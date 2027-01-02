// SPDX-FileCopyrightText: Copyright (c) 2026 Qiusheng Wu and Terrio contributors
// SPDX-License-Identifier: MIT

//! How `ili2gpkg` 5.3.1 maps an association, deduced from its output. An association with two roles and
//! no attributes where one role admits a single object is *embedded*: a column of the table of the class
//! on the other side refers to the class of the role, and the association has no table. Any other
//! association has a table of its own with one column per role, `NOT NULL`, and its attributes; when it
//! has attributes and one role admits several objects, that role's column is `UNIQUE`.

use std::collections::{HashMap, HashSet};

use super::foreign::Foreign;
use super::inheritance::Plan;
use super::system::{ClassTable, Column, ColumnKind, EnumTable, ForeignKey};
use super::{Result, TakenNames, check_table, column_name, column_type, ili, names, unsupported};
use crate::Error;
use crate::drivers::vector::ili::{Association, Catalog, Model, Role, Scope, Topic, Type};

/// Where the next thing declared in a topic goes: `ili2gpkg` writes the tables in the order the classes and
/// the associations are declared.
#[derive(Clone, Copy)]
pub(super) enum Step {
    Class(usize),
    Association(usize),
}

pub(super) fn declared(topic: &Topic) -> Vec<Step> {
    let mut steps = Vec::new();
    for at in 0..=topic.classes.len() {
        steps.extend(
            (0..topic.associations.len()).filter(|&j| topic.associations[j].after.min(topic.classes.len()) == at).map(Step::Association),
        );
        if at < topic.classes.len() {
            steps.push(Step::Class(at));
        }
    }
    steps
}

/// What an association becomes.
pub(super) enum Place {
    /// `EXTENDS` an embedded association and adds nothing: it is a row of the class names, no more.
    Extension { base: String },
    /// `EXTENDS` an association that has a table: a type of that table (`T_Type`), with the attributes it adds in its columns.
    /// `base` is the association it extends, `root` the position of the one whose table it is.
    Merged { base: String, root: usize },
    /// A column in the table of the class on the other side.
    Embedded,
    /// A table of its own, whose roles refer to `targets`, the tables of each role: several when the class is abstract and has none
    /// (a column for each, none of them required); `unique` is the role whose column is `UNIQUE`.
    Own { targets: Vec<Vec<String>>, unique: Option<usize> },
}

/// A column that an embedded association adds to a table.
#[derive(Clone)]
pub(super) struct Key {
    /// The class of the topic whose attributes the column follows.
    pub holder: usize,
    /// `Model.Topic.Association.role`.
    pub ili: String,
    pub role: String,
    pub target: String,
    pub not_null: bool,
    /// A column of a structure that follows all its attributes, and not those of one class.
    pub last: bool,
    /// A column that goes before `T_Id`: the table of a class of an earlier model that holds the structure writes it first.
    pub first: bool,
    /// The role of the class that holds the column is `ORDERED`: a `T_Seq` column follows it.
    pub ordered: bool,
}

/// The associations of a topic: what each becomes, and the columns they add to the tables of the classes.
pub(super) struct Layout {
    pub places: Vec<Place>,
    /// By class of the topic: the columns embedded in its table.
    pub keys: Vec<Vec<Key>>,
    /// The columns that the table of a class of another topic or model gets, by the name of that class (`Model.Topic.Class`).
    pub cross: Vec<(String, Key)>,
}

/// The class and the topic (as positions in the model) that a role points to.
fn resolve(model: &Model, at: usize, target: &str) -> Result<(usize, usize)> {
    let parts: Vec<&str> = target.split('.').collect();
    let (topic, class) = match parts.as_slice() {
        [class] => (model.topics[at].name.as_str(), *class),
        [topic, class] => (*topic, *class),
        [m, topic, class] if *m == model.name => (*topic, *class),
        _ => return Err(unsupported(format_args!("a role that points to a class outside the topics of its model ({target})"))),
    };
    let found = model.topics.iter().position(|t| t.name == topic).and_then(|t| {
        let c = model.topics[t].classes.iter().position(|c| c.name == class)?;
        Some((t, c))
    });
    found.ok_or_else(|| unsupported(format_args!("a role that points to a class outside the topics of its model ({target})")))
}

/// The single class a role points to.
fn target_of(model: &Model, at: usize, role: &Role) -> Result<(usize, usize)> {
    match role.targets.as_slice() {
        [one] => resolve(model, at, one),
        _ => Err(unsupported(format_args!("a role that points to no class or to several ({})", role.name))),
    }
}

/// The table of the class of another model that a role points to.
fn other<'a>(model: &Model, at: usize, association: &Association, role: &Role, outside: &'a Foreign) -> Option<&'a str> {
    let key = (model.name.clone(), model.topics[at].name.clone(), association.name.clone(), role.name.clone());
    outside.roles.get(&key).map(|b| b.table.as_str())
}

/// By topic and class: whether a role of an association points to it.
pub(super) fn referenced(model: &Model, outside: &Foreign) -> Result<Vec<Vec<bool>>> {
    let mut out: Vec<Vec<bool>> = model.topics.iter().map(|t| vec![false; t.classes.len()]).collect();
    for (t, topic) in model.topics.iter().enumerate() {
        for association in topic.associations.iter().filter(|a| a.extends.is_none()) {
            // The class that holds an embedded column is not referred to, the other one is.
            let holder = embedded_in(model, t, association, outside).map(|(holder, _)| holder);
            for role in association.roles.iter().enumerate().filter(|(n, _)| Some(*n) != holder).map(|(_, r)| r) {
                if other(model, t, association, role, outside).is_some() {
                    continue;
                }
                let (tt, c) = target_of(model, t, role)?;
                out[tt][c] = true;
            }
        }
    }
    Ok(out)
}

/// The name in `topic` of an association or class, written plain or qualified.
fn local_name<'a>(model: &str, topic: &str, name: &'a str) -> &'a str {
    [format!("{model}.{topic}."), format!("{topic}.")].iter().find_map(|p| name.strip_prefix(p.as_str())).unwrap_or(name)
}

fn many(role: &Role) -> bool {
    role.max.is_none_or(|m| m > 1)
}

/// For an association that is embedded: the position of the role whose class holds the column, and of the role that names it
/// and gives the class it refers to. With two roles and no attributes, the class of the role that admits several holds it; if
/// neither does, the class of the second. `OID AS` does not change it: `ili2gpkg` ignores the identifier of an embedded association.
fn embedding(association: &Association) -> Option<(usize, usize)> {
    let [first, second] = association.roles.as_slice() else { return None };
    match (many(first), many(second)) {
        _ if !association.attributes.is_empty() => None,
        (true, true) => None,
        (true, false) => Some((0, 1)),
        _ => Some((1, 0)),
    }
}

/// The position in the topic of the association that the one at `j` extends, when it is there.
fn base_of(model: &Model, topic: &Topic, j: usize) -> Option<usize> {
    let base = local_name(&model.name, &topic.name, topic.associations[j].extends.as_deref()?);
    topic.associations.iter().position(|a| a.name == base)
}

/// The position of the association that has the table an association is written in: the first one of those it extends.
fn root_of(model: &Model, topic: &Topic, j: usize) -> usize {
    std::iter::successors(Some(j), |&k| base_of(model, topic, k)).take(topic.associations.len() + 1).last().unwrap_or(j)
}

/// Whether an association that extends this one adds attributes, which gives it a table (`ili2gpkg` does not embed it).
fn grows(model: &Model, at: usize, association: &Association) -> bool {
    let topic = &model.topics[at];
    let Some(j) = topic.associations.iter().position(|a| a.name == association.name) else { return false };
    topic
        .associations
        .iter()
        .enumerate()
        .any(|(k, a)| k != j && a.extends.is_some() && !a.attributes.is_empty() && root_of(model, topic, k) == j)
}

/// For an association that is embedded in this model (a column cannot go into a table of another model, so
/// `ili2gpkg` writes a table for the association when the holder is foreign): the holder and naming roles.
fn embedded_in(model: &Model, at: usize, association: &Association, outside: &Foreign) -> Option<(usize, usize)> {
    embedding(association)
        .filter(|&(holder, _)| other(model, at, association, &association.roles[holder], outside).is_none())
        .filter(|_| !grows(model, at, association))
}

/// What each association of the topic at `at` becomes. `roots` has, for each topic up to this one, the table that holds
/// the objects of each class (none for an abstract class without a table).
pub(super) fn layout(model: &Model, at: usize, plan: &Plan, roots: &[Vec<Option<String>>], outside: &Foreign) -> Result<Layout> {
    let topic = &model.topics[at];
    let mut places = Vec::new();
    let mut cross = Vec::new();
    let mut keys: Vec<Vec<Key>> = topic.classes.iter().map(|_| Vec::new()).collect();
    // By class (topic and position): the names that its roles and attributes take.
    let mut taken: HashMap<(usize, usize), Vec<String>> = HashMap::new();
    for (j, association) in topic.associations.iter().enumerate() {
        let name = &association.name;
        if association.extended || (association.has_oid && oid_of(association).is_none()) {
            return Err(unsupported(format_args!(
                "an association with EXTENDED or with an OID AS other than INTERLIS.UUIDOID or INTERLIS.STANDARDOID ({name})"
            )));
        }
        if association.has_oid && topic.uuid_oid {
            return Err(unsupported(format_args!("an association with OID AS in a topic that has one too ({name})")));
        }
        if let Some(base) = &association.extends {
            // `ili2gpkg` writes the same thing as for the association it extends, which was only seen when that one is embedded.
            let base = local_name(&model.name, &topic.name, base);
            let embedded = topic
                .associations
                .iter()
                .find(|a| a.name == base)
                .is_some_and(|b| !b.has_oid && !b.extended && b.extends.is_none() && embedded_in(model, at, b, outside).is_some());
            let base = format!("{}.{}.{base}", model.name, topic.name);
            // An extension that is abstract or has an identifier of its own was not seen: it is refused below.
            let plain = !association.has_oid && !association.is_abstract;
            if association.roles.is_empty() && association.attributes.is_empty() && embedded && plain {
                places.push(Place::Extension { base });
                continue;
            }
            let root = root_of(model, topic, j);
            // The model may declare them in any order, but where `ili2gpkg` puts the columns then was not seen.
            if root > j || base_of(model, topic, j).is_some_and(|k| k > j) {
                return Err(unsupported(format_args!("an association declared before the one it extends ({name})")));
            }
            let root_place = places.get(root).filter(|_| root != j);
            let (Some(Place::Own { targets, .. }), false) = (root_place, association.has_oid || association.is_abstract) else {
                return Err(unsupported(format_args!(
                    "an association that extends one that has no table, or an abstract or OID one ({name})"
                )));
            };
            // Not seen with a role to a class of another model.
            let root_association = &topic.associations[root];
            if root_association.roles.iter().any(|r| other(model, at, root_association, r, outside).is_some()) {
                return Err(unsupported(format_args!("an association that extends one with a role to a class of another model ({name})")));
            }
            if topic.associations[root].is_abstract || topic.associations[root].has_oid {
                return Err(unsupported(format_args!("an association that extends an abstract one or one with OID AS ({name})")));
            }
            check_extension(model, topic, j)?;
            // A role may only narrow one of the base, to classes that are written in the same table.
            for role in &association.roles {
                let k = topic.associations[root].roles.iter().position(|r| r.name == role.name);
                let same =
                    k.is_some_and(|k| role_tables(model, at, plan, association, role, roots, outside).is_ok_and(|t| t == targets[k]));
                if !same || role.ordered {
                    return Err(unsupported(format_args!(
                        "an association that extends another with a role that is ORDERED or points to other tables ({name})"
                    )));
                }
                // The column follows the role of the base: what `ili2gpkg` does with another cardinality was not seen. One that is not
                // written is inherited.
                let narrowed = |b: &Role| role.stated && (role.min, role.max) != (b.min, b.max);
                if k.is_some_and(|k| narrowed(&topic.associations[root].roles[k])) {
                    return Err(unsupported(format_args!(
                        "an association that extends another and changes the cardinality of a role ({name}.{})",
                        role.name
                    )));
                }
            }
            places.push(Place::Merged { base, root });
            continue;
        }
        check_roles(model, at, plan, association, outside, &mut taken)?;
        let Some((holder, naming)) = embedded_in(model, at, association, outside) else {
            places.push(own(model, at, plan, association, roots, outside, grows(model, at, association))?);
            continue;
        };
        let (holder, naming) = (&association.roles[holder], &association.roles[naming]);
        // The class that holds the column, and the role that names it and gives the class it refers to.
        let (holder_topic, holder_class) = target_of(model, at, holder)?;
        if holder_topic != at {
            return Err(unsupported(format_args!("an association that is embedded in a class of another topic ({name})")));
        }
        let target = match other(model, at, association, naming, outside) {
            Some(table) => Some(table.to_owned()),
            None => {
                let (ref_topic, ref_class) = target_of(model, at, naming)?;
                roots.get(ref_topic).and_then(|t| t[ref_class].clone())
            }
        };
        let target = target
            .ok_or_else(|| unsupported(format_args!("a role that points to a class of a topic that comes later ({})", naming.name)))?;
        // The tables that have the classes: that of the class, or those of the classes under an abstract one.
        let tables = plan.tables_holding(holder_class);
        // Seen for a role that admits several objects of a class that has its own table, in an association with nothing else.
        if holder.ordered && (!many(holder) || tables != [holder_class] || association.has_oid || association.is_abstract) {
            return Err(unsupported(format_args!(
                "an ORDERED role of an embedded association that is abstract, has OID AS, admits a single object or whose class has not one table of its own ({name}.{})",
                holder.name
            )));
        }
        if tables.is_empty() {
            // A class that extends one of another topic or model has the table of its base, which that topic writes.
            let Some((base, _)) = &plan.foreign[holder_class] else {
                return Err(unsupported(format_args!("an association that is embedded in a class with no table ({name})")));
            };
            cross.push((
                base.clone(),
                Key {
                    holder: holder_class,
                    ili: format!("{}.{}.{name}.{}", model.name, topic.name, naming.name),
                    role: naming.name.clone(),
                    target: target.clone(),
                    not_null: false,
                    ordered: holder.ordered,
                    last: true,
                    first: false,
                },
            ));
            places.push(Place::Embedded);
            continue;
        }
        for j in tables {
            keys[j].push(Key {
                holder: holder_class,
                ili: format!("{}.{}.{name}.{}", model.name, topic.name, naming.name),
                role: naming.name.clone(),
                target: target.clone(),
                not_null: naming.min >= 1 && j == holder_class,
                ordered: holder.ordered,
                last: false,
                first: false,
            });
        }
        places.push(Place::Embedded);
    }
    // `ili2gpkg` writes the columns of the embedded associations of a class in the order of the names of their roles, by byte.
    keys.iter_mut().for_each(|k| k.sort_by(|a, b| a.role.cmp(&b.role)));
    Ok(Layout { places, keys, cross })
}

/// The type of the `T_Ili_Tid` column of an association with `OID AS`, and the domain that `ili2gpkg` records for it.
fn oid_of(association: &Association) -> Option<(&'static str, &'static str)> {
    match association.oid_domain.as_deref() {
        Some("INTERLIS.UUIDOID") => Some(("TEXT(36)", "INTERLIS.UUIDOID")),
        Some("INTERLIS.STANDARDOID") => Some(("TEXT(200)", "INTERLIS.STANDARDOID")),
        _ => None,
    }
}

/// The tables that a role of an association refers to.
fn role_tables(
    model: &Model,
    at: usize,
    plan: &Plan,
    association: &Association,
    role: &Role,
    roots: &[Vec<Option<String>>],
    outside: &Foreign,
) -> Result<Vec<String>> {
    if let Some(table) = other(model, at, association, role, outside) {
        return Ok(vec![table.to_owned()]);
    }
    let (t, c) = target_of(model, at, role)?;
    let mut tables: Vec<String> = roots.get(t).and_then(|r| r[c].clone()).into_iter().collect();
    // An abstract class with no table: the tables of the classes under it.
    if tables.is_empty() && t == at {
        tables = plan.tables_holding(c).into_iter().filter_map(|j| roots[at][j].clone()).collect();
    }
    if tables.is_empty() {
        return Err(unsupported(format_args!("a role that points to a class of a topic that comes later ({})", role.name)));
    }
    Ok(tables)
}

/// The name of the `T_Seq` column of an `ORDERED` role, after the column it follows: that of the role or, when the association is
/// embedded, that of the other role. What `ili2gpkg` does when the table has that name
/// already, or when it is too long, was not seen.
pub(super) fn sequence_column(column: &str, of: &str, seen: &mut HashSet<String>) -> Result<String> {
    let name = format!("{column}_T_Seq");
    if name.len() > names::MAX_NAME || !seen.insert(name.to_ascii_lowercase()) {
        return Err(unsupported(format_args!("the column name '{name}' of an ORDERED role ({of}), which is taken or too long")));
    }
    Ok(name)
}

/// Refuses the combinations of what an association with a table may have that were not compared with `ili2gpkg` 5.3.1: each was
/// seen alone, and `ORDERED`, `OID AS`, booleans and enumerations together in one of two roles that nothing extends.
/// Booleans and enumerations are refused where the type of the attribute is known.
fn check_combination(association: &Association, typed: bool) -> Result<()> {
    let refuse = |what: &str| Err(unsupported(format_args!("{what} ({})", association.name)));
    let ordered = association.roles.iter().any(|r| r.ordered);
    let several = association.roles.len() > 2;
    if typed && (ordered || several) {
        return refuse("an association with an ORDERED role or more than two roles that another extends");
    }
    if several && (ordered || association.has_oid) {
        return refuse("an association of more than two roles with an ORDERED one or with OID AS");
    }
    if association.is_abstract && (ordered || association.has_oid || (several && !association.attributes.is_empty())) {
        return refuse("an abstract association with an ORDERED role, OID AS or more than two roles and attributes");
    }
    if association.roles.iter().any(|r| r.ordered && !many(r)) {
        return refuse("an ORDERED role that admits a single object");
    }
    Ok(())
}

/// Refuses a role or an attribute with the name of a column that is added to the table, which would be changed.
pub(super) fn check_added(name: &str, of: &str, added: &HashSet<String>) -> Result<()> {
    if added.contains(&names::shorten(&name.to_ascii_lowercase(), names::MAX_NAME)?) {
        return Err(unsupported(format_args!("the column name '{name}' ({of}), which is the one of a column that is added")));
    }
    Ok(())
}

/// An association that has a table of its own.
fn own(
    model: &Model,
    at: usize,
    plan: &Plan,
    association: &Association,
    roots: &[Vec<Option<String>>],
    outside: &Foreign,
    grown: bool,
) -> Result<Place> {
    if association.roles.len() < 2 {
        return Err(unsupported(format_args!("an association of less than two roles ({})", association.name)));
    }
    let mut targets = Vec::new();
    for role in &association.roles {
        if role.ordered && other(model, at, association, role, outside).is_some() {
            return Err(unsupported(format_args!(
                "a role that is ORDERED and whose class is in another model ({}.{})",
                association.name, role.name
            )));
        }
        let tables = role_tables(model, at, plan, association, role, roots, outside)?;
        // `ili2gpkg` writes one `T_Seq` column for a role, which was only seen with one table.
        if role.ordered && tables.len() > 1 {
            return Err(unsupported(format_args!("a role that is ORDERED and points to several tables ({})", role.name)));
        }
        targets.push(tables);
    }
    let unique = match association.roles.as_slice() {
        [first, second] if (!association.attributes.is_empty() || grown) && many(first) != many(second) => {
            let n = if many(first) { 0 } else { 1 };
            // `ili2gpkg` writes it only when the class of that role is in the topic of the association.
            let local = other(model, at, association, &association.roles[n], outside).is_none()
                && target_of(model, at, &association.roles[n]).is_ok_and(|(t, _)| t == at);
            local.then_some(n)
        }
        _ => None,
    };
    Ok(Place::Own { targets, unique })
}

/// The table of an association that has one: a column for each role, then its attributes.
pub(super) fn table(
    catalog: &Catalog,
    at: Scope<'_>,
    (association, extensions): (&Association, &[(&Association, String)]),
    place: &Place,
    table: String,
    interlis_unqualified: bool,
    used: &mut TakenNames,
) -> Result<(ClassTable, Vec<EnumTable>)> {
    let Place::Own { targets, unique } = place else { unreachable!("a table of an association that has one") };
    let (model, topic) = (at.model.name.as_str(), at.topic.expect("an association of a topic").name.as_str());
    let key = names::key_table(&table)?;
    let (fkey, index) = (
        names::first_free(&format!("{key}_T_basket_fkey"), &mut used.keys),
        names::first_free(&format!("{key}_t_basket_idx"), &mut used.indexes),
    );
    let mut seen: HashSet<String> = ["t_id".into(), "t_basket".into()].into();
    // The associations that extend this one are written in its table, told apart by `T_Type`.
    let typed = !extensions.is_empty();
    check_combination(association, typed)?;
    // The names of the columns that are added, besides `T_Id` and `T_basket`, which `column_name` refuses.
    let mut added: HashSet<String> = HashSet::new();
    if typed {
        seen.insert("t_type".into());
        added.insert("t_type".into());
    }
    let type_column = if typed { "\n  ,T_Type TEXT(60) NOT NULL" } else { "" };
    let oid = oid_of(association).filter(|_| association.has_oid);
    let oid_column = match oid {
        Some((sql_type, _)) => {
            seen.insert("t_ili_tid".into());
            added.insert("t_ili_tid".into());
            format!("\n  ,T_Ili_Tid {sql_type} NULL")
        }
        None => String::new(),
    };
    let mut declarations = String::new();
    let mut foreign_keys = Vec::new();
    let mut unique_columns = Vec::new();
    // After `T_Id`, `T_basket` and the identifier.
    let mut position = 2 + usize::from(typed) + usize::from(oid.is_some());
    for (n, (role, tables)) in association.roles.iter().zip(targets).enumerate() {
        for target in tables {
            let many = tables.len() > 1;
            let wanted = if many { format!("{}_{target}", role.name) } else { role.name.clone() };
            check_added(&wanted, &association.name, &added)?;
            let column = column_name(&wanted, &association.name, &mut seen, false)?;
            let (constraint, role_index) = (
                names::first_free(&format!("{key}_{}_fkey", names::key_table(&column)?), &mut used.keys),
                names::first_free(&format!("{key}_{}_idx", names::key_table(&column)?), &mut used.indexes),
            );
            let null = if many { "NULL" } else { "NOT NULL" };
            declarations.push_str(&format!(
                "\n  ,{column} INTEGER {null} CONSTRAINT {constraint} REFERENCES {target} DEFERRABLE INITIALLY DEFERRED"
            ));
            if *unique == Some(n) {
                unique_columns.push((column.clone(), position));
            }
            let seq = if role.ordered { Some(sequence_column(&column, &association.name, &mut seen)?) } else { None };
            foreign_keys.push(ForeignKey {
                ili: format!("{model}.{topic}.{}.{}", association.name, role.name),
                column,
                target: target.clone(),
                index: role_index,
                position,
            });
            position += 1;
            if let Some(seq) = seq {
                added.insert(seq.to_ascii_lowercase());
                declarations.push_str(&format!("\n  ,{seq} INTEGER NOT NULL"));
                position += 1;
            }
        }
    }
    let mut columns = Vec::new();
    let mut enums = Vec::new();
    let writers = std::iter::once((association, None)).chain(extensions.iter().map(|(a, name)| (*a, Some(name))));
    for (writer, subtype) in writers {
        for attribute in &writer.attributes {
            let path = format!("{}.{}", writer.name, attribute.name);
            if attribute.extended || attribute.only_mandatory || attribute.transient {
                return Err(unsupported(format_args!("an attribute of an association that is transient or extends another ({path})")));
            }
            // A structure is a column of its own table, which refers to this one.
            if catalog.structure_of(at, &attribute.ty).is_some() && !super::structures::is_geometry(catalog, at, attribute) {
                // `structures::keys` writes it only for an association with a table of its own.
                if typed {
                    return Err(unsupported(format_args!("a structure in an association that extends another or is extended ({path})")));
                }
                continue;
            }
            // The rows of the base share the table and have no value for it; what `ili2gpkg` writes was not seen.
            if subtype.is_some() && attribute.mandatory {
                return Err(unsupported(format_args!("a MANDATORY attribute in an association that extends another ({path})")));
            }
            check_added(&attribute.name, &writer.name, &added)?;
            // Two extensions may have an attribute of the same name: how `ili2gpkg` names the second column was not seen.
            if subtype.is_some() && seen.contains(&attribute.name.to_ascii_lowercase()) {
                return Err(unsupported(format_args!("a column name that repeats in an association that extends another ({path})")));
            }
            let column = column_name(&attribute.name, &writer.name, &mut seen, typed)?;
            let mut mandatory = false;
            let (sql_type, kind) = column_type(catalog, at, attribute, &path, interlis_unqualified, &mut mandatory)?;
            if mandatory {
                return Err(unsupported(format_args!("a domain that is MANDATORY in an association ({path})")));
            }
            // Seen in an association of two roles that is not abstract and that no other shares a table with.
            if (typed || association.roles.len() > 2 || association.is_abstract)
                && matches!(kind, ColumnKind::Boolean(_) | ColumnKind::Enumeration { .. })
            {
                return Err(unsupported(format_args!(
                    "a boolean or an enumeration in an association that is abstract, has more than two roles, extends another or is extended ({path})"
                )));
            }
            if let Type::Enumeration(e) = &attribute.ty {
                let topic = at.topic.expect("an association of a topic");
                let name = names::enumeration_table(&topic.name, &writer.name, &attribute.name)?;
                check_table(&name)?;
                ili::check_elements(&e.elements).map_err(|m| Error::InvalidData(format!("INTERLIS model: the attribute {path}: {m}")))?;
                let values = ili::EnumValues::of(&e.elements, false, e.ordered);
                enums.push(EnumTable { ili: format!("{model}.{}.{}.{}", topic.name, writer.name, attribute.name), name, values });
            }
            declarations.push_str(&format!("\n  ,{column} {sql_type} {}", if attribute.mandatory { "NOT NULL" } else { "NULL" }));
            columns.push(Column {
                ili: attribute.name.clone(),
                owner: format!("{model}.{topic}.{}", writer.name),
                subtype: subtype.cloned(),
                tables: vec![table.clone()],
                name: column,
                kind,
                display_name: attribute.display_name.clone(),
            });
        }
    }
    let mut autoindexes = Vec::new();
    for (column, position) in unique_columns {
        let constraint = names::first_free(&format!("{key}_{}_key", names::key_table(&column)?), &mut used.keys);
        declarations.push_str(&format!("\n  ,CONSTRAINT {constraint} UNIQUE ({column})"));
        autoindexes.push(vec![position]);
    }
    let sql = format!(
        "CREATE TABLE {table} (\n  T_Id INTEGER NOT NULL PRIMARY KEY\n  ,T_basket INTEGER NOT NULL CONSTRAINT {fkey} \
         REFERENCES T_ILI2DB_BASKET DEFERRABLE INITIALLY DEFERRED{type_column}{oid_column}{declarations}\n)"
    );
    let types = typed.then(|| {
        let mut types: Vec<String> = std::iter::once(table.clone()).chain(extensions.iter().map(|(_, name)| name.clone())).collect();
        types.sort();
        types
    });
    let table = ClassTable {
        name: table,
        index,
        sql,
        description: None,
        display_name: None,
        columns,
        types,
        oid: oid.map(|(_, domain)| domain),
        kind: "ASSOCIATION",
        foreign_keys,
        lead: 0,
        autoindexes,
        side: None,
        base: None,
    };
    Ok((table, enums))
}

/// The errors of the model in what the association at `j`, which extends another, declares: a role or an attribute that repeats,
/// a reversed cardinality, and an attribute named like a role or an attribute of an association above it.
fn check_extension(model: &Model, topic: &Topic, j: usize) -> Result<()> {
    let association = &topic.associations[j];
    let invalid = |m: String| Error::InvalidData(format!("INTERLIS model: association {}: {m}", association.name));
    for (n, role) in association.roles.iter().enumerate() {
        if association.roles[..n].iter().any(|r| r.name == role.name) {
            return Err(invalid(format!("there can not be a role {} twice", role.name)));
        }
        if let Some(max) = role.max
            && max < role.min
        {
            return Err(invalid(format!("the role {} has cardinality {}..{max}", role.name, role.min)));
        }
    }
    let chain: Vec<&Association> = std::iter::successors(Some(j), |&k| base_of(model, topic, k))
        .take(topic.associations.len())
        .map(|k| &topic.associations[k])
        .collect();
    for (n, attribute) in association.attributes.iter().enumerate() {
        if association.attributes[..n].iter().any(|a| a.name == attribute.name) {
            return Err(invalid(format!("defines the attribute {} twice", attribute.name)));
        }
        if chain.iter().any(|a| a.roles.iter().any(|r| r.name == attribute.name)) {
            return Err(invalid(format!("the attribute {} is already a role", attribute.name)));
        }
        // One that is `EXTENDED` is refused where the table is written.
        if !attribute.extended && chain[1..].iter().any(|a| a.attributes.iter().any(|b| b.name == attribute.name)) {
            return Err(invalid(format!("the attribute {} is already one of an association it extends", attribute.name)));
        }
    }
    Ok(())
}

/// The errors of the model that `ili2c` finds in the roles and attributes of an association: a name that repeats in the
/// association, a reversed cardinality, a role named like an attribute or role of an opposing class (or of its ancestors or
/// descendants), and a role to another topic that is not `EXTERNAL`.
fn check_roles(
    model: &Model,
    at: usize,
    plan: &Plan,
    association: &Association,
    outside: &Foreign,
    taken: &mut HashMap<(usize, usize), Vec<String>>,
) -> Result<()> {
    let invalid = |m: String| Error::InvalidData(format!("INTERLIS model: association {}: {m}", association.name));
    for (n, role) in association.roles.iter().enumerate() {
        if association.roles[..n].iter().any(|r| r.name == role.name) {
            return Err(invalid(format!("there can not be a role {} twice", role.name)));
        }
        if let Some(max) = role.max
            && max < role.min
        {
            return Err(invalid(format!("the role {} has cardinality {}..{max}", role.name, role.min)));
        }
        if other(model, at, association, role, outside).is_some() {
            if !role.external {
                return Err(invalid(format!("the role {} points to another model and has to be EXTERNAL", role.name)));
            }
            continue;
        }
        let (t, c) = target_of(model, at, role)?;
        if model.topics[t].classes[c].is_structure {
            return Err(invalid(format!("the role {} points to the structure {}", role.name, model.topics[t].classes[c].name)));
        }
        if t != at && !role.external {
            return Err(invalid(format!("the role {} points to another topic and has to be EXTERNAL", role.name)));
        }
    }
    for (n, attribute) in association.attributes.iter().enumerate() {
        if association.attributes[..n].iter().any(|a| a.name == attribute.name) {
            return Err(invalid(format!("defines the attribute {} twice", attribute.name)));
        }
        if association.roles.iter().any(|r| r.name == attribute.name) {
            return Err(invalid(format!("the attribute {} is already a role", attribute.name)));
        }
    }
    for (n, role) in association.roles.iter().enumerate() {
        if other(model, at, association, role, outside).is_some() {
            continue;
        }
        let (t, c) = target_of(model, at, role)?;
        // `ili2c` checks role-name clashes only on target classes in the association's own topic.
        if t != at {
            continue;
        }
        let class = &model.topics[t].classes[c];
        // The attributes and roles of the class, its ancestors and its descendants.
        let related: Vec<usize> = (0..model.topics[t].classes.len()).filter(|&k| plan.descends(c, k) || plan.descends(k, c)).collect();
        for other in association.roles.iter().enumerate().filter(|(m, _)| *m != n).map(|(_, r)| r) {
            let clash = related.iter().any(|&k| {
                model.topics[t].classes[k].attributes.iter().any(|a| a.name == other.name)
                    || taken.get(&(t, k)).is_some_and(|names| names.contains(&other.name))
            });
            if clash {
                return Err(invalid(format!("the role {} is already an attribute or role of {}", other.name, class.name)));
            }
        }
    }
    for (n, role) in association.roles.iter().enumerate() {
        if other(model, at, association, role, outside).is_some() {
            continue;
        }
        let (t, c) = target_of(model, at, role)?;
        if t != at {
            continue;
        }
        for other in association.roles.iter().enumerate().filter(|(m, _)| *m != n).map(|(_, r)| r) {
            taken.entry((t, c)).or_default().push(other.name.clone());
        }
    }
    Ok(())
}
