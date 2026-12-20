use crate::field::Fp2;
use super::{check_nonzero, evaluate_required, take, Inputs};

pub struct Expression {
    start: usize,
    end: usize,
}

pub enum TableCoordinate<T> {
    Challenge(usize),
    Complement(usize),
    Fixed(T),
}

#[derive(Clone, Copy)]
pub enum CommitmentSource {
    Activation,
    Helper,
    Incoming,
    Outgoing,
}

pub struct PrivateTable<T> {
    pub commitment: CommitmentSource,
    pub slices: Vec<(usize, bool)>,
    pub log_size: usize,
    pub point: Vec<TableCoordinate<T>>,
    pub mask_row: usize,
    pub extension_round: usize,
}

pub enum TableEntry<T> {
    Eq { start: usize, point: Vec<T> },
    Public(usize),
    Private(PrivateTable<T>),
}

#[derive(Clone, Copy)]
pub enum FactorRef {
    Table(usize),
    Node(usize),
}

pub struct Summand<T> {
    pub coefficient: T,
    pub factors: Vec<FactorRef>,
}

pub enum Node<T> {
    Affine { constant: T, entries: Vec<(T, usize)> },
    Sum(Vec<Summand<T>>),
}

pub struct Term<T> {
    pub coefficient: T,
    pub wrapper: Vec<usize>,
    pub factors: Vec<FactorRef>,
}

pub struct Body<T> {
    pub tables: Vec<TableEntry<T>>,
    pub nodes: Vec<Node<T>>,
    pub terms: Vec<Term<T>>,
    pub hosted: Vec<(usize, T)>,
}

pub struct Template {
    pub body: Body<Expression>,
    pub nonzero: Vec<Expression>,
}

pub struct Layout {
    pub incoming_row: usize,
    pub outgoing_row: usize,
}

pub enum BuildError {
    MalformedTable,
    ZeroBatchingChallenge,
}

fn take_index(words: &[u64], position: &mut usize) -> Option<usize> {
    let word = require_some!(take(words, position));
    if word > usize::MAX as u64 {
        return None;
    }
    Some(word as usize)
}

fn take_bit(words: &[u64], position: &mut usize) -> Option<bool> {
    match require_some!(take(words, position)) {
        0 => Some(false),
        1 => Some(true),
        _ => None,
    }
}

macro_rules! read_list {
    ($words:expr, $position:expr, $next:expr) => {{
        let count = require_some!(take_index($words, $position));
        if count > $words.len() - *$position {
            return None;
        }
        let mut result = Vec::with_capacity(count);
        let mut index = 0;
        let mut valid = true;
        while index < count && valid {
            match $next {
                Some(item) => result.push(item),
                None => valid = false,
            }
            index += 1;
        }
        if !valid {
            return None;
        }
        result
    }};
}

fn read_expression(words: &[u64], position: &mut usize) -> Option<Expression> {
    let size = require_some!(take_index(words, position));
    if size > words.len() - *position {
        return None;
    }
    let start = *position;
    *position += size;
    Some(Expression { start, end: *position })
}

fn read_coordinate(words: &[u64], position: &mut usize) -> Option<TableCoordinate<Expression>> {
    match require_some!(take(words, position)) {
        0 => Some(TableCoordinate::Challenge(require_some!(take_index(words, position)))),
        1 => Some(TableCoordinate::Complement(require_some!(take_index(words, position)))),
        2 => Some(TableCoordinate::Fixed(require_some!(read_expression(words, position)))),
        _ => None,
    }
}

fn read_private_slice(words: &[u64], position: &mut usize) -> Option<(usize, bool)> {
    let offset = require_some!(take_index(words, position));
    let imaginary = require_some!(take_bit(words, position));
    Some((offset, imaginary))
}

fn read_indexed_expression(words: &[u64], position: &mut usize) -> Option<(usize, Expression)> {
    let index = require_some!(take_index(words, position));
    let expression = require_some!(read_expression(words, position));
    Some((index, expression))
}

fn read_affine_entry(words: &[u64], position: &mut usize) -> Option<(Expression, usize)> {
    let (index, expression) = require_some!(read_indexed_expression(words, position));
    Some((expression, index))
}

fn read_commitment(words: &[u64], position: &mut usize) -> Option<CommitmentSource> {
    match require_some!(take(words, position)) {
        0 => Some(CommitmentSource::Activation),
        1 => Some(CommitmentSource::Helper),
        2 => Some(CommitmentSource::Incoming),
        3 => Some(CommitmentSource::Outgoing),
        _ => None,
    }
}

fn read_mask_row(
    words: &[u64],
    position: &mut usize,
    commitment: CommitmentSource,
    layout: &Layout,
) -> Option<usize> {
    match commitment {
        CommitmentSource::Incoming => Some(layout.incoming_row),
        CommitmentSource::Outgoing => Some(layout.outgoing_row),
        _ => take_index(words, position),
    }
}

fn read_table(words: &[u64], position: &mut usize, layout: &Layout) -> Option<TableEntry<Expression>> {
    match require_some!(take(words, position)) {
        0 => {
            let start = require_some!(take_index(words, position));
            let point = read_list!(words, position, read_expression(words, position));
            Some(TableEntry::Eq { start, point })
        }
        1 => Some(TableEntry::Public(require_some!(take_index(words, position)))),
        2 => {
            let commitment = require_some!(read_commitment(words, position));
            let log_size = require_some!(take_index(words, position));
            let mask_row = require_some!(read_mask_row(words, position, commitment, layout));
            let extension_round = require_some!(take_index(words, position));
            let slices = read_list!(words, position, read_private_slice(words, position));
            let point = read_list!(words, position, read_coordinate(words, position));
            Some(TableEntry::Private(PrivateTable {
                commitment,
                slices,
                log_size,
                point,
                mask_row,
                extension_round,
            }))
        }
        _ => None,
    }
}

fn read_factor(words: &[u64], position: &mut usize) -> Option<FactorRef> {
    match require_some!(take(words, position)) {
        0 => Some(FactorRef::Table(require_some!(take_index(words, position)))),
        1 => Some(FactorRef::Node(require_some!(take_index(words, position)))),
        _ => None,
    }
}

fn read_summand(words: &[u64], position: &mut usize) -> Option<Summand<Expression>> {
    let coefficient = require_some!(read_expression(words, position));
    let factors = read_list!(words, position, read_factor(words, position));
    Some(Summand { coefficient, factors })
}

fn read_node(words: &[u64], position: &mut usize) -> Option<Node<Expression>> {
    match require_some!(take(words, position)) {
        0 => {
            let constant = require_some!(read_expression(words, position));
            let entries = read_list!(words, position, read_affine_entry(words, position));
            Some(Node::Affine { constant, entries })
        }
        1 => Some(Node::Sum(read_list!(
            words,
            position,
            read_summand(words, position)
        ))),
        _ => None,
    }
}

fn read_term(words: &[u64], position: &mut usize) -> Option<Term<Expression>> {
    let coefficient = require_some!(read_expression(words, position));
    let wrapper = read_list!(words, position, take_index(words, position));
    let factors = read_list!(words, position, read_factor(words, position));
    Some(Term { coefficient, wrapper, factors })
}

pub fn decode(words: &[u64], layout: &Layout) -> Option<Template> {
    let mut cursor = 0;
    let position = &mut cursor;
    let tables = read_list!(words, position, read_table(words, position, layout));
    let nodes = read_list!(words, position, read_node(words, position));
    let terms = read_list!(words, position, read_term(words, position));
    let hosted = read_list!(words, position, read_indexed_expression(words, position));
    let nonzero = read_list!(words, position, read_expression(words, position));
    if cursor != words.len() {
        return None;
    }
    Some(Template { body: Body { tables, nodes, terms, hosted }, nonzero })
}

fn evaluate_expression(
    words: &[u64],
    expression: &Expression,
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<Fp2, BuildError> {
    if expression.start > expression.end || expression.end > words.len() {
        return Err(BuildError::MalformedTable);
    }
    match evaluate_required(&words[expression.start..expression.end], inputs, draws) {
        Ok(result) => Ok(result),
        Err(_) => Err(BuildError::MalformedTable),
    }
}

pub fn check_template(
    words: &[u64],
    template: &Template,
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<(), BuildError> {
    let mut values = Vec::with_capacity(template.nonzero.len());
    let mut index = 0;
    let mut failure = None;
    while index < template.nonzero.len() && failure.is_none() {
        match evaluate_expression(words, &template.nonzero[index], inputs, draws) {
            Ok(value) => values.push(value),
            Err(reason) => failure = Some(reason),
        }
        index += 1;
    }
    if let Some(reason) = failure {
        return Err(reason);
    }
    match check_nonzero(&values) {
        Ok(()) => Ok(()),
        Err(_) => Err(BuildError::ZeroBatchingChallenge),
    }
}

macro_rules! map_body_list {
    ($source:expr, |$item:ident| $value:expr) => {{
        let mut result = Vec::with_capacity($source.len());
        let mut index = 0;
        while index < $source.len() {
            let $item = &$source[index];
            result.push($value);
            index += 1;
        }
        result
    }};
}

macro_rules! require_ok {
    ($value:expr) => {
        match $value {
            Ok(value) => value,
            Err(reason) => return Err(reason),
        }
    };
}

macro_rules! map_checked_list {
    ($source:expr, |$item:ident| $value:expr) => {{
        let mut result = Vec::with_capacity($source.len());
        let mut index = 0;
        let mut failure = None;
        while index < $source.len() && failure.is_none() {
            let $item = &$source[index];
            match $value {
                Ok(value) => result.push(value),
                Err(reason) => failure = Some(reason),
            }
            index += 1;
        }
        if let Some(reason) = failure {
            return Err(reason);
        }
        result
    }};
}

fn evaluate_coordinate(
    words: &[u64],
    coordinate: &TableCoordinate<Expression>,
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<TableCoordinate<Fp2>, BuildError> {
    match coordinate {
        TableCoordinate::Challenge(index) => Ok(TableCoordinate::Challenge(*index)),
        TableCoordinate::Complement(index) => Ok(TableCoordinate::Complement(*index)),
        TableCoordinate::Fixed(expression) => {
            let value = require_ok!(evaluate_expression(words, expression, inputs, draws));
            Ok(TableCoordinate::Fixed(value))
        }
    }
}

fn evaluate_affine_entry(
    words: &[u64],
    entry: &(Expression, usize),
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<(Fp2, usize), BuildError> {
    let value = require_ok!(evaluate_expression(words, &entry.0, inputs, draws));
    Ok((value, entry.1))
}

fn evaluate_host(
    words: &[u64],
    entry: &(usize, Expression),
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<(usize, Fp2), BuildError> {
    let value = require_ok!(evaluate_expression(words, &entry.1, inputs, draws));
    Ok((entry.0, value))
}

fn evaluate_summand(
    words: &[u64],
    term: &Summand<Expression>,
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<Summand<Fp2>, BuildError> {
    let coefficient = require_ok!(evaluate_expression(words, &term.coefficient, inputs, draws));
    let factors = map_body_list!(term.factors, |factor| *factor);
    Ok(Summand { coefficient, factors })
}

fn evaluate_table(
    words: &[u64],
    table: &TableEntry<Expression>,
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<TableEntry<Fp2>, BuildError> {
    let result = match table {
        TableEntry::Eq { start, point } => TableEntry::Eq {
            start: *start,
            point: map_checked_list!(point, |expression| evaluate_expression(words, expression, inputs, draws)),
        },
        TableEntry::Public(index) => TableEntry::Public(*index),
        TableEntry::Private(source) => {
            let point = map_checked_list!(source.point, |coordinate|
                evaluate_coordinate(words, coordinate, inputs, draws));
            TableEntry::Private(PrivateTable {
                commitment: source.commitment,
                slices: map_body_list!(source.slices, |slice| *slice),
                log_size: source.log_size,
                point,
                mask_row: source.mask_row,
                extension_round: source.extension_round,
            })
        }
    };
    Ok(result)
}

fn evaluate_node(
    words: &[u64],
    node: &Node<Expression>,
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<Node<Fp2>, BuildError> {
    let result = match node {
        Node::Affine { constant, entries } => Node::Affine {
            constant: require_ok!(evaluate_expression(words, constant, inputs, draws)),
            entries: map_checked_list!(entries, |entry| evaluate_affine_entry(words, entry, inputs, draws)),
        },
        Node::Sum(terms) => Node::Sum(map_checked_list!(terms, |term|
            evaluate_summand(words, term, inputs, draws))),
    };
    Ok(result)
}

fn evaluate_term(
    words: &[u64],
    term: &Term<Expression>,
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<Term<Fp2>, BuildError> {
    Ok(Term {
        coefficient: require_ok!(evaluate_expression(words, &term.coefficient, inputs, draws)),
        wrapper: map_body_list!(term.wrapper, |entry| *entry),
        factors: map_body_list!(term.factors, |factor| *factor),
    })
}

/// Resolve the numeric coefficients after the ordered nonzero checks succeed.
/// The public table indices are resolved by the caller's block-specific provider.
pub fn build(
    words: &[u64],
    layout: &Layout,
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<Body<Fp2>, BuildError> {
    let template = match decode(words, layout) {
        Some(template) => template,
        None => return Err(BuildError::MalformedTable),
    };
    require_ok!(check_template(words, &template, inputs, draws));
    let body = &template.body;
    Ok(Body {
        tables: map_checked_list!(body.tables, |table| evaluate_table(words, table, inputs, draws)),
        nodes: map_checked_list!(body.nodes, |node| evaluate_node(words, node, inputs, draws)),
        terms: map_checked_list!(body.terms, |term| evaluate_term(words, term, inputs, draws)),
        hosted: map_checked_list!(body.hosted, |entry| evaluate_host(words, entry, inputs, draws)),
    })
}

pub enum ResolvedTable {
    Eq { start: usize, point: Vec<Fp2> },
    Public(Vec<Fp2>),
    Private(PrivateTable<Fp2>),
}

pub struct Definition {
    pub tables: Vec<ResolvedTable>,
    pub nodes: Vec<Node<Fp2>>,
    pub terms: Vec<Term<Fp2>>,
    pub hosted: Vec<(usize, Fp2)>,
}

fn resolve_table(
    table: &TableEntry<Fp2>,
    provided: &mut [Option<Vec<Fp2>>],
) -> Result<ResolvedTable, BuildError> {
    match table {
        TableEntry::Eq { start, point } => Ok(ResolvedTable::Eq {
            start: *start,
            point: map_body_list!(point, |value| *value),
        }),
        TableEntry::Public(index) => {
            if *index >= provided.len() {
                return Err(BuildError::MalformedTable);
            }
            match core::mem::replace(&mut provided[*index], None) {
                Some(values) => Ok(ResolvedTable::Public(values)),
                None => Err(BuildError::MalformedTable),
            }
        }
        TableEntry::Private(source) => Ok(ResolvedTable::Private(PrivateTable {
            commitment: source.commitment,
            slices: map_body_list!(source.slices, |slice| *slice),
            log_size: source.log_size,
            point: map_body_list!(source.point, |coordinate| match coordinate {
                TableCoordinate::Challenge(index) => TableCoordinate::Challenge(*index),
                TableCoordinate::Complement(index) => TableCoordinate::Complement(*index),
                TableCoordinate::Fixed(value) => TableCoordinate::Fixed(*value),
            }),
            mask_row: source.mask_row,
            extension_round: source.extension_round,
        })),
    }
}

pub fn define(
    words: &[u64],
    layout: &Layout,
    inputs: &Inputs,
    draws: &[Fp2],
    mut provided: Vec<Option<Vec<Fp2>>>,
) -> Result<Definition, BuildError> {
    let body = require_ok!(build(words, layout, inputs, draws));
    Ok(Definition {
        tables: map_checked_list!(body.tables, |table| resolve_table(table, &mut provided)),
        nodes: body.nodes,
        terms: body.terms,
        hosted: body.hosted,
    })
}
