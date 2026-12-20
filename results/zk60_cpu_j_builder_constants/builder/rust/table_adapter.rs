use crate::accumulator::{Commitment, Coordinate, Kind, PrivateTable, SlotShape};
use crate::field::Fp2;
use crate::slot_step::DefinitionData;
use crate::slot_constants::slot_chunk;
use crate::table_builder::definition::{
    self, BuildError, CommitmentSource, Definition, FactorRef, Layout, Node, ResolvedTable,
    TableCoordinate, Term,
};
use crate::table_builder::Inputs;
use crate::{Factor, NodeBody, Slot, SlotIr, SlotTerm, SubTerm, Table};

pub struct StepLayout {
    pub tables: Layout,
    pub ordinal: u64,
    pub shape: SlotShape,
    pub kind: Kind,
}

fn reference_fits(reference: usize) -> bool {
    reference <= u16::MAX as usize
}

fn factors_fit(factors: &[FactorRef]) -> bool {
    let mut index = 0;
    let mut fits = true;
    while index < factors.len() && fits {
        let reference = match &factors[index] {
            FactorRef::Table(reference) => *reference,
            FactorRef::Node(reference) => *reference,
        };
        fits = reference_fits(reference);
        index += 1;
    }
    fits
}

fn node_fits(node: &Node<Fp2>) -> bool {
    match node {
        Node::Affine { entries, .. } => {
            let mut index = 0;
            let mut fits = true;
            while index < entries.len() && fits {
                fits = reference_fits(entries[index].1);
                index += 1;
            }
            fits
        }
        Node::Sum(terms) => {
            let mut index = 0;
            let mut fits = true;
            while index < terms.len() && fits {
                fits = factors_fit(&terms[index].factors);
                index += 1;
            }
            fits
        }
    }
}

fn term_fits(term: &Term<Fp2>) -> bool {
    let mut index = 0;
    let mut fits = factors_fit(&term.factors);
    while index < term.wrapper.len() && fits {
        fits = reference_fits(term.wrapper[index]);
        index += 1;
    }
    fits
}

fn definition_fits(definition: &Definition) -> bool {
    let mut index = 0;
    let mut fits = true;
    while index < definition.nodes.len() && fits {
        fits = node_fits(&definition.nodes[index]);
        index += 1;
    }
    index = 0;
    while index < definition.terms.len() && fits {
        fits = term_fits(&definition.terms[index]);
        index += 1;
    }
    fits
}

fn convert_factors(factors: Vec<FactorRef>) -> Vec<Factor> {
    let mut converted = Vec::with_capacity(factors.len());
    for factor in factors {
        converted.push(match factor {
            FactorRef::Table(reference) => Factor::Table(reference as u16),
            FactorRef::Node(reference) => Factor::Node(reference as u16),
        });
    }
    converted
}

fn convert_node(node: Node<Fp2>) -> NodeBody {
    match node {
        Node::Affine { constant, entries } => {
            let mut converted = Vec::with_capacity(entries.len());
            for (coefficient, table) in entries {
                converted.push((coefficient, table as u16));
            }
            NodeBody::Affine { konst: constant, terms: converted }
        }
        Node::Sum(terms) => {
            let mut converted = Vec::with_capacity(terms.len());
            for term in terms {
                converted.push(SubTerm {
                    coef: term.coefficient,
                    factors: convert_factors(term.factors),
                });
            }
            NodeBody::Sum { subterms: converted }
        }
    }
}

fn convert_term(term: Term<Fp2>) -> SlotTerm {
    let mut wrapper = Vec::with_capacity(term.wrapper.len());
    for table in term.wrapper {
        wrapper.push(table as u16);
    }
    SlotTerm {
        coef: term.coefficient,
        wrapper,
        inner: convert_factors(term.factors),
    }
}

fn convert_private(table: definition::PrivateTable<Fp2>) -> PrivateTable {
    let commitment = match table.commitment {
        CommitmentSource::Activation => Commitment::A,
        CommitmentSource::Helper => Commitment::H,
        CommitmentSource::Incoming => Commitment::Input,
        CommitmentSource::Outgoing => Commitment::Output,
    };
    let mut slices = Vec::with_capacity(table.slices.len());
    for (offset, imaginary) in table.slices {
        let coefficient = if imaginary { Fp2::U } else { Fp2::ONE };
        slices.push((offset, coefficient));
    }
    let mut point = Vec::with_capacity(table.point.len());
    for coordinate in table.point {
        point.push(match coordinate {
            TableCoordinate::Challenge(index) => Coordinate::Challenge(index),
            TableCoordinate::Complement(index) => Coordinate::Complement(index),
            TableCoordinate::Fixed(value) => Coordinate::Fixed(value),
        });
    }
    PrivateTable {
        commitment,
        slices,
        log_size: table.log_size,
        point,
        mask_row: table.mask_row,
        extension_round: table.extension_round,
    }
}

pub fn adapt(definition: Definition, layout: &StepLayout) -> Result<DefinitionData, BuildError> {
    if !definition_fits(&definition) {
        return Err(BuildError::MalformedTable);
    }
    let mut tables = Vec::with_capacity(definition.tables.len());
    let mut private_tables = Vec::new();
    for table in definition.tables {
        match table {
            ResolvedTable::Eq { start, point } => tables.push(Table::Eq { start, point }),
            ResolvedTable::Public(values) => tables.push(Table::Public(values)),
            ResolvedTable::Private(table) => {
                tables.push(Table::Private);
                private_tables.push(convert_private(table));
            }
        }
    }
    let mut nodes = Vec::with_capacity(definition.nodes.len());
    for node in definition.nodes {
        nodes.push(convert_node(node));
    }
    let mut terms = Vec::with_capacity(definition.terms.len());
    for term in definition.terms {
        terms.push(convert_term(term));
    }
    Ok(DefinitionData {
        core: Slot {
            ordinal: layout.ordinal,
            main_rounds: layout.shape.main,
            extension_rounds: layout.shape.extension,
            degree: layout.shape.degree,
            tables,
            hosted: definition.hosted,
            ir: SlotIr { nodes, terms },
        },
        private_tables,
        kind: layout.kind,
    })
}

fn append_chunk(out: &mut Vec<u64>, chunk: &[u64]) {
    out.extend_from_slice(chunk);
}

pub fn slot_words(slot: usize) -> Result<Vec<u64>, BuildError> {
    if slot >= 23 {
        return Err(BuildError::MalformedTable);
    }
    let mut words = Vec::new();
    let mut chunk = 0;
    let mut ended = false;
    while chunk < 32 && !ended {
        match slot_chunk(slot, chunk) {
            Some(values) => append_chunk(&mut words, values),
            None => ended = true,
        }
        chunk += 1;
    }
    if ended {
        Ok(words)
    } else {
        Err(BuildError::MalformedTable)
    }
}

pub fn define_step(
    slot: usize,
    layout: &StepLayout,
    inputs: &Inputs,
    draws: &[Fp2],
    provided: Vec<Option<Vec<Fp2>>>,
) -> Result<DefinitionData, BuildError> {
    if slot as u64 != layout.ordinal {
        return Err(BuildError::MalformedTable);
    }
    let words = slot_words(slot)?;
    let result = definition::define(&words, &layout.tables, inputs, draws, provided)?;
    adapt(result, layout)
}
