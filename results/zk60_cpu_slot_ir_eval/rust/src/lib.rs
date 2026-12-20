pub mod field;
use field::Fp2;

pub type TableId = u16;
pub type NodeId = u16;

pub enum Factor {
    Table(TableId),
    Node(NodeId),
}

pub struct SubTerm {
    pub coef: Fp2,
    pub factors: Vec<Factor>,
}

pub enum NodeBody {
    Affine {
        konst: Fp2,
        terms: Vec<(Fp2, TableId)>,
    },
    Sum {
        subterms: Vec<SubTerm>,
    },
}

pub struct SlotTerm {
    pub coef: Fp2,
    pub wrapper: Vec<TableId>,
    pub inner: Vec<Factor>,
}

pub struct SlotIr {
    pub nodes: Vec<NodeBody>,
    pub terms: Vec<SlotTerm>,
}

fn factor_value(factor: &Factor, tables: &[Fp2], nodes: &[Fp2]) -> Fp2 {
    match *factor {
        Factor::Table(index) => tables[index as usize],
        Factor::Node(index) => nodes[index as usize],
    }
}

fn affine_value(konst: Fp2, terms: &[(Fp2, TableId)], tables: &[Fp2]) -> Fp2 {
    let mut acc = konst;
    let mut i = 0;
    while i < terms.len() {
        let (coef, table) = terms[i];
        acc = acc.add(coef.mul(tables[table as usize]));
        i += 1;
    }
    acc
}

fn factor_product(init: Fp2, factors: &[Factor], tables: &[Fp2], nodes: &[Fp2]) -> Fp2 {
    let mut acc = init;
    let mut i = 0;
    while i < factors.len() {
        acc = acc.mul(factor_value(&factors[i], tables, nodes));
        i += 1;
    }
    acc
}

fn sum_value(terms: &[SubTerm], tables: &[Fp2], nodes: &[Fp2]) -> Fp2 {
    let mut acc = Fp2::ZERO;
    let mut i = 0;
    while i < terms.len() {
        let term = &terms[i];
        let product = factor_product(term.coef, &term.factors, tables, nodes);
        acc = acc.add(product);
        i += 1;
    }
    acc
}

fn node_value(body: &NodeBody, tables: &[Fp2], nodes: &[Fp2]) -> Fp2 {
    match body {
        NodeBody::Affine { konst, terms } => affine_value(*konst, terms, tables),
        NodeBody::Sum { subterms } => sum_value(subterms, tables, nodes),
    }
}

fn term_value(term: &SlotTerm, tables: &[Fp2], nodes: &[Fp2]) -> Fp2 {
    let mut acc = term.coef;
    let mut i = 0;
    while i < term.wrapper.len() {
        acc = acc.mul(tables[term.wrapper[i] as usize]);
        i += 1;
    }
    factor_product(acc, &term.inner, tables, nodes)
}

fn term_sum(terms: &[SlotTerm], tables: &[Fp2], nodes: &[Fp2]) -> Fp2 {
    let mut acc = Fp2::ZERO;
    let mut i = 0;
    while i < terms.len() {
        acc = acc.add(term_value(&terms[i], tables, nodes));
        i += 1;
    }
    acc
}

impl SlotIr {
    /// Evaluate in node order. Table indices must reference `tables`, and a
    /// node body may only reference an earlier node. Top-level terms can read
    /// any node. These are the bounds checked by the native graph validator.
    pub fn eval(&self, tables: &[Fp2]) -> Fp2 {
        let mut nodes = Vec::with_capacity(self.nodes.len());
        let mut i = 0;
        while i < self.nodes.len() {
            let value = node_value(&self.nodes[i], tables, &nodes);
            nodes.push(value);
            i += 1;
        }
        term_sum(&self.terms, tables, &nodes)
    }
}

pub fn evaluate(ir: &SlotIr, tables: &[Fp2]) -> Fp2 {
    ir.eval(tables)
}
