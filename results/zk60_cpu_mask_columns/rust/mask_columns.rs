//! Installed mask-column continuation with direct model evaluation.
use crate::field::{Fp, Fp2, P};
use crate::{Digest, StepHash};
use crate::{mask_direct, mask_eval, mask_path};

pub type Column = (usize, Vec<Fp>, Digest, Vec<Digest>);

#[derive(Debug, Eq, PartialEq)]
pub enum Refusal {
    Index(usize),
    Length(usize),
    PathLength(usize),
    Merkle(usize),
    Product(usize),
    Proximity(usize),
}

const ROOT512_EXP: u64 = (P - 1) / 512;
const ROOT4096_EXP: u64 = (P - 1) / 4096;

pub fn root512() -> Fp { Fp(7).pow(ROOT512_EXP) }
pub fn root4096() -> Fp { Fp(7).pow(ROOT4096_EXP) }
pub fn point(omega: Fp, position: usize) -> Fp {
    Fp(7).mul(omega.pow(position as u64))
}

pub fn product_acc23(column: &[Fp], weights: &[Fp2]) -> Fp2 {
    let mut acc = Fp2 { c0: column[46], c1: column[47] };
    let mut i = 0;
    while i < 23 {
        let word = Fp2 { c0: column[2 * i], c1: column[2 * i + 1] };
        acc = acc.add(word.mul(weights[i]));
        i += 1;
    }
    acc
}

pub fn proximity_acc23(column: &[Fp], scalars: &[Fp2]) -> Fp2 {
    let mut acc = Fp2 { c0: column[48], c1: column[49] };
    let mut i = 0;
    while i < scalars.len() && i < column.len() {
        acc = acc.add(scalars[i].mul_base(column[i]));
        i += 1;
    }
    acc
}

pub fn check_one<H: StepHash>(hash: &H, leaf_key: Option<Digest>, node_key: Option<Digest>,
    powers: &[Fp], omega4096: Fp, root: Digest, weights: &[Vec<Fp2>], q: &[Fp2], prox: &[Fp2],
    scalars: &[Fp2], current: &Column, wanted: usize) -> Option<Refusal>
{
    let (position, column, salt, path) = current;
    let j = *position;
    if j != wanted { return Some(Refusal::Index(j)); }
    if column.len() != 50 { return Some(Refusal::Length(j)); }
    if path.len() != 12 { return Some(Refusal::PathLength(j)); }
    if mask_path::rejected(hash,leaf_key,node_key,root,j,column,*salt,path) {
        return Some(Refusal::Merkle(j));
    }
    let (wv,qv,pv) = mask_eval::m_enc(powers,weights,q,prox,point(omega4096,j));
    if product_acc23(column,&wv) != qv { return Some(Refusal::Product(j)); }
    if proximity_acc23(column,scalars) != pv { return Some(Refusal::Proximity(j)); }
    None
}

pub fn check_prepared<H: StepHash>(hash: &H, leaf_key: Option<Digest>, node_key: Option<Digest>,
    powers: &[Fp], omega4096: Fp, root: Digest, weights: &[Vec<Fp2>], q: &[Fp2], prox: &[Fp2],
    scalars: &[Fp2], columns: &[Column], indices: &[usize]) -> Option<Refusal>
{
    let mut i = 0;
    while i < columns.len() && i < indices.len() {
        if let Some(error) = check_one(hash,leaf_key,node_key,powers,omega4096,root,weights,q,prox,
            scalars,&columns[i],indices[i]) {
            return Some(error);
        }
        i += 1;
    }
    None
}

pub fn check<H: StepHash>(hash: &H, leaf_key: Option<Digest>, node_key: Option<Digest>,
    root: Digest, weights: &[Vec<Fp2>], q: &[Fp2], prox: &[Fp2], scalars: &[Fp2],
    columns: &[Column], indices: &[usize]) -> Option<Refusal>
{
    let powers = mask_direct::pow_list(root512(),512);
    check_prepared(hash,leaf_key,node_key,&powers,root4096(),root,weights,q,prox,scalars,columns,indices)
}
