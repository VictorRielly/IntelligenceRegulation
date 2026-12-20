//! Serial readers for the original fold and tower wire fields.
use crate::{Digest, field::{Fp, Fp2, P}};
use crate::frontier_read::{self as bytes, Refusal};
use crate::frontier_position_read;

pub trait Reader {
    type Value;
    fn read<'a>(&self, wire: &'a [u8]) -> Result<(Self::Value, &'a [u8]), Refusal>;
}

pub fn many<'a, R: Reader>(reader: &R, mut wire: &'a [u8], count: usize)
    -> Result<(Vec<R::Value>, &'a [u8]), Refusal>
{
    let mut values = Vec::new();
    let mut i = 0;
    while i < count {
        let (value, rest) = reader.read(wire)?;
        values.push(value);
        wire = rest;
        i += 1;
    }
    Ok((values, wire))
}

pub struct WordReader;
impl Reader for WordReader {
    type Value = Fp;
    fn read<'a>(&self, wire: &'a [u8]) -> Result<(Fp, &'a [u8]), Refusal> {
        let (value, rest) = bytes::word(wire)?;
        if value >= P { return Err(Refusal::Noncanonical); }
        Ok((Fp(value), rest))
    }
}

pub struct ExtReader;
impl Reader for ExtReader {
    type Value = Fp2;
    fn read<'a>(&self, wire: &'a [u8]) -> Result<(Fp2, &'a [u8]), Refusal> {
        let (a, rest) = WordReader.read(wire)?;
        let (b, rest) = WordReader.read(rest)?;
        Ok((Fp2::new(a, b), rest))
    }
}

pub struct DigestReader;
impl Reader for DigestReader {
    type Value = Digest;
    fn read<'a>(&self, wire: &'a [u8]) -> Result<(Digest, &'a [u8]), Refusal> {
        bytes::digest(wire)
    }
}

pub struct PairReader;
impl Reader for PairReader {
    type Value = (Fp2, Fp2);
    fn read<'a>(&self, wire: &'a [u8]) -> Result<((Fp2, Fp2), &'a [u8]), Refusal> {
        let (a, rest) = ExtReader.read(wire)?;
        let (b, rest) = ExtReader.read(rest)?;
        Ok(((a, b), rest))
    }
}

#[derive(Clone, Copy)]
pub struct Columns { pub count: usize, pub rows: usize, pub depth: usize }

pub struct IndexReader { pub depth: usize }
impl Reader for IndexReader {
    type Value = usize;
    fn read<'a>(&self, wire: &'a [u8]) -> Result<(usize, &'a [u8]), Refusal> {
        frontier_position_read::position(wire, self.depth)
    }
}

pub struct Column { pub words: Vec<Fp>, pub salt: Digest, pub path: Vec<Digest> }
pub struct ColumnReader { pub shape: Columns }
impl Reader for ColumnReader {
    type Value = Column;
    fn read<'a>(&self, wire: &'a [u8]) -> Result<(Column, &'a [u8]), Refusal> {
        let (words, rest) = many(&WordReader, wire, self.shape.rows)?;
        let (salt, rest) = bytes::digest(rest)?;
        let (path, rest) = many(&DigestReader, rest, self.shape.depth)?;
        Ok((Column { words, salt, path }, rest))
    }
}

pub struct Fold { pub mask_sum: Fp2, pub rounds: Vec<(Fp2, Fp2)> }
pub fn fold(wire: &[u8], rounds: usize) -> Result<(Fold, &[u8]), Refusal> {
    let (mask_sum, rest) = ExtReader.read(wire)?;
    let (rounds, rest) = many(&PairReader, rest, rounds)?;
    Ok((Fold { mask_sum, rounds }, rest))
}

pub struct Opened { pub position: usize, pub column: Column }
pub struct OpenedReader { pub shape: Columns }
impl Reader for OpenedReader {
    type Value = Opened;
    fn read<'a>(&self, wire: &'a [u8]) -> Result<(Opened, &'a [u8]), Refusal> {
        let (position, rest) = IndexReader { depth: self.shape.depth }.read(wire)?;
        let (column, rest) = ColumnReader { shape: self.shape }.read(rest)?;
        Ok((Opened { position, column }, rest))
    }
}

pub struct Later { pub next_root: Digest, pub fold: Fold, pub columns: Vec<Opened> }
pub fn later(wire: &[u8], shape: Columns, rounds: usize) -> Result<(Later, &[u8]), Refusal> {
    let (next_root, rest) = bytes::digest(wire)?;
    let (fold, rest) = fold(rest, rounds)?;
    let (columns, rest) = many(&OpenedReader { shape }, rest, shape.count)?;
    Ok((Later { next_root, fold, columns }, rest))
}

pub struct BaseColumn { pub position: usize, pub data: Column, pub mask: Column }
pub struct BaseColumnReader { pub shape: Columns }
impl Reader for BaseColumnReader {
    type Value = BaseColumn;
    fn read<'a>(&self, wire: &'a [u8]) -> Result<(BaseColumn, &'a [u8]), Refusal> {
        let (position, rest) = IndexReader { depth: self.shape.depth }.read(wire)?;
        let (data, rest) = ColumnReader { shape: self.shape }.read(rest)?;
        let (mask, rest) = ColumnReader { shape: self.shape }.read(rest)?;
        Ok((BaseColumn { position, data, mask }, rest))
    }
}

pub struct Base {
    pub mask_root: Digest, pub mask_target: Fp2,
    pub message: Vec<Fp2>, pub pads: Vec<Fp2>, pub columns: Vec<BaseColumn>,
}
pub fn base(wire: &[u8], shape: Columns, message_words: usize, pad_words: usize)
    -> Result<(Base, &[u8]), Refusal>
{
    let (mask_root, rest) = bytes::digest(wire)?;
    let (mask_target, rest) = ExtReader.read(rest)?;
    let (message, rest) = many(&ExtReader, rest, message_words)?;
    let (pads, rest) = many(&ExtReader, rest, pad_words)?;
    let (columns, rest) = many(&BaseColumnReader { shape }, rest, shape.count)?;
    Ok((Base { mask_root, mask_target, message, pads, columns }, rest))
}

pub fn u32_length(wire: &[u8]) -> Result<(usize, &[u8]), Refusal> {
    let (head, rest) = bytes::take(wire, 4)?;
    let array = match head.try_into() {
        Ok(value) => value,
        Err(_) => return Err(Refusal::Truncated),
    };
    Ok((u32::from_le_bytes(array) as usize, rest))
}

/// Read and compare one complete eight-byte wire version.
pub fn magic(wire: &[u8], expected: [u8;8]) -> Result<&[u8], Refusal> {
    let (head, rest) = bytes::take(wire, 8)?;
    let actual: [u8;8] = match head.try_into() {
        Ok(value) => value,
        Err(_) => return Err(Refusal::Truncated),
    };
    if actual != expected { return Err(Refusal::Geometry); }
    Ok(rest)
}
