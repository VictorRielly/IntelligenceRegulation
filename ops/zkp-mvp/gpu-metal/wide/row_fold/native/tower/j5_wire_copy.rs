//! The J5 corpus codec copy, included by the exporter and by hashline's drift test.
//! The block's first frame remains an abstract stand-in. Neither copy is a production decoder.

use super::{BaseColumn, BaseProof, Column, FoldProof, JointProof, JointTower,
    LaterRung, OpenedColumn, Shape, Tower, TowerProof};
use zkp_core::field::{Fp, Fp2, P};

const TOWER_MAGIC: &[u8; 8] = b"HLB6BT01";
const JOINT_MAGIC: &[u8; 8] = b"HLB6BJ01";
const STANDIN: &[u8; 16] = b"J5-STANDIN-FIRST";

type R<T> = std::result::Result<T, &'static str>;

// ---- the wire, as multiproof writes it (`wide.rs:24-47`, `:61-80`; `tower.rs:26-38`, `:129-148`) ----

fn put_body(out: &mut Vec<u8>, c: &Column) {
    for w in &c.words {
        out.extend_from_slice(&w.to_bytes());
    }
    out.extend_from_slice(&c.salt);
    for d in &c.path {
        out.extend_from_slice(d);
    }
}

fn put_fold(out: &mut Vec<u8>, f: &FoldProof) {
    out.extend_from_slice(&f.mask_sum.to_bytes());
    for pair in &f.rounds {
        for x in pair {
            out.extend_from_slice(&x.to_bytes());
        }
    }
}

pub(super) fn put_later(out: &mut Vec<u8>, r: &LaterRung) {
    out.extend_from_slice(&r.next_root);
    put_fold(out, &r.fold);
    for c in &r.columns {
        out.extend_from_slice(&(c.at as u64).to_le_bytes());
        put_body(out, &c.column);
    }
}

fn put_base(out: &mut Vec<u8>, b: &BaseProof) {
    out.extend_from_slice(&b.mask_root);
    out.extend_from_slice(&b.mask_target.to_bytes());
    for f in b.message_response.iter().chain(&b.pad_response) {
        out.extend_from_slice(&f.to_bytes());
    }
    for c in &b.columns {
        out.extend_from_slice(&(c.at as u64).to_le_bytes());
        put_body(out, &c.data);
        put_body(out, &c.mask);
    }
}

pub(super) fn standin(w2_root: &[u8; 32]) -> Vec<u8> {
    let mut v = STANDIN.to_vec();
    v.extend_from_slice(w2_root);
    v
}

pub(super) fn encode_tower(p: &TowerProof) -> Vec<u8> {
    let first = standin(&p.first.w2_root);
    let mut out = TOWER_MAGIC.to_vec();
    out.extend_from_slice(&(first.len() as u32).to_le_bytes());
    out.extend_from_slice(&first);
    put_later(&mut out, &p.second);
    put_later(&mut out, &p.third);
    put_base(&mut out, &p.base);
    out
}

pub(super) fn encode_joint(p: &JointProof) -> Vec<u8> {
    let mut out = JOINT_MAGIC.to_vec();
    for r in [&p.first, &p.second, &p.third] {
        put_later(&mut out, r);
    }
    put_base(&mut out, &p.base);
    out
}

// ---- the wire, as multiproof reads it (`lib.rs:26-58`; `wide.rs:49-106`; `tower.rs:40-55`, `:106-120`,
// `:150-170`; `tower/joint.rs:54-64`) ----

#[derive(Clone, Copy)]
struct Cols {
    count: usize,
    rows: usize,
    depth: u32,
}

fn cols(s: Shape) -> Cols {
    Cols { count: s.checks(), rows: s.physical_lanes(), depth: s.depth() }
}

struct Rd<'a>(&'a [u8]);

impl Rd<'_> {
    fn take(&mut self, n: usize) -> R<&[u8]> {
        let (v, r) = self.0.split_at_checked(n).ok_or("truncated column opening")?;
        self.0 = r;
        Ok(v)
    }
    fn dig(&mut self) -> R<[u8; 32]> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    fn word(&mut self) -> R<Fp> {
        let v = u64::from_le_bytes(self.take(8)?.try_into().unwrap());
        if v >= P {
            return Err("noncanonical field element");
        }
        Ok(Fp(v))
    }
    fn ext(&mut self) -> R<Fp2> {
        Ok(Fp2::new(self.word()?, self.word()?))
    }
    fn index(&mut self, g: Cols) -> R<u64> {
        let i = u64::from_le_bytes(self.take(8)?.try_into().unwrap());
        if i >= 1u64 << g.depth {
            return Err("index outside committed domain");
        }
        Ok(i)
    }
    fn body(&mut self, g: Cols) -> R<Column> {
        let words = (0..g.rows).map(|_| self.word()).collect::<R<Vec<_>>>()?;
        let salt = self.dig()?;
        let path = (0..g.depth).map(|_| self.dig()).collect::<R<Vec<_>>>()?;
        Ok(Column { words, salt, path })
    }
    fn later(&mut self, g: Cols, rounds: usize) -> R<LaterRung> {
        let next_root = self.dig()?;
        let mask_sum = self.ext()?;
        let rounds = (0..rounds).map(|_| Ok([self.ext()?, self.ext()?])).collect::<R<Vec<_>>>()?;
        let columns = (0..g.count)
            .map(|_| {
                let at = self.index(g)? as usize;
                Ok(OpenedColumn { at, column: self.body(g)? })
            })
            .collect::<R<Vec<_>>>()?;
        Ok(LaterRung { next_root, fold: FoldProof { mask_sum, rounds }, columns })
    }
    fn base(&mut self, g: Cols, msg: usize, pads: usize) -> R<BaseProof> {
        let mask_root = self.dig()?;
        let mask_target = self.ext()?;
        let message_response = (0..msg).map(|_| self.ext()).collect::<R<Vec<_>>>()?;
        let pad_response = (0..pads).map(|_| self.ext()).collect::<R<Vec<_>>>()?;
        let columns = (0..g.count)
            .map(|_| {
                let at = self.index(g)? as usize;
                let data = self.body(g)?;
                let mask = self.body(g)?;
                Ok(BaseColumn { at, data, mask })
            })
            .collect::<R<Vec<_>>>()?;
        Ok(BaseProof { mask_root, mask_target, message_response, pad_response, columns })
    }
}

pub(super) fn decode_tower(t: &Tower, honest: &TowerProof, bytes: &[u8]) -> R<TowerProof> {
    let shapes = t.wire_shapes();
    let mut r = Rd(bytes);
    if r.take(8)? != TOWER_MAGIC {
        return Err("tower version");
    }
    let n = u32::from_le_bytes(r.take(4)?.try_into().unwrap()) as usize;
    let first = r.take(n)?;
    // The first opening is the first rung's (abstract in Lean): the stand-in decodes to the honest rung only.
    if first != standin(&honest.first.w2_root).as_slice() {
        return Err("first-rung stand-in");
    }
    let second = r.later(cols(shapes.w2), shapes.fold_rounds[1])?;
    let third = r.later(cols(shapes.w3), shapes.fold_rounds[2])?;
    let base = r.base(cols(shapes.w4), shapes.w4.width(), shapes.w4.pads())?;
    if !r.0.is_empty() {
        return Err("trailing tower bytes");
    }
    Ok(TowerProof { first: honest.first.clone(), second, third, base })
}

pub(super) fn decode_joint(t: &JointTower, bytes: &[u8]) -> R<JointProof> {
    let s = t.wire_shapes();
    if bytes.len() as u128 != t.ordinary_payload_bytes() + 8 {
        return Err("wrong J payload length");
    }
    let mut r = Rd(bytes);
    if r.take(8)? != JOINT_MAGIC {
        return Err("J version");
    }
    let first = r.later(cols(s.source), s.fold_rounds[0])?;
    let second = r.later(cols(s.w2), s.fold_rounds[1])?;
    let third = r.later(cols(s.w3), s.fold_rounds[2])?;
    let base = r.base(cols(s.w4), s.w4.width(), s.w4.pads())?;
    if !r.0.is_empty() {
        return Err("trailing J bytes");
    }
    Ok(JointProof { first, second, third, base })
}
