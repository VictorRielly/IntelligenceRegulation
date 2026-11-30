//! Wire bridge to Sol's native B6b first fold. The A and H roots belong to
//! the parent transcript. The W2 root and the masked sumcheck messages are
//! carried in this frame. A single ordered list of positions serves both trees.

use super::{expand, pack, payload_extent, take, Columns, Result};
use zk60_b6b_opening_dev::row_fold::native::{Column, Geometry, OldColumn, Rung, Shape};
use zk60_b6b_opening_dev::row_fold::FoldProof;
use zkp_core::field::{Fp, Fp2, P};
use zkp_core::hashtag::HashTag;
use zkp_core::merkle::Digest;

const MAGIC: &[u8; 8] = b"HLB6BF01";
mod tower;
pub use tower::{JointWire, TowerWire};

pub struct FirstWire {
    a: Columns,
    h: Columns,
    rounds: usize,
    a_tag: HashTag,
    h_tag: HashTag,
}

fn native_record(buf: &mut Vec<u8>, at: usize, col: &Column, geometry: Columns) -> Result<()> {
    if at >= 1usize << geometry.depth {
        return Err("column outside committed domain");
    }
    buf.extend_from_slice(&(at as u64).to_le_bytes());
    native_body(buf, col, geometry)
}

fn native_body(buf: &mut Vec<u8>, col: &Column, geometry: Columns) -> Result<()> {
    if col.words.len() != geometry.rows || col.path.len() != geometry.depth as usize {
        return Err("wrong source column shape");
    }
    if col.words.iter().any(|w| w.0 >= P) {
        return Err("invalid native column");
    }
    for word in &col.words {
        buf.extend_from_slice(&word.to_bytes());
    }
    buf.extend_from_slice(&col.salt);
    for digest in &col.path {
        buf.extend_from_slice(digest);
    }
    Ok(())
}

fn word(input: &mut &[u8]) -> Result<Fp> {
    let value = u64::from_le_bytes(take(input, 8)?.try_into().unwrap());
    if value >= P {
        return Err("noncanonical field element");
    }
    Ok(Fp(value))
}

fn extension(input: &mut &[u8]) -> Result<Fp2> {
    Ok(Fp2::new(word(input)?, word(input)?))
}

fn put_extension(out: &mut Vec<u8>, f: Fp2) -> Result<()> {
    if f.c0.0 >= P || f.c1.0 >= P {
        return Err("noncanonical extension element");
    }
    out.extend_from_slice(&f.to_bytes());
    Ok(())
}

fn put_fold(out: &mut Vec<u8>, fold: &FoldProof, rounds: usize) -> Result<()> {
    if fold.rounds.len() != rounds {
        return Err("incorrect masked fold length");
    }
    put_extension(out, fold.mask_sum)?;
    for pair in &fold.rounds {
        for f in pair {
            put_extension(out, *f)?;
        }
    }
    Ok(())
}

fn get_fold(input: &mut &[u8], rounds: usize) -> Result<FoldProof> {
    let mask_sum = extension(input)?;
    let rounds = (0..rounds)
        .map(|_| Ok([extension(input)?, extension(input)?]))
        .collect::<Result<Vec<_>>>()?;
    Ok(FoldProof { mask_sum, rounds })
}

fn read_record(input: &mut &[u8], geometry: Columns, at: u64) -> Result<Column> {
    if geometry.index(input)? != at {
        return Err("disagreeing A/H ordinal");
    }
    read_body(input, geometry)
}

fn read_body(input: &mut &[u8], geometry: Columns) -> Result<Column> {
    let words = (0..geometry.rows)
        .map(|_| word(input))
        .collect::<Result<Vec<_>>>()?;
    let salt = take(input, 32)?.try_into().unwrap();
    let path = (0..geometry.depth)
        .map(|_| Ok(take(input, 32)?.try_into().unwrap()))
        .collect::<Result<Vec<_>>>()?;
    Ok(Column { words, salt, path })
}

fn columns(shape: Shape) -> Columns {
    Columns {
        count: shape.checks(),
        rows: shape.physical_lanes(),
        depth: shape.depth(),
    }
}

impl FirstWire {
    pub fn new(native: &Geometry) -> Self {
        let (a, h, _) = native.first_shapes();
        Self {
            a: columns(a),
            h: columns(h),
            rounds: native.first_fold_rounds(),
            a_tag: a.hash_tag(),
            h_tag: h.hash_tag(),
        }
    }

    pub fn encode(&self, r: &Rung, a_root: &Digest, h_root: &Digest) -> Result<Vec<u8>> {
        if r.old_columns.len() != self.a.count || r.fold.rounds.len() != self.rounds {
            return Err("wrong native first-rung shape");
        }
        let mut out = MAGIC.to_vec();
        out.extend_from_slice(&r.w2_root);
        put_fold(&mut out, &r.fold, self.rounds)?;
        let mut a_rows = Vec::with_capacity(self.a.native_len()?);
        let mut h_rows = Vec::with_capacity(self.h.native_len()?);
        for col in &r.old_columns {
            native_record(&mut a_rows, col.at, &col.a, self.a)?;
            native_record(&mut h_rows, col.at, &col.h, self.h)?;
        }
        let a = pack(self.a, &a_rows, a_root, &self.a_tag)?;
        let h = pack(self.h, &h_rows, h_root, &self.h_tag)?;
        let indices = self.a.count * 8;
        if a[..indices] != h[..indices] {
            return Err("source lists differ");
        }
        out.extend_from_slice(&a);
        out.extend_from_slice(&h[indices..]);
        Ok(out)
    }

    /// Merkle authentication only. Pass the result to Geometry::replay_first
    /// to check the masked fold and the Fiat-Shamir query points, then verify
    /// its pending switch against the rest of the proof.
    pub fn decode(&self, mut wire: &[u8], a_root: &Digest, h_root: &Digest) -> Result<Rung> {
        if take(&mut wire, 8)? != MAGIC {
            return Err("first-rung version");
        }
        let w2_root = take(&mut wire, 32)?.try_into().unwrap();
        let fold = get_fold(&mut wire, self.rounds)?;
        let indices = take(&mut wire, self.a.count * 8)?;
        let positions: Vec<_> = indices
            .chunks_exact(8)
            .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
            .collect();
        let mut native = |shape, root, tag: &HashTag| {
            let mut bytes = indices.to_vec();
            bytes.extend_from_slice(take(&mut wire, payload_extent(shape, &positions)?)?);
            expand(shape, &bytes, root, tag)
        };
        let a_buf = native(self.a, a_root, &self.a_tag)?;
        let h_buf = native(self.h, h_root, &self.h_tag)?;
        if !wire.is_empty() {
            return Err("trailing first-rung bytes");
        }
        let (mut a, mut h) = (a_buf.as_slice(), h_buf.as_slice());
        let old_columns = positions
            .into_iter()
            .map(|at| {
                Ok(OldColumn {
                    at: at as usize,
                    a: read_record(&mut a, self.a, at)?,
                    h: read_record(&mut h, self.h, at)?,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Rung {
            w2_root,
            fold,
            old_columns,
        })
    }
}
