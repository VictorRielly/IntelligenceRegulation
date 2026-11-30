//! An opening for one A/H batch. Later stages keep native, ordered paths.
//! Call the native tower verifier with the expected source claims after decode.

use super::{
    columns, extension, get_fold, native_body, native_record, put_extension, put_fold, read_body,
    take, Columns, Digest, FirstWire, Result,
};
use zk60_b6b_opening_dev::row_fold::native::{
    BaseColumn, BaseProof, LaterRung, OpenedColumn, Tower, TowerProof,
};

const MAGIC: &[u8; 8] = b"HLB6BT01";

mod joint;
pub use joint::JointWire;

struct LaterWire {
    columns: Columns,
    rounds: usize,
}

impl LaterWire {
    fn write(&self, out: &mut Vec<u8>, rung: &LaterRung) -> Result<()> {
        if rung.columns.len() != self.columns.count {
            return Err("later query count");
        }
        out.extend_from_slice(&rung.next_root);
        put_fold(out, &rung.fold, self.rounds)?;
        for entry in &rung.columns {
            native_record(out, entry.at, &entry.column, self.columns)?;
        }
        Ok(())
    }

    fn read(&self, input: &mut &[u8]) -> Result<LaterRung> {
        let next_root = take(input, 32)?.try_into().unwrap();
        let fold = get_fold(input, self.rounds)?;
        let columns = (0..self.columns.count)
            .map(|_| {
                let at = self.columns.index(input)? as usize;
                Ok(OpenedColumn {
                    at,
                    column: read_body(input, self.columns)?,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(LaterRung {
            next_root,
            fold,
            columns,
        })
    }
}

pub struct TowerWire {
    first: FirstWire,
    second: LaterWire,
    third: LaterWire,
    base: Columns,
    message_words: usize,
    pad_words: usize,
}

impl TowerWire {
    /// Take every dimension from the same verifier that checks the decoded proof.
    pub fn new(tower: &Tower) -> Self {
        let shapes = tower.wire_shapes();
        Self {
            first: FirstWire::new(tower.source_geometry()),
            second: LaterWire {
                columns: columns(shapes.w2),
                rounds: shapes.fold_rounds[1],
            },
            third: LaterWire {
                columns: columns(shapes.w3),
                rounds: shapes.fold_rounds[2],
            },
            base: columns(shapes.w4),
            message_words: shapes.w4.width(),
            pad_words: shapes.w4.pads(),
        }
    }

    pub fn encode(&self, proof: &TowerProof, a_root: &Digest, h_root: &Digest) -> Result<Vec<u8>> {
        let first = self.first.encode(&proof.first, a_root, h_root)?;
        let mut out = MAGIC.to_vec();
        let len = u32::try_from(first.len()).map_err(|_| "oversized first opening")?;
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&first);
        self.second.write(&mut out, &proof.second)?;
        self.third.write(&mut out, &proof.third)?;
        write_base(&mut out, &proof.base, self.base, self.message_words, self.pad_words)?;
        Ok(out)
    }

    /// Parsing alone does not check the native fold, BAT or BASE equations.
    pub fn decode(&self, mut input: &[u8], a_root: &Digest, h_root: &Digest) -> Result<TowerProof> {
        if take(&mut input, 8)? != MAGIC {
            return Err("tower version");
        }
        let n = u32::from_le_bytes(take(&mut input, 4)?.try_into().unwrap()) as usize;
        let first = self.first.decode(take(&mut input, n)?, a_root, h_root)?;
        let second = self.second.read(&mut input)?;
        let third = self.third.read(&mut input)?;
        let base = read_base(&mut input, self.base, self.message_words, self.pad_words)?;
        if !input.is_empty() {
            return Err("trailing tower bytes");
        }
        Ok(TowerProof {
            first,
            second,
            third,
            base,
        })
    }
}

fn write_base(out: &mut Vec<u8>, base: &BaseProof, geometry: Columns, message_words: usize, pad_words: usize) -> Result<()> {
    if base.message_response.len() != message_words
        || base.pad_response.len() != pad_words
        || base.columns.len() != geometry.count
    {
        return Err("BASE geometry mismatch");
    }
    out.extend_from_slice(&base.mask_root);
    put_extension(out, base.mask_target)?;
    for f in base.message_response.iter().chain(&base.pad_response) {
        put_extension(out, *f)?;
    }
    for entry in &base.columns {
        native_record(out, entry.at, &entry.data, geometry)?;
        native_body(out, &entry.mask, geometry)?;
    }
    Ok(())
}

fn read_base(input: &mut &[u8], geometry: Columns, message_words: usize, pad_words: usize) -> Result<BaseProof> {
    let mask_root = take(input, 32)?.try_into().unwrap();
    let mask_target = extension(input)?;
    let mut words = |n| {
        (0..n)
            .map(|_| extension(input))
            .collect::<Result<Vec<_>>>()
    };
    let message_response = words(message_words)?;
    let pad_response = words(pad_words)?;
    let columns = (0..geometry.count)
        .map(|_| {
            let at = geometry.index(input)? as usize;
            let data = read_body(input, geometry)?;
            let mask = read_body(input, geometry)?;
            Ok(BaseColumn { at, data, mask })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(BaseProof { mask_root, mask_target, message_response, pad_response, columns })
}
