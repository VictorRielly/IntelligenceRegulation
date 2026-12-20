use crate::accumulator::{Kind, SlotShape};
use crate::field::Fp2;
use crate::slot_step::DefinitionData;
use crate::slots_loop::{BlockDefinitionBuilder, History};
use crate::table_adapter::{define_step, StepLayout};
use crate::table_builder::definition::{BuildError, Layout};
use crate::table_builder::Inputs;

const SLOT_COUNT: usize = 23;
const ROW_WIDTH: usize = 64;

pub const MALFORMED_TABLE: u32 = 1;
pub const ZERO_BATCHING_CHALLENGE: u32 = 2;

pub trait PublicTableProvider {
    fn tables(&self, slot: usize, history: &History, draws: &[Fp2]) -> Vec<Option<Vec<Fp2>>>;
}

pub struct StageDefinition<P> {
    pub cn_a: u64,
    pub cn_m: u64,
    pub rows: Layout,
    pub slots: Vec<(SlotShape, Kind)>,
    pub provider: P,
}

fn append_draw_row(buffer: &mut Vec<Fp2>, row: &[Fp2]) {
    buffer.extend_from_slice(row);
    let mut column = row.len();
    while column < ROW_WIDTH {
        buffer.push(Fp2::ZERO);
        column += 1;
    }
}

pub fn draw_buffer(slot: usize, prior: &[Vec<Fp2>], draws: &[Fp2]) -> Result<Vec<Fp2>, BuildError> {
    if slot >= SLOT_COUNT || prior.len() > slot {
        return Err(BuildError::MalformedTable);
    }
    let mut buffer = Vec::with_capacity(SLOT_COUNT * ROW_WIDTH);
    let mut source = 0;
    while source < SLOT_COUNT {
        let row: &[Fp2] = if source == slot {
            draws
        } else if source < prior.len() {
            &prior[source]
        } else {
            &[]
        };
        if row.len() > ROW_WIDTH {
            return Err(BuildError::MalformedTable);
        }
        append_draw_row(&mut buffer, row);
        source += 1;
    }
    Ok(buffer)
}

impl<P: PublicTableProvider> BlockDefinitionBuilder for StageDefinition<P> {
    fn define(&self, slot: usize, history: &History, draws: &[Fp2]) -> Result<DefinitionData, u32> {
        if slot >= self.slots.len() {
            return Err(MALFORMED_TABLE);
        }
        let buffer = match draw_buffer(slot, &history.draws, draws) {
            Ok(buffer) => buffer,
            Err(_) => return Err(MALFORMED_TABLE),
        };
        let inputs = Inputs {
            alpha: history.alpha,
            beta: history.beta,
            gamma: history.gamma,
            cn_a: self.cn_a,
            cn_m: self.cn_m,
        };
        let (shape, kind) = self.slots[slot];
        let layout = StepLayout {
            tables: Layout {
                incoming_row: self.rows.incoming_row,
                outgoing_row: self.rows.outgoing_row,
            },
            ordinal: slot as u64,
            shape,
            kind,
        };
        let provided = self.provider.tables(slot, history, draws);
        match define_step(slot, &layout, &inputs, &buffer, provided) {
            Ok(data) => Ok(data),
            Err(BuildError::MalformedTable) => Err(MALFORMED_TABLE),
            Err(BuildError::ZeroBatchingChallenge) => Err(ZERO_BATCHING_CHALLENGE),
        }
    }
}
