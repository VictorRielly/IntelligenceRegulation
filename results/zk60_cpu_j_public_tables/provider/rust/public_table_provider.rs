use crate::block_definition::PublicTableProvider;
use crate::field::{Fp, Fp2};
use crate::host_tables::{host_table, HostTable};
use crate::lookup_tables::{lookup_table, LookupInputs};
use crate::row_tables::{slot10_table, slot5_table, slot7_table};
use crate::slots_loop::History;
use crate::weight_fold::column_tables::{slot11_table, slot12_table, slot13_table};
use crate::weight_fold::slot6_table;

pub struct WeightTableInputs<'a> {
    pub matrix: &'a [i8],
    pub multipliers: &'a [u64],
}

pub struct InstalledPublicTables<'a> {
    pub q: WeightTableInputs<'a>,
    pub k: WeightTableInputs<'a>,
    pub v: WeightTableInputs<'a>,
    pub output: WeightTableInputs<'a>,
    pub gate: WeightTableInputs<'a>,
    pub up: WeightTableInputs<'a>,
    pub down: WeightTableInputs<'a>,
    pub gamma_a: &'a [Fp],
    pub gamma_m: &'a [Fp],
    pub cosine: &'a [Fp],
    pub sine: &'a [Fp],
    pub group_ids: &'a [Fp],
    pub exp: &'a [Fp],
    pub activation: &'a [Fp],
    pub groups: usize,
}

fn supplied<E>(value: Result<Vec<Fp2>, E>) -> Option<Vec<Fp2>> {
    match value {
        Ok(table) => Some(table),
        Err(_) => None,
    }
}

fn one(table: Option<Vec<Fp2>>) -> Vec<Option<Vec<Fp2>>> {
    let mut out = Vec::with_capacity(1);
    out.push(table);
    out
}

fn two(first: Option<Vec<Fp2>>, second: Option<Vec<Fp2>>) -> Vec<Option<Vec<Fp2>>> {
    let mut out = Vec::with_capacity(2);
    out.push(first);
    out.push(second);
    out
}

fn three(first: Option<Vec<Fp2>>, second: Option<Vec<Fp2>>, third: Option<Vec<Fp2>>) -> Vec<Option<Vec<Fp2>>> {
    let mut out = Vec::with_capacity(3);
    out.push(first);
    out.push(second);
    out.push(third);
    out
}

fn lookup_tables(input: LookupInputs<'_>) -> Vec<Option<Vec<Fp2>>> {
    let mut out = Vec::with_capacity(25);
    let mut index = 0;
    while index < 25 {
        out.push(supplied(lookup_table(input, index)));
        index += 1;
    }
    out
}

impl PublicTableProvider for InstalledPublicTables<'_> {
    fn tables(&self, slot: usize, history: &History, draws: &[Fp2]) -> Vec<Option<Vec<Fp2>>> {
        match slot {
            0 | 1 => one(supplied(host_table(HostTable::SupportD, &[]))),
            3 => one(supplied(host_table(HostTable::SupportL, &[]))),
            4 | 17 => one(supplied(host_table(HostTable::CausalMask, &[]))),
            5 => one(supplied(slot5_table(self.q.matrix, self.q.multipliers, draws))),
            6 => one(supplied(slot6_table(self.k.matrix, self.k.multipliers, draws))),
            7 => one(supplied(slot7_table(self.v.matrix, self.v.multipliers, draws))),
            10 => one(supplied(slot10_table(self.output.matrix, self.output.multipliers, draws))),
            11 => one(supplied(slot11_table(self.gate.matrix, self.gate.multipliers, draws))),
            12 => one(supplied(slot12_table(self.up.matrix, self.up.multipliers, draws))),
            13 => one(supplied(slot13_table(self.down.matrix, self.down.multipliers, draws))),
            14 => three(
                supplied(host_table(HostTable::Gamma, self.gamma_a)),
                supplied(host_table(HostTable::Gamma, self.gamma_m)),
                supplied(host_table(HostTable::SupportD, &[])),
            ),
            15 => two(
                supplied(host_table(HostTable::QueryCosine, self.cosine)),
                supplied(host_table(HostTable::QuerySine, self.sine)),
            ),
            16 => two(
                supplied(host_table(HostTable::KeyCosine, self.cosine)),
                supplied(host_table(HostTable::KeySine, self.sine)),
            ),
            18 => two(
                supplied(host_table(HostTable::Group, self.group_ids)),
                supplied(host_table(HostTable::SupportF, &[])),
            ),
            19 => lookup_tables(LookupInputs {
                exp: self.exp,
                activation: self.activation,
                groups: self.groups,
                beta: history.beta,
                gamma: history.gamma,
            }),
            20 => one(supplied(host_table(HostTable::Ones, &[]))),
            _ => Vec::new(),
        }
    }
}
