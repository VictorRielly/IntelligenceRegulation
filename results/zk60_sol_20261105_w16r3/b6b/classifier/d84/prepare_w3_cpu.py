"""Stage the W3-only CPU forward-row conversion against the reviewed speed base."""

import argparse
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from prepare_batch_round import edit
from rehearse_revision2_speed import extract_reviewed_speed, inventory, record_hash, require


NATIVE = "wide/row_fold/native.rs"
TOWER = "wide/row_fold/native/tower.rs"


def apply_w3_cpu(work):
    edit(work / NATIVE, [
        ('''        let row_len = 1usize
            .checked_shl(row_log)
            .ok_or_else(|| WideEncodeError("row_log overflow".into()))?;
        if coeff_rows.len() % row_len != 0 {
            return Err(WideEncodeError("misaligned row slice".into()));
        }
        for row in coeff_rows.chunks_exact_mut(row_len) {
            ntt.forward(row);
        }
        Ok(())
    }
}''', '''        forward_cpu_tiles(coeff_rows, row_log, ntt, false)
    }
}

/// W3's CPU schedule. The data, salts, tree ordering and backend policy for
/// A/H/W2 stay unchanged. Both schedules use the same forward NTT body.
struct CpuW3RowEncoder;

impl WideRowEncoder for CpuW3RowEncoder {
    fn forward_rows(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError> {
        forward_cpu_tiles(coeff_rows, row_log, ntt, true)
    }
}

fn forward_cpu_tiles(
    coeff_rows: &mut [Fp],
    row_log: u32,
    ntt: &NttTables,
    one_row_per_tile: bool,
) -> Result<(), WideEncodeError> {
    let row_len = 1usize
        .checked_shl(row_log)
        .ok_or_else(|| WideEncodeError("row_log overflow".into()))?;
    if coeff_rows.len() % row_len != 0 {
        return Err(WideEncodeError("misaligned row slice".into()));
    }
    let tile_words = if one_row_per_tile { row_len } else { coeff_rows.len().max(row_len) };
    zkp_core::kernel::launch_tiles(coeff_rows, tile_words, |_, rows| {
        for row in rows.chunks_exact_mut(row_len) {
            ntt.forward(row);
        }
    });
    Ok(())
}'''),
    ])
    edit(work / TOWER, [
        ("authenticate, bat, commit_switch, lane,", "authenticate, bat, commit_switch, commit_switch_with, lane,"),
        ('''        let next = commit_switch(self.next, witness, ntt, coins)?;''', '''        let next = if self.next.role == Role::W3 {
            commit_switch_with(self.next, witness, ntt, coins, &super::CpuW3RowEncoder)?
        } else {
            commit_switch(self.next, witness, ntt, coins)?
        };'''),
    ])


def prepare(work, commit):
    with TemporaryDirectory(prefix="pinned-w3-v1-", dir=work.parent) as temp:
        source, before = extract_reviewed_speed(Path(temp), commit)
        initial = inventory(source)
        shutil.copytree(source, work)
    apply_w3_cpu(work)
    after = inventory(work)
    delta = {p: after[p] for p in after if after[p] != initial.get(p)}
    require(set(delta) == {NATIVE, TOWER} and set(after) == set(initial), "only the W3 CPU row schedule changed")
    return {"scope": "Detached W3 CPU row-preparation candidate, before native proof qualification",
            "speed_base_commit": commit, "speed_base_inventory_sha256": before,
            "w3_cpu_candidate_inventory_sha256": record_hash(after), "changed_sources": delta}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("reviewed_speed_commit")
    args = parser.parse_args()
    print(json.dumps(prepare(args.work.resolve(), args.reviewed_speed_commit), indent=2))
