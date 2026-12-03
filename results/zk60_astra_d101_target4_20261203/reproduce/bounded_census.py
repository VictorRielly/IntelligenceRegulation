"""Measure the scratch draft's exact CPU packing decision alongside the unchanged baseline GPU proof."""
import argparse
import hashlib
from pathlib import Path

PREIMAGE = 'e8cba03b1e7faf7893cc28adf929e7108e85369135617a0fb257629c2d13bb9c'
PLANNER = '2dad67e7ef7f3a7fedc8e240e9f8af017e95905bfbacc9fbf660eac433080714'
MEASURE = '''
        pub(super) fn measure(batch: &Batch<'_>, expected_tiles: u32) {
            let shape = (batch.a_rows(), batch.h_rows(), batch.width(), batch.extent(), batch.rounds());
            let started = Instant::now();
            let plan = plan_eq_cache(shape, false, batch.terms_iter(), EQ_CACHE_METADATA_BYTES);
            let plan_ns = started.elapsed().as_nanos();
            let (mut groups, mut tiles, mut bound, mut actual, mut pack_ns) = (0, 0, 0, 0, 0);
            if let Some(plan) = plan {
                let started = Instant::now();
                let (descs, packed) = flatten_terms(batch.terms_iter(), Some(&plan))
                    .expect("bounded first-fold diagnostic serialization failed");
                pack_ns = started.elapsed().as_nanos();
                assert_eq!(descs.len(), expected_tiles as usize);
                tiles = descs.iter().filter(|d| d.is_eval > 1).count();
                assert_eq!(tiles, plan.eval_tiles);
                let fixed = descs.len() * (std::mem::size_of::<TermTileDesc>() + 48) + 76 * 16;
                bound = fixed + plan.entries * 16;
                actual = fixed + packed.len() * 16;
                assert!(actual <= bound && bound <= EQ_CACHE_METADATA_BYTES);
                groups = plan.selected.len();
            }
            eprintln!(concat!("D101_T4_BOUNDED_PLAN selected_groups={} cached_tiles={} ",
                "conservative_metadata_bytes={} serialized_metadata_bytes={} ",
                "old_low_products_covered={} once_cpu_table_products={} ",
                "plan_ns={} serialize_ns={}"),
                groups, tiles, bound, actual, 7 * 8 * 256 * tiles, 255 * groups, plan_ns, pack_ns);
        }
    }
'''


def overlay(raw, planner):
    assert hashlib.sha256(raw).hexdigest() == PREIMAGE
    assert hashlib.sha256(planner).hexdigest() == PLANNER
    s = raw.decode()
    marker = '    fn begin_metal(\n'
    assert s.count(marker) == 1
    s = s.replace(marker, '    mod t4_diagnostic_plan {\n        use super::*;\n' + planner.decode() + MEASURE + '\n' + marker)
    marker = '                t4_flatten_ns, t4_wait_ns, t4_alloc_ns, t4_upload_ns, t4_other_ns);'
    assert s.count(marker) == 1
    return s.replace(marker, marker+'\n            t4_diagnostic_plan::measure(batch, n_tiles);').encode()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    result = overlay(args.source.read_bytes(), Path(__file__).with_name('bounded_planner.rs.txt').read_bytes())
    with args.output.open('xb') as f:
        f.write(result)
    print(hashlib.sha256(result).hexdigest())
