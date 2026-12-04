"""Apply an untimed T6 observer to a fresh disposable six-crate activation tree."""
from pathlib import Path
import argparse
import hashlib
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('tree', type=Path)
args = parser.parse_args()
root = args.tree.resolve(strict=True)
wide = root/'ops/zkp-mvp/gpu-metal/wide/row_fold/native.rs'
rng = root/'ops/zkp-mvp/gpu-metal/zkp-core/src/rng.rs'
compact = root/'ops/zkp-mvp/gpu-metal/hashline/src/private_block/block_compact.rs'

def replace(src, old, new):
    assert src.count(old) == 1, f'expected unique activation seam: {old}'
    return src.replace(old, new, 1)

changes = {}
source = wide.read_text()
old = '''        let used_bulk = salt_fill.uses_bulk(shape) && coins.0.try_append_bytes32(&mut salts, size);
        if !used_bulk {
            salts.resize_with(size, || coins.salt());
        }
'''
new = old + '''        eprintln!("D101_T6_ORACLE role={:?} rows={} width={} log={} active={} salts={} bytes={}",
            shape.role, shape.rows, shape.width, shape.code_log, usize::from(used_bulk), salts.len(), salts.len() * 32);
'''
changes[wide] = replace(source, old, new)

source = rng.read_text()
old = '        let mut carry = [0u8; SALT];\n'
new = '''        let mut actual_refills = 0usize;
        let old_len = out.len();
        let requested = remaining;
        let mut carry = [0u8; SALT];
'''
source = replace(source, old, new)
old = '''        while remaining != 0 {
            if self.pos == RNG_BLOCK {
                self.refill();
            }
'''
new = old.replace('                self.refill();','                self.refill();\n                actual_refills += 1;')
source = replace(source, old, new)
old = '        debug_assert_eq!(carried, 0);\n'
new = old + '''        eprintln!("D101_T6_BULK salts={} bytes={} from_buffer={} refills={} expected_refills={}",
            out.len() - old_len, (out.len() - old_len) * SALT, requested.min(buffered), actual_refills, refills);
'''
changes[rng] = replace(source, old, new)

source = compact.read_text()
# This Source::new occurrence is distinct from the coins used later by prove().
old = '''        let mut coins = Coins::from_os().map_err(err)?;
        let mask_base'''
new = '''        let mut coins = Coins::from_os().map_err(err)?;
        eprintln!("D101_T6_ENTROPY role={} acquisitions=1 bytes=32", if is_h { "H" } else { "A" });
        let mask_base'''
changes[compact] = replace(source, old, new)

# No files are changed until the three source seams have matched.
for path, content in changes.items():
    path.write_text(content)
print(json.dumps({str(p.relative_to(root)): hashlib.sha256(s.encode()).hexdigest()
                  for p, s in changes.items()}, indent=2))
