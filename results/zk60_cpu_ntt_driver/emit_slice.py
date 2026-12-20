"""Copy the exact field operations that the serial forward driver calls."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PIN = 'a156784412119eb19ebdbed4b1b42abf9bb28bc7'
PATH = 'ops/zkp-mvp/gpu-metal/zkp-core/src/field.rs'
source = subprocess.check_output(['git', 'show', f'{PIN}:{PATH}'], cwd=ROOT).decode()

def span(start, end):
    first = source.index(start)
    return source[first:source.index(end, first)]

out = '// Exact field bodies from the pinned source in emit_slice.py.\n\n'
out += span('pub const P:', '#[derive')
out += '\n#[derive(Clone, Copy)]\n'
out += span('#[repr(transparent)]\npub struct Fp', '\n\n') + '\n\nimpl Fp {\n'
out += span('    pub const ONE:', '    #[inline(always)]')
out += span('    #[inline(always)]\n    pub fn new(v: u64)', '    /// From a signed integer')
out += span('    #[inline(always)]\n    pub fn add(self, rhs: Fp)', '    #[inline(always)]\n    pub fn neg')
out += span('    #[inline(always)]\n    pub fn mul(self, rhs: Fp)', '    #[inline(always)]\n    pub fn double')
out += span('    pub fn pow(', '    pub fn inv(')
out += span('    /// 2^k-th primitive root of unity.', '    #[inline(always)]\n    pub fn to_bytes')
out += '}\n\n'
out += span('#[inline(always)]\nfn reduce128(', '/// Batch inversion')
# Reuse the checked helper bodies with one shared field representation.
results = ROOT.parent
scatter = (results / 'zk60_cpu_ntt_scatter/rust/src/scatter.rs').read_text()
out += scatter[:scatter.index('/// One prepared CPU BAT coefficient lane')]
out += (results / 'zk60_cpu_ntt_twiddles/rust/src/table.rs').read_text() + '\n'
out += (results / 'zk60_cpu_ntt_width_pass/rust/src/pass.rs').read_text() + '\n'
out += 'include!("driver.rs");\n'
target = ROOT / 'rust/src/lib.rs'
if sys.argv[1:] == ['--check']:
    if target.read_text() != out:
        sys.exit('Field slice differs from the pinned source.')
elif not sys.argv[1:]:
    target.write_text(out)
else:
    sys.exit('usage: emit_slice.py [--check]')
