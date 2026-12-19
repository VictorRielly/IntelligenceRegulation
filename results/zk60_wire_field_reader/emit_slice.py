"""Extract the exact Reader bodies and field representation from a pinned tree."""
from pathlib import Path
import subprocess
import sys

PIN = 'a156784412119eb19ebdbed4b1b42abf9bb28bc7'
ROOT = 'ops/zkp-mvp/gpu-metal/'
RESULT = Path(__file__).resolve().parent

def source(path):
    return subprocess.check_output(['git', 'show', f'{PIN}:{ROOT}{path}'], cwd=RESULT).decode()

def section(text, start, end):
    first = text.index(start)
    return text[first:text.index(end, first)]

wire = source('hashline/src/private_block/wire.rs')
field = source('zkp-core/src/field.rs')
reader = section(wire, "struct Reader<'a>", '    fn fp2_vec(') + '}\n'
word = section(field, 'pub const P:', '\n').rstrip()
fp = section(field, '#[repr(transparent)]\npub struct Fp', '\n\n')
fp2 = section(field, 'pub struct Fp2 {', 'impl Fp2 {')
fp2_new = section(field, '    #[inline(always)]\n    pub fn new(c0: Fp, c1: Fp)',
                  '    #[inline(always)]\n    pub fn from_base(')
wrappers = """
pub fn reader_take8(bytes: &[u8], pos: usize) -> (Result<[u8; 8], String>, usize) {
    let mut reader = Reader { bytes, pos };
    let result = reader.take::<8>();
    (result, reader.pos)
}

pub fn reader_fp(bytes: &[u8], pos: usize) -> (Result<Fp, String>, usize) {
    let mut reader = Reader { bytes, pos };
    let result = reader.fp();
    (result, reader.pos)
}

pub fn reader_fp2(bytes: &[u8], pos: usize) -> (Result<Fp2, String>, usize) {
    let mut reader = Reader { bytes, pos };
    let result = reader.fp2();
    (result, reader.pos)
}
"""
out = '// Production Reader bodies at the pin in emit_slice.py.\n'
out += '// The public wrappers expose the cursor for both Rust Result constructors.\n\n'
out += f'{word}\n{fp}\n\n{fp2}impl Fp2 {{\n{fp2_new}}}\n\n{reader}{wrappers}'
target = RESULT / 'rust/src/lib.rs'
if sys.argv[1:] == ['--check']:
    if target.read_text() != out:
        sys.exit('Rust replay slice differs from the pinned source.')
elif not sys.argv[1:]:
    target.write_text(out)
else:
    sys.exit('usage: emit_slice.py [--check]')
