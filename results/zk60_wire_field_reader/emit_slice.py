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
original_loops = section(wire, '    fn fp2_vec(', '    fn mask(')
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
out += '\ninclude!("proposed.rs");\n\n#[cfg(test)]\nmod tests;\n'
test_source = '// Verbatim production methods for the Rust comparison tests.\n'
test_source += "impl Reader<'_> {\n" + original_loops + '}\n'
outputs = {
    RESULT / 'rust/src/lib.rs': out,
    RESULT / 'rust/src/production_loop_baseline.rs': test_source,
}
if sys.argv[1:] == ['--check']:
    for target, content in outputs.items():
        if target.read_text() != content:
            sys.exit(f'{target.name} differs from the pinned source slice.')
elif not sys.argv[1:]:
    for target, content in outputs.items():
        target.write_text(content)
else:
    sys.exit('usage: emit_slice.py [--check]')
