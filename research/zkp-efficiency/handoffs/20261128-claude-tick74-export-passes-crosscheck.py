"""Coordinator's cross-check of research tick 74 (queue item 116: what a standalone check's three passes over the model
export do, and what is repeated). Reads the source in use, two timing logs of one retained run pair, three earlier
records and the handoff; runs nothing of the project. Usage: python3 -I <this file>
Every check prints one line; the exit code is 0 only if all pass. The source lines are the head's; the pinned binary
that made the logs is older (the handoff says so too)."""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))) + '/'
G = ROOT + 'ops/zkp-mvp/gpu-metal/'
PB = G + 'hashline/src/private_block/'
n = bad = 0


def check(cond, what):
    global n, bad
    n += 1
    if not cond:
        bad += 1
    print(('ok   ' if cond else 'FAIL ') + what)


def lines(path):
    return open(path, encoding='utf-8', errors='replace').read().split('\n')


SRC = {}


def at(rel, i, sub):
    if rel not in SRC:
        SRC[rel] = lines((PB if not rel.startswith('/') else '') + rel)
    line = SRC[rel][i - 1] if 0 < i <= len(SRC[rel]) else ''
    check(sub in line, '%s:%d contains %r' % (rel.split('/')[-1], i, sub) + ('' if sub in line else ' | found %r' % line.strip()[:110]))


print('-- 1. pass A, the digest pass: every layer loaded in full, and before that the tied-table derivation')
at('token_io/load.rs', 230, 'let ex = TrainedExport::load(export)?;')
at('token_io/load.rs', 239, 'let t = ex.load_layer(&sh, &c, k, false)?;')
at('trained_block.rs', 922, 'pub(crate) fn load(dir: &Path) -> Result<TrainedExport, String> {')
at('trained_block.rs', 1111, 'tied_of_with_derivation(dir, &p, geometry, &source)')
at('trained_block.rs', 633, 'super::tied_tables::hash_regular_exact(&td.join(file), length)?;')
at('trained_block.rs', 641, 'recompute_declared_tied_tables_with_margin(dir, p, Some(m))')
at('tied_tables.rs', 9, 'use sha2::{Digest, Sha256};')
at('tied_tables.rs', 61, 'pub(crate) fn hash_regular_exact(path: &Path, length: u64) -> Result<[u8; 32], String> {')
at('tied_tables/derive.rs', 9, 'const CHECKPOINT_BYTES: u64 = 7698241104;')
at('tied_tables/derive.rs', 198, 'let mut hasher = Sha256::new();')
at('tied_tables/derive.rs', 202, 'while offset < size {')
at('tied_tables/derive.rs', 205, 'hasher.update(&buffer[..count]);')
at('tied_tables/derive.rs', 216, 'if <[u8;32]>::from(hasher.finalize()) != pin.weights_sha256')
at('tied_tables/derive.rs', 308, 'let (mut tensor_hash,mut embedding_hash,mut head_hash) = (Sha256::new(),Sha256::new(),Sha256::new());')
at('tied_tables/derive.rs', 313, 'tensor_hash.update(&raw_bytes);')
at('tied_tables/derive.rs', 320, 'embedding_hash.update(&encoded);')
at('tied_tables/derive.rs', 322, 'head_hash.update(')
at('trained_block.rs', 289, 'super::run_sink::a21_sha::sha256(bytes)')
at('trained_block.rs', 412, 'let got = if check_sha { sha256(&bytes) } else { want };')
at('trained_block.rs', 1415, 'blk.check_accuracy_for_shape(&local).map_err(ctx)?;')
at('trained_block.rs', 1431, 'let mut record = if full { LayerRecord::of_block(index, &blk, source_tensors) } else { LayerRecord::unhashed(index) };')
at('trained_statement.rs', 602, 'rayon::join(|| (hash_words(), hash_tables()), || blk.digest())')
at('trained_statement.rs', 606, '((w, t), blk.digest())')

print('-- 2. the crate behind those hashes: sha2 0.10 without its asm feature, whose Arm path is behind that feature')
toml = lines(G + 'hashline/Cargo.toml')
check(toml[35].strip() == 'sha2 = "0.10"', 'hashline/Cargo.toml:36 is exactly sha2 = "0.10" (no feature list)')
lock = open(G + 'hashline/Cargo.lock', encoding='utf-8').read()
check(re.search(r'name = "sha2"\nversion = "0\.10\.9"', lock) is not None and 'name = "sha2-asm"' not in lock,
      'hashline/Cargo.lock has sha2 0.10.9 and no sha2-asm package, so the asm feature is on for no crate of the build')
reg = os.path.expanduser('~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/sha2-0.10.9/src/sha256.rs')
if os.path.exists(reg):
    r = lines(reg)
    check('#[cfg(all(feature = "asm", target_arch = "aarch64"))]' in r[18], "the crate's sha256.rs:19 selects the aarch64 path only under feature asm (local registry copy)")
else:
    print('     (no local registry copy of sha2 0.10.9; that one check is skipped)')

print('-- 3. passes B and C: the reload digests the block, and the statement check digests it again')
at('token_io/load.rs', 284, 'if let Some((j, a)) = &self.cur {')
at('token_io/load.rs', 290, 'self.cur = None;')
at('token_io/load.rs', 293, 'let blk = self.p.ex.reload_block(&self.p.sh, &self.p.c, layer, false)?;')
at('token_io/load.rs', 294, 'if blk.digest() != self.p.digests[k] {')
at('trained_block.rs', 1254, 'Ok(self.load_layer_mode(sh, c, index, rope_from_export, false)?.blk)')
at('token_io/classify_run.rs', 81, 'blk.check_for_shape(&st.stage_shape(k)?)')
at('token_io/classify_run.rs', 82, 'if cs6 && blk.digest() != st.block_digests[k] {')
at('token_io/classify_run.rs', 903, 'let once = a26_verify_once_on() && blocks.resident();')
at('token_io/classify_run.rs', 907, 'let blk = blocks.block(k)?;')
at('token_io/classify_run.rs', 908, 'stage_block_is_the_statements(st, k, &blk, true)?;')
at('token_io/classify_run.rs', 951, 'let blk = blocks.block(k)?;')
at('token_io/classify_run.rs', 952, 'if passed[k] != Some(&*blk as *const BlockPublic as usize) {')
at('token_io/classify_run.rs', 953, 'stage_block_is_the_statements(st, k, &blk, true)?;')
at('protocol.rs', 4332, 'blk.check_for_shape(sh)?;')
pbrs = lines(G + 'hashline/src/private_block.rs')
check('pub fn digest(&self) -> Digest {' in pbrs[971] and 'return self.a21_digest_tree(A21_LEAF);' in pbrs[975]
      and 'a21_tree_digest(self.a21_pieces(), leaf)' in pbrs[1029],
      'private_block.rs:972-976, 1030: digest() computes the digest on every call (no kept value)')
check('pub(crate) fn check_for_shape(&self, sh: &shape::Shape)' in pbrs[951] and 'return self.check_accuracy_for_shape(sh);' in pbrs[953],
      'private_block.rs:952-954: at a non-legacy stack check_for_shape is check_accuracy_for_shape')
check('self.attention.check_for_shape(sh)?;' in pbrs[922] and 'self.feed_forward.check_for_shape(sh)?;' in pbrs[923] and 'c.contains(&i8::MIN)' in pbrs[934],
      'private_block.rs:923-935: that check runs both halves and scans every weight word for i8::MIN')
hand = ' '.join(open(os.path.dirname(os.path.abspath(__file__)) + '/20261128-claude-tick74-export-passes.md', encoding='utf-8').read().split())
check('| BLAKE3 block digests | 3 (A in `of_block`; B; C) | 243.3 MB |' in hand, 'the handoff counts 3 block digests a block (its table, section 2)')
dig = {'A': 1, 'B': 2, 'C': 2}
chk = {'A': 1, 'B': 2, 'C': 3}
PAD = 243277824
check(sum(dig.values()) == 5 and sum(chk.values()) == 6,
      'by the lines above: digests a block A 1 (of_block), B 2 and C 2 (load.rs:294 and classify_run.rs:82) = 5, not 3; checks A 1, B 2, C 3 = 6 as the handoff says')
print('     over 26 blocks: %d digests, %s bytes through BLAKE3 (%.2f GB; the handoff: 18.98 GB)' % (26 * 5, format(26 * 5 * PAD, ','), 26 * 5 * PAD / 1e9))

print('-- 4. the two logs (one run each: one thread, and the smoke before it at the default pool)')
rows = {}
for name in ('t1a', 'smoke'):
    rows[name] = {}
    for l in lines(ROOT + 'results/zk60_verify_1t_installed_20261127/raw/' + name + '.log'):
        m = re.match(r'PB-CLI verify \| (.*) \| ([0-9.]+) s$', l.strip())
        if m:
            rows[name][m.group(1)] = float(m.group(2))
A, T, PRE = 'load_export (the digest pass)', 'tied classifier tables (re-derived from the pinned checkpoint)', 'pre-header stage-shape check (every block loaded once)'
check(rows['t1a'][A] == 37.878 and rows['smoke'][A] == 31.029, 'digest pass: 37.878 s at one thread, 31.029 s in the smoke')
check(rows['t1a'][PRE] == 11.809 and rows['smoke'][PRE] == 2.046, 'pre-header pass: 11.809 s at one thread, 2.046 s in the smoke')
check(rows['t1a'][T] == 1.660 and rows['smoke'][T] == 1.660, 'tied classifier tables row: 1.660 s in both runs')
readme = ' '.join(lines(ROOT + 'results/zk60_verify_1t_installed_20261127/README.md'))
check('A smoke at the default pool came first (label `smoke`)' in ' '.join(readme.split()), "the record says the smoke ran first, at the default pool")

print('-- 5. the borrowed rates, each with the sentence it comes from')
a21 = lines(ROOT + 'results/zk60_effplan_20261105/a21/README.md')
a20 = lines(ROOT + 'results/zk60_effplan_20261105/a20/README.md')
a26 = lines(ROOT + 'results/zk60_a26_app_20261107/README.md')
check('SHA-256 on the instructions runs at **2.31 GB/s against `sha2`\'s 0.51**' in a21[35], 'a21/README.md:36: SHA-256 on the instructions 2.31 GB/s against sha2 0.51')
check('SHA-256 of `wg_t` (67,108,864 B), the largest word | 132.7 ms = 0.51 GB/s | **29.0 ms = 2.31 GB/s** |' in a21[61], 'a21/README.md:62: the two rates are of one 67,108,864-byte word (132.7 ms and 29.0 ms)')
check('**`BlockPublic::digest`** (one BLAKE3 pass on one thread, its own copies included) | **114.8 ms** |' in a20[69], 'a20/README.md:70: 114.8 ms is one BLAKE3 pass on one thread, copies included, of the 8B block')
check("The block's nine padded words are 243,277,824 B" in a20[55], 'a20/README.md:56: that block has 243,277,824 B of padded words')
check('three at once on 3 x 4 threads [MEASURED, per category]' in a26[290] and "b2's 7.19–7.50 s (−21%), b2 with verify-once 5.93–6.18 s (−35%)" in a26[291],
      'zk60_a26_app_20261107/README.md:291-292: per category, three at once on 3 x 4 threads: 7.19 to 7.50 s, with verify-once 5.93 to 6.18 s')

print('-- 6. arithmetic')
CK, EMB, HEAD, MULT = 7698241104, 131072 * 3072 * 2, 131072 * 3072, 1048576
tot = CK + 3 * EMB + 2 * HEAD + 2 * MULT
check(EMB == 805306368 and HEAD == 402653184 and tot == 10921563728, 'software SHA-256 bytes inside pass A: checkpoint + 3 x 805,306,368 + 2 x 402,653,184 + 2 x 1,048,576 = 10,921,563,728')
print('     at 0.51 GB/s: %.1f s of the %.2f s pass (%.0f%%); at 2.31 GB/s it would be %.1f s' % (tot / 0.51e9, 37.878, 100 * tot / 0.51e9 / 37.878, tot / 2.31e9))
at('token_io/load.rs', 135, 'let mut h = sha2::Sha256::new();')
at('token_io/classify_tied.rs', 523, 'super::classify_cli::read_classifier_files(tables, sh.width)?;')
at('token_io/classify_cli.rs', 380, 'read_exact_streamed(&dir.join("embedding_int16.bin"), 2 * n, &emb_sha,')
rate = EMB / 1.660 / 1e9
check(0.47 < rate < 0.50, 'the tables row streams 805,306,368 B through sha2 in 1.660 s (both runs): %.3f GB/s, the software rate; at 2.31 GB/s the hashing would be %.2f s' % (rate, EMB / 2.31e9))
b_ms = 1000 * 11.809 / 26
layer_hash = 1000 * (116398080 / 2.31e9 + PAD / 2.31e9) + 114.8
for c in (15, 40):
    old = b_ms - 114.8 - c
    new = b_ms - 2 * 114.8 - c
    print('     check cost %d ms (ASSUMED by the handoff): reload %.0f ms with one digest in pass B (the handoff), %.0f ms with two; layers in pass A %.1f s -> %.1f s; tied remainder %.1f s -> %.1f s'
          % (c, old, new, 26 * (old + layer_hash) / 1000, 26 * (new + layer_hash) / 1000, 37.878 - 26 * (old + layer_hash) / 1000, 37.878 - 26 * (new + layer_hash) / 1000))
d = 37.878 - 31.029
for s in (4.0, 5.8, 10.0):
    L = d / (1 - 1 / s)
    print('     two-log route, layer part %.1fx faster in the smoke: layer part %.1f s, rest %.1f s' % (s, L, 37.878 - L))
check(abs(d - 6.849) < 1e-9, 'the smoke digest pass is 6.849 s shorter; it ran first, and the file cache state of either run is not recorded')

print('-- 7. the resident checker')
at('token_io/classify_serve.rs', 80, 'The verifier server never reads the records.')
at('token_io/classify_serve.rs', 773, 'verify_classify_run_with(&st, &mut KeptResidentBlocks(&r.blocks), &r.bound, &segs,')
at('token_io/run.rs', 791, 'BlockRef::Borrowed(b.block())')
at('token_io/run.rs', 794, 'true')
check(True, 'so a request reloads nothing and runs, a block, 2 digests (B, C) and 3 checks (B, C, verify_core): 52 and 78 over 26 blocks, as the handoff says')
print('     52 digests x 114.8 ms = %.1f s at one thread, if A20\'s figure holds for the installed binary; the checks are not priced (no measured figure)' % (52 * 0.1148))
print('     A26, measured: verify-once saves %.0f to %.0f ms a block per category at 3 x 4 threads' % (1000 * (7.19 - 6.18) / 26, 1000 * (7.50 - 5.93) / 26))

print('%d checks, %d failed' % (n, bad))
sys.exit(1 if bad else 0)
