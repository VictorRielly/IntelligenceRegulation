"""Stage a fresh-coin observer and authenticate every source observation point."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def change(source, before, after):
    assert source.count(before) == 1, before
    return source.replace(before, after, 1)


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def stage(base, out, sol, repo):
    source = json.loads((base / 'source-manifest.json').read_bytes())
    assert source['revision'] == '740bca7b50afe58554934ba5e15d376c2fa7befe'
    build = load_module('ordinary_build', base / 'build.py')
    inventory = load_module('inventory', repo / 'results/zk60_astra_d100_20261202/reproduce/stage.py')
    out.mkdir(mode=0o700)
    (out / 'study').mkdir()
    for path in base.glob('*.py'):
        shutil.copyfile(path, out / path.name)
    root = out / 'reference'
    shutil.copytree(base / 'reference', root)
    before = inventory.snapshot(root)
    assert inventory.inventory(before) == source['reference']['source_sha256']
    with (out / 'sol-observer-files.json').open('x') as log:
        subprocess.run([sys.executable, '-B', sol, root], check=True, stdout=log)
    native = root / inventory.NATIVE
    rng = native / 'zkp-core/src/rng.rs'
    block = native / 'hashline/src/private_block/block_compact.rs'
    wide = native / 'wide/row_fold/native.rs'
    protocol = native / 'hashline/src/private_block/protocol.rs'
    s = rng.read_text()
    s = change(s, 'const RNG_BLOCK: usize = 8192;', '''const RNG_BLOCK: usize = 8192;
std::thread_local! { static T6_SUCCESSFUL_OS_SEEDS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) }; }
/// Available only in the detached observation build. Count successful complete seed reads on this thread.
pub fn t6_seed_read_totals() -> (usize, usize) { T6_SUCCESSFUL_OS_SEEDS.with(|t| t.get()) }''')
    s = change(s, '        source.read_exact(&mut entropy)?;', '''        source.read_exact(&mut entropy)?;
        T6_SUCCESSFUL_OS_SEEDS.with(|t| { let (reads, bytes) = t.get(); t.set((reads + 1, bytes + entropy.len())); });''')
    s = change(s, '        true\n    }\n\n    pub fn bytes32', '''        eprintln!("D101_T6_TAIL buffered={} refills={} bytes={} final_pos={} unread={}", requested.min(buffered), actual_refills, requested, self.pos, self.buf.len() - self.pos);
        true
    }

    pub fn bytes32''')
    rng.write_text(s)
    c = block.read_text()
    c = change(c, '''        let mut coins = Coins::from_os().map_err(err)?;
        eprintln!("D101_T6_ENTROPY role={} acquisitions=1 bytes=32", if is_h { "H" } else { "A" });''', '''        let seed_before = zkp_core::rng::t6_seed_read_totals();
        let mut coins = Coins::from_os().map_err(err)?;
        let seed_after = zkp_core::rng::t6_seed_read_totals();
        eprintln!("D101_T6_ENTROPY role={} acquisitions={} bytes={}", if is_h { "H" } else { "A" }, seed_after.0 - seed_before.0, seed_after.1 - seed_before.1);''')
    block.write_text(c)
    w = wide.read_text()
    w = change(w, '        let tag = shape.role.tag();\n        let keys = OracleHashKeys {', '''        eprintln!("D101_T6_SCOPE role={:?} owned={} active={} pads={} checks={} capacity={} len={}", shape.role, usize::from(matches!(salt_fill, SaltFill::CompactOwned)), usize::from(used_bulk), shape.pads, shape.checks, salts.capacity(), salts.len());
        let tag = shape.role.tag();
        let keys = OracleHashKeys {''')
    scalar_draw = '        salts.resize_with(size, || coins.salt());\n'
    scalar_anchor = '        const SALT_TILE: usize = 256;'
    w = change(w, scalar_draw + scalar_anchor, scalar_draw + '''        eprintln!("D101_T6_SCALAR role={:?} rows={} width={} log={} salts={} bytes={}",
            shape.role, shape.rows, shape.width, shape.code_log, salts.len(), salts.len() * 32);
''' + scalar_anchor)
    wide.write_text(w)
    core = '    let result = CoreProof {'
    protocol.write_text(change(protocol.read_text(), core,
        '    eprintln!("D101_T6_BLOCK compact={}", usize::from(b6b_open.is_some()));\n' + core))
    after = inventory.snapshot(root)
    changed = [k for k in sorted(before) if before[k] != after[k]]
    assert set(before) == set(after) and changed == sorted(str(p.relative_to(root)) for p in (rng, block, wide, protocol))
    observed = dict(source)
    observed['reference'] = dict(source['reference'], source_sha256=inventory.inventory(after))
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        observed['resident_sha256'] = build.example_sources(out, 'reference', Path(tmp))['source_sha256']
    observed.pop('instrumented')
    observed['observer'] = dict(ordinary_reference_sha256=source['reference']['source_sha256'],
                               ordinary_resident_sha256=source['resident_sha256'],
                               sol_overlay_sha256=hashlib.sha256(sol.read_bytes()).hexdigest(),
                               changed={k: [inventory.sha(before[k]), inventory.sha(after[k])] for k in changed})
    save(out / 'source-manifest.json', observed)
    print(observed['observer'], flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('base', 'out', 'sol', 'repo'):
        p.add_argument(name, type=Path)
    args = p.parse_args()
    stage(*(getattr(args, name).resolve() for name in ('base', 'out', 'sol', 'repo')))
