"""Read the public A/H roots at the actual fixed-coin block wire boundary."""
import argparse
import importlib.util
import json
from pathlib import Path


def get(path):
    return json.loads(path.read_bytes())


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def main(arm, repo):
    spec = importlib.util.spec_from_file_location('inventory', repo / 'results/zk60_astra_d100_20261202/reproduce/stage.py')
    inv = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(inv)
    basepath = arm / 'refusal-source-manifest.json'
    original = get(basepath)
    current = get(basepath)
    sites = {
        3: [('token_io/classify_run.rs', '        let end = position_tag(&tr);\n        let seg = Segment { b6b_open: core.b6b_open, b_root: Some(cur.root()),', 'core'),
            ('token_io/classify_joint_run.rs', '        let raw =\n            BlockFrame::from_core(core)?.encode(&lay, index, binding, &start, &position_tag(tr))?;', 'core')],
        8: [('run_fork_wire.rs', '    out.extend_from_slice(COMPACT_FORK_MAGIC);', 'f')],
    }
    for size, points in sites.items():
        name = f'parity{size}-reference'
        root = arm / name
        before = inv.snapshot(root)
        assert inv.inventory(before) == original[name]['source_sha256']
        touched = {}
        for file, anchor, obj in points:
            p = root / inv.NATIVE / 'hashline/src/private_block' / file
            text = p.read_text()
            assert text.count(anchor) == 1, file
            marker = ('{\n    let public_hex = |root: &[u8; 32]| root.iter().map(|b| format!("{b:02x}")).collect::<String>();\n'
                      f'    eprintln!("D101_T6_FIXED_ROOTS block={{}} A={{}} H={{}}", k, public_hex(&{obj}.a_root), public_hex(&{obj}.h_root));\n' + '}\n')
            p.write_text(text.replace(anchor, marker + anchor))
            key = str(p.relative_to(root))
            touched[key] = [inv.sha(before[key]), inv.sha(p.read_bytes())]
        after = inv.snapshot(root)
        assert before.keys() == after.keys() and set(touched) == {k for k in before if before[k] != after[k]}
        current[name].update(source_sha256=inv.inventory(after), upstream_source_sha256=inv.inventory(before), fixed_public_root_observer=touched)
    save(arm / 'upstream-refusal-source-manifest.json', original)
    save(basepath, current)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('arm', type=Path)
    p.add_argument('repo', type=Path)
    args = p.parse_args()
    main(args.arm.resolve(), args.repo.resolve())
