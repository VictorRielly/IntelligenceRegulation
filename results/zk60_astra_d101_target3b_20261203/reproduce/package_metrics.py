"""Publish portable native source, parity, activation, and paired timing evidence."""
import argparse
import hashlib
import json
from pathlib import Path
import platform


def read(path):
    return json.loads(path.read_bytes())


def write(path, data):
    raw = json.dumps(data, indent=2) + '\n'
    if '/Users/' in raw or '/private/tmp/' in raw:
        raise ValueError('Found a host-local path in ' + path.name)
    path.write_text(raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work', type=Path)
    parser.add_argument('timing', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    work = args.work
    out = args.output
    out.mkdir(parents=True, exist_ok=True)
    local_gate = work/'GATE.json'
    gate = local_gate if local_gate.exists() else Path(__file__).with_name('INTEGRATION_GATE.json')
    sources = dict(platform=dict(machine=platform.machine(), system=platform.system(), macos=platform.mac_ver()[0]),
                   coordinator_gate=read(gate), fixture=read(work/'parent/fixture-pin.json'))
    assert sources['fixture'] == read(work/'candidate/fixture-pin.json')
    for side in ('parent','candidate'):
        root = work / side
        record = read(root / 'source-manifest.json')
        assert record['revision'] == sources['coordinator_gate']['first_parent' if side=='parent' else 'revision']
        sources[side] = dict(native=record, measurement=read(root/'validated-binaries.json'))
    prior = work/'parity-parent/reuse.json'
    if prior.exists():
        sources['ordinary_parent_reuse'] = read(prior)
    recipe = Path(__file__).resolve().parent/'sol/census_overlay.py'
    sources['actual_hit_census_recipe_sha256'] = hashlib.sha256(recipe.read_bytes()).hexdigest()
    evidence = work/'evidence'
    for name in ('PARITY','PARENT_CENSUS_PARITY','CANDIDATE_CENSUS_PARITY','PARENT_GEOMETRY','CENSUS'):
        write(out/(name+'.json'), read(evidence/(name+'.json')))
    for kind in ('J','J31','W16R2'):
        write(out/(kind+'.json'), read(args.timing/(kind+'-results.json')))
    write(out/'COMPARISON.json', read(args.timing/'COMPARISON.json'))
    write(out/'SOURCES.json', sources)


if __name__ == '__main__':
    main()
