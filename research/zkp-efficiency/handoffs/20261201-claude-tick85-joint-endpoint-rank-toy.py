#!/usr/bin/env python3
"""Tick 85 (item 126): toy rank check of a joint endpoint commitment, using the repository's
FA2 tool scripts/zk60_fable_joint_rank.py (analysis only, standard library).

What it models: a LINEAR model of the verifier's view of ONE commitment holding two planes
(input rows, output rows), two claims (one per plane, own reserved pair each), one proximity
vector, at n = 4 columns and 2 data rows per plane. It does NOT model pads, the hash layer,
the CFS channel or adaptive challenges, and it is not a privacy proof.
Cases: baseline single endpoint (the tool's own form), joint with a proximity pair (6 mask rows,
the boundary's derived rule 2*sites+2), joint with ONE proximity row (5 mask rows, the old budget
of today's endpoint reused), joint with a proximity pair and one spare row is not separately
modelled (a spare uniform row cannot reduce disclosure).
"""
import importlib.util, json, sys, datetime, pathlib
root = pathlib.Path('/Users/victorrielly/IntelligenceRegulation/scripts')
spec = importlib.util.spec_from_file_location('jr', root / 'zk60_fable_joint_rank.py')
jr = importlib.util.module_from_spec(spec); sys.modules['jr'] = jr; spec.loader.exec_module(jr)

def member(name, kind='pairmask'):
    return {'name': name, 'data_rows': 2, 'mask_rows': 1, 'kind': kind}

def run(name, groups, prox_pair):
    m = jr.commitment_with_values(name, groups, 4, prox_pair=prox_pair)
    r = jr.analyze(m)
    return {'case': name, 'data_unknowns': r['counts']['data_unknowns'], 'mask_unknowns': r['counts']['mask_unknowns'],
            'rank_mask': r['rank_mask'], 'disclosed_dim': r['disclosed_dim'],
            'observation_functionals_killing_masks_but_not_data': r['observation_functionals_killing_masks_but_not_data']}

out = []
out.append(run('single endpoint, 1 claim, prox pair (rows 2 data + pair + prox pair)', [{'name': 'g0', 'members': [member('in')]}], True))
out.append(run('single endpoint, 1 claim, ONE prox row', [{'name': 'g0', 'members': [member('in')]}], False))
out.append(run('joint, 2 claims in 2 groups, own pair each, prox pair (6 mask rows)', [{'name': 'g0', 'members': [member('in')]}, {'name': 'g1', 'members': [member('out')]}], True))
out.append(run('joint, 2 claims in 2 groups, own pair each, ONE prox row (5 mask rows)', [{'name': 'g0', 'members': [member('in')]}, {'name': 'g1', 'members': [member('out')]}], False))
out.append(run('joint, 2 claims in ONE group (equal column weights), prox pair', [{'name': 'g0', 'members': [member('in'), member('out')]}], True))
print('clock', datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'))
for o in out:
    print(json.dumps(o))
