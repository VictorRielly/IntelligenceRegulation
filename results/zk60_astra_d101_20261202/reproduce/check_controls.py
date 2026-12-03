"""Require matching fixed-coin frame inventories and equal damaged-receipt rejection."""
import argparse
import json
from pathlib import Path

def load(path):
    return json.loads(path.read_bytes())

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('before',type=Path)
    parser.add_argument('after',type=Path)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    arms=(args.before,args.after)
    record={'revisions':[load(a/'source-manifest.json')['revision'] for a in arms], 'controls':{},'provenance':{}}
    frames=[load(a/'positive-controls/ordered-frames.json') for a in arms]
    keys=('W16R2','/1','/2','J','J31')
    assert all(set(f)==set(keys) for f in frames)
    for key in keys:
        left,right=(f[key] for f in frames)
        expected=34 if key=='J31' else 28
        assert left['honest_verified'] and right['honest_verified'],(key,'honest verification')
        assert len(left['frames'])==expected and [v['index'] for v in left['frames']]==list(range(expected))
        assert left['frames']==right['frames'],(key,'frame mismatch')
        assert left['total_bytes']==right['total_bytes']==sum(v['size'] for v in left['frames'])
        assert left['refusals']==right['refusals'],(key,'damaged frame or exact error mismatch')
        assert set(left['refusals'])=={'truncated_head','damaged_block','damaged_tail'}
        record['controls'][key]=dict(intact_frame_count=expected,total_bytes=left['total_bytes'],
            frames=left['frames'],intact_verified_on_both=True,identical_refusals=left['refusals'],
            log_sha256_before=left['native_log_sha256'],log_sha256_after=right['native_log_sha256'])
    for side,arm in zip(('before','after'),arms):
        out=arm/'positive-controls'
        guards={}
        for kind in ('build','compute'):
            g=load(out/(kind+'.guard.json'))
            assert g['exit']==0 and not any(g[k] for k in ('guard_killed','refused','guard_error','gpu_telemetry_lost','gpu_drain_failed','stragglers_killed','hard_killed'))
            guards[kind]=g['run_id']
        record['provenance'][side]=dict(guards=guards,binary_sha256={str(n):load(out/f'bin-{n}.json')['sha256'] for n in (3,8)},
            parent_source=load(arm/'fixed-coin-source-manifest.json'),test_source=load(arm/'refusal-source-manifest.json'))
    args.out.write_text(json.dumps(record,indent=2)+'\n')
    print(len(keys),'profiles,',sum(v['intact_frame_count'] for v in record['controls'].values()),'matched frames,',
          sum(len(v['identical_refusals']) for v in record['controls'].values()),'matching refusals')
if __name__=='__main__':
    main()
