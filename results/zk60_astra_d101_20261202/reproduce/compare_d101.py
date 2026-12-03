"""Compare two verified D101 readbacks; positive fractional savings mean less time."""
import argparse
import json
from pathlib import Path
from statistics import median

def comparison(before, after):
    result={'profiles':{},'stream':{}}
    for profile in ('W16R2','J','J31'):
        a,b=(r['windows'][profile] for r in (before,after))
        result['profiles'][profile]={}
        for side in ('prove','check'):
            summary={}
            for k in ('ah_wall_s','ah_cpu_core_s','request_wall_s','request_cpu_core_s'):
                x,y=(r['sides'][side]['medians'][k] for r in (a,b))
                summary[k]=dict(before=x,after=y,saved_fraction=1-y/x)
            av=[r['ah_wall_s'] for r in a['sides'][side]['repetitions']]
            bv=[r['ah_wall_s'] for r in b['sides'][side]['repetitions']]
            controls=[r['windows']['W16R2']['sides'][side]['medians']['request_wall_s'] for r in (before,after)]
            noise=max((max(av)-min(av))/median(av),(max(bv)-min(bv))/median(bv),abs(1-controls[1]/controls[0]))
            gain=summary['ah_wall_s']['saved_fraction']
            if profile=='W16R2':
                outcome='legacy control'
            elif gain>noise and max(bv)<min(av):
                outcome='faster beyond measured noise'
            elif gain < -noise and max(av)<min(bv):
                outcome='slower beyond measured noise'
            else:
                outcome='unresolved at measured noise'
            summary.update(observed_noise_fraction=noise,phase_wall_outcome=outcome,
                           before_phase_wall_range_s=[min(av),max(av)],after_phase_wall_range_s=[min(bv),max(bv)])
            result['profiles'][profile][side]=summary
    old,new=[r['windows']['stream']['stream']['windows'] for r in (before,after)]
    for name,x in old.items():
        y=new[name]
        assert (x['positions'],x['proofs'])==(y['positions'],y['proofs'])
        result['stream'][name]=dict(positions=x['positions'],proofs=x['proofs'],before=x,after=y,
            throughput_change_fraction=y['positions_per_second']/x['positions_per_second']-1)
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('before',type=Path)
    parser.add_argument('after',type=Path)
    parser.add_argument('out',type=Path)
    a=parser.parse_args()
    before,after=[json.loads(p.read_bytes()) for p in (a.before,a.after)]
    assert before['fixture']==after['fixture'] and before['runners']==after['runners']
    assert before['source']['revision']!=after['source']['revision']
    for scope in ('reference','instrumented'):
        assert before['source'][scope]['patch_sha256']==after['source'][scope]['patch_sha256']
    assert before['source']['resident_patch_sha256']==after['source']['resident_patch_sha256']
    a.out.write_text(json.dumps(comparison(before,after),indent=2)+'\n')
if __name__=='__main__':
    main()
