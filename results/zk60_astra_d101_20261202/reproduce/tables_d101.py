"""Render the D101 medians, empirical spreads and request-stream denominators."""
import json
from pathlib import Path
import sys

def tables(comp):
    rows=['## Serial requests','',
          'Times are medians of three fresh measured requests after one excluded warmup. Wall time is in seconds and process CPU time is in core-seconds. Positive savings mean less time.','',
          '| Profile | Operation | A/H wall before → after | A/H wall saved | A/H CPU before → after | Whole wall before → after | Whole CPU before → after |',
          '| --- | --- | ---: | ---: | ---: | ---: | ---: |']
    def pair(x):
        return f"{x['before']:.3f} → {x['after']:.3f}"
    names={'prove':'Prove','check':'Verify'}
    for profile,ops in comp['profiles'].items():
        for side,v in ops.items():
            rows.append(f"| {profile} | {names[side]} | {pair(v['ah_wall_s'])} | {v['ah_wall_s']['saved_fraction']:+.2%} | {pair(v['ah_cpu_core_s'])} | {pair(v['request_wall_s'])} | {pair(v['request_cpu_core_s'])} |")
    rows.extend(['','## Opening phase and observed noise','',
           '| Profile | Operation | Before wall range (s) | After wall range (s) | Noise threshold | Result |',
           '| --- | --- | ---: | ---: | ---: | --- |'])
    for profile,ops in comp['profiles'].items():
        for side,v in ops.items():
            amin,amax=v['before_phase_wall_range_s']
            bmin,bmax=v['after_phase_wall_range_s']
            rows.append(f"| {profile} | {names[side]} | {amin:.3f}–{amax:.3f} | {bmin:.3f}–{bmax:.3f} | {v['observed_noise_fraction']:.2%} | {v['phase_wall_outcome']} |")
    rows.extend(['','## Two-lane J31 stream','',
          'Two lanes shared six fork workers. Both warmup receipts verified before six measured requests entered the queue. The primary proving window covers all 768 fixture positions. The first-to-last completion window spans five inter-completion intervals.','',
          '| Interval | Positions | Wall before → after (s) | Positions/s before → after | Change in rate | CPU before → after (core-s) |',
          '| --- | ---: | ---: | ---: | ---: | ---: |'])
    labels={'steady_queue_to_last_proof':'Queue to last proof','steady_first_to_last_completion':'First to last proof','steady_queue_through_last_check':'Queue through last verification'}
    for key in labels:
        v=comp['stream'][key]
        x,y=v['before'],v['after']
        rows.append(f"| {labels[key]} | {v['positions']} | {x['seconds']:.3f} → {y['seconds']:.3f} | {x['positions_per_second']:.3f} → {y['positions_per_second']:.3f} | {v['throughput_change_fraction']:+.2%} | {x['process_cpu_s']:.3f} → {y['process_cpu_s']:.3f} |")
    return '\n'.join(rows)+'\n'
if __name__=='__main__':
    print(tables(json.loads(Path(sys.argv[1]).read_bytes())),end='')
