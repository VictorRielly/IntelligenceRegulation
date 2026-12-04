"""Read four native-receipt windows of trained or serial A/H salt caller clocks."""
import argparse
from collections import Counter
import json
from pathlib import Path
from statistics import median


def union(spans):
    windows=[]
    for lo,hi in sorted(spans):
        if windows and lo <= windows[-1][1]:
            windows[-1][1]=max(hi,windows[-1][1])
        else:
            windows.append([lo,hi])
    return sum(hi-lo for lo,hi in windows)


def summary(log, blocks):
    calls=[]
    group=[]
    expected=['begin','calibration','salt_begin','salt_end']
    for raw in log.read_text().splitlines():
        role,name,wall,user_us,system_us,caller_ns,minor,major,vol,inv=raw.split('\t')
        assert name==expected[len(group)] and role in ('A','H')
        if group:
            assert role==group[0][0]
        group.append((role,float(wall),int(caller_ns),int(user_us)+int(system_us)))
        if len(group)==4:
            lo,hi=group[2:]
            assert hi[1]>lo[1] and hi[2]>=lo[2] and hi[3]>=lo[3]
            calls.append((role,lo[1],hi[1],(hi[2]-lo[2])/1e9,(hi[3]-lo[3])/1e6))
            group=[]
    assert not group and len(calls)==10*2*blocks
    records=[]
    if blocks:
        for i in range(10):
            batch=calls[i*2*blocks:(i+1)*2*blocks]
            assert Counter(row[0] for row in batch)==Counter({'A':blocks,'H':blocks})
            if i:
                assert min(row[1] for row in batch) >= max(row[2] for row in calls[(i-1)*2*blocks:i*2*blocks])
            records.append(dict(index=i,warmup=(i==0),calls=len(batch),salt_bytes=len(batch)*(1<<26),
                                aggregate_wall_s=sum(row[2]-row[1] for row in batch),
                                wall_union_s=union([(row[1],row[2]) for row in batch]),
                                caller_cpu_s=sum(row[3] for row in batch),
                                process_cpu_sum_over_calls_s=sum(row[4] for row in batch)))
    return dict(requests=records, measured_median={key:median(row[key] for row in records[1:]) for key in records[0] if key.endswith('_s')} if records else {})


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('run',type=Path)
    p.add_argument('profile',choices=['J','J31','W16R2'])
    a=p.parse_args()
    loc=a.run/('serial.salt.tsv' if a.profile=='J31' else 'instrumented/prove.salt.tsv')
    print(json.dumps(summary(loc,{'J':26,'J31':32,'W16R2':0}[a.profile]),indent=2))
