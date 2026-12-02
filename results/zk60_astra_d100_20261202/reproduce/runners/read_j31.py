"""Read accepted native J31 events and time-share only serial native intervals."""
from pathlib import Path
import json,statistics,math,sys
from account import phases,Phase,Busy,measure,medians
def read(path):return json.loads(path.read_bytes())
def evmap(events,q):
    return {e['event']:e for e in events if e['request']==q and e['event'] in ('request_begin','seal_begin','seal_end','prepared','prove_begin','commit_end','fork_turn_begin','prove_end','proof_complete','check_begin','readback_end','check_end')}
def edge(family,label,x,y):return Phase(family,label,-1,x['host_s'],y['host_s'],x['cpu_s'],y['cpu_s'])
def serial(root):
    events=read(root/'serial.events.json'); ref=read(root/'reference.events.json')
    native=phases(root/'serial.phases.tsv');busy=Busy(list(root.glob('serial.device.*.tsv')))
    out={}
    for side,extent,sections in [
        ('prove',('request_begin','proof_complete'),[('seal wait','request_begin','seal_begin'),('seal','seal_begin','seal_end'),('endpoint setup','seal_end','prepared'),('native prove','prove_begin','prove_end'),('write receipt','prove_end','proof_complete')]),
        ('check',('check_begin','check_end'),[('readback','check_begin','readback_end'),('native verify','readback_end','check_end')])]:
        reps=[];refs=[]
        for i in range(4):
            e=evmap(events,i);r=evmap(ref,i)
            starts,ends=extent
            outer=edge('scope','request '+side,e[starts],e[ends]);base=edge('scope','request '+side,r[starts],r[ends])
            made=[edge('driver',label,e[a],e[b]) for label,a,b in sections]
            m=measure(outer,native+made,busy)
            m.update(receipt_bytes=e['proof_complete']['bytes'],frames=e['check_end']['frames'],accepted=e['check_end']['accepted'])
            assert m['accepted'] and m['receipt_bytes']==e['check_end']['bytes'] and e['proof_complete']['receipt_id']==e['check_end']['receipt_id']
            assert r['check_end']['accepted'] and r['proof_complete']['receipt_id']==r['check_end']['receipt_id']
            if side=='prove':assert m['device_intervals']>0
            reps.append(m);refs.append(dict(wall_s=base.b-base.a,process_cpu_s=base.d-base.c,receipt_bytes=r['check_end']['bytes']))
        out[side]=dict(repetitions=reps[1:],medians=medians(reps[1:]),warmup_totals=[reps[0][k] for k in ('wall_s','process_cpu_s','gpu_busy_s')],reference_repetitions=refs[1:],reference_warmup_wall_s=refs[0]['wall_s'],reference_warm_wall_s=statistics.median(i['wall_s'] for i in refs[1:]))
    return out
def activity_window(samples, start, end):
    """Integrate the recorded Darwin CPU ticks and IOAccelerator percent on any host."""
    assert samples[0][0] <= start < end <= samples[-1][0]
    cpu_busy = device_busy = duration = 0.0
    peak_bytes = intervals = 0
    for left, right in zip(samples, samples[1:]):
        dt = min(end, right[0]) - max(start, left[0])
        if dt <= 0:
            continue
        ticks = [(b - a) % (1 << 32) for a, b in zip(left[1], right[1])]
        assert 0 < right[0] - left[0] < 5 and sum(ticks) > 0
        cpu_busy += dt * (1 - ticks[2] / sum(ticks))
        device_busy += dt * (left[2] + right[2]) / 200
        duration += dt
        peak_bytes = max(peak_bytes, left[3], right[3])
        intervals += 1
    assert abs(duration - (end - start)) < 0.001
    return dict(seconds=duration, host_cpu_busy_fraction=cpu_busy / duration,
                device_gpu_busy_fraction=device_busy / duration,
                peak_sampled_gpu_mib=peak_bytes / 2**20, sample_intervals=intervals)

def stream(root):
    e=read(root/'stream.events.json')
    busy=Busy(list(root.glob('stream.device.*.tsv')))
    waves={i['wave']:i for i in e if i['event']=='wave_end'}
    w=waves['steady'];a,b=w['start_host_s'],w['last_proof_host_s']
    sf=w['first_proof_host_s']
    assert waves['warm']['host_s']<=a and all(i['host_s']>=b for i in e if i['wave']=='steady' and i['event']=='check_begin')
    t=b-a;cpu=w['queue_to_last_proof_cpu_s'];gpu=busy.inside(a,b)
    recorded,=[v for v in e if v['event']=='gpu_window']
    assert abs(gpu-recorded['device_union_s'])<.001 and recorded['missing_device_times']==0
    steady=[v for v in e if v['wave']=='steady' and v['event']=='check_end'];warm=[v for v in e if v['wave']=='warm' and v['event']=='check_end']
    assert len(steady)==6 and len(warm)==2 and w['accepted']==6
    assert len({v['receipt_id'] for v in steady+warm})==8 and all(i['accepted'] and i['frames']==34 for i in steady+warm)
    # The sampler stores its one-core threshold as ten times the captured host CPU count.
    with (root/'samples.jsonl').open() as f:
        cpu_limit = json.loads(next(f))['foreign_cpu_limit_one_core']
    logical, remainder = divmod(int(cpu_limit), 10)
    assert logical > 0 and remainder == 0 and int(cpu_limit) == cpu_limit
    samples = read(root/'activity.json')
    windows={}
    for name,start,end in [('steady_queue_to_last_proof',a,b),('steady_first_to_last_completion',sf,b),('steady_queue_through_last_check',a,w['host_s'])]:
        n=5 if name=='steady_first_to_last_completion' else 6
        h=activity_window(samples,start,end)
        native_cpu=(w['last_proof_cpu_s']-w['first_proof_cpu_s'] if n==5 else (w['through_check_cpu_s'] if 'check' in name else cpu))
        n_gpu=busy.inside(start,end)
        h.update(proofs=n,positions=n*128,positions_per_second=n*128/(end-start),process_cpu_s=native_cpu,
                 process_cpu_capacity_fraction=native_cpu/(end-start)/logical,command_buffer_union_s=n_gpu,command_buffer_busy_fraction=n_gpu/(end-start))
        windows[name]=h
    import csv
    # Disjoint state of the two request lanes during the steady window. A held
    # fork turn also covers its join while the next lane can still seal/commit.
    bands=[]
    for q in range(2,8):
        m=evmap(e,q)
        for label,left,right in [('sealing','seal_begin','seal_end'),('prepare endpoints','seal_end','prepared'),('boundary commitment','prove_begin','commit_end'),('waiting for fork turn','commit_end','fork_turn_begin'),('forks and join','fork_turn_begin','prove_end'),('write frames','prove_end','proof_complete')]:
            lo,hi=m[left]['host_s'],m[right]['host_s']
            if hi>lo:bands.append((lo,hi,label))
    cuts=sorted({a,b,*[x for lo,hi,_ in bands for x in (lo,hi) if a<x<b]})
    states={}
    for left,right in zip(cuts,cuts[1:]):
        names=sorted(label for lo,hi,label in bands if lo<=left and hi>=right)
        name=' + '.join(names) if names else 'dispatch or unmarked'
        row=states.setdefault(name,dict(wall_s=0.,gpu_busy_s=0.,no_device_execution_s=0.))
        wall=right-left
        device=busy.inside(left,right)
        row['wall_s']+=wall;row['gpu_busy_s']+=device;row['no_device_execution_s']+=wall-device
    assert abs(sum(v['wall_s'] for v in states.values())-t)<.00001
    submitted=[]
    for path in root.glob('stream.device.*.tsv'):
        with path.open() as f:
            for line in csv.DictReader(f,delimiter='\t'):
                begin=min(float(line['committed']),float(line['gpu_start']))
                end=float(line['gpu_end'])
                if end>a and begin<b and end>begin>0.:submitted.append((max(begin,a),min(end,b)))
    covered=0.;right=a
    for first,last in sorted(submitted):
        covered+=max(0.,last-max(right,first));right=max(right,last)
    assert gpu-.0001<=covered<=t+.0001
    queue=dict(traced_gpu_execution_s=gpu,submitted_but_no_traced_execution_s=max(0.,covered-gpu),no_submitted_command_buffer_s=t-covered,
               note='Intervals from host commit to GPU end, extended back to GPU start for buffers already executing when host commit returned. Wide backends stamp immediately before commit.')
    completion_rows = []
    for verified in sorted(steady + warm, key=lambda v: v['request']):
        stamps = evmap(e, verified['request'])
        epoch = waves[verified['wave']]['start_host_s']
        native = stamps['prove_end']
        completion_rows.append(dict(request=verified['request'], wave=verified['wave'], lane=verified['slot'],
            request_begin_s=stamps['request_begin']['host_s'] - epoch, frame_publication_s=stamps['proof_complete']['host_s'] - epoch,
            verified_s=verified['host_s'] - epoch, receipt_bytes=verified['bytes'], frames=verified['frames'],
            accepted=verified['accepted'], verified_frame_inventory_id=verified['receipt_id'],
            **{k:native[k] for k in ('preflight_s','commit_s','forks_s','join_s','turn_wait_s')}))
    turn_s = sum(v['wall_s'] for state, v in states.items() if 'forks and join' in state)
    waiting_s = sum(v['wall_s'] for state, v in states.items() if 'waiting for fork turn' in state)
    return dict(profile='D90 public synthetic J31, L32 T128',logical_cpus=logical,lanes=2,fork_workers=6,warm_verified=2,steady_verified=6,
                unique_verified_receipts=8,receipt_bytes=[i['bytes'] for i in steady],windows=windows,missing_device_timestamps=recorded['missing_device_times'],
                requests=completion_rows,steady_fork_turn_active_s=turn_s,steady_fork_turn_active_fraction=turn_s/t,steady_fork_turn_waiting_s=waiting_s,steady_lane_states=states,steady_submission_coverage=queue,steady_command_buffers=recorded['overlapping_buffers'],average_core_equivalents=cpu/t)
if __name__=='__main__':
    import os
    sys.path.insert(0,str(Path(os.environ.get('D100_REPO',Path.cwd()))/'results/zk60_astra_20261026/app_small_receipt_20261129'))
    fun={'J31':serial,'stream':stream}[sys.argv[1]]
    out=fun(Path(sys.argv[2]));Path(sys.argv[3]).write_text(json.dumps(out,indent=2)+'\n')
