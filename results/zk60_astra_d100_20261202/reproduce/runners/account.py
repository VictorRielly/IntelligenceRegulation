"""Partition each serial request's wall and process CPU, and clip the Metal busy union to those intervals."""
import bisect,csv,json,math,statistics
from collections import defaultdict
from pathlib import Path
from typing import NamedTuple
class Phase(NamedTuple):
    family:str
    label:str
    slot:int
    a:float
    b:float
    c:float
    d:float

def phases(path):
    rows=[]
    with path.open() as f:
        for line in f:
            family,name,slot,*clocks=line.rstrip('\n').split('\t')
            rows.append(Phase(family,name,int(slot),*map(float,clocks)))
    return rows

class Busy:
    def __init__(self,files):
        spans=[]
        self.invalid=[]
        for f in files:
            with f.open() as inp:
                for r in csv.DictReader(inp,delimiter='\t'):
                    a,b=float(r['gpu_start']),float(r['gpu_end'])
                    if not (0<a<b):
                        self.invalid.append((float(r['begin']),float(r['done'])))
                        continue
                    spans.append((a,b))
        self.spans=sorted(spans)
        self.starts,self.ends,self.prefix=[],[],[0.]
        for a,b in self.spans:
            if self.ends and a<=self.ends[-1]:
                self.ends[-1]=max(b,self.ends[-1])
            else:
                self.starts.append(a);self.ends.append(b)
        for a,b in zip(self.starts,self.ends):self.prefix.append(self.prefix[-1]+b-a)
    def until(self,t):
        i=bisect.bisect_right(self.starts,t)-1
        return 0. if i<0 else self.prefix[i]+min(t,self.ends[i])-self.starts[i]
    def inside(self,a,b):return self.until(b)-self.until(a)

def group(p):
    l=p.label.lower()
    if p.slot>=0:return 'Block sumcheck'
    if p.family=='scope':
        if l.startswith('request'):return 'Request administration and residual'
        if l.startswith('stage_in'):return 'Token input proof'
        if l.startswith('stage_out'):return 'Token output proof'
        if l.startswith('joint boundary commitment'):return 'Boundary commitment'
        if l.startswith('joint boundary'):return 'Boundary opening and join'
        if 'compact a/h' in l:return 'Block A/H opening and authentication'
    if p.family=='derived':return p.label
    if p.family in ('cli','driver'):
        if 'read frames' in l or 'readback' in l:return 'Read receipt and statement'
        if 'seal_chain' in l or l=='seal':return 'Witness sealing'
        if 'seal wait' in l:return 'Seal queue wait'
        if 'load_export' in l or 'tied classifier' in l:return 'Request setup and public inputs'
        if 'owner file' in l or 'write receipt' in l:return 'Write receipt and statement'
        if 'honest stage' in l or 'stage out-c values' in l or 'endpoint setup' in l:return 'Token inputs and endpoint preparation'
        if 'the run' in l or 'verify receipt' in l or 'fork' in l or 'native prove' in l or 'native verify' in l:return 'Native run residual'
    if p.family=='fork':
        if 'preflight' in l:return 'Run preflight and head'
        if 'boundary commitment' in l:return 'Boundary commitment'
        if 'join' in l or 'external endpoint' in l:return 'Boundary opening and join'
        if 'decode' in l:return 'Block frame encoding and decoding'
        if 'workers' in l:return 'Block worker orchestration and residual'
    if p.family=='core':
        if l.startswith(('open a','open h','verify a','verify h')):return 'Block A/H opening and authentication'
        if l.startswith(('verify m','open m','m:')):return 'Block mask commitment and opening'
        if l.startswith(('a:','h:')):
            return ('Block A/H commitment' if 'commit (' in l else ('Block A row preparation' if l.startswith('a:') else 'Block H row preparation'))
        if 'boundary' in l:
            return 'Boundary commitment' if 'commit' in l else 'Boundary opening and join'
        if 'endpoint' in l and ('open' in l or 'verify' in l):return 'Boundary opening and join'
        if 'frame' in l or 'decode' in l:return 'Block frame encoding and decoding'
        if 'witness' in l:return 'Block witness access'
        if 'block load' in l:return 'Block load and identity checks'
        if 'setup' in l or 'transcript' in l or 'drop block' in l:return 'Block setup and transcript'
    return p.label

def measure(outer,rows,busy):
    a,b,c,d=outer.a,outer.b,outer.c,outer.d
    others=[r for r in rows if r!=outer and a<=r.a<r.b<=b]
    point=defaultdict(list)
    cpu=defaultdict(list)
    for i,r in enumerate([outer,*others]):
        point[r.a].append((True,i,r));point[r.b].append((False,i,r))
        cpu[r.a].append(r.c);cpu[r.b].append(r.d)
    active={}
    bins=defaultdict(lambda:[0.,0.,0.])
    native=defaultdict(lambda:[0.,0.,0.])
    previous=a
    previous_cpu=c
    max_cpu_back=0.
    for t in sorted(point):
        cur=min(d,max(c,statistics.median(cpu[t])))
        max_cpu_back=max(max_cpu_back,previous_cpu-cur)
        cur=max(previous_cpu,cur)
        if t>previous:
            p=min(active.values(),key=lambda row:row.b-row.a)
            val=(t-previous,cur-previous_cpu,busy.inside(previous,t))
            for v,k in ((bins,group(p)),(native,p.family+' / '+p.label)):
                for n,e in enumerate(val):v[k][n]+=e
        for on,i,r in point[t]:
            if on:active[i]=r
            else:del active[i]
        previous=t;previous_cpu=cur
    total=(b-a,d-c,busy.inside(a,b))
    for j,v in enumerate(total):assert math.isclose(v,sum(y[j] for y in bins.values()),abs_tol=5e-6)
    assert max_cpu_back<.005,max_cpu_back
    return dict(wall_s=total[0],process_cpu_s=total[1],gpu_busy_s=total[2],phases=dict(bins),native_labels=dict(native),
                clock_reversal_s=max_cpu_back,device_intervals=sum(x<b and y>a for x,y in busy.spans),
                invalid_device_intervals=sum(x<=b and y>=a for x,y in busy.invalid))

def medians(reps):
    keys=set().union(*(r['phases'] for r in reps))
    rows={k:[statistics.median(r['phases'].get(k,[0.,0.,0.])[j] for r in reps) for j in range(3)] for k in sorted(keys)}
    return dict(phases=rows,totals=[statistics.median(r[k] for r in reps) for k in ('wall_s','process_cpu_s','gpu_busy_s')])

def three(root):
    out={}
    for side in ('prove','check'):
        w=root/'instrumented'
        native=phases(w/(side+'.phases.tsv'))
        outer=[r for r in native if r.label=='request '+side]
        outer.sort(key=lambda r:r.a)
        assert len(outer)==4
        busy=Busy(list(w.glob(side+'.device.*.tsv')))
        if side=='check':
            for r in outer:
                verify,=[v for v in native if v.family=='cli' and v.label=='verify receipt' and r.a<=v.a<v.b<=r.b]
                token,=[v for v in native if v.label=='stage_in tokens' and verify.a<=v.a<v.b<=verify.b]
                # Native verification starts before examining blocks, binding tables, opening
                # the IN-C frame and entering the token circuit. Both endpoints have paired clocks.
                native.append(Phase('derived','Verifier preflight and input-frame setup',-1,verify.a,token.a,verify.c,token.c))
                openings=sorted((v for v in native if v.family=='scope' and v.label=='compact A/H opening' and verify.a<=v.a<v.b<=verify.b),key=lambda v:v.a)
                if openings:
                    headers=sorted((v for v in native if v.family=='core' and v.label=='transcript header + the A and H roots' and verify.a<=v.a<v.b<=verify.b),key=lambda v:v.a)
                    assert len(openings)==len(headers)==26
                    for prev,header,opening in zip([token,*openings[:-1]],headers,openings):
                        assert prev.b<=header.a<header.b<=opening.a
                        # The joint caller checks the preceding trailer, obtains and checks
                        # the next block, decodes its frame and initializes its transcript.
                        native.append(Phase('derived','Block transitions, identity checks and compact frame decoding',-1,prev.b,header.a,prev.d,header.c))
        reps=[measure(r,native,busy) for r in outer]
        ev=json.loads((w/(side+'.json')).read_bytes())
        ref=json.loads((root/'reference'/(side+'.json')).read_bytes())
        for rec,event,r in zip(reps,ev,outer):
            assert event['start']<=r.a<r.b<=event['end']+.003
            assert abs(event['cpu_s']-rec['process_cpu_s'])<.07
            rec.update(caller_wall_s=event['wall_s'],receipt_bytes=event['receipt_bytes'],frames=event['frames'],accepted=event['status'])
            if side=='prove':assert rec['device_intervals']>0
        out[side]=dict(repetitions=reps[1:],medians=medians(reps[1:]),warmup_totals=[reps[0][k] for k in ('wall_s','process_cpu_s','gpu_busy_s')],reference_warmup_wall_s=ref[0]['wall_s'],reference_warm_wall_s=ref[1]['wall_s'],reference_warm_bytes=ref[1]['receipt_bytes'])
    import re
    lines=(root/'instrumented/check.log').read_text(errors='replace')
    vals=[float(v) for v in re.findall(r'PB-CLI verify \| pre-header stage-shape check \(every block loaded once\) \| ([0-9.]+) s',lines)]
    assert len(vals)==4
    out['check']['pre_header_block_checks_wall_s']=vals[1:]
    return out
if __name__=='__main__':
    import sys
    r=three(Path(sys.argv[1]));Path(sys.argv[2]).write_text(json.dumps(r,indent=2))
    for side,rec in r.items():
        print(side,rec['medians']['totals'],sorted(rec['medians']['phases'].items(),key=lambda k:-k[1][0])[:3])
