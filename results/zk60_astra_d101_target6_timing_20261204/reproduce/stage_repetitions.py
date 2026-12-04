"""Extend diagnostic windows to nine measured requests and reconcile every resulting receipt."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

def replace_once(text, old, new):
    assert text.count(old)==1,old
    return text.replace(old,new)
def adapt(src,dest,edits):
    text=src.read_text()
    for left,right in edits:
        text=replace_once(text,left,right)
    dest.write_text(text)
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def stage(work,repo):
    output=work/'repetitions'
    output.mkdir(exist_ok=True)
    base=repo/'results/zk60_astra_d100_20261202/reproduce/runners'
    d101=repo/'results/zk60_astra_d101_20261202/reproduce'
    t3=repo/'results/zk60_astra_d101_target3b_20261203/reproduce'
    for arm in ('parent','candidate'):
        root=work/'timing-stages'/arm
        tpath=root/'timers.json'
        timers=json.loads(tpath.read_bytes())
        for name,edits in [('threeb.py',[("('instrumented',4)","('instrumented',10)")]),
                           ('j31.py',[("HL_D100_PER_SLOT='3'","HL_D100_PER_SLOT='9' if mode=='serial' else '3'"),
                                      ("(8 if mode=='stream' else 4)","{'stream':8,'reference':4,'serial':10}[mode]")])]:
            path=root/name
            text=path.read_text()
            for old,new in edits:
                if old in text:text=replace_once(text,old,new)
                assert text.count(new)==1
            if text!=path.read_text():path.write_text(text)
            timers['runners'][name]['after']=digest(path)
        timers['serial_repetitions']=dict(warmup=1,diagnostic_measured=9,ordinary_trained_measured=1,ordinary_synthetic_measured=3)
        tpath.write_text(json.dumps(timers,indent=2)+'\n')

    adapt(base/'account.py',output/'t6_account.py',[
        ('assert len(outer)==4','assert len(outer)==10'),
        ('for rec,event,r in zip(reps,ev,outer):','assert len(ev)==10 and len(ref)==2\n        for rec,event,r in zip(reps,ev,outer,strict=True):'),
        ('assert len(vals)==4','assert len(vals)==10')])
    raw=(base/'read_j31.py').read_text()
    raw=raw[:raw.index('def activity_window(')]
    raw=replace_once(raw,'from account import','from t6_account import')
    raw=replace_once(raw,"        for i in range(4):\n            e=evmap(events,i);r=evmap(ref,i)\n            starts,ends=extent",
                     """        starts,ends=extent
        for i in range(4):
            r=evmap(ref,i)
            assert r['check_end']['accepted'] and r['proof_complete']['receipt_id']==r['check_end']['receipt_id']
            base=edge('scope','request '+side,r[starts],r[ends])
            refs.append(dict(wall_s=base.b-base.a,process_cpu_s=base.d-base.c,receipt_bytes=r['check_end']['bytes']))
        for i in range(10):
            e=evmap(events,i)""")
    raw=replace_once(raw,";base=edge('scope','request '+side,r[starts],r[ends])",'')
    raw=replace_once(raw,"            assert r['check_end']['accepted'] and r['proof_complete']['receipt_id']==r['check_end']['receipt_id']\n            if side", "            if side")
    raw=replace_once(raw,"reps.append(m);refs.append(dict(wall_s=base.b-base.a,process_cpu_s=base.d-base.c,receipt_bytes=r['check_end']['bytes']))","reps.append(m)")
    (output/'t6_j31.py').write_text(raw)
    raw=(d101/'reduce_d101.py').read_text()
    raw=raw[:raw.index('def summarize(')]
    raw=replace_once(raw,"('instrumented',4)","('instrumented',10)")
    raw=replace_once(raw,"    for mode in ('reference','serial'):", "    for mode,n in [('reference',4),('serial',10)]:")
    raw=raw.replace('range(4)','range(n)').replace("for e in check.values()})==4","for e in check.values()})==n").replace('verified=4,measured=3','verified=n,measured=n-1')
    (output/'t6_receipts.py').write_text(raw)
    adapt(t3/'read_bat.py',output/'t6_read.py',[
        ('from account import three','from t6_account import three'),
        ('from read_j31 import serial','from t6_j31 import serial'),
        ('from reduce_d101 import receipts_j31,receipts_3b','from t6_receipts import receipts_j31,receipts_3b'),
        ('len(digests)==4','len(digests)==(4 if mode=="reference" else 10)'),
        ('len(set(ids))==8','len(set(ids))==14'),('4*N','10*N'),('range(4)','range(10)'),
        ('        output[side]=dict(', '        assert len(reps)==9 and len(ref)==(3 if synthetic else 1)\n        output[side]=dict(')])
    adapt(t3/'serial_series.py',output/'serial_series.py',[('from read_bat import summarize','from t6_read import summarize')])
    timers=work/'recipes'
    adapt(timers/'salt_metrics.py',output/'salt_metrics.py',[('len(calls)==4*2*blocks','len(calls)==10*2*blocks'),('range(4)','range(10)')])
    shutil.copyfile(timers/'decide_t6.py',output/'decide_t6.py')
    helper=Path(__file__).resolve().with_name('receipt_window.py')
    for target in (output,work/'timing-run'):
        shutil.copyfile(helper,target/'receipt_window.py')
    for file,anchor,call in [
        (output/'serial_series.py','        rows.append(row)',"        from receipt_window import window\n        window(repo,root/'study'/record['run'],row,args.profile,out/'receipts',release=True)\n"),
        (work/'timing-run/stream_series.py','            rows.append(row)',"            from receipt_window import window\n            window(stream.REPO,trial,row,'STREAM',a.out/'receipts',release=True)\n")]:
        text=file.read_text()
        if call not in text:text=replace_once(text,anchor,call+anchor)
        assert text.count(call)==1
        file.write_text(text)
    for path,anchor,call in [
        (output/'serial_series.py','            attempts.append(','''            from receipt_window import release_excluded
            fields=record.name.split('-')
            assert len(fields)==4 and fields[0]==profile and fields[-1]=='native.json'
            release_excluded(Path(env['D100_REPO']),output,profile,fields[2],int(fields[1]),read(root/'source-manifest.json')['revision'],record.parent/'receipts')
'''),
        (work/'timing-run/stream_series.py','                excluded.append(','''                from receipt_window import release_excluded
                release_excluded(stream.REPO,trial,'STREAM',label,order,read(root/'adapter.json')['revision'],a.out/'receipts')
''')]:
        text=path.read_text()
        if call not in text:text=replace_once(text,anchor,call+anchor)
        path.write_text(text)
    authors=[output/name for name in ('t6_account.py','t6_j31.py','t6_receipts.py','t6_read.py','serial_series.py','salt_metrics.py','decide_t6.py','receipt_window.py')]
    (output/'FILE-HASHES.json').write_text(json.dumps({p.name:digest(p) for p in authors},indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('--repo',type=Path,default=Path.cwd())
    a=p.parse_args()
    stage(a.work.resolve(),a.repo.resolve())
