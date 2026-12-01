"""Measure one matched stream arm with fresh witnesses and separate resident verification."""
import argparse
from concurrent.futures import Future, ThreadPoolExecutor
import ctypes
import hashlib
import json
import os
from pathlib import Path
import plistlib
import shutil
import subprocess
import sys
import threading
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, POLICY, local_export, require, sha
from proven_media.classifier_cli import CONTEXT
from proven_media.w16r2_runtime import NATIVE_SETTINGS, PROVER_ONLY_SETTINGS

sys.path.insert(0, str(REPO / "results/zk60_coord_batch2_20261112"))
import run_batch2 as bench

WARM, TIMED, LANES, THREADS = 6, 48, 6, 8
POSTS_HASH = "5bd96d7d3316144d59cd803a94dedaf2bc5f8405e542edcd1063529faa96647e"


def write(path, obj):
    with path.open("x") as f:
        json.dump(obj, f, indent=2)
        f.write("\n")


class Activity:
    """Sample Darwin's host CPU ticks and whole-device activity on one monotonic clock."""
    def __init__(self, clock=time.monotonic):
        self.clock = clock
        self.lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")
        self.host = self.lib.mach_host_self()
        self.rows = []
        self.stopped = threading.Event()
        self.error = None
        self.thread = threading.Thread(target=self.collect, daemon=True)

    def sample(self):
        begin = self.clock()
        raw = subprocess.check_output(["/usr/sbin/ioreg","-r","-c","IOAccelerator","-d","1","-a"],timeout=8)
        stats = [d["PerformanceStatistics"] for d in plistlib.loads(raw) if "PerformanceStatistics" in d]
        require(len(stats)==1 and 0 <= stats[0]["Device Utilization %"] <= 100,"one measured Apple GPU")
        ticks, count = (ctypes.c_uint * 4)(), ctypes.c_uint(4)
        status = self.lib.host_statistics(self.host,3,ctypes.byref(ticks),ctypes.byref(count))
        require(status==0 and count.value==4,"Darwin host CPU load counters")
        self.rows.append(((begin+self.clock())/2, list(ticks), stats[0]["Device Utilization %"],
                          stats[0]["In use system memory"]))

    def collect(self):
        try:
            while not self.stopped.wait(1.0):
                self.sample()
        except Exception as exc:
            self.error = exc

    def __enter__(self):
        self.sample()
        self.thread.start()
        return self

    def __exit__(self, kind, value, trace):
        self.stopped.set()
        self.thread.join()
        self.sample()
        if self.error and kind is None:
            raise self.error

    def window(self, start, end):
        require(self.rows[0][0] <= start < end <= self.rows[-1][0],"activity samples bracket clock")
        cpu = gpu = seconds = 0.0
        peak = 0
        intervals = 0
        for a,b in zip(self.rows,self.rows[1:]):
            dt = min(end,b[0]) - max(start,a[0])
            if dt <= 0:
                continue
            diff = [(y-x) % (1 << 32) for x,y in zip(a[1],b[1])]
            require(sum(diff)>0 and b[0]-a[0]<5,"unbroken device and host activity samples")
            cpu += dt * (1 - diff[2]/sum(diff))
            gpu += dt * (a[2]+b[2])/200
            seconds += dt
            peak = max(peak,a[3],b[3])
            intervals += 1
        require(abs(seconds-(end-start))<0.001,"complete phase interval coverage")
        return dict(seconds=seconds,host_cpu_busy_fraction=cpu/seconds,device_gpu_busy_fraction=gpu/seconds,
                    peak_sampled_gpu_mib=peak/2**20,sample_intervals=intervals)


def native(directory, command, exe, flag, identity, profile, first_fold_slots=None):
    prove = command=="serve"
    export = local_export("prove" if prove else "verify")
    env = {k:v for k,v in os.environ.items() if not k.startswith(("HL_","DYLD_","A26_FIXED_"))}
    env.update(ZK60_MODELS=str(bench.MODELS_DIR),**NATIVE_SETTINGS)
    env.update(HL_PB_ORACLE="0",HL_PB_TIMING="0",HL_GPU="1" if prove else "0",HL_GPU_REQUIRED="0",
               HL_OWNER_PRIVATE_DIR=str(directory/"diagnostics"))
    if first_fold_slots is not None:
        require(prove and type(first_fold_slots) is int and first_fold_slots in (1,6),
                "one or six Metal first-fold slots on the resident prover")
        env["HL_B6B_FIRST_FOLD_SLOTS"] = str(first_fold_slots)
    if not prove:
        for k in PROVER_ONLY_SETTINGS:
            env.pop(k,None)
    extra = ["--witness-cache-gib","16"] if prove else ["--expect-statement",identity,"--min-bits","97"]
    # Six prover lanes match the installed study. Verification is timed separately.
    cmd=[exe,command,"--export",export,"--tables",export/"token_io","--policies",POLICY,"--label",CONTEXT,
         "--lanes",str(LANES if prove else 3),"--lane-threads",str(THREADS if prove else 4),*extra,flag]
    server=bench.NativeServer(list(map(str,cmd)),directory/(command+".log"),env)
    try:
        require(server.ready.wait(900) and server.start and server.start.get("event")=="serve-start" and
                server.start["run_profile"]==profile and server.start["trained_statement_identity"]==identity and
                server.start["blocks"]==26,"resident process attested selected trained profile")
    except BaseException:
        server.close()
        raise
    return server


def response(server, request):
    result=Future()
    def collect(event, _wall):
        result.set_result((time.monotonic(),event))
    server.send(request,collect)
    return result


def completed(future, server, status, ident, timeout=1800):
    stop=time.monotonic()+timeout
    while not future.done():
        if server.ended.wait(0.2) and not future.done():
            raise RuntimeError(f"resident process ended before {ident}")
        require(time.monotonic()<stop,f"completion timeout for {ident}")
    stamp,event=future.result()
    require(event.get("id")==ident and event.get("status")==status,
            f"{ident} expected {status}, received {event.get('status')} for {event.get('id')}")
    return stamp,event


def measure(root,arm,config):
    os.umask(0o077)
    c=config[arm]
    bins={role:Path(c[role]["path"]).resolve(strict=True) for role in ("prover","guest")}
    require(all(sha(exe)==c[role]["sha256"] for role,exe in bins.items()),"pinned executables")
    require(sha(bench.POSTS_STREAM8)==POSTS_HASH,"installed eight-post stream")
    fresh=root/arm
    fresh.mkdir(mode=0o700)
    work=fresh/"receipts"
    work.mkdir(mode=0o700)
    writer_logs=fresh/"writer-logs"
    writer_logs.mkdir(mode=0o700)
    total=WARM+TIMED
    require(shutil.disk_usage(work).free>total*c["max_frame_bytes"]+6_000_000_000,"space for pending verified receipts and fresh witnesses")
    rows=[]
    all_proofs=[]
    windows={}
    process_cpu={}
    with Activity() as activity:
        start=time.monotonic()
        texts=bench.encode_posts(bench.POSTS_STREAM8)
        require(len(texts)==8 and sum(map(len,texts))==137,"stream token counts")
        pool_cls,export=bench.load_astra_pool_cls()
        pool=pool_cls(bench.PY,fresh,writer_logs,count=2,export=export)
        try:
            prover=native(fresh,"serve",bins["prover"],c["flag"],c["identity"],c["profile"],c.get("first_fold_slots"))
            try:
                ready=time.monotonic()
                prover_ready_cpu=bench.cpu_seconds(prover.p.pid)
                def witness(q):
                    frame=work/f"q{q:03}"
                    frame.mkdir(mode=0o700)
                    (frame/"public").mkdir(mode=0o700)
                    ids=texts[q%8]
                    t=time.monotonic()
                    bench.private_write(frame/"content.ids",(",".join(map(str,ids))+"\n").encode())
                    spec=[dict(name="chunk",policy_id=POLICY,content_file=str(frame/"content.ids"),chunk_index=0)]
                    bench.private_write(frame/"witness.json",json.dumps(spec).encode())
                    pool.write(frame/"witness.json",frame/"act")
                    return frame,t,time.monotonic()
                with ThreadPoolExecutor(max_workers=2) as writers:
                    for phase,requests in (("warm",range(WARM)),("steady",range(WARM,total))):
                        phase_cpu=bench.cpu_seconds(prover.p.pid)
                        arrival=time.monotonic()
                        writes=[writers.submit(witness,q) for q in requests]
                        pending=[]
                        for q,written in zip(requests,writes):
                            f,wstart,wend=written.result()
                            ident=f"request-{q}"
                            sent=time.monotonic()
                            reply=response(prover,dict(id=ident,content_file=str(f/"content.ids"),policy=POLICY,
                                  chunk=0,seq_dir=str(f/"act/chunk"),out=str(f/"public/receipt"),
                                  owner_dir=str(f/"owner"),log=str(f/"prove.log")))
                            pending.append((q,ident,wstart,wend,sent,reply))
                        done=[]
                        for q,ident,wstart,wend,sent,reply in pending:
                            finish,event=completed(reply,prover,"proved",ident)
                            done.append(finish)
                            rows.append(dict(index=q,post_index=q%8,phase=phase,content_tokens=len(texts[q%8]),
                                   arrival_s=arrival-start,witness_start_s=wstart-start,witness_ready_s=wend-start,
                                   prover_submit_s=sent-start,proved_s=finish-start,prover_service_s=event["seconds"],
                                   prover_queue_s=event["queued_seconds"],prover_lane=event["lane"]))
                        windows[phase]=(arrival,max(done))
                        end_cpu=bench.cpu_seconds(prover.p.pid)
                        require(phase_cpu is not None and end_cpu is not None,"resident prover CPU counters")
                        process_cpu["prover_"+phase]=end_cpu-phase_cpu
                require(prover_ready_cpu is not None,"prover initialization CPU counter")
                process_cpu["prover_at_ready"]=prover_ready_cpu
                proof_end=windows["steady"][1]
                all_proofs=[r["proved_s"]+start for r in rows]
            finally:
                prover.close()
        finally:
            pool.close()

        checker_init=time.monotonic()
        checker=native(fresh,"check-serve",bins["guest"],c["flag"],c["identity"],c["profile"])
        try:
            check_ready=time.monotonic()
            checker_ready_cpu=bench.cpu_seconds(checker.p.pid)
            pending=[]
            for row in rows:
                q=row["index"]
                f=work/f"q{q:03}"
                ident=f"check-{q}"
                pending.append((ident,response(checker,dict(id=ident,policy=POLICY,expect_total=row["content_tokens"],
                        content_file=str(f/"content.ids"),chunks=[dict(artifact=str(f/"public/receipt"),decommitment=str(f/"owner/input.dec"))],
                        log=str(f/"verify.log")))))
            for row,(ident,reply) in zip(rows,pending):
                checked,event=completed(reply,checker,"checked",ident)
                row.update(checked_s=checked-start,guest_service_s=event["seconds"],guest_queue_s=event["queued_seconds"])
            checked_end=start+max(r["checked_s"] for r in rows)
            checker_end_cpu=bench.cpu_seconds(checker.p.pid)
            require(checker_ready_cpu is not None and checker_end_cpu is not None,"resident verifier CPU counters")
            process_cpu["verifier_at_ready"]=checker_ready_cpu
            process_cpu["verifier_checks"]=checker_end_cpu-checker_ready_cpu
        finally:
            checker.close()

    # Byte accounting and evidence hashing are outside both native measurement windows.
    trace=fresh/"activity.json"
    write(trace,dict(columns=["monotonic_s","host_cpu_ticks_user_system_idle_nice","gpu_percent","gpu_bytes"],
                     clock_origin_s=start,rows=activity.rows))
    for row in rows:
        f=work/f'q{row["index"]:03}'
        receipt=f/"public/receipt"
        frames=sorted(receipt.glob("segment-*.bin"))
        require([p.name for p in frames]==[f"segment-{i:03}.bin" for i in range(28)],"28 canonical proof files")
        st=json.loads((receipt/"statement/statement.json").read_bytes())
        require(st["run_profile"]==c["profile"] and st["trained_statement_identity"]==c["identity"] and
                st["content_length_n"]==row["content_tokens"] and st["T"]==128,"verified statement and request")
        row.update(proof_bytes=sum(p.stat().st_size for p in frames),statement_sha256=sha(receipt/"statement/statement.json"),
                   frame_inventory_sha256=hashlib.sha256("".join(sha(p) for p in frames).encode()).hexdigest(),
                   events_sha256=[sha(f/"prove.log"),sha(f/"verify.log")],verdict=st["verdict"])
    require(len(rows)==total and len({r["statement_sha256"] for r in rows})==total,"every measured request has its own checked receipt")
    windows.update(startup=(start,ready),amortized=(start,proof_end),verification=(check_ready,checked_end),
                   verifier_startup=(checker_init,check_ready),through_all_checks=(start,checked_end))
    spans={k:activity.window(a,b) for k,(a,b) in windows.items()}
    for name,items in (("amortized",rows),("steady",rows[WARM:]),("through_all_checks",rows)):
        seconds=spans[name]["seconds"]
        content=sum(r["content_tokens"] for r in items)
        spans[name].update(proved_positions=len(items)*128,content_positions=content,
                           proved_positions_per_second=len(items)*128/seconds,content_positions_per_second=content/seconds)
    result=dict(arm=arm,profile=c["profile"],source_commit=c["commit"],source_overlay_sha256=c.get("overlay_sha256"),
                input_sha256=POSTS_HASH,prover_sha256=sha(bins["prover"]),guest_sha256=sha(bins["guest"]),
                warm_requests=WARM,timed_requests=TIMED,prover_lanes=LANES,prover_threads_per_lane=THREADS,
                witness_workers=2,checker_lanes=3,checker_threads_per_lane=4,verified_receipts=len(rows),
                rate_clock="Amortized from before tokenization, service initialization and all fresh witness work. Steady from before the second wave's witnesses through its last proof. All receipts checked by a separate process.",
                utilization="Time-weighted Darwin host CPU load and sampled whole-device IOAccelerator GPU utilization, including writer work.",
                activity_trace_sha256=sha(trace),resident_process_cpu_seconds=process_cpu,windows=spans,requests=rows)
    require(all_proofs and all_proofs[-1]<=checked_end and len(rows[WARM:])==48,"stream completed and drained")
    if "first_fold_slots" in c:
        result["first_fold_slots"] = c["first_fold_slots"]
    write(fresh/"measurement.json",result)
    # Only this run's transient working directory is retired after independent checks.
    shutil.rmtree(work)
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path)
    p.add_argument("arm",choices=("installed","small"))
    p.add_argument("config",type=Path,help="private source and binary pins")
    args=p.parse_args()
    root=args.work.resolve(strict=True)
    require(not root.stat().st_mode & 0o077,"owner-only measurement directory")
    measure(root,args.arm,json.loads(args.config.read_bytes()))
