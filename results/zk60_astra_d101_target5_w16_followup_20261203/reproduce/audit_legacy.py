"""Replay native timings and retained frame evidence after the authorized between-window release."""
from datetime import datetime,timezone
import hashlib
import json
from pathlib import Path
from statistics import median
import sys
from decision import decide
from series import admission,phases,read,sha,save

def events(p):
    return [json.loads(line) for line in p.read_text(errors="replace").splitlines() if line.startswith("{")]
def stamp(s):
    return datetime.fromisoformat(s.replace("Z","+00:00"))
def audit(root):
    rows=read(root/"WINDOWS.json")
    decision=decide(rows);assert decision==read(root/"DECISION.json")
    records=[];inventories=set();previous=None
    for row in rows:
        trial=root/row["trial"]
        assert admission(trial)==row["admission"]
        guard=read(trial/"guard.json")
        start=datetime.fromtimestamp(trial.stat().st_birthtime,timezone.utc)
        if previous is not None:assert previous<=start
        native=trial/"instrumented"
        limits=[r["utc"] for r in events(trial/"admission.jsonl")]
        assert start<=stamp(limits[0])
        release=read(trial/"released.json")
        frames=read(trial/"frame-inventory.json")
        assert frames["guard"]==release["guard"]==guard["run_id"]
        assert release["inventory_sha256"]==sha(trial/"frame-inventory.json")
        previous=stamp(release["release_completed_utc"])
        assert previous>=stamp(guard["ts_end"])
        for role in ("prove","check"):
            outer=sorted((p for p in phases(native/(role+".phases.tsv")) if p.label=="request "+role),key=lambda r:r.a)
            assert len(outer)==10
            assert [p.b-p.a for p in outer[1:]]==row["sides"][role]["native_request_wall_s"]
            assert [p.d-p.c for p in outer[1:]]==row["sides"][role]["process_core_s"]
            assert [e["wall_s"] for e in read(native/(role+".json"))[1:]]==row["sides"][role]["caller_wall_s"]
        accepted=[]
        for i,r in enumerate(frames["requests"]):
            q=native/f"pass-{i}"
            assert i==r["index"] and r["statement_sha256"]==sha(q/"public/receipt/statement/statement.json")
            assert r["statement_sha256"]==row["verified_statements"][i]
            proof=events(q/"prove.log");verified=events(q/"verify.log")
            p,=[v for v in proof if v["event"]=="proved"]
            c,=[v for v in verified if v["event"]=="classified"]
            owner,=[v for v in verified if v["event"]=="content-checked"]
            chunk,=[v for v in verified if v["event"]=="chunk-verified"]
            assert p["verdict"]==c["verdict"]==chunk["verdict"]==owner["verdict"]=="not-flagged"
            assert p["whole_run_floor_bits"]==c["whole_run_floor_bits"]==r["floor_bits"]>=97
            assert c["published_by"]=="this verifier" and owner["range"]==chunk["range"]==[0,52]
            segments=sorted((v for v in proof if v["event"]=="segment"),key=lambda v:v["index"])
            assert [v["index"] for v in segments]==list(range(28))
            assert [v["bytes"] for v in segments]==[f["size"] for f in r["frames"]]
            assert p["receipt_bytes"]==row["receipt_bytes"][i]==sum(f["size"] for f in r["frames"])
            assert [f["name"] for f in r["frames"]]==[f"segment-{j:03}.bin" for j in range(28)]
            assert all(len(bytes.fromhex(f["sha256"]))==32 for f in r["frames"])
            assert not list((q/"public/receipt").glob("segment-*.bin"))
            ordered="".join(f["sha256"] for f in r["frames"]).encode()
            ident=hashlib.sha256(ordered).hexdigest()
            assert ident not in inventories;inventories.add(ident)
            accepted.append(dict(index=i,statement_sha256=r["statement_sha256"],floor_bits=r["floor_bits"],ordered_frames_sha256=ident,
                                 frames=[{k:f[k] for k in ("name","size","sha256")} for f in r["frames"]]))
        records.append(dict(order=row["order"],setting=row["setting"],guard=guard["run_id"],guard_end=guard["ts_end"],
                            wrapper_directory_created=start.isoformat(),first_admission_sample=limits[0],
                            release_completed=previous.isoformat(),receipts=accepted,rss_gib=guard["peak_rss_gib"],gpu_gib=row["peak_gpu_gib"]))
    assert len(inventories)==60
    return dict(verified=60,frames=1680,min_floor_bits=min(x["floor_bits"] for r in records for x in r["receipts"]),
                max_rss_gib=max(r["rss_gib"] for r in records),max_gpu_gib=max(r["gpu_gib"] for r in records),windows=records)
if __name__=="__main__":
    root=Path(sys.argv[1]).resolve(strict=True);save(Path(sys.argv[2]),audit(root))
