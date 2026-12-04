"""Archive per-frame digests after a window has ended, with optional release of its scratch payloads."""
from datetime import datetime,timezone
import hashlib
import json
from pathlib import Path

def read(p):
    return json.loads(p.read_bytes())
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def verify_record(trial,window):
    guard=read(trial/"guard.json")
    assert guard["exit"]==0 and guard["run_id"]==window["admission"]["guard"]["run_id"]
    assert trial.name==window["trial"] and trial.name.startswith("t5-w16-layout-")
    assert trial.resolve(strict=True)==trial and window["verified"]==10 and window["frames"]==280
    output=trial/"frame-inventory.json"
    mode=trial/"instrumented"
    if output.is_file():
        inventory=read(output)
        assert inventory["guard"]==guard["run_id"] and len(inventory["requests"])==10
        return inventory
    rows=[]
    for i in range(10):
        receipt=mode/f"pass-{i}"/"public/receipt"
        status=receipt/"statement/statement.json"
        assert sha(status)==window["verified_statements"][i]
        s=read(status)
        assert s["whole_run_floor_bits"]>=97 and s["content_length_n"]==52 and s["T"]==128 and s["verdict"]=="not-flagged"
        files=sorted(receipt.glob("segment-*.bin"))
        assert len(files)==28 and [f.name for f in files]==[f"segment-{j:03}.bin" for j in range(28)]
        items=[]
        for f in files:
            assert f.resolve(strict=True)==f and f.is_file()
            st=f.stat()
            items.append(dict(name=f.name,size=st.st_size,ino=st.st_ino,mtime_ns=st.st_mtime_ns,sha256=sha(f)))
        assert sum(v["size"] for v in items)==window["receipt_bytes"][i]
        rows.append(dict(index=i,statement_sha256=window["verified_statements"][i],floor_bits=s["whole_run_floor_bits"],frames=items))
    data=dict(guard=guard["run_id"],verified=10,requests=rows)
    temp=output.with_suffix(".tmp")
    temp.write_text(json.dumps(data,indent=2)+"\n")
    temp.replace(output)
    assert read(output)==data
    return data
def archive(trial,window,release=False):
    data=verify_record(trial,window)
    if release:
        released=trial/"released.json"
        if released.is_file():
            prior=read(released)
            assert prior["guard"]==data["guard"] and prior["inventory_sha256"]==sha(trial/"frame-inventory.json")
            assert not any((trial/"instrumented").glob("pass-*/public/receipt/segment-*.bin"))
            return data
        for r in data["requests"]:
            d=trial/"instrumented"/f'pass-{r["index"]}'/"public/receipt"
            assert sha(d/"statement/statement.json")==r["statement_sha256"]
            for j,v in enumerate(r["frames"]):
                assert v["name"]==f"segment-{j:03}.bin"
                f=d/v["name"]
                if not f.exists():continue
                assert f.resolve(strict=True)==f
                stat=f.stat()
                assert (stat.st_size,stat.st_ino,stat.st_mtime_ns)==(v["size"],v["ino"],v["mtime_ns"])
                f.unlink()
        assert not any((trial/"instrumented").glob("pass-*/public/receipt/segment-*.bin"))
        temp=released.with_suffix(".tmp")
        temp.write_text(json.dumps(dict(guard=data["guard"],frames=280,inventory_sha256=sha(trial/"frame-inventory.json"),
                                        release_completed_utc=datetime.now(timezone.utc).isoformat()),indent=2)+"\n")
        temp.replace(released)
    return data
