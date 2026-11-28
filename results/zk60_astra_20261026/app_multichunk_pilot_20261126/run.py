"""Publish a four-receipt public fixture, download its archive and replay from that copy."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from urllib.request import build_opener, ProxyHandler

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PRIOR = HERE.parent / "app_composed_native_20261122"
sys.path.insert(0, str(PRIOR))
from qualify import APP, clean_guard, configure, loopback, quiet, save, sha

FIXTURE = ROOT / "results/zk60_a24_app_20261107/posts/long.json"
FIXTURE_SHA = "1069cbe0e5479fc4aa9a9e1cf676b1240f077aebc56ee0c25c535e608a3f01d1"
OUT = HERE / "native"


def fixture():
    assert sha(FIXTURE) == FIXTURE_SHA
    sentences = json.loads(FIXTURE.read_bytes())[0].split(". ")
    return ". ".join(sentences[1:3]) + "."


def check_inputs(public):
    from proven_media import provers, w16r2_runtime as w16
    from proven_media.fast_runtime_selection import runtime_for
    from proven_media.w16r2_public_verifier import GUARD_SHA
    from tools import fast_service, verify_publication
    import httpx, numpy, uvicorn, cryptography
    runtime = runtime_for()
    assert sha(ROOT / "scripts/zk60_resource_guard.py") == GUARD_SHA
    assert sha(runtime.BINARY) == runtime.BINARY_SHA and sha(w16.PROVER_BINARY) == runtime.PROVER_BINARY_SHA
    assert runtime.EXPORT.is_dir() and w16.baseline.NATIVE_MODELS.is_dir()
    assert runtime.VERIFIER_EXPORT.parent == public
    encoder = provers.make_prover()
    for template in runtime.templates():
        runtime.validate(runtime.deployment(template))
    binding = runtime.service_binding()
    assert binding["mode"] == "resident" and binding["public_content_only"] and not binding["production"]
    n = encoder.content_length(fixture())
    plan = encoder.plan_text(fixture())
    assert 50 <= n <= 55
    assert [(c["category"],c["category_chunk_index"]) for c in plan] == [
        ("sexual",0),("violence",0),("hate",0),("hate",1)]
    return runtime, {"fixture_sha256":FIXTURE_SHA, "text_sha256":hashlib.sha256(fixture().encode()).hexdigest(),
                     "content_tokens":n, "plan":[[c["category"],c["start"],c["end"]] for c in plan],
                     "profile_sha256":runtime.PROFILE_SHA, "prover_sha256":runtime.PROVER_BINARY_SHA,
                     "verifier_sha256":runtime.BINARY_SHA}


class ArchiveStream:
    def __init__(self, stream):
        self.stream = stream
        self.size = 0
        self.digest = hashlib.sha256()

    def read(self, size):
        data = self.stream.read(size)
        self.size += len(data)
        self.digest.update(data)
        return data


def extract_store(response, destination, pid):
    names = set()
    prefix = f"proven-media-{pid}/"
    counted = ArchiveStream(response)
    with tarfile.open(fileobj=counted, mode="r|") as archive:
        for member in archive:
            if (not member.isfile() or not member.name.startswith(prefix) or
                    any(p in ("", ".", "..") for p in member.name.split("/")) or member.name in names):
                raise ValueError("Unexpected guest archive member")
            names.add(member.name)
            target = destination / member.name
            target.parent.mkdir(parents=True, exist_ok=True)
            with archive.extractfile(member) as source, target.open("xb") as out:
                shutil.copyfileobj(source, out, 1 << 20)
            assert target.stat().st_size == member.size
    while counted.read(1 << 20):
        pass
    return len(names), counted.size, counted.digest.hexdigest()


def publish(public, private):
    import httpx
    from proven_media import app, fast_service, manifest
    from proven_media.fast_runtime_selection import runtime_for
    runtime = runtime_for()
    child = None

    def launch(command):
        nonlocal child
        assert child is None
        assert command[-6:] == [str(APP/"tools/fast_service.py"),"--prover-mode",runtime.KIND,
                                "--writer-mode","resident",str(runtime.service_dir())]
        argv = list(command)
        argv[argv.index("--max-secs")+1] = "900"
        i = argv.index("--")
        argv[i:i] = ["--result-json",str(OUT/"service.guard.json")]
        with (private/"controller.log").open("xb") as log:
            child = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT)
        return child.pid

    with loopback(app.app) as url, httpx.Client(base_url=url,trust_env=False,timeout=120) as author, \
            httpx.Client(base_url=url,trust_env=False,timeout=120) as guest:
        try:
            key = guest.get("/api/publisher-key").raise_for_status().json()["public_key"]
            assert not guest.get("/api/session").raise_for_status().json()["author"]
            app.S.prover.launcher = launch
            access = app.S.auth.provision("multichunk")
            identity = author.post("/api/session",json={"access_key":access}).raise_for_status().json()
            author.headers["X-PM-CSRF"] = identity["csrf"]
            assert not identity["operator"]
            preview = author.post("/api/tokenize",json={"text":fixture()}).raise_for_status().json()
            assert preview["fits"] and preview["proofs"] == 4
            started = time.monotonic()
            submitted = author.post("/api/posts",data={"kind":"text","author":"multichunk","text":fixture()}).raise_for_status().json()
            pid = submitted["post_id"]
            assert submitted["proofs"] == 4
            while time.monotonic()-started < 4600:
                post = app.S.store.post(pid)
                if post["status"] in ("published","failed"):
                    break
                assert child is None or child.poll() is None, "The guarded service exited before publication"
                time.sleep(1)
            assert post["status"] == "published", post["status"]
            published_seconds = time.monotonic()-started
            rows = app.S.store.q("SELECT * FROM jobs WHERE post_id=? AND kind='prove'",(pid,))
            assert len(rows)==4 and all(r["status"]=="done" for r in rows)
            for row in rows:
                assert all((Path(row["job_dir"])/"logs"/(name+".exit")).read_text().strip()=="0" for name in ("verify","inowner"))
            signed = guest.get(f"/api/posts/{pid}/manifest.json").raise_for_status().json()
            assert manifest.verify_signature(signed,key)["accepted"] and len(signed["entries"])==4
            assert sorted((e["category"],e["category_chunk_index"]) for e in signed["entries"]) == [
                ("hate",0),("hate",1),("sexual",0),("violence",0)]
            assert all(e["proof_status"]=="accepted" and e["verdict_bound_by_proof"] for e in signed["entries"])
            # Release the resident service before streaming the store or requesting standalone checks.
            app.S.worker.stop()
            app.S.worker.join(timeout=30)
            assert not app.S.worker.is_alive()
            assert child is not None
            fast_service.stop(runtime.service_dir())
            child.wait(timeout=180)
            clean_guard(json.loads((OUT/"service.guard.json").read_bytes()))
            assert child.returncode==0
            # A batch is normally closed by the queue worker. Close this isolated local batch
            # through the operator's publisher API if the worker stopped before the next tick.
            app.S.publisher.tick(force=True)
            checked = guest.post(f"/api/posts/{pid}/verify-manifest").raise_for_status().json()
            assert checked["accepted"] and not checked["pending_anchor"]
            assert checked["signed_post_coverage"]["accepted_chunks"]==4
            assert checked["signed_post_coverage"]["content_tokens"]==preview["count"]
            route = f"/api/posts/{pid}/verification-store.tar"
            head = guest.head(route).raise_for_status()
            saved = public.parent / "received"
            saved.mkdir()
            with build_opener(ProxyHandler({})).open(url+route,timeout=180) as response:
                assert head.headers["etag"] == response.headers["ETag"]
                assert response.headers["Content-Length"] == head.headers["content-length"]
                members, transfer_bytes, transfer_digest = extract_store(response,saved,pid)
                assert transfer_bytes == int(head.headers["content-length"])
            received = saved/f"proven-media-{pid}"
            assert json.loads((received/f"{pid}.manifest.json").read_bytes())==signed
            save(OUT/"manifest.json",signed)
            segs = []
            for entry in signed["entries"]:
                raw = app.S.publisher.get_bytes(entry["bundle"]["manifest_sha256"])
                assert hashlib.sha256(raw).hexdigest()==entry["bundle"]["manifest_sha256"]
                inv = json.loads(raw)
                assert inv["statement_sha256"]==entry["statement_sha256"]
                (OUT/f"c{entry['chunk']}.{entry['category']}.publication.json").write_bytes(raw)
                segs.extend(inv["segments"])
            distinct = {s["sha256"]:s["bytes"] for s in segs}
            return {"public_scratch":str(public.parent),"post_id":pid,"publisher_key":key,"content_tokens":preview["count"],
                    "cold_submit_to_publish_seconds":round(published_seconds,3),
                    "archive_bytes":transfer_bytes,"archive_sha256":transfer_digest,"archive_etag":head.headers["etag"],
                    "members":members,"segment_references":len(segs),"unique_segments":len(distinct),
                    "logical_segment_bytes":sum(s["bytes"] for s in segs),"distinct_segment_bytes":sum(distinct.values()),
                    "author_input_bindings":len(rows),"coverage":checked["signed_post_coverage"]}
        finally:
            if child is not None and child.poll() is None:
                app.S.worker.stop()
                app.S.worker.join(timeout=30)
                fast_service.stop(runtime.service_dir())
                child.wait(timeout=180)


def replay(facts):
    from proven_media import manifest
    from proven_media.publisher import make_publisher
    from tools.verify_manifest import verify_proofs
    public = Path(facts["public_scratch"])
    pid = facts["post_id"]
    received = public/"received"/f"proven-media-{pid}"
    store = received/"public-store"
    signed = json.loads((received/f"{pid}.manifest.json").read_bytes())
    pub = make_publisher(store,mode="local",read_only=True)
    report = manifest.verify_manifest(signed,pub,expected_public_key=facts["publisher_key"],rehash_segments=True)
    assert report["accepted"] and not report["pending_anchor"]
    export_name = "verifier-export-w16r2-94643880"
    if not (store/export_name).exists():
        (public/"operator"/export_name).rename(store/export_name)
    assert not (store/export_name).is_symlink()
    env = dict(os.environ,PM_PROVER="stub",PM_PRIVATE_DIR=str(public/"unused-private"),PM_PUBLIC_DIR=str(public/"unused-public"))
    env.pop("PM_W16R2_VERIFIER_KIT",None)

    def native(publisher, publication, post_id):
        i, category, digest = publication["chunk"], publication["category"], publication["statement_sha256"]
        saved = OUT/f"c{i}.{category}.native.json"
        if saved.exists():
            proof=json.loads(saved.read_bytes())
            assert proof["ok"] and proof["statement_sha256"]==digest
            clean_guard(proof["guard"])
            return proof
        time.sleep(10)
        quiet()
        cmd=[sys.executable,"-IB",str(APP/"tools/verify_publication.py"),"--post-id",post_id,
             "--category",category,"--chunk",str(i),"--public-dir",str(store),"--run-verifier"]
        completed = subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=4800)
        result = json.loads(completed.stdout)
        assert completed.returncode==0 and result["accepted"], (i,category,result.get("reasons"))
        proof=result["proof_verifier"]
        assert proof["ok"] and proof["statement_sha256"]==digest and proof["content_tokens"]==facts["content_tokens"]
        clean_guard(proof["guard"])
        save(saved,proof)
        return proof

    verify_proofs(signed,pub,report,native)
    assert report["accepted"] and report["checks"]["complete_post_proof_replay"] and report["signed_post_coverage"]==facts["coverage"]
    assert len(report["proof_verifier_runs"])==4
    return {"passed":True,"validated_statement_digests":sorted(report["proof_verifier_runs"]),
            "lowest_verifier_floor_bits":min(x["verified"]["whole_run_floor_bits"] for x in report["proof_verifier_runs"].values())}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action",choices=("preflight","launch","run","resume"))
    parser.add_argument("source_sha256", nargs="?")
    args=parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions are required")
    os.umask(0o077)
    os.environ["PM_GUARD_WAIT_SECS"]="3600"
    if args.action!="preflight" and args.source_sha256!=sha(Path(__file__)):
        raise ValueError("The run needs the approved controller SHA-256.")
    if args.action=="launch":
        if OUT.exists():
            raise FileExistsError("A four-receipt pilot already exists; inspect it before resuming.")
        with (HERE/"native-controller.log").open("xb") as log:
            child=subprocess.Popen([sys.executable,"-IB",str(Path(__file__).resolve()),"run",args.source_sha256],
                                   stdin=subprocess.DEVNULL,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
        print(f"Detached four-receipt pilot, PID {child.pid}",flush=True)
        raise SystemExit(child.wait())
    if args.action=="preflight":
        source=json.loads((PRIOR/"qualification-20261125T070919.014403Z/RESULT.json").read_bytes())
        public=Path(source["public_scratch"])
        with tempfile.TemporaryDirectory() as d:
            configure(Path(d),public)
            _,inputs=check_inputs(public)
        print(json.dumps(inputs,indent=2))
        return
    if args.action=="run":
        OUT.mkdir()
        quiet()
        workspace=Path(tempfile.mkdtemp(prefix="astra-multichunk-",dir=Path.home()/"zk60-artifacts")).resolve()
        public=workspace/"operator"
        public.mkdir()
        save(OUT/"status.json",{"stage":"publishing", "public_scratch":str(workspace)})
        with tempfile.TemporaryDirectory(prefix="astra-multichunk-",dir=Path.home()/"zk60-owner-private") as private:
            configure(Path(private),public)
            _,inputs=check_inputs(public)
            save(OUT/"inputs.json",inputs)
            facts=publish(public,Path(private))
            save(OUT/"download.json",facts)
    else:
        facts=json.loads((OUT/"download.json").read_bytes())
        configure(Path(facts["public_scratch"])/"unused-private",Path(facts["public_scratch"]))
    if (OUT/"RESULT.json").exists():
        raise FileExistsError("This pilot already has a final result")
    save(OUT/"status.json",{"stage":"replaying", "public_scratch":facts["public_scratch"]})
    result=replay(facts)
    save(OUT/"RESULT.json",{**facts,**result})
    save(OUT/"status.json",{"stage":"complete","public_scratch":facts["public_scratch"]})
    # Keep the independently downloaded store and its verifier export for subsequent
    # checks. Only the publisher's scratch created by this run has become redundant.
    workspace=Path(facts["public_scratch"])
    if workspace.parent == Path.home()/"zk60-artifacts" and workspace.name.startswith("astra-multichunk-"):
        shutil.rmtree(workspace/"operator")
    print(OUT/"RESULT.json",flush=True)


if __name__=="__main__":
    try:
        main()
    except Exception as exc:
        if len(sys.argv)>1 and sys.argv[1] in ("run","resume") and OUT.is_dir():
            save(OUT/"failure.json",{"action":sys.argv[1],"error":type(exc).__name__,"message":str(exc)})
        raise
