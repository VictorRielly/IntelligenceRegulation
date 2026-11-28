"""Rebuild the guest's tar digest and compare the signed inventories with the independent checker logs."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PILOT = HERE / "native"
ROOT = HERE.parents[2]
PRIOR = HERE.parent / "app_composed_native_20261122"
sys.path[:0] = [str(ROOT / "apps/proven-media"), str(PRIOR), str(HERE.parent / "app_guest_trusted_key_20261128")]

from check_reader import ARCHIVE, EXPECTED_SHA, unpack
from proven_media import public_store_download
from proven_media.publisher import LocalChainPublisher
from qualify_download_resume import TarDigest
from qualify import clean_guard


def read(path):
    return json.loads(path.read_bytes())


def released_reader(received, pid, public_key):
    raw = ARCHIVE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == EXPECTED_SHA
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        unpack(raw, root)
        absent = root / "absent"
        env = dict(os.environ, PM_REPO_ROOT=str(root), PM_PRIVATE_DIR=str(absent), PM_PUBLIC_DIR=str(absent))
        checkout = root / "apps/proven-media"
        command = [sys.executable, "-IB", str(checkout / "tools/verify_manifest.py"),
                   str(received / f"{pid}.manifest.json"), "--public-key", public_key,
                   "--public-dir", str(received / "public-store"), "--rehash"]
        report = json.loads(subprocess.check_output(command, cwd=checkout, env=env, timeout=300))
        assert report["accepted"] and all(report["checks"].values()) and not absent.exists()
        return report


def audit():
    result = read(PILOT / "RESULT.json")
    plan = read(PILOT / "inputs.json")
    expected = read(HERE.parent / "app_multichunk_pilot_20261126/PREFLIGHT.json")
    controller_sha = expected.pop("controller_sha256")
    assert plan == expected and hashlib.sha256((HERE / "run.py").read_bytes()).hexdigest() == controller_sha
    assert result["passed"] and result["content_tokens"] == plan["content_tokens"]
    service = read(PILOT / "service.guard.json")
    clean_guard(service)
    assert (service["class"], service["need_gib"], service["cap_gib"]) == ("gpu", 196, 220)
    pid = result["post_id"]
    received = Path(result["public_scratch"]) / "received" / f"proven-media-{pid}"
    signed = read(received / f"{pid}.manifest.json")
    assert signed == read(PILOT / "manifest.json")
    store = LocalChainPublisher(received / "public-store")
    report = released_reader(received, pid, result["publisher_key"])
    assert report["accepted"] and not report["pending_anchor"]
    coverage = report["signed_post_coverage"]
    assert coverage == result["coverage"] and coverage["accepted_chunks"] == coverage["planned_chunks"] == 4
    assert [[e["category"], *e["token_range"]] for e in sorted(signed["entries"], key=lambda e:e["chunk"])] == plan["plan"]

    segments = []
    distinct = {}
    checks = []
    for entry in sorted(signed["entries"], key=lambda e:e["chunk"]):
        index, category = entry["chunk"], entry["category"]
        inventory_hash = entry["bundle"]["manifest_sha256"]
        raw = store.get_bytes(inventory_hash)
        assert hashlib.sha256(raw).hexdigest() == inventory_hash
        assert raw == (PILOT / f"c{index}.{category}.publication.json").read_bytes()
        inventory = json.loads(raw)
        statement_hash = entry["statement_sha256"]
        statement_bytes = store.get_bytes(statement_hash)
        assert hashlib.sha256(statement_bytes).hexdigest() == statement_hash
        statement = json.loads(statement_bytes)
        assert (inventory["category"],inventory["chunk"],inventory["statement_sha256"]) == (category,index,statement_hash)
        native = read(PILOT / f"c{index}.{category}.native.json")
        guard, event = native["guard"], native["verified"]
        assert native["ok"] and native["exit"] == 0 and native["statement_sha256"] == statement_hash
        evidence = Path(native["evidence_dir"]).resolve(strict=True)
        assert evidence.parent == (received / "public-store/verify-from-store").resolve(strict=True)
        assert read(evidence / "verify.guard.json") == guard and (evidence / "verify.done").read_text().strip() == "0"
        events = [json.loads(line) for line in (evidence / "verify.log").read_text().splitlines()
                  if line.lstrip().startswith("{")]
        assert [row for row in events if row.get("event") == "classified"] == [event]
        clean_guard(guard)
        assert (guard["class"], guard["need_gib"], guard["cap_gib"]) == ("gpu", 12, 16)
        assert guard["cmd"][1] == "verify" and entry["verifier_id"] == plan["verifier_sha256"]
        assert native["content_tokens"] == coverage["content_tokens"] == statement["chunk"]["content_total"]
        assert statement["chunk"]["range"] == entry["token_range"] == inventory["token_range"]
        assert event["chunk"] == entry["category_chunk_index"] and event["policy"] == entry["policy_id"]
        assert event["verdict"] == ("flagged" if entry["verdict"]=="yes" else "not-flagged")
        assert event["input_token_endpoint_root"] == statement["input_token_endpoint_root"]
        assert event["whole_run_floor_bits"] >= 95
        assert len(inventory["segments"]) == 28
        for row in inventory["segments"]:
            digest, size = row["sha256"], row["bytes"]
            segments.append(size)
            assert distinct.setdefault(digest, size) == size
        checks.append({"policy":category, "policy_chunk":event["chunk"], "content_range":entry["token_range"],
                       "statement_sha256":statement_hash,"floor_bits":event["whole_run_floor_bits"],
                       "segment_bytes":sum(r["bytes"] for r in inventory["segments"]),
                       "guard_run":guard["run_id"], "peak_rss_gib":guard["peak_rss_gib"],
                       "guest_verifier_seconds":round(guard["child_wall_seconds"],3)})
    assert sorted(c["statement_sha256"] for c in checks) == result["validated_statement_digests"]
    assert len({c["guard_run"] for c in checks}) == len({c["statement_sha256"] for c in checks}) == 4
    assert len(checks) == result["author_input_bindings"]

    members = public_store_download.store_members(store, pid, signed)
    assert len(members) == result["members"]
    # Independently price and write USTAR from the extracted guest store. The app
    # emits two terminal blocks; Python additionally pads its final 10 KiB record.
    size = 1024 + sum(512 + (length + 511)//512*512 for _,_,length in members)
    target = TarDigest(size)
    with tarfile.open(fileobj=target, mode="w|", format=tarfile.USTAR_FORMAT) as tar:
        for name, payload, length in members:
            info = tarfile.TarInfo(name)
            info.size = length
            with (io.BytesIO(payload) if isinstance(payload,bytes) else payload.open("rb")) as stream:
                tar.addfile(info,stream)
    assert target.remaining == 0 and target.digest.hexdigest() == result["archive_sha256"]
    assert size == result["archive_bytes"]
    assert (len(segments),len(distinct),sum(segments),sum(distinct.values())) == (
        result["segment_references"],result["unique_segments"],result["logical_segment_bytes"],result["distinct_segment_bytes"])
    # The controller writes download.json immediately before dispatching replay
    # and RESULT.json after the whole-post check. Use the original local files.
    download_end_ns = (PILOT / "download.json").stat().st_mtime_ns
    replay_end_ns = (PILOT / "RESULT.json").stat().st_mtime_ns
    replay_elapsed = (replay_end_ns - download_end_ns) / 1e9
    assert replay_elapsed >= sum(c["guest_verifier_seconds"] for c in checks)
    return {"passed":True, "controller_sha256":controller_sha, "reader_source_sha256":EXPECTED_SHA,
            "publisher_public_key":result["publisher_key"],
            "signed_manifest_checks":len(report["checks"]), "publisher_guard_run":service["run_id"],
            "cold_submit_to_publish_seconds":result["cold_submit_to_publish_seconds"],
            "download_to_replay_result_seconds":round(replay_elapsed, 3),
            "content_tokens":coverage["content_tokens"],"checks":checks,"verified_labels":coverage["labels"],
            "total_segment_references":len(segments),"unique_segments":len(distinct),
            "distinct_segment_bytes":sum(distinct.values()),"archive_bytes":size,
            "archive_members":len(members),"archive_sha256":target.digest.hexdigest(),
            "metadata_and_tar_bytes":size-sum(distinct.values()),"fresh_author_input_checks":result["author_input_bindings"]}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(audit(),indent=2))
