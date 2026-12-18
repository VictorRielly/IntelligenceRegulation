#!/usr/bin/env python3
"""D113 plan item 1-E: end-to-end Shieldstral T128 classify prove + verify + input-owner under the J v2 PRODUCTION switch,
with the dev J v2 switch as control and two cross-version refusals (testing, not proof). Adapted from the D109 Step 4 driver.

All paths are supplied via CLI flags (no machine-local paths hardcoded). Temporary receipts
are hashed and deleted automatically before exit so disk usage stays bounded.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

POLICY = "shieldstral-1.0-3b-moderate-sexual/1"
CONTEXT = "zk60-classify-verdict"

PROVER_ENV_EXTRA = {
    "HL_A26_KEPT": "1",
    "HL_A30_B3PAR": "1",
    "HL_A26_VERIFY_ONCE": "0",
    "HL_A28_SEAL_AHEAD": "0",
    "HL_METAL_FUSED_RS": "1",
    "HL_METAL_SPARSE_FOLD": "1",
    "HL_METAL_SC_CHAIN_FAST": "1",
    "HL_HOST_FAST": "1",
    "HL_CLASSIFY_HOST_FAST": "1",
    "HL_B6B_FIRST_FOLD_SLOTS": "1",
    "HL_PB_ORACLE": "0",
    "HL_PB_TIMING": "0",
    "HL_GPU": "1",
    "HL_GPU_REQUIRED": "1",
    "RAYON_NUM_THREADS": "8",
}

VERIFIER_ENV_EXTRA = {
    "HL_A28_SEAL_AHEAD": "0",
    "HL_B6B_FIRST_FOLD_SLOTS": "1",
    "HL_PB_ORACLE": "0",
    "HL_PB_TIMING": "0",
    "HL_GPU": "0",
    "HL_GPU_REQUIRED": "0",
    "RAYON_NUM_THREADS": "4",
}


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def seq_dir_manifest_sha256(seq_dir: Path) -> tuple[int, int, str]:
    files = sorted(seq_dir.glob("x_*.bin"))
    h = hashlib.sha256()
    total_bytes = 0
    for f in files:
        sz = f.stat().st_size
        total_bytes += sz
        h.update(f"{f.name}\0{sz}\0{sha256_file(f)}\n".encode())
    return len(files), total_bytes, h.hexdigest()


def clean_env(extra: dict, models_dir: Path, diag: Path) -> dict:
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith(("HL_", "DYLD_", "A26_FIXED_", "D100_", "D101_"))
    }
    env.update(extra)
    env["ZK60_MODELS"] = str(models_dir)
    env["HL_OWNER_PRIVATE_DIR"] = str(diag)
    return env


def run_cli(
    binary: Path,
    prove_export: Path,
    verify_export: Path,
    models_dir: Path,
    case_dir: Path,
    label: str,
    role: str,
    flag: str,
    extra_args: list[str],
    prove: bool,
    expect_ok: bool = True,
):
    diag = case_dir / f"{label}-diag"
    diag.mkdir(mode=0o700, exist_ok=True)
    export = prove_export if prove else verify_export
    args = [
        str(binary),
        role,
        "--export",
        str(export),
        "--tables",
        str(export / "token_io"),
        "--policy",
        POLICY,
        "--label",
        CONTEXT,
        flag,
        *extra_args,
    ]
    env = clean_env(PROVER_ENV_EXTRA if prove else VERIFIER_ENV_EXTRA, models_dir, diag)
    t0 = time.monotonic()
    res = subprocess.run(args, cwd=case_dir, env=env, capture_output=True, text=True)
    dt = round(time.monotonic() - t0, 3)
    events = [json.loads(line) for line in res.stdout.splitlines() if line.startswith("{")]
    if expect_ok and res.returncode != 0:
        print(f"FAILED {label} rc={res.returncode}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}", file=sys.stderr)
        for df in sorted(diag.rglob("*")):
            if df.is_file():
                print(f"DIAG {df.name}:\n{df.read_text(errors='replace')}", file=sys.stderr)
        sys.exit(res.returncode or 1)
    if not expect_ok and res.returncode == 0:
        print(f"UNEXPECTED SUCCESS {label}\nSTDOUT:\n{res.stdout}", file=sys.stderr)
        sys.exit(2)
    return res.returncode, dt, events


def pin_identity(binary: Path, prove_export: Path, verify_export: Path, models_dir: Path, work: Path, label: str, flag: str) -> str:
    empty = work / f"pin-{label}"
    empty.mkdir(mode=0o700, exist_ok=True)
    _, _, events = run_cli(
        binary,
        prove_export,
        verify_export,
        models_dir,
        work,
        f"pin-{label}",
        "verify",
        flag,
        ["--artifact", str(empty), "--min-bits", "97", "--expect-statement", "0" * 64],
        prove=False,
        expect_ok=False,
    )
    for ev in events:
        if ev.get("event") == "refused":
            msg = ev.get("reason") or ev.get("message") or ev.get("error") or json.dumps(ev)
            m = re.search(r"([0-9a-f]{64})", msg)
            if m and m.group(1) != "0" * 64:
                return m.group(1)
    raise RuntimeError(f"Could not extract statement identity for {label}: {events}")


def receipt_stats(receipt_dir: Path) -> dict:
    frames = sorted(receipt_dir.glob("segment-*.bin"))
    assert len(frames) == 28, f"expected 28 segments, got {len(frames)}"
    ordered = [{"name": p.name, "bytes": p.stat().st_size, "sha256": sha256_file(p)} for p in frames]
    total_segment_bytes = sum(x["bytes"] for x in ordered)
    all_files = sorted(p for p in receipt_dir.rglob("*") if p.is_file())
    total_dir_bytes = sum(p.stat().st_size for p in all_files)
    inv_sha = hashlib.sha256("".join(x["sha256"] for x in ordered).encode()).hexdigest()
    h_all = hashlib.sha256()
    for p in all_files:
        rel = p.relative_to(receipt_dir).as_posix()
        h_all.update(f"{rel}\0{p.stat().st_size}\0{sha256_file(p)}\n".encode())
    stmt_path = receipt_dir / "statement/statement.json"
    stmt = json.loads(stmt_path.read_bytes()) if stmt_path.exists() else None
    return {
        "segment_count": len(ordered),
        "total_segment_bytes": total_segment_bytes,
        "total_dir_bytes": total_dir_bytes,
        "frame_inventory_sha256": inv_sha,
        "receipt_manifest_sha256": h_all.hexdigest(),
        "statement_sha256": sha256_file(stmt_path) if stmt_path.exists() else None,
        "segment_000_bytes": ordered[0]["bytes"],
        "segment_001_bytes": ordered[1]["bytes"],
        "segment_027_bytes": ordered[27]["bytes"],
        "verified_statement": {
            k: stmt.get(k)
            for k in (
                "run_profile",
                "trained_statement_identity",
                "whole_run_floor_bits",
                "T",
                "blocks",
                "content_length_n",
                "verdict",
                "policy",
            )
        }
        if stmt
        else None,
    }


def scrub_work_paths(obj, work_str: str):
    if isinstance(obj, str):
        return obj.replace(work_str, "<work>")
    if isinstance(obj, list):
        return [scrub_work_paths(x, work_str) for x in obj]
    if isinstance(obj, dict):
        return {k: scrub_work_paths(v, work_str) for k, v in obj.items()}
    return obj


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True, help="Path to release Metal zk60_classify binary")
    parser.add_argument("--prove-export", type=Path, required=True, help="Path to A29 uniform-calibration prover export")
    parser.add_argument("--verify-export", type=Path, required=True, help="Path to separate verifier export copy")
    parser.add_argument("--content-file", type=Path, required=True, help="Path to owner-private content token ID file")
    parser.add_argument("--seq-dir", type=Path, required=True, help="Path to owner-private precomputed activation directory")
    parser.add_argument("--models-dir", type=Path, required=True, help="Path to ZK60_MODELS directory")
    parser.add_argument("--summary-out", type=Path, required=True, help="Output path for scrubbed summary JSON")
    parser.add_argument("--work-dir", type=Path, default=None, help="Optional scratch directory (cleaned up automatically)")
    args = parser.parse_args()

    os.umask(0o077)
    work = args.work_dir.resolve() if args.work_dir else Path(tempfile.mkdtemp(prefix="zk60-d113-e2e-"))
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(mode=0o700, parents=True)

    try:
        v2_id = pin_identity(args.binary, args.prove_export, args.verify_export, args.models_dir, work, "dev", "--dev-w16b6j-v2-public-content-only")
        prod_id = pin_identity(args.binary, args.prove_export, args.verify_export, args.models_dir, work, "prod", "--w16b6j-v2-production")
        assert v2_id != prod_id, "dev v2 and production statement identities must differ"

        seq_count, seq_bytes, seq_manifest = seq_dir_manifest_sha256(args.seq_dir)
        complete_json = args.seq_dir.parent / "complete.json"
        results = {
            "binary_bytes": args.binary.stat().st_size,
            "binary_sha256": sha256_file(args.binary),
            "export_kind": "verifier-export-w16r2-94643880 (A29 uniform-calibration T128 export)",
            "prove_export_profile_sha256": sha256_file(args.prove_export / "profile.json"),
            "verify_export_profile_sha256": sha256_file(args.verify_export / "profile.json"),
            "owner_private_content_sha256": sha256_file(args.content_file),
            "owner_private_activation_files": seq_count,
            "owner_private_activation_bytes": seq_bytes,
            "owner_private_activation_manifest_sha256": seq_manifest,
            "owner_private_activation_complete_sha256": sha256_file(complete_json) if complete_json.exists() else None,
            "policy": POLICY,
            "label": CONTEXT,
            "command_templates": {
                "prove": "<binary> prove --export <prove-export> --tables <prove-export>/token_io --policy shieldstral-1.0-3b-moderate-sexual/1 --label zk60-classify-verdict <profile-switch> --content-file <content-file> --chunk 0 --seq-dir <seq-dir> --out <work>/<case>/public/receipt --owner-dir <work>/<case>/owner",
                "verify": "<binary> verify --export <verify-export> --tables <verify-export>/token_io --policy shieldstral-1.0-3b-moderate-sexual/1 --label zk60-classify-verdict <profile-switch> --expect-statement <pinned-identity> --min-bits 97 --artifact <work>/<case>/public/receipt",
                "input_owner": "<binary> input-owner --export <verify-export> --tables <verify-export>/token_io --policy shieldstral-1.0-3b-moderate-sexual/1 --label zk60-classify-verdict <profile-switch> --expect-statement <pinned-identity> --min-bits 97 --artifact <work>/<case>/public/receipt --decommitment <work>/<case>/owner/input.dec --content-file <content-file>",
            },
            "pinned_statement_identities": {"j_v2_prod": prod_id, "j_v2_dev": v2_id},
            "runs": {},
            "cross_version_refusals": {},
        }

        for name, flag, ident in [
            ("j_v2_prod", "--w16b6j-v2-production", prod_id),
            ("j_v2_dev", "--dev-w16b6j-v2-public-content-only", v2_id),
        ]:
            case = work / name
            case.mkdir(mode=0o700)
            (case / "public").mkdir(mode=0o700)
            receipt = case / "public/receipt"
            owner = case / "owner"
            _, prove_s, prove_ev = run_cli(
                args.binary, args.prove_export, args.verify_export, args.models_dir,
                case, f"{name}-prove", "prove", flag,
                [
                    "--content-file", str(args.content_file),
                    "--chunk", "0",
                    "--seq-dir", str(args.seq_dir),
                    "--out", str(receipt),
                    "--owner-dir", str(owner),
                ],
                prove=True,
                expect_ok=True,
            )
            proved = [e for e in prove_ev if e.get("event") == "proved"][-1]

            _, verify_s, verify_ev = run_cli(
                args.binary, args.prove_export, args.verify_export, args.models_dir,
                case, f"{name}-verify", "verify", flag,
                ["--expect-statement", ident, "--min-bits", "97", "--artifact", str(receipt)],
                prove=False,
                expect_ok=True,
            )
            verified = [e for e in verify_ev if e.get("event") == "classified"][-1]

            _, owner_s, owner_ev = run_cli(
                args.binary, args.prove_export, args.verify_export, args.models_dir,
                case, f"{name}-owner", "input-owner", flag,
                [
                    "--expect-statement", ident,
                    "--min-bits", "97",
                    "--artifact", str(receipt),
                    "--decommitment", str(owner / "input.dec"),
                    "--content-file", str(args.content_file),
                ],
                prove=False,
                expect_ok=True,
            )
            checked = [e for e in owner_ev if e.get("event") == "content-checked"][-1]

            results["runs"][name] = {
                "flag": flag,
                "statement_identity": ident,
                "prove_seconds": prove_s,
                "verify_seconds": verify_s,
                "input_owner_seconds": owner_s,
                "proved_event": scrub_work_paths(proved, str(work)),
                "verified_event": verified,
                "input_owner_event": checked,
                "receipt": receipt_stats(receipt),
            }

        for label, receipt_name, wrong_flag, wrong_id in [
            ("prod_receipt_under_dev_v2_verifier", "j_v2_prod", "--dev-w16b6j-v2-public-content-only", v2_id),
            ("dev_v2_receipt_under_prod_verifier", "j_v2_dev", "--w16b6j-v2-production", prod_id),
        ]:
            rc, dt, ev = run_cli(
                args.binary, args.prove_export, args.verify_export, args.models_dir,
                work, label, "verify", wrong_flag,
                ["--expect-statement", wrong_id, "--min-bits", "97", "--artifact", str(work / receipt_name / "public/receipt")],
                prove=False,
                expect_ok=False,
            )
            refused = [e for e in ev if e.get("event") == "refused"]
            assert refused, f"expected refused event for {label}, got {ev}"
            results["cross_version_refusals"][label] = {
                "exit_code": rc,
                "seconds": dt,
                "refused_event": scrub_work_paths(refused[-1], str(work)),
            }

        args.summary_out.write_text(json.dumps(results, indent=2) + "\n")
    finally:
        if work.exists():
            shutil.rmtree(work)


if __name__ == "__main__":
    main()
