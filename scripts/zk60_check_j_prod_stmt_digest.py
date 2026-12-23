#!/usr/bin/env python3
"""Check byte-for-byte agreement of Lean's `ProdShapeS.jDeployedStatementDigest`
against the exported Rust digests in `JDeployedConstsJ.lean` and
`results/zk60_claude_d113_prof_20261217/j_v2prod_config.json`, plus 3-way framing
parity against `joint_boundary.rs`.

Why this script exists: `decide +kernel` on `ZK60.Exec.blake3H` over the
2,361-byte framed input does not finish within 200 s, so byte agreement of
`jDeployedStatementDigest` with the exported Rust digests is checked outside
Lean's kernel via `lean --run`.

Build prerequisite and freshness check:
- Without `--olean-dir`: requires a prior `lake build ZK60Formal.Lib.SegmentRun.JPrivacy.ProdShapeS`
  inside `--formal`. Before invoking Lake, this script reads `formal/lake-manifest.json`
  and refuses unless every listed package directory already exists under `.lake/packages/`
  and `ProdShapeS.olean` exists under `.lake/build/lib/lean/`, so an unbuilt tree never
  triggers dependency downloads or directory writes. It then invokes
  `lake build --no-build ZK60Formal.Lib.SegmentRun.JPrivacy.ProdShapeS` in `--formal`,
  using Lake's content-hash build trace across `ProdShapeS` and all transitive imports
  (including `ZK60Formal.ExecTranscript`). Any nonzero Lake exit refuses the run and
  prints Lake's diagnostic.
- With `--olean-dir`: no Lake build trace covers an external `.olean` override directory,
  so freshness is NOT checked; a warning is printed to stderr and freshness is the
  caller's responsibility.

Runs with plain Python 3 (stdlib only) and Lean 4.34.1.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
DEFAULT_FORMAL = REPO / "formal"
DEFAULT_CONFIG = REPO / "results/zk60_claude_d113_prof_20261217/j_v2prod_config.json"
DEFAULT_JOINT_RS = REPO / "ops/zkp-mvp/gpu-metal/hashline/src/private_block/joint_boundary.rs"
DEFAULT_CONSTS_LEAN = DEFAULT_FORMAL / "ZK60Formal/Lib/SegmentRun/JPrivacy/JDeployedConstsJ.lean"

TARGET_MODULE = "ZK60Formal.Lib.SegmentRun.JPrivacy.ProdShapeS"
TARGET_OLEAN_REL = Path(".lake/build/lib/lean/ZK60Formal/Lib/SegmentRun/JPrivacy/ProdShapeS.olean")


def find_lean_bin(explicit: Path | None) -> Path:
    if explicit is not None:
        if not explicit.is_file():
            raise SystemExit(f"FAIL: lean binary not found: {explicit}")
        return explicit
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).is_file():
        return Path(env_bin)
    found = shutil.which("lean")
    if found:
        return Path(found)
    fallback = Path.home() / ".elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
    if fallback.is_file():
        return fallback
    raise SystemExit("FAIL: Lean 4 binary not found (pass --lean-bin or set LEAN_BIN)")


def find_lake_bin(explicit: Path | None, lean_bin: Path) -> Path:
    if explicit is not None:
        if not explicit.is_file():
            raise SystemExit(f"FAIL: lake binary not found: {explicit}")
        return explicit
    env_bin = os.environ.get("LAKE_BIN")
    if env_bin and Path(env_bin).is_file():
        return Path(env_bin)
    sibling = lean_bin.resolve().parent / "lake"
    if sibling.is_file():
        return sibling
    found = shutil.which("lake")
    if found:
        return Path(found)
    for cand in (
        Path.home() / ".elan/bin/lake",
        Path("/opt/homebrew/bin/lake"),
    ):
        if cand.is_file():
            return cand
    raise SystemExit("FAIL: lake binary not found (pass --lake-bin or set LAKE_BIN)")


def build_lean_path(formal: Path, lean_bin: Path, extra_olean_dir: Path | None) -> str:
    parts: list[str] = []
    if extra_olean_dir is not None:
        parts.append(str(extra_olean_dir))
    default_olean = formal / ".lake/build/lib/lean"
    if str(default_olean) not in parts:
        parts.append(str(default_olean))
    pkg_root = formal / ".lake/packages"
    if pkg_root.is_dir():
        for d in sorted(pkg_root.glob("*/.lake/build/lib/lean")):
            parts.append(str(d))
    lean_lib = lean_bin.resolve().parent.parent / "lib/lean"
    if lean_lib.is_dir():
        parts.append(str(lean_lib))
    return ":".join(parts)


def check_lake_packages_present(formal: Path) -> None:
    """Refuse BEFORE invoking Lake if any package in `lake-manifest.json` or `ProdShapeS.olean` is missing.

    Prevents `lake build --no-build` from fetching dependencies or creating `.lake/` in an unbuilt tree.
    """
    manifest_path = formal / "lake-manifest.json"
    if not manifest_path.is_file():
        raise ValueError(
            f"missing {manifest_path}; cannot verify Lake packages without fetching — run `lake build` first"
        )
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise ValueError(f"malformed {manifest_path}: {exc}") from exc
    if not isinstance(manifest, dict) or not isinstance(manifest.get("packages"), list):
        raise ValueError(f"unexpected lake-manifest.json schema in {manifest_path}: missing 'packages' list")

    packages_dir_rel = manifest.get("packagesDir", ".lake/packages")
    if not isinstance(packages_dir_rel, str) or not packages_dir_rel:
        raise ValueError(f"unexpected packagesDir in {manifest_path}: {packages_dir_rel!r}")
    packages_dir = formal / packages_dir_rel
    missing: list[str] = []
    for entry in manifest["packages"]:
        if not isinstance(entry, dict) or not isinstance(entry.get("name"), str) or not entry["name"]:
            raise ValueError(f"malformed package entry in {manifest_path}: {entry!r}")
        pkg_name = entry["name"]
        if not (packages_dir / pkg_name).is_dir():
            missing.append(pkg_name)
    if missing:
        raise ValueError(
            f"missing Lake package director{'y' if len(missing) == 1 else 'ies'} under {packages_dir}: "
            f"{', '.join(missing)} — run `lake build` first"
        )
    target_olean = formal / TARGET_OLEAN_REL
    if not target_olean.is_file():
        raise ValueError(
            f"missing built .olean {target_olean} — run `lake build` first"
        )


def check_lake_up_to_date(formal: Path, lake_bin: Path, lean_bin: Path) -> None:
    """Verify via Lake's content-hash trace that TARGET_MODULE and all transitive imports are up-to-date."""
    if not formal.is_dir():
        raise ValueError(f"formal directory not found: {formal}")
    check_lake_packages_present(formal)
    env = dict(os.environ)
    tool_dirs = [str(lean_bin.resolve().parent), str(lake_bin.resolve().parent)]
    existing_path = env.get("PATH", "")
    env["PATH"] = ":".join(tool_dirs + ([existing_path] if existing_path else []))
    proc = subprocess.run(
        [str(lake_bin), "build", "--no-build", TARGET_MODULE],
        cwd=str(formal),
        env=env,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        combined = "\n".join(s for s in (proc.stdout.strip(), proc.stderr.strip()) if s)
        tail = "\n".join(combined.splitlines()[-25:])
        raise ValueError(
            f"Lake freshness check failed (`lake build --no-build {TARGET_MODULE}` exited {proc.returncode}); "
            f"run `lake build {TARGET_MODULE}` inside {formal}:\n{tail}"
        )


def parse_rust_joint_boundary(path: Path) -> dict:
    txt = path.read_text(encoding="utf-8")

    def const_int(name: str) -> int:
        m = re.search(
            r"pub\(super\)\s+const\s+" + re.escape(name) + r"\s*:\s*(?:usize|u32)\s*=\s*([^;]+);",
            txt,
        )
        if not m:
            raise ValueError(f"Rust constant {name} not found in {path}")
        expr = m.group(1).strip()
        if not re.fullmatch(r"\d+", expr):
            raise ValueError(f"unexpected expression for {name}: {expr!r}")
        return int(expr)

    blocks = const_int("BLOCKS")
    for req in (
        "pub(super) const PLANES: usize = BLOCKS + 1;",
        "pub(super) const SITES: usize = 2 * PLANES;",
        "pub(super) const LOGICAL_ROWS: usize = PLANES + 1;",
        "pub(super) const PHYSICAL_ROWS: usize = LOGICAL_ROWS + 2;",
        "for num in [config.blocks, config.planes, config.sites, config.width_log as usize, config.logical_rows,",
        "config.physical_rows, config.source_pads, config.source_code_log as usize, config.fold_rounds]",
        "for num in [ord, site.row(), ord % 2, pair[0], pair[1]]",
    ):
        if req not in txt:
            raise ValueError(f"expected joint_boundary.rs line missing: {req}")

    planes = blocks + 1
    sites = 2 * planes
    width_log = const_int("WIDTH_LOG")
    logical_rows = planes + 1
    physical_rows = logical_rows + 2
    source_pads = const_int("SOURCE_PADS")
    source_code_log = const_int("SOURCE_CODE_LOG")
    fold_rounds = const_int("FOLD_ROUNDS")

    m_dest = re.search(
        r"pub\(super\)\s+const\s+DESTINATIONS\s*:\s*\[\[u32;\s*4\];\s*3\]\s*=\s*(\[[^\n]+\]);",
        txt,
    )
    if not m_dest:
        raise ValueError("DESTINATIONS not found in joint_boundary.rs")
    destinations = json.loads(m_dest.group(1))
    if len(destinations) != 3 or not all(len(r) == 4 for r in destinations):
        raise ValueError("unexpected DESTINATIONS shape in joint_boundary.rs")

    m_dom = re.search(
        r'pub\(crate\)\s+const\s+SHIELD_3B\s*:\s*Self\s*=\s*Self\s*\{\s*domain:\s*b"([^"]+)",',
        txt,
        re.S,
    )
    if not m_dom:
        raise ValueError("SHIELD_3B domain not found in joint_boundary.rs")
    return {
        "domain": m_dom.group(1).encode("ascii"),
        "geometry": [
            blocks,
            planes,
            sites,
            width_log,
            logical_rows,
            physical_rows,
            source_pads,
            source_code_log,
            fold_rounds,
        ],
        "destinations": destinations,
        "sites": sites,
    }


def build_framed_input(rs: dict, context: bytes, scale: int = 0) -> bytes:
    if len(context) != 32:
        raise ValueError("context must be 32 bytes")
    buf = bytearray()
    buf += rs["domain"]
    buf += context
    buf += struct.pack("<i", scale)
    for num in rs["geometry"]:
        buf += struct.pack("<Q", num)
    for geom in rs["destinations"]:
        for num in geom:
            buf += struct.pack("<I", num)
    for ord_i in range(rs["sites"]):
        for num in (ord_i, ord_i // 2, ord_i % 2, 2 * ord_i, 2 * ord_i + 1):
            buf += struct.pack("<Q", num)
    return bytes(buf)


LEAN_HEX_HELPERS = """import ZK60Formal.Lib.SegmentRun.JPrivacy.ProdShapeS

open ZK60.Exec
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (digOfBytes)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ
open ZK60.Lib.SegmentRun.JPrivacy.ProdShapeS

def byteHex (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits.getD (b.toNat / 16) '0'
  let lo := digits.getD (b.toNat % 16) '0'
  String.ofList [hi, lo]

def bytesHex (l : List UInt8) : String :=
  String.join (l.map byteHex)
"""

EVAL_LEAN = (
    LEAN_HEX_HELPERS
    + """
def main : IO Unit := do
  let zIn := jDeployedStmtDigestInput zeroDig
  let sBind := digOfBytes jP0SampleBindingBytes
  let sIn := jDeployedStmtDigestInput sBind
  let zOut := jDeployedStatementDigest zeroDig
  let zExp := digOfBytes jP0StmtDigestAtZeroBindingBytes
  let sOut := jDeployedStatementDigest sBind
  let sExp := digOfBytes jP0StmtDigestAtSampleBindingBytes
  IO.println s!"ZERO_DIGEST_HEX={bytesHex zOut.toList}"
  IO.println s!"SAMPLE_DIGEST_HEX={bytesHex sOut.toList}"
  IO.println s!"ZERO_EXP_HEX={bytesHex zExp.toList}"
  IO.println s!"SAMPLE_EXP_HEX={bytesHex sExp.toList}"
  IO.println s!"ZERO_INPUT_HEX={bytesHex zIn}"
  IO.println s!"SAMPLE_INPUT_HEX={bytesHex sIn}"
  if zOut != zExp || sOut != sExp || zOut == zeroDig || sOut == sBind || zOut == sOut then
    throw (IO.userError "jDeployedStatementDigest mismatch against JDeployedConstsJ")
"""
)

# Negative-control Lean programs intentionally exit 0 and emit the same key/value
# format as EVAL_LEAN so `--self-test` exercises each individual clause of this
# script's own comparison function (`compare_stmt_digest_outputs` via `verify_stmt_digest`).
CONTROL_IDENTITY_EVAL_LEAN = (
    LEAN_HEX_HELPERS
    + """
def main : IO Unit := do
  let bad : Dig → Dig := fun b => b
  let zIn := jDeployedStmtDigestInput zeroDig
  let sBind := digOfBytes jP0SampleBindingBytes
  let sIn := jDeployedStmtDigestInput sBind
  let zOut := bad zeroDig
  let zExp := digOfBytes jP0StmtDigestAtZeroBindingBytes
  let sOut := bad sBind
  let sExp := digOfBytes jP0StmtDigestAtSampleBindingBytes
  IO.println s!"ZERO_DIGEST_HEX={bytesHex zOut.toList}"
  IO.println s!"SAMPLE_DIGEST_HEX={bytesHex sOut.toList}"
  IO.println s!"ZERO_EXP_HEX={bytesHex zExp.toList}"
  IO.println s!"SAMPLE_EXP_HEX={bytesHex sExp.toList}"
  IO.println s!"ZERO_INPUT_HEX={bytesHex zIn}"
  IO.println s!"SAMPLE_INPUT_HEX={bytesHex sIn}"
"""
)

CONTROL_DOMAIN_FLIP_EVAL_LEAN = (
    LEAN_HEX_HELPERS
    + """
def main : IO Unit := do
  let zInBad := (0x7b : UInt8) :: (jDeployedStmtDigestInput zeroDig).tail
  let sBind := digOfBytes jP0SampleBindingBytes
  let sIn := jDeployedStmtDigestInput sBind
  let zOut := blake3H ⟨none, zInBad⟩
  let zExp := digOfBytes jP0StmtDigestAtZeroBindingBytes
  let sOut := jDeployedStatementDigest sBind
  let sExp := digOfBytes jP0StmtDigestAtSampleBindingBytes
  IO.println s!"ZERO_DIGEST_HEX={bytesHex zOut.toList}"
  IO.println s!"SAMPLE_DIGEST_HEX={bytesHex sOut.toList}"
  IO.println s!"ZERO_EXP_HEX={bytesHex zExp.toList}"
  IO.println s!"SAMPLE_EXP_HEX={bytesHex sExp.toList}"
  IO.println s!"ZERO_INPUT_HEX={bytesHex zInBad}"
  IO.println s!"SAMPLE_INPUT_HEX={bytesHex sIn}"
"""
)

CONTROL_ZERO_CONSTS_FLIP_LEAN = (
    LEAN_HEX_HELPERS
    + """
def flipHead (l : List UInt8) : List UInt8 :=
  match l with
  | [] => []
  | b :: rest => (b ^^^ 1) :: rest

def main : IO Unit := do
  let zIn := jDeployedStmtDigestInput zeroDig
  let sBind := digOfBytes jP0SampleBindingBytes
  let sIn := jDeployedStmtDigestInput sBind
  let zOut := jDeployedStatementDigest zeroDig
  let zExpBad := flipHead (digOfBytes jP0StmtDigestAtZeroBindingBytes).toList
  let sOut := jDeployedStatementDigest sBind
  let sExp := digOfBytes jP0StmtDigestAtSampleBindingBytes
  IO.println s!"ZERO_DIGEST_HEX={bytesHex zOut.toList}"
  IO.println s!"SAMPLE_DIGEST_HEX={bytesHex sOut.toList}"
  IO.println s!"ZERO_EXP_HEX={bytesHex zExpBad}"
  IO.println s!"SAMPLE_EXP_HEX={bytesHex sExp.toList}"
  IO.println s!"ZERO_INPUT_HEX={bytesHex zIn}"
  IO.println s!"SAMPLE_INPUT_HEX={bytesHex sIn}"
"""
)

CONTROL_SAMPLE_CONSTS_FLIP_LEAN = (
    LEAN_HEX_HELPERS
    + """
def flipHead (l : List UInt8) : List UInt8 :=
  match l with
  | [] => []
  | b :: rest => (b ^^^ 1) :: rest

def main : IO Unit := do
  let zIn := jDeployedStmtDigestInput zeroDig
  let sBind := digOfBytes jP0SampleBindingBytes
  let sIn := jDeployedStmtDigestInput sBind
  let zOut := jDeployedStatementDigest zeroDig
  let zExp := digOfBytes jP0StmtDigestAtZeroBindingBytes
  let sOut := jDeployedStatementDigest sBind
  let sExpBad := flipHead (digOfBytes jP0StmtDigestAtSampleBindingBytes).toList
  IO.println s!"ZERO_DIGEST_HEX={bytesHex zOut.toList}"
  IO.println s!"SAMPLE_DIGEST_HEX={bytesHex sOut.toList}"
  IO.println s!"ZERO_EXP_HEX={bytesHex zExp.toList}"
  IO.println s!"SAMPLE_EXP_HEX={bytesHex sExpBad}"
  IO.println s!"ZERO_INPUT_HEX={bytesHex zIn}"
  IO.println s!"SAMPLE_INPUT_HEX={bytesHex sIn}"
"""
)


def evaluate_lean_digest(lean_bin: Path, lean_path: str, lean_src: str) -> dict[str, str]:
    env = dict(os.environ)
    env["LEAN_PATH"] = lean_path
    with tempfile.TemporaryDirectory(prefix="zk60-stmt-digest-") as td:
        eval_file = Path(td) / "eval_stmt_digest.lean"
        eval_file.write_text(lean_src, encoding="utf-8")
        proc = subprocess.run([str(lean_bin), "--run", str(eval_file)], env=env, capture_output=True, text=True)
        if proc.returncode != 0:
            raise ValueError(
                f"lean --run evaluation failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
            )
        kv: dict[str, str] = {}
        for line in proc.stdout.splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                kv[k.strip()] = v.strip()
        return kv


def compare_stmt_digest_outputs(kv: dict[str, str], cfg_sd: dict, rs: dict) -> dict[str, str]:
    """Compare Lean-emitted digests and framed inputs against `j_v2prod_config.json` and `joint_boundary.rs`.

    Every clause is non-redundant and pinned by a dedicated `--self-test` control:
    1. ZERO_DIGEST_HEX vs config zero_binding_digest_hex
    2. ZERO_EXP_HEX vs config zero_binding_digest_hex
    3. SAMPLE_DIGEST_HEX vs config sample_binding_digest_hex
    4. SAMPLE_EXP_HEX vs config sample_binding_digest_hex
    5. ZERO_INPUT_HEX vs Rust framing at zeroDig (also enforces exact 2361-byte length)
    6. SAMPLE_INPUT_HEX vs Rust framing at sampleBinding (also enforces exact 2361-byte length)
    """
    sample_binding = bytes.fromhex(cfg_sd["sample_binding_hex"])
    zero_in_rs = build_framed_input(rs, b"\x00" * 32, scale=int(cfg_sd["scale_i32"]))
    sample_in_rs = build_framed_input(rs, sample_binding, scale=int(cfg_sd["scale_i32"]))

    if kv.get("ZERO_DIGEST_HEX") != cfg_sd["zero_binding_digest_hex"]:
        raise ValueError(
            f"zero-binding Lean digest mismatch: lean={kv.get('ZERO_DIGEST_HEX')} "
            f"config={cfg_sd['zero_binding_digest_hex']}"
        )
    if kv.get("ZERO_EXP_HEX") != cfg_sd["zero_binding_digest_hex"]:
        raise ValueError(
            f"zero-binding JDeployedConstsJ mismatch: consts={kv.get('ZERO_EXP_HEX')} "
            f"config={cfg_sd['zero_binding_digest_hex']}"
        )
    if kv.get("SAMPLE_DIGEST_HEX") != cfg_sd["sample_binding_digest_hex"]:
        raise ValueError(
            f"sample-binding Lean digest mismatch: lean={kv.get('SAMPLE_DIGEST_HEX')} "
            f"config={cfg_sd['sample_binding_digest_hex']}"
        )
    if kv.get("SAMPLE_EXP_HEX") != cfg_sd["sample_binding_digest_hex"]:
        raise ValueError(
            f"sample-binding JDeployedConstsJ mismatch: consts={kv.get('SAMPLE_EXP_HEX')} "
            f"config={cfg_sd['sample_binding_digest_hex']}"
        )
    if bytes.fromhex(kv.get("ZERO_INPUT_HEX", "")) != zero_in_rs:
        raise ValueError("Lean jDeployedStmtDigestInput(zeroDig) differs from joint_boundary.rs framing")
    if bytes.fromhex(kv.get("SAMPLE_INPUT_HEX", "")) != sample_in_rs:
        raise ValueError("Lean jDeployedStmtDigestInput(sampleBinding) differs from joint_boundary.rs framing")

    return {
        "input_len": str(len(zero_in_rs)),
        "zero_digest_hex": kv["ZERO_DIGEST_HEX"],
        "sample_digest_hex": kv["SAMPLE_DIGEST_HEX"],
        "zero_input_sha256": hashlib.sha256(zero_in_rs).hexdigest(),
    }


def verify_stmt_digest(
    *,
    formal: Path,
    config: Path,
    joint_boundary_rs: Path,
    lean_bin: Path,
    lake_bin: Path | None = None,
    extra_olean_dir: Path | None = None,
    lean_src: str = EVAL_LEAN,
    check_freshness: bool = True,
) -> dict[str, str]:
    """Full end-to-end verification: Lake freshness check (unless --olean-dir) + parsing + Lean + comparison."""
    if check_freshness:
        if extra_olean_dir is None:
            resolved_lake = find_lake_bin(lake_bin, lean_bin)
            check_lake_up_to_date(formal, resolved_lake, lean_bin)
        else:
            print(
                "WARNING: --olean-dir supplied; Lake .olean freshness is NOT checked "
                "(caller is responsible for ensuring .olean files match the Lean sources).",
                file=sys.stderr,
            )
    cfg_sd = json.loads(config.read_text(encoding="utf-8"))["p0"]["statement_digest"]
    rs = parse_rust_joint_boundary(joint_boundary_rs)
    lean_path = build_lean_path(formal, lean_bin, extra_olean_dir)
    kv = evaluate_lean_digest(lean_bin, lean_path, lean_src)
    return compare_stmt_digest_outputs(kv, cfg_sd, rs)


def _flip_last_hex_nibble(hex_str: str) -> str:
    last = int(hex_str[-1], 16) ^ 1
    return hex_str[:-1] + f"{last:x}"


def run_self_test(
    *,
    formal: Path,
    config: Path,
    joint_boundary_rs: Path,
    lean_bin: Path,
    lake_bin: Path | None = None,
    extra_olean_dir: Path | None = None,
) -> list[tuple[str, str]]:
    """Run 8 negative controls through `verify_stmt_digest`, pinning every comparison clause individually."""
    results: list[tuple[str, str]] = []
    orig_cfg = json.loads(config.read_text(encoding="utf-8"))
    orig_rs = joint_boundary_rs.read_text(encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="zk60-stmt-selftest-") as td:
        tmp = Path(td)

        # 1. Tampered config JSON: zero_binding_digest_hex flipped by 1 bit.
        cfg_zero = json.loads(json.dumps(orig_cfg))
        cfg_zero["p0"]["statement_digest"]["zero_binding_digest_hex"] = _flip_last_hex_nibble(
            cfg_zero["p0"]["statement_digest"]["zero_binding_digest_hex"]
        )
        cfg_zero_path = tmp / "cfg_zero_tampered.json"
        cfg_zero_path.write_text(json.dumps(cfg_zero), encoding="utf-8")

        # 2. Tampered config JSON: sample_binding_digest_hex flipped by 1 bit.
        cfg_sample = json.loads(json.dumps(orig_cfg))
        cfg_sample["p0"]["statement_digest"]["sample_binding_digest_hex"] = _flip_last_hex_nibble(
            cfg_sample["p0"]["statement_digest"]["sample_binding_digest_hex"]
        )
        cfg_sample_path = tmp / "cfg_sample_tampered.json"
        cfg_sample_path.write_text(json.dumps(cfg_sample), encoding="utf-8")

        # 3. Tampered config JSON: ONLY sample_binding_hex flipped by 1 bit (leaves zero framing intact).
        cfg_sample_bind = json.loads(json.dumps(orig_cfg))
        cfg_sample_bind["p0"]["statement_digest"]["sample_binding_hex"] = _flip_last_hex_nibble(
            cfg_sample_bind["p0"]["statement_digest"]["sample_binding_hex"]
        )
        cfg_sample_bind_path = tmp / "cfg_sample_binding_tampered.json"
        cfg_sample_bind_path.write_text(json.dumps(cfg_sample_bind), encoding="utf-8")

        # 4. Tampered joint_boundary.rs: 1-byte domain corruption in SHIELD_3B.
        m_dom = re.search(
            r'(pub\(crate\)\s+const\s+SHIELD_3B\s*:\s*Self\s*=\s*Self\s*\{\s*domain:\s*b")([^"]+)(")',
            orig_rs,
            re.S,
        )
        if not m_dom:
            raise ValueError("self-test setup failed: SHIELD_3B domain not found")
        dom_str = m_dom.group(2)
        flipped_first = "X" if dom_str[0] != "X" else "Y"
        rs_tampered = orig_rs[: m_dom.start(2)] + flipped_first + dom_str[1:] + orig_rs[m_dom.end(2) :]
        rs_tampered_path = tmp / "joint_boundary_tampered.rs"
        rs_tampered_path.write_text(rs_tampered, encoding="utf-8")

        common = dict(
            formal=formal,
            lean_bin=lean_bin,
            lake_bin=lake_bin,
            extra_olean_dir=extra_olean_dir,
            check_freshness=False,
        )
        cases = [
            (
                "tampered-config-zero-digest",
                dict(config=cfg_zero_path, joint_boundary_rs=joint_boundary_rs, lean_src=EVAL_LEAN, **common),
                "zero-binding Lean digest mismatch",
            ),
            (
                "tampered-consts-zero-digest",
                dict(config=config, joint_boundary_rs=joint_boundary_rs, lean_src=CONTROL_ZERO_CONSTS_FLIP_LEAN, **common),
                "zero-binding JDeployedConstsJ mismatch",
            ),
            (
                "tampered-config-sample-digest",
                dict(config=cfg_sample_path, joint_boundary_rs=joint_boundary_rs, lean_src=EVAL_LEAN, **common),
                "sample-binding Lean digest mismatch",
            ),
            (
                "tampered-consts-sample-digest",
                dict(config=config, joint_boundary_rs=joint_boundary_rs, lean_src=CONTROL_SAMPLE_CONSTS_FLIP_LEAN, **common),
                "sample-binding JDeployedConstsJ mismatch",
            ),
            (
                "tampered-rust-domain-1byte",
                dict(config=config, joint_boundary_rs=rs_tampered_path, lean_src=EVAL_LEAN, **common),
                "jDeployedStmtDigestInput(zeroDig) differs",
            ),
            (
                "tampered-config-sample-binding",
                dict(config=cfg_sample_bind_path, joint_boundary_rs=joint_boundary_rs, lean_src=EVAL_LEAN, **common),
                "(sampleBinding) differs",
            ),
            (
                "identity-placeholder-lean",
                dict(config=config, joint_boundary_rs=joint_boundary_rs, lean_src=CONTROL_IDENTITY_EVAL_LEAN, **common),
                "zero-binding Lean digest mismatch",
            ),
            (
                "domain-1byte-flip-lean",
                dict(config=config, joint_boundary_rs=joint_boundary_rs, lean_src=CONTROL_DOMAIN_FLIP_EVAL_LEAN, **common),
                "zero-binding Lean digest mismatch",
            ),
        ]

        for label, kwargs, expected_substr in cases:
            try:
                verify_stmt_digest(**kwargs)
            except ValueError as exc:
                msg = str(exc)
                if expected_substr not in msg:
                    raise SystemExit(
                        f"FAIL: self-test control {label} failed for unexpected reason: "
                        f"expected {expected_substr!r} in {msg!r}"
                    )
                results.append((label, msg))
            else:
                raise SystemExit(f"FAIL: self-test control {label} unexpectedly passed")

    return results


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Verify ProdShapeS.jDeployedStatementDigest against j_v2prod_config.json via lean --run."
    )
    ap.add_argument("--formal", type=Path, default=DEFAULT_FORMAL)
    ap.add_argument("--config", type=Path, default=DEFAULT_CONFIG)
    ap.add_argument("--joint-boundary-rs", type=Path, default=DEFAULT_JOINT_RS)
    ap.add_argument("--consts-lean", type=Path, default=DEFAULT_CONSTS_LEAN)
    ap.add_argument("--lean-bin", type=Path, default=None)
    ap.add_argument("--lake-bin", type=Path, default=None)
    ap.add_argument(
        "--olean-dir",
        type=Path,
        default=None,
        help="optional override directory for prebuilt ZK60Formal oleans (skips Lake freshness check with a warning)",
    )
    ap.add_argument(
        "--self-test",
        action="store_true",
        help="run 8 per-clause negative controls through verify_stmt_digest",
    )
    args = ap.parse_args(argv)

    lean_bin = find_lean_bin(args.lean_bin)
    try:
        summary = verify_stmt_digest(
            formal=args.formal,
            config=args.config,
            joint_boundary_rs=args.joint_boundary_rs,
            lean_bin=lean_bin,
            lake_bin=args.lake_bin,
            extra_olean_dir=args.olean_dir,
        )
    except ValueError as exc:
        raise SystemExit(f"FAIL: {exc}")

    print(
        f"[PASS] ProdShapeS.jDeployedStatementDigest matches JDeployedConstsJ and j_v2prod_config.json "
        f"(len={summary['input_len']}, zero={summary['zero_digest_hex']}, sample={summary['sample_digest_hex']}, "
        f"zero_input_sha256={summary['zero_input_sha256']})"
    )

    if args.self_test:
        for label, msg in run_self_test(
            formal=args.formal,
            config=args.config,
            joint_boundary_rs=args.joint_boundary_rs,
            lean_bin=lean_bin,
            lake_bin=args.lake_bin,
            extra_olean_dir=args.olean_dir,
        ):
            print(f"[OK] self-test control {label} rejected: {msg}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
