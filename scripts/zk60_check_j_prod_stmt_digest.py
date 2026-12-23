#!/usr/bin/env python3
"""Check byte-for-byte agreement of Lean's `ProdShapeS.jDeployedStatementDigest`
against the exported Rust digests in `JDeployedConstsJ.lean` and
`results/zk60_claude_d113_prof_20261217/j_v2prod_config.json`, plus 3-way framing
parity against `joint_boundary.rs`.

Why this script exists: `decide +kernel` on `ZK60.Exec.blake3H` over the
2,361-byte framed input does not finish within 200 s, so byte agreement of
`jDeployedStatementDigest` with the exported Rust digests is checked outside
Lean's kernel via `lean --run`.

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


def build_lean_path(formal: Path, lean_bin: Path, extra_olean_dir: Path | None) -> str:
    parts: list[str] = []
    if extra_olean_dir is not None:
        parts.append(str(extra_olean_dir))
    else:
        parts.append(str(formal / ".lake/build/lib/lean"))
    pkg_root = formal / ".lake/packages"
    if pkg_root.is_dir():
        for d in sorted(pkg_root.glob("*/.lake/build/lib/lean")):
            parts.append(str(d))
    lean_lib = lean_bin.resolve().parent.parent / "lib/lean"
    if lean_lib.is_dir():
        parts.append(str(lean_lib))
    return ":".join(parts)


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


EVAL_LEAN = """import ZK60Formal.Lib.SegmentRun.JPrivacy.ProdShapeS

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

def main : IO Unit := do
  let zIn := jDeployedStmtDigestInput zeroDig
  let sBind := digOfBytes jP0SampleBindingBytes
  let sIn := jDeployedStmtDigestInput sBind
  let zOut := jDeployedStatementDigest zeroDig
  let zExp := digOfBytes jP0StmtDigestAtZeroBindingBytes
  let sOut := jDeployedStatementDigest sBind
  let sExp := digOfBytes jP0StmtDigestAtSampleBindingBytes
  IO.println s!"INPUT_LEN={zIn.length}"
  IO.println s!"ZERO_DIGEST_HEX={bytesHex zOut.toList}"
  IO.println s!"SAMPLE_DIGEST_HEX={bytesHex sOut.toList}"
  IO.println s!"ZERO_EXP_HEX={bytesHex zExp.toList}"
  IO.println s!"SAMPLE_EXP_HEX={bytesHex sExp.toList}"
  IO.println s!"ZERO_INPUT_HEX={bytesHex zIn}"
  IO.println s!"SAMPLE_INPUT_HEX={bytesHex sIn}"
  if zOut != zExp || sOut != sExp || zOut == zeroDig || sOut == sBind || zOut == sOut then
    throw (IO.userError "jDeployedStatementDigest mismatch against JDeployedConstsJ")
"""

CONTROL_IDENTITY_LEAN = """import ZK60Formal.Lib.SegmentRun.JPrivacy.ProdShapeS
open ZK60.Exec ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ
def main : IO Unit := do
  let bad : Dig → Dig := fun b => b
  if bad zeroDig != digOfBytes jP0StmtDigestAtZeroBindingBytes then
    throw (IO.userError "identity placeholder disagrees with exported zero-binding digest")
"""

CONTROL_DOMAIN_FLIP_LEAN = """import ZK60Formal.Lib.SegmentRun.JPrivacy.ProdShapeS
open ZK60.Exec ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ
open ZK60.Lib.SegmentRun.JPrivacy.ProdShapeS
def main : IO Unit := do
  let corrupted := (0x7b : UInt8) :: (jDeployedStmtDigestInput zeroDig).tail
  if blake3H ⟨none, corrupted⟩ != digOfBytes jP0StmtDigestAtZeroBindingBytes then
    throw (IO.userError "1-byte domain corruption disagrees with exported zero-binding digest")
"""


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Verify ProdShapeS.jDeployedStatementDigest against j_v2prod_config.json via lean --run.")
    ap.add_argument("--formal", type=Path, default=DEFAULT_FORMAL)
    ap.add_argument("--config", type=Path, default=DEFAULT_CONFIG)
    ap.add_argument("--joint-boundary-rs", type=Path, default=DEFAULT_JOINT_RS)
    ap.add_argument("--consts-lean", type=Path, default=DEFAULT_CONSTS_LEAN)
    ap.add_argument("--lean-bin", type=Path, default=None)
    ap.add_argument("--olean-dir", type=Path, default=None, help="optional override directory for rebuilt ZK60Formal oleans")
    ap.add_argument("--self-test", action="store_true", help="also run identity-placeholder and 1-byte domain-flip negative controls")
    args = ap.parse_args(argv)

    lean_bin = find_lean_bin(args.lean_bin)
    lean_path = build_lean_path(args.formal, lean_bin, args.olean_dir)
    env = dict(os.environ)
    env["LEAN_PATH"] = lean_path

    cfg_sd = json.loads(args.config.read_text(encoding="utf-8"))["p0"]["statement_digest"]
    rs = parse_rust_joint_boundary(args.joint_boundary_rs)
    sample_binding = bytes.fromhex(cfg_sd["sample_binding_hex"])
    zero_in_rs = build_framed_input(rs, b"\x00" * 32, scale=int(cfg_sd["scale_i32"]))
    sample_in_rs = build_framed_input(rs, sample_binding, scale=int(cfg_sd["scale_i32"]))

    with tempfile.TemporaryDirectory(prefix="zk60-stmt-digest-") as td:
        tmp = Path(td)
        eval_file = tmp / "eval_stmt_digest.lean"
        eval_file.write_text(EVAL_LEAN, encoding="utf-8")
        proc = subprocess.run([str(lean_bin), "--run", str(eval_file)], env=env, capture_output=True, text=True)
        if proc.returncode != 0:
            raise SystemExit(f"FAIL: lean --run evaluation failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
        kv = {}
        for line in proc.stdout.splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                kv[k.strip()] = v.strip()

        if kv.get("INPUT_LEN") != "2361":
            raise SystemExit(f"FAIL: expected INPUT_LEN=2361, got {kv.get('INPUT_LEN')!r}")
        if kv.get("ZERO_DIGEST_HEX") != cfg_sd["zero_binding_digest_hex"] or kv.get("ZERO_EXP_HEX") != cfg_sd["zero_binding_digest_hex"]:
            raise SystemExit(
                f"FAIL: zero-binding digest mismatch: lean={kv.get('ZERO_DIGEST_HEX')} "
                f"consts={kv.get('ZERO_EXP_HEX')} config={cfg_sd['zero_binding_digest_hex']}"
            )
        if kv.get("SAMPLE_DIGEST_HEX") != cfg_sd["sample_binding_digest_hex"] or kv.get("SAMPLE_EXP_HEX") != cfg_sd["sample_binding_digest_hex"]:
            raise SystemExit(
                f"FAIL: sample-binding digest mismatch: lean={kv.get('SAMPLE_DIGEST_HEX')} "
                f"consts={kv.get('SAMPLE_EXP_HEX')} config={cfg_sd['sample_binding_digest_hex']}"
            )
        if bytes.fromhex(kv["ZERO_INPUT_HEX"]) != zero_in_rs:
            raise SystemExit("FAIL: Lean jDeployedStmtDigestInput(zeroDig) differs from joint_boundary.rs framing")
        if bytes.fromhex(kv["SAMPLE_INPUT_HEX"]) != sample_in_rs:
            raise SystemExit("FAIL: Lean jDeployedStmtDigestInput(sampleBinding) differs from joint_boundary.rs framing")

        print(
            f"[PASS] ProdShapeS.jDeployedStatementDigest matches JDeployedConstsJ and j_v2prod_config.json "
            f"(len=2361, zero={kv['ZERO_DIGEST_HEX']}, sample={kv['SAMPLE_DIGEST_HEX']}, "
            f"zero_input_sha256={hashlib.sha256(zero_in_rs).hexdigest()})"
        )

        if args.self_test:
            for label, src in (
                ("identity-placeholder", CONTROL_IDENTITY_LEAN),
                ("domain-1byte-flip", CONTROL_DOMAIN_FLIP_LEAN),
            ):
                cf = tmp / f"ctrl_{label}.lean"
                cf.write_text(src, encoding="utf-8")
                cr = subprocess.run([str(lean_bin), "--run", str(cf)], env=env, capture_output=True, text=True)
                if cr.returncode == 0:
                    raise SystemExit(f"FAIL: self-test control {label} unexpectedly passed")
                print(f"[OK] self-test control {label} rejected (rc={cr.returncode})")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
