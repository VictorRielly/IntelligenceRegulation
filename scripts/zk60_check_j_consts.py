#!/usr/bin/env python3
"""Byte-for-byte checker for formal/ZK60Formal/Lib/SegmentRun/JPrivacy/JDeployedConstsJ.lean.

Regenerates JDeployedConstsJ.lean in memory using scripts/zk60_gen_j_consts.py
from the J v2 PRODUCTION export by default (D113, schema `zk60-j-config-export/2`;
`--input` selects another export, schema `/1` or `/2`), verifies hygiene (only
the required nonVacuitySpec/nonVacuity witness, no other theorem/lemma/axiom, no
sorry, no trivial `premises _ := True`, no local paths), and compares byte for
byte against the committed Lean file. Exits 0 on exact match and non-zero on any
difference.
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import re
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import zk60_gen_j_consts as gen  # noqa: E402


LOCAL_HOME_PREFIX = "/" + "Users" + "/"

THEOREM_DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|axiom)\s+(\S+)", re.MULTILINE)
ALLOWED_THEOREMS = {"nonVacuity"}

FORBIDDEN_TOKENS = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"premises\s+_\s*:=\s*True\b"), "trivial premises _ := True"),
    (re.compile(re.escape(LOCAL_HOME_PREFIX)), "local home path"),
]


def check_hygiene(text: str) -> list[str]:
    problems: list[str] = []
    # Strip block comments before scanning for declaration keywords (keep local-path scan on full text).
    no_comments = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    found_theorems = set(THEOREM_DECL_RE.findall(no_comments))
    extra = sorted(found_theorems - ALLOWED_THEOREMS)
    if extra:
        problems.append(f"unexpected theorem/lemma/axiom declarations: {extra}")
    if "nonVacuity" not in found_theorems or "def nonVacuitySpec" not in no_comments:
        problems.append("missing required nonVacuitySpec / nonVacuity declarations")
    for pat, label in FORBIDDEN_TOKENS:
        haystack = text if label == "local home path" else no_comments
        if pat.search(haystack):
            problems.append(f"forbidden {label} found in generated Lean file")
    return problems


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Check JDeployedConstsJ.lean byte-for-byte against the J config export (default: the J v2 production export).")
    parser.add_argument("--input", type=Path, default=gen.DEFAULT_JSON, help="Input config JSON path.")
    parser.add_argument("--target", type=Path, default=gen.DEFAULT_OUT, help="Committed Lean file path to verify.")
    args = parser.parse_args(argv)

    if not args.input.is_file():
        print(f"FAIL: missing input JSON: {args.input}", file=sys.stderr)
        return 2
    if not args.target.is_file():
        print(f"FAIL: missing target Lean file: {args.target}", file=sys.stderr)
        return 2

    expected_text = gen.generate_from_file(args.input)
    expected_bytes = expected_text.encode("utf-8")
    actual_bytes = args.target.read_bytes()

    problems = check_hygiene(expected_text)
    if problems:
        for p in problems:
            print(f"FAIL: {p}", file=sys.stderr)
        return 1

    if actual_bytes != expected_bytes:
        exp_sha = hashlib.sha256(expected_bytes).hexdigest()
        act_sha = hashlib.sha256(actual_bytes).hexdigest()
        print(
            f"FAIL: byte-for-byte mismatch for {args.target.name}: expected sha256={exp_sha} ({len(expected_bytes)} B), "
            f"actual sha256={act_sha} ({len(actual_bytes)} B)",
            file=sys.stderr,
        )
        diff = list(
            difflib.unified_diff(
                actual_bytes.decode("utf-8", errors="replace").splitlines(keepends=True),
                expected_text.splitlines(keepends=True),
                fromfile="actual",
                tofile="expected",
                n=2,
            )
        )
        for line in diff[:40]:
            sys.stderr.write(line)
        return 1

    sha = hashlib.sha256(actual_bytes).hexdigest()
    json_bytes = args.input.read_bytes()
    json_sha = hashlib.sha256(json_bytes).hexdigest()
    schema = json.loads(json_bytes.decode("utf-8")).get("schema")
    print(f"PASS: {args.target.name} matches byte for byte ({len(actual_bytes)} B, sha256={sha}; json {args.input.name} schema {schema} sha256={json_sha})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
