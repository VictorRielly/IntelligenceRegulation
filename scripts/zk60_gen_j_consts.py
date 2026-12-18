#!/usr/bin/env python3
"""Generate formal/ZK60Formal/Lib/SegmentRun/JPrivacy/JDeployedConstsJ.lean
from the deployed Profile J v2 config JSON exported by zk60_export_j_config.

The default input is the J v2 PRODUCTION export (D113: run profile
`...-w16b6j-prod-jv2/1`, schema `zk60-j-config-export/2`). Schema `/1` (the
development exports) is still accepted and renders exactly the schema `/1`
file; schema `/2` renders the same sections plus section 7, generated from the
top-level `d113` object (classifier profile, policies, joint and block towers,
joint-mode stage geometry, decoder query counts, the longest hash input and the
request-header family).

The generated Lean file holds exported deployed constants (`def` byte lists,
`Nat`s, `Int`s, `Bool`s, and `List`s thereof), a header comment naming the
input JSON's SHA-256, and the single `ZK60.Lib.NonVacuitySpec` / `nonVacuity`
witness required by `ops/zkp-mvp/gpu-metal/checks/src/lean_gates.rs`. No other
theorems, no `sorry`, no root imports, no timestamps, no local filesystem paths.
Output is 100% deterministic.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_JSON = REPO_ROOT / "results/zk60_claude_d113_prof_20261217/j_v2prod_config.json"
DEFAULT_OUT = REPO_ROOT / "formal/ZK60Formal/Lib/SegmentRun/JPrivacy/JDeployedConstsJ.lean"

SCHEMA_V1 = "zk60-j-config-export/1"
SCHEMA_V2 = "zk60-j-config-export/2"

ROLE_ORDER = ("a", "h", "joint", "w2", "w3", "w4", "baseMask")

# The registered category policies, by the id's category word (`...-moderate-<word>/<n>`).
POLICY_ID_RE = re.compile(r"-moderate-([a-z]+)/[0-9]+$")


def hex_to_bytes(h: str, label: str, expected_len: int | None = None) -> bytes:
    if not isinstance(h, str) or len(h) % 2 != 0:
        raise ValueError(f"{label}: invalid hex string")
    raw = bytes.fromhex(h)
    if expected_len is not None and len(raw) != expected_len:
        raise ValueError(f"{label}: expected {expected_len} bytes, got {len(raw)}")
    return raw


def fmt_byte_list(raw: bytes, indent: str = "  ") -> str:
    if not raw:
        return "[]"
    lines = []
    for i in range(0, len(raw), 16):
        chunk = ", ".join(f"0x{b:02x}" for b in raw[i : i + 16])
        lines.append(chunk)
    if len(lines) == 1:
        return f"[{lines[0]}]"
    joined = (",\n" + indent).join(lines)
    return f"[\n{indent}{joined}\n]"


def fmt_nat_list(vals: list[int]) -> str:
    return "[" + ", ".join(str(int(v)) for v in vals) + "]"


def fmt_bool(b: bool) -> str:
    return "true" if b else "false"


def emit_bytes_def(out: list[str], name: str, raw: bytes, doc: str | None = None) -> None:
    if doc:
        out.append(f"/-- {doc} -/")
    out.append(f"def {name} : List UInt8 :=")
    out.append(f"  {fmt_byte_list(raw, indent='    ')}")
    out.append("")


def emit_nat_def(out: list[str], name: str, val: int, doc: str | None = None) -> None:
    if val < 0:
        raise ValueError(f"{name}: expected non-negative Nat, got {val}")
    if doc:
        out.append(f"/-- {doc} -/")
    out.append(f"def {name} : Nat := {int(val)}")
    out.append("")


def emit_bool_def(out: list[str], name: str, val: bool, doc: str | None = None) -> None:
    if doc:
        out.append(f"/-- {doc} -/")
    out.append(f"def {name} : Bool := {fmt_bool(bool(val))}")
    out.append("")


def want_nat(val: Any, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int) or val < 0:
        raise ValueError(f"{label}: expected a non-negative integer, got {val!r}")
    return val


def want_int(val: Any, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{label}: expected an integer, got {val!r}")
    return val


def want_bool(val: Any, label: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{label}: expected a boolean, got {val!r}")
    return val


def fmt_int(v: int) -> str:
    return str(v) if v >= 0 else f"({v})"


def emit_nat(out: list[str], name: str, val: Any, doc: str | None = None) -> None:
    emit_nat_def(out, name, want_nat(val, name), doc)


def emit_int(out: list[str], name: str, val: Any, doc: str | None = None) -> None:
    v = want_int(val, name)
    if doc:
        out.append(f"/-- {doc} -/")
    out.append(f"def {name} : Int := {fmt_int(v)}")
    out.append("")


def emit_bool(out: list[str], name: str, val: Any, doc: str | None = None) -> None:
    emit_bool_def(out, name, want_bool(val, name), doc)


def emit_nat_list(out: list[str], name: str, vals: Any, doc: str | None = None) -> None:
    if not isinstance(vals, list):
        raise ValueError(f"{name}: expected a list, got {vals!r}")
    nums = [want_nat(v, f"{name}[{i}]") for i, v in enumerate(vals)]
    if doc:
        out.append(f"/-- {doc} -/")
    out.append(f"def {name} : List Nat := {fmt_nat_list(nums)}")
    out.append("")


def emit_bool_list(out: list[str], name: str, vals: list[bool], doc: str | None = None) -> None:
    if doc:
        out.append(f"/-- {doc} -/")
    out.append(f"def {name} : List Bool := [" + ", ".join(fmt_bool(v) for v in vals) + "]")
    out.append("")


def name_key(name: Any, label: str) -> str:
    """A rung / group / source name as a Lean identifier part: `BASE` -> `Base`, `W2` -> `W2`, `J` -> `J`."""
    if not isinstance(name, str) or not re.fullmatch(r"[A-Z][A-Z0-9]*", name):
        raise ValueError(f"{label}: unexpected name {name!r}")
    return name.capitalize() if name.isalpha() else name


def policy_key(policy_id: Any) -> str:
    m = POLICY_ID_RE.search(policy_id) if isinstance(policy_id, str) else None
    if not m:
        raise ValueError(f"unexpected policy id {policy_id!r}")
    return m.group(1).capitalize()


def emit_rung(out: list[str], prefix: str, r: dict[str, Any]) -> None:
    """One tower rung in `ZK60.B6b.Rung` field order: width, pads, checks, code log, rows, fold rounds."""
    key = name_key(r["name"], prefix)
    width = want_nat(r["width"], f"{prefix}{key}.width")
    if width != 1 << want_nat(r["width_log"], f"{prefix}{key}.width_log"):
        raise ValueError(f"{prefix}{key}: width is not 2^width_log")
    emit_nat(out, f"{prefix}{key}Width", width, f"`{r['name']}`: data words per row (`2^{r['width_log']}`).")
    emit_nat(out, f"{prefix}{key}Pads", r["pads"])
    emit_nat(out, f"{prefix}{key}Checks", r["checks"])
    emit_nat(out, f"{prefix}{key}CodeLog", r["code_log"])
    emit_nat(out, f"{prefix}{key}Rows", r["rows"])
    if r.get("fold_rounds") is not None:
        emit_nat(out, f"{prefix}{key}FoldRounds", r["fold_rounds"])


def emit_dim(out: list[str], prefix: str, dim: dict[str, Any]) -> None:
    """A `wire::Dim` in `ZK60.Exec.Block.Dim` field order: checks, vec, encoded columns, path (Merkle depth)."""
    emit_nat(out, f"{prefix}Checks", dim["checks"])
    emit_nat(out, f"{prefix}Vec", dim["vec"])
    emit_nat(out, f"{prefix}EncCols", dim["enc_cols"])
    emit_nat(out, f"{prefix}MerkleDepth", dim["merkle_depth"])


def emit_stage(out: list[str], prefix: str, st: dict[str, Any]) -> None:
    emit_nat(out, f"{prefix}SegmentIndex", st["segment_index"])
    emit_nat(out, f"{prefix}SegmentTotal", st["segment_total"])
    emit_nat(out, f"{prefix}SegmentLen", st["segment_len"])
    emit_bool(out, f"{prefix}HasBRoot", st["has_b_root"])
    emit_nat(out, f"{prefix}LogN", st["log_n"])
    emit_nat(out, f"{prefix}MRows", st["m_rows"])
    emit_nat(out, f"{prefix}ARows", st["a_rows"])
    emit_nat(out, f"{prefix}HRows", st["h_rows"])
    emit_nat(out, f"{prefix}AGroups", st["a_groups"])
    emit_nat(out, f"{prefix}HGroups", st["h_groups"])
    emit_dim(out, f"{prefix}Dim", st["stage_dim"])
    closes = st["closes"]
    emit_nat(out, f"{prefix}CloseCount", len(closes), "Number of closing openings.")
    for c in closes:
        key = name_key(c["name"], f"{prefix}close")
        emit_nat(out, f"{prefix}Close{key}Groups", c["groups"])
        emit_nat(out, f"{prefix}Close{key}Rows", c["rows"])
        emit_dim(out, f"{prefix}Close{key}Dim", c["dim"])


def emit_decoder_groups(out: list[str], prefix: str, dq: dict[str, Any]) -> None:
    total = 0
    for g in dq["groups"]:
        key = name_key(g["name"], f"{prefix}group")
        emit_nat(out, f"{prefix}Group{key}Rows", g["rows"])
        emit_nat(out, f"{prefix}Group{key}CheckedCols", g["checked_cols"])
        emit_nat(out, f"{prefix}Group{key}MerkleDepth", g["merkle_depth"])
        emit_nat(out, f"{prefix}Group{key}Queries", g["queries"])
        total += want_nat(g["queries"], f"{prefix}{key}.queries")
    if total != want_nat(dq["queries"], f"{prefix}.queries"):
        raise ValueError(f"{prefix}: group queries do not sum to the total")
    emit_nat(out, f"{prefix}Queries", dq["queries"], "Total decoder queries (sum of the groups).")


def render_d113(out: list[str], d113: dict[str, Any]) -> None:
    """Section 7: the schema `/2` `d113` object (D113 production extension)."""
    out.extend([
        "/-! ## 7. D113 Production Extension (schema `/2`, the `d113` object) -/",
        "",
        "/-! ### 7.1 The classifier profile at the exported request -/",
        "",
    ])
    cp = d113["classifier_profile"]
    fn = cp["final_norm"]
    emit_nat(out, "jClsN", cp["n"], "Content length `n` of the exported request.")
    emit_int(out, "jClsC", cp["c"], "Verdict threshold `c`.")
    emit_nat(out, "jClsLimbs", cp["limbs"], "Margin limbs (`ClassifierProfile::new`).")
    emit_nat(out, "jClsWindowBits", cp["window_bits"])
    emit_nat(out, "jClsDMax", cp["d_max"])
    emit_nat(out, "jClsWrho", cp["wrho"])
    emit_int(out, "jClsFinalNormG0", fn["g0"], "Final norm `g0`.")
    emit_int(out, "jClsFinalNormCn", fn["cn"], "Final norm `Cn`.")
    emit_int(out, "jClsFinalNormCeps", fn["ceps"], "Final norm `Ceps`.")
    emit_nat(out, "jClsFinalNormTn", fn["tn"], "Final norm `tn`.")
    emit_nat(out, "jClsNumSpecial", cp["ns_num_special"])
    emit_nat(out, "jClsV", cp["v"])
    emit_nat(out, "jClsD", cp["d"])
    emit_nat(out, "jClsBos", cp["bos"])
    emit_nat(out, "jClsPadId", cp["pad_id"])
    emit_nat(out, "jClsYesId", cp["yes_id"])
    emit_nat(out, "jClsNoId", cp["no_id"])
    emit_nat(out, "jClsP0", cp["p0"], "Template prefix length `P0`.")
    emit_nat(out, "jClsS", cp["s"], "Template suffix length `S`.")
    emit_nat(out, "jClsTokens", cp["tokens"])
    emit_nat(out, "jClsItemLength", cp["item_length"])
    emit_nat(out, "jClsPadPositions", cp["pad_positions"])
    emit_nat(out, "jClsVerdictRow", cp["verdict_row"])
    emit_nat_list(out, "jClsTemplatePrefixIds", cp["template_prefix_ids"])
    emit_nat_list(out, "jClsTemplateSuffixIds", cp["template_suffix_ids"])
    emit_nat_list(out, "jClsKap", cp["kap_u64"], "`ClassifierProfile::kappa` at the 128 positions.")
    flags = cp["is_template_01"]
    if not isinstance(flags, list) or any(v not in (0, 1) or isinstance(v, bool) for v in flags):
        raise ValueError("is_template_01: expected a list of 0/1")
    emit_bool_list(out, "jClsIsTemplate", [v == 1 for v in flags], "`ClassifierProfile::is_template` at the 128 positions.")

    out.extend(["/-! ### 7.2 The registered category policies -/", ""])
    policies = d113["policies"]
    emit_nat(out, "jPolicyCount", len(policies))
    seen: set[str] = set()
    for p in policies:
        key = policy_key(p["policy_id"])
        if key in seen:
            raise ValueError(f"duplicate policy key {key}")
        seen.add(key)
        pre = f"jPol{key}"
        emit_nat(out, f"{pre}P0", p["p0"], f"Policy `{p['policy_id']}`.")
        emit_nat(out, f"{pre}S", p["s"])
        emit_nat(out, f"{pre}NMax", p["n_max"])
        emit_nat(out, f"{pre}ChunkSize", p["chunk_size"])
        emit_nat(out, f"{pre}ChunkOverlap", p["chunk_overlap"])
        emit_int(out, f"{pre}C", p["c"])
        emit_nat(out, f"{pre}YesId", p["yes_id"])
        emit_nat(out, f"{pre}NoId", p["no_id"])
        emit_nat(out, f"{pre}PadId", p["pad_id"])
        emit_nat(out, f"{pre}NumSpecial", p["ns_num_special"])
        emit_nat(out, f"{pre}V", p["v"])
        emit_nat_list(out, f"{pre}TemplatePrefixIds", p["template_prefix_ids"])
        emit_nat_list(out, f"{pre}TemplateSuffixIds", p["template_suffix_ids"])

    out.extend(["/-! ### 7.3 The joint tower (`installed_tower_for`) -/", ""])
    jt = d113["joint_tower"]
    cfg = jt["config"]
    emit_nat(out, "jJointCfgBlocks", cfg["blocks"])
    emit_nat(out, "jJointCfgPlanes", cfg["planes"])
    emit_nat(out, "jJointCfgSites", cfg["sites"])
    emit_nat(out, "jJointCfgWidthLog", cfg["width_log"])
    emit_nat(out, "jJointCfgLogicalRows", cfg["logical_rows"])
    emit_nat(out, "jJointCfgPhysicalRows", cfg["physical_rows"])
    emit_nat(out, "jJointCfgSourcePads", cfg["source_pads"])
    emit_nat(out, "jJointCfgSourceCodeLog", cfg["source_code_log"])
    emit_nat(out, "jJointCfgFoldRounds", cfg["fold_rounds"])
    emit_nat_list(out, "jJointTowerFoldRounds", jt["fold_rounds"])
    for r in jt["rungs"]:
        emit_rung(out, "jJointRung", r)

    out.extend(["/-! ### 7.4 The block tower (`block_compact::tower`, every block) -/", ""])
    bt = d113["block_tower"]
    emit_bool(out, "jBlockTowerRevision2", bt["revision2"])
    emit_bool(out, "jBlockTowerAllBlocksSame", bt["all_blocks_same_tower"])
    lay = bt["layout"]
    emit_nat(out, "jBlockLayoutLogCols", lay["log_cols"])
    emit_nat(out, "jBlockLayoutADataRows", lay["a_data_rows"])
    emit_nat(out, "jBlockLayoutAMaskBase", lay["a_mask_base"])
    emit_nat(out, "jBlockLayoutASites", lay["a_sites"])
    emit_nat(out, "jBlockLayoutARows", lay["a_rows"])
    emit_nat(out, "jBlockLayoutHDataRows", lay["h_data_rows"])
    emit_nat(out, "jBlockLayoutHMaskBase", lay["h_mask_base"])
    emit_nat(out, "jBlockLayoutHSites", lay["h_sites"])
    emit_nat(out, "jBlockLayoutHRows", lay["h_rows"])
    emit_nat(out, "jBlockLayoutMRows", lay["m_rows"])
    emit_nat_list(out, "jBlockTowerSourcesRows", bt["sources_rows"])
    emit_nat_list(out, "jBlockTowerFoldRounds", bt["fold_rounds"])
    for r in bt["rungs"]:
        emit_rung(out, "jBlockRung", r)
    for s in bt["source_shapes"]:
        key = name_key(s["name"], "jBlockSrc")
        emit_nat(out, f"jBlockSrc{key}WidthLog", s["width_log"])
        emit_rung(out, "jBlockSrc", s)

    out.extend(["/-! ### 7.5 Stage geometry in joint mode -/", ""])
    sg = d113["stage_geometry_joint_mode"]
    emit_stage(out, "jStageInC", sg["in_c"])
    emit_stage(out, "jStageOutC", sg["out_c"])
    ep = sg["input_endpoint"]
    emit_nat(out, "jStageEpDataRows", ep["ep_data_rows"], "Input endpoint data rows (`IncGeo.epDataRows`).")
    emit_nat(out, "jStageEpRows", ep["ep_rows"], "Input endpoint commitment rows (`IncGeo.epRows`).")
    emit_nat(out, "jStageEpLogN", ep["ep_log_n"])
    emit_nat(out, "jStageEpInvRate", ep["inv_rate"])
    emit_nat(out, "jStageEpCheckedCols", ep["checked_cols"])
    emit_nat(out, "jStageEpWords", ep["words"])
    emit_bool(out, "jStageSequentialBoundariesOpened", sg["sequential_boundaries_opened"])

    out.extend(["/-! ### 7.6 Decoder query counts (leaf queries per opened column, plus the path) -/", ""])
    dq = d113["decoder_queries"]
    emit_nat(out, "jDecLeafQueriesPerColumn", dq["leaf_queries_per_column"])
    bm = dq["block_m"]
    emit_nat(out, "jDecBlockMRows", bm["rows"])
    emit_nat(out, "jDecBlockMCheckedCols", bm["checked_cols"])
    emit_nat(out, "jDecBlockMMerkleDepth", bm["merkle_depth"])
    emit_nat(out, "jDecBlockMQueries", bm["queries"], "Block frame decoder (M only).")
    emit_decoder_groups(out, "jDecInC", dq["in_c"])
    emit_decoder_groups(out, "jDecOutC", dq["out_c"])

    out.extend(["/-! ### 7.7 The longest single keyed BLAKE3 input -/", ""])
    lk = d113["longest_keyed_blake3_input"]
    mx = lk["max"]
    emit_nat(out, "jLongestHashInputBytes", mx["bytes"], "Bytes of the longest listed keyed BLAKE3 input.")
    label = mx["label"]
    if not isinstance(label, str) or not label.isascii():
        raise ValueError("longest input label: expected ASCII")
    emit_bytes_def(out, "jLongestHashInputLabelBytes", label.encode("ascii"), "Its transcript label (ASCII).")
    cands = [want_nat(c["bytes"], "candidate.bytes") for c in lk["candidates"]]
    if max(cands) != mx["bytes"]:
        raise ValueError("longest input: max is not the candidates' maximum")
    emit_nat_list(out, "jLongestHashInputCandidatesBytes", cands, "Bytes of every listed candidate.")

    out.extend(["/-! ### 7.8 The request-header family (every policy, `n` and chunk) -/", ""])
    hf = d113["header_family"]
    for word, key in (("shape_len_range", "ShapeLen"), ("params_len_range", "ParamsLen"), ("chunk_len_range", "ChunkLen")):
        lo, hi = hf[word]
        emit_nat(out, f"jHdrFam{key}Min", lo)
        emit_nat(out, f"jHdrFam{key}Max", hi)
    emit_nat(out, "jHdrFamHeaderFitsLhsMax", hf["header_fits_lhs_max"])
    emit_nat(out, "jHdrFamLqMin", hf["lq_min"])
    er = hf["exported_request"]
    emit_nat(out, "jHdrFamExportedN", er["n"])
    emit_nat_list(out, "jHdrFamExportedChunkWords", er["chunk"])
    emit_nat(out, "jHdrFamExportedHeaderFitsLhs", er["header_fits_lhs"])
    for p in hf["policies"]:
        key = policy_key(p["policy_id"])
        pre = f"jHdrFam{key}"
        by_n = p["by_n"]
        ns = [want_nat(b["n"], f"{pre}.n") for b in by_n]
        if ns != list(range(p["n_min"], p["n_max"] + 1)):
            raise ValueError(f"{pre}: by_n does not cover n_min..n_max in order")
        for b in by_n:
            if (b["shape_len"], b["chunk_len"]) != (hf["shape_len_range"][0], hf["chunk_len_range"][0]):
                raise ValueError(f"{pre}: shape or chunk length varies")
        plens = [want_nat(b["params_len"], f"{pre}.params_len") for b in by_n]
        fits = [want_nat(b["header_fits_lhs"], f"{pre}.header_fits_lhs") for b in by_n]
        ch = p["chunks"]
        emit_nat(out, f"{pre}NMin", p["n_min"], f"Policy `{p['policy_id']}`.")
        emit_nat(out, f"{pre}NMax", p["n_max"])
        emit_nat(out, f"{pre}P0", p["p0"])
        emit_nat(out, f"{pre}S", p["s"])
        emit_nat(out, f"{pre}ChunkSize", p["chunk_size"])
        emit_nat(out, f"{pre}ChunkOverlap", p["chunk_overlap"])
        emit_nat(out, f"{pre}ParamsLenMin", min(plens))
        emit_nat(out, f"{pre}ParamsLenMax", max(plens))
        emit_nat(out, f"{pre}HeaderFitsLhsMin", min(fits))
        emit_nat(out, f"{pre}HeaderFitsLhsMax", max(fits))
        emit_nat_list(out, f"{pre}ParamsLenByN", plens, "Parameter-line length at `n = NMin, ..., NMax`.")
        emit_bool(out, f"{pre}ParamsSubstitutionOk", p["params_substitution_ok"])
        emit_bool(out, f"{pre}MultiChunkHeaderEqualsNMaxHeader", p["multi_chunk_header_equals_n_max_header"])
        emit_nat(out, f"{pre}ChunkTotalMax", ch["total_range"][1])
        emit_nat(out, f"{pre}ChunkCountMax", ch["count_range"][1])
        emit_bool(out, f"{pre}EveryChunkHoldsMin", ch["every_chunk_holds_min_of_total_and_size"])


def render_lean(raw_json_bytes: bytes, data: dict[str, Any]) -> str:
    schema = data.get("schema")
    if schema not in (SCHEMA_V1, SCHEMA_V2):
        raise ValueError(f"unsupported JSON schema: {schema!r}")
    is_v2 = schema == SCHEMA_V2
    if is_v2 and not isinstance(data.get("d113"), dict):
        raise ValueError("schema /2 export without a `d113` object")

    json_sha256 = hashlib.sha256(raw_json_bytes).hexdigest()
    prof_ver = data["profile_version"]
    run_hdr = data["run_profile_and_header"]
    hdr_w = run_hdr["header_words"]
    hdr_fit = run_hdr["header_fits"]
    p0 = data["p0"]
    emb_fold = p0["embedding_fold"]
    chk_open = p0["check_opening"]
    stmt_dig = p0["statement_digest"]
    r0 = data["r0"]
    kt = data["keys_and_tags"]
    ei = data["entry_and_input"]
    entry = ei["base_entry"]
    ep_geo = ei["input_endpoint_geometry"]
    dec_p = ei["in_c_decoder_params"]
    inc_len = ei["in_c_part_len"]

    out: list[str] = [
        "/-",
        "AUTO-GENERATED FILE -- DO NOT EDIT BY HAND.",
        "",
        "Generated by `scripts/zk60_gen_j_consts.py` from the deployed Profile J",
        f"({prof_ver}) Rust config export JSON.",
        f"Source JSON SHA-256: {json_sha256}",
        f"Run profile:         {data['run_profile']}",
        f"Block profile:       {data['block_profile']}",
        f"Policy:              {data['policy_id']}",
        f"Leaf rule:           {data['leaf_rule']}",
    ]
    if is_v2:
        out.extend([
            f"Schema:              {schema} (section 7: the `d113` object)",
            "",
            "DEFINITIONS + REQUIRED NON-VACUITY WITNESS: byte lists (`List UInt8`),",
            "`Nat`s, `Int`s, `Bool`s, lists thereof, and the `ZK60.Lib.NonVacuity`",
            "spec/witness required by `lean_gates.rs`. No other theorems, no `sorry`.",
        ])
    else:
        out.extend([
            "",
            "DEFINITIONS + REQUIRED NON-VACUITY WITNESS: byte lists (`List UInt8`),",
            "`Nat`s, `Bool`s, lists thereof, and the `ZK60.Lib.NonVacuity` spec/witness",
            "required by `lean_gates.rs`. No other theorems, no `sorry`.",
        ])
    out.extend([
        "-/",
        "import ZK60Formal.Lib.NonVacuity",
        "",
        "set_option autoImplicit false",
        "",
        "namespace ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ",
        "",
        "/-! ## 1. Provenance and Statement Identity -/",
        "",
    ])

    emit_bytes_def(
        out,
        "jExportJsonSha256Bytes",
        hex_to_bytes(json_sha256, "json_sha256", 32),
        "SHA-256 of the source config export JSON.",
    )
    emit_bytes_def(
        out,
        "jExportProfileSha256Bytes",
        hex_to_bytes(data["export_profile_sha256_hex"], "export_profile_sha256_hex", 32),
        "SHA-256 of the Shieldstral calibration export profile.json.",
    )
    emit_bytes_def(
        out,
        "jTrainedStatementIdentityBytes",
        hex_to_bytes(data["trained_statement_identity_hex"], "trained_statement_identity_hex", 32),
        "BLAKE3 trained statement identity of the deployed run profile.",
    )
    emit_bytes_def(
        out,
        "jRunContextBytes",
        hex_to_bytes(data["context_hex"], "context_hex", 32),
        "Classifier run context digest (variant, layers, label).",
    )

    out.extend(["/-! ## 2. Run Profile and Header Words (`ClsHdrW`) -/", ""])
    domain_bytes = hex_to_bytes(run_hdr["domain_hex"], "domain_hex")
    emit_bytes_def(out, "jRunDomainBytes", domain_bytes, "Run profile domain bytes.")
    emit_nat_def(out, "jRunDomainLen", len(domain_bytes), "Byte length of `jRunDomainBytes` (70 != 35).")
    emit_bool_def(out, "jRunDomainLenNe35", run_hdr["domain_len_ne_35"])

    shape_bytes = hex_to_bytes(hdr_w["shape_hex"], "shape_hex", 88)
    emit_bytes_def(out, "jHdrShapeBytes", shape_bytes, "`ClsHdrW.shape`: 11 u64 LE words (88 bytes).")
    out.append("/-- The 11 u64 header shape words `[l, T, d, f, Hq, Hkv, dh, V, p0, n, suffix_len]`. -/")
    out.append(f"def jHdrShapeWords : List Nat := {fmt_nat_list(hdr_w['shape_words_u64'])}")
    out.append("")
    emit_bytes_def(out, "jHdrInDigBytes", hex_to_bytes(hdr_w["in_dig_hex"], "in_dig_hex", 32), "`ClsHdrW.inDig`: input endpoint spec digest.")
    emit_bytes_def(out, "jHdrPubStBytes", hex_to_bytes(hdr_w["pub_st_hex"], "pub_st_hex", 32), "`ClsHdrW.pubSt`: public statement digest.")
    params_bytes = hex_to_bytes(hdr_w["params_hex"], "params_hex")
    emit_bytes_def(out, "jHdrParamsBytes", params_bytes, "`ClsHdrW.params`: canonical parameter line bytes.")
    emit_nat_def(out, "jHdrParamsLen", len(params_bytes), "Byte length of `jHdrParamsBytes`.")
    emit_bytes_def(out, "jHdrCalibBytes", hex_to_bytes(hdr_w["calib_hex"], "calib_hex", 32), "`ClsHdrW.calib`: calibration digest.")
    emit_bytes_def(out, "jHdrSchedBytes", hex_to_bytes(hdr_w["sched_hex"], "sched_hex", 32), "`ClsHdrW.sched`: schedule digest.")
    chunk_bytes = hex_to_bytes(hdr_w["chunk_hex"], "chunk_hex", 56)
    emit_bytes_def(out, "jHdrChunkBytes", chunk_bytes, "`ClsHdrW.chunk`: 7 u64 LE words (56 bytes).")
    emit_nat_def(out, "jHdrFitsLhs", hdr_fit["lhs"], "`64 + (shape.length + params.length + chunk.length + 84)`.")
    emit_nat_def(out, "jHdrFitsLqMin", hdr_fit["lq_min"], "Minimum `Lq` bound `2^20 = 1,048,576`.")
    emit_bool_def(out, "jHdrFits", hdr_fit["fits"], "Whether the run header fits `Lq >= 2^20`.")
    emit_nat_def(out, "jStartMsgLen", hdr_fit["start_msg_len"], "`12 + domain_len` (`\"hashline-v1/\"`, then the domain).")

    out.extend(["/-! ## 3. Keys and Tags (`DeployedV2Keys` / `KeySepJ`) -/", ""])
    emit_bool_def(out, "jRunKeyPresent", kt["run_key_present"], "Whether `cfg.key` is `some _`.")
    emit_bytes_def(out, "jRunKeyBytes", hex_to_bytes(kt["run_key_hex"], "run_key_hex", 32), "Run transcript key (`stage_tag.transcript_key`).")

    st_tag = kt["stage_tag"]
    emit_bytes_def(out, "jStageTranscriptKeyBytes", hex_to_bytes(st_tag["transcript_key_hex"], "stage.transcript", 32))
    emit_bytes_def(out, "jStageColumnKeyBytes", hex_to_bytes(st_tag["column_key_hex"], "stage.column", 32))
    emit_bytes_def(out, "jStageLeafKeyBytes", hex_to_bytes(st_tag["leaf_key_hex"], "stage.leaf", 32))
    emit_bytes_def(out, "jStageNodeKeyBytes", hex_to_bytes(st_tag["node_key_hex"], "stage.node", 32))
    emit_bool_def(out, "jStageTagLeafNeNode", st_tag["leaf_ne_node"])

    bo_tag = kt["block_opening_profile"]
    emit_bytes_def(out, "jBlockKeyBytes", hex_to_bytes(kt["block_key_hex"], "block_key_hex", 32), "Block tower transcript key (`OPENING_PROFILE`).")
    emit_bytes_def(out, "jBlockOpeningColumnKeyBytes", hex_to_bytes(bo_tag["column_key_hex"], "block_open.column", 32))
    emit_bytes_def(out, "jBlockOpeningLeafKeyBytes", hex_to_bytes(bo_tag["leaf_key_hex"], "block_open.leaf", 32))
    emit_bytes_def(out, "jBlockOpeningNodeKeyBytes", hex_to_bytes(bo_tag["node_key_hex"], "block_open.node", 32))

    jo_tag = kt["joint_opening_profile"]
    emit_bytes_def(out, "jJointKeyBytes", hex_to_bytes(kt["joint_key_hex"], "joint_key_hex", 32), "Joint tower child transcript key (`JOINT_OPENING`).")
    emit_bytes_def(out, "jJointOpeningColumnKeyBytes", hex_to_bytes(jo_tag["column_key_hex"], "joint_open.column", 32))
    emit_bytes_def(out, "jJointOpeningLeafKeyBytes", hex_to_bytes(jo_tag["leaf_key_hex"], "joint_open.leaf", 32))
    emit_bytes_def(out, "jJointOpeningNodeKeyBytes", hex_to_bytes(jo_tag["node_key_hex"], "joint_open.node", 32))

    role_tags = kt["wide_opening_role_tags"]
    for role in ROLE_ORDER:
        rt = role_tags[role]
        emit_bytes_def(out, f"jTowerRole_{role}_TranscriptKeyBytes", hex_to_bytes(rt["transcript_key_hex"], f"{role}.transcript", 32))
        emit_bytes_def(out, f"jTowerRole_{role}_ColumnKeyBytes", hex_to_bytes(rt["column_key_hex"], f"{role}.column", 32))
        emit_bytes_def(out, f"jTowerRole_{role}_LeafKeyBytes", hex_to_bytes(rt["leaf_key_hex"], f"{role}.leaf", 32))
        emit_bytes_def(out, f"jTowerRole_{role}_NodeKeyBytes", hex_to_bytes(rt["node_key_hex"], f"{role}.node", 32))
        emit_bool_def(out, f"jTowerRole_{role}_LeafNeNode", rt["leaf_ne_node"])

    out.extend(["/-! ## 4. `P0` (`NativeWiring.ShieldInstance`) -/", ""])
    emit_bytes_def(out, "jP0EmbeddingDigestBytes", hex_to_bytes(p0["embedding_digest_hex"], "embedding_digest_hex", 32))
    emit_bytes_def(out, "jP0WeightsDigestBytes", hex_to_bytes(p0["weights_digest_hex"], "weights_digest_hex", 32))
    emit_nat_def(out, "jP0EmbVocabV", emb_fold["vocab_size_v"], "Embedding vocabulary size `V = 131072`.")
    emit_nat_def(out, "jP0EmbWidthD", emb_fold["d"])
    emit_nat_def(out, "jP0EmbWidthDPad", emb_fold["d_pad"])
    emit_nat_def(out, "jP0EmbFoldBits", emb_fold["r_emb_bits"])
    emit_nat_def(out, "jP0BosId", emb_fold["bos"])
    emit_nat_def(out, "jP0VerdictRow", emb_fold["verdict_row"])
    emit_nat_def(out, "jP0YesId", emb_fold["yes_id"])
    emit_nat_def(out, "jP0NoId", emb_fold["no_id"])
    emit_nat_def(out, "jP0PadId", emb_fold["pad_id"])
    emit_nat_def(out, "jP0NumSpecial", emb_fold["num_special"])
    emit_nat_def(out, "jP0TemplatePrefixLen", emb_fold["template_prefix_len"])
    emit_nat_def(out, "jP0TemplateSuffixLen", emb_fold["template_suffix_len"])

    emit_nat_def(out, "jP0InRow", p0["in_row"], f"Boundary mask row for IN-C ({int(p0['in_row'])}).")
    emit_nat_def(out, "jP0OutRow", p0["out_row"], f"Boundary mask row for OUT-C ({int(p0['out_row'])}).")
    emit_nat_def(out, "jP0IoIn", p0["io_in"], f"Boundary mask row for block input ({int(p0['io_in'])}).")
    emit_nat_def(out, "jP0IoOut", p0["io_out"], f"Boundary mask row for block output ({int(p0['io_out'])}).")
    emit_bool_def(out, "jP0RowPattern32_34Ok", p0["row_pattern_32_34_ok"])

    emit_nat_def(out, "jP0CheckOpenInCAGroups", chk_open["stage_in_c_a_groups"])
    emit_nat_def(out, "jP0CheckOpenInCHGroups", chk_open["stage_in_c_h_groups"])
    emit_nat_def(out, "jP0CheckOpenInCARows", chk_open["stage_in_c_a_rows"])
    emit_nat_def(out, "jP0CheckOpenInCHRows", chk_open["stage_in_c_h_rows"])
    emit_nat_def(out, "jP0CheckOpenInCLogN", chk_open["stage_in_c_log_n"])
    emit_nat_def(out, "jP0CheckOpenInCEpGroups", chk_open["stage_in_c_ep_groups"])
    emit_nat_def(out, "jP0CheckOpenInCEpDataRows", chk_open["stage_in_c_ep_data_rows"])
    emit_nat_def(out, "jP0CheckOpenInCEpCommitRows", chk_open["stage_in_c_ep_commitment_rows"])
    emit_nat_def(out, "jP0CheckOpenInCEpLogN", chk_open["stage_in_c_ep_log_n"])
    emit_nat_def(out, "jP0CheckOpenOutCAGroups", chk_open["stage_out_c_a_groups"])
    emit_nat_def(out, "jP0CheckOpenOutCHGroups", chk_open["stage_out_c_h_groups"])
    emit_nat_def(out, "jP0CheckOpenOutCARows", chk_open["stage_out_c_a_rows"])
    emit_nat_def(out, "jP0CheckOpenOutCHRows", chk_open["stage_out_c_h_rows"])
    emit_nat_def(out, "jP0CheckOpenOutCLogN", chk_open["stage_out_c_log_n"])
    emit_nat_def(out, "jP0CheckOpenBlockLogN", chk_open["block_log_n"])
    emit_nat_def(out, "jP0CheckOpenBlockOpenedCols", chk_open["block_opened_cols"])
    emit_nat_def(out, "jP0NttLog", chk_open["ntt_log"])

    emit_bytes_def(out, "jP0StmtDigestDomainBytes", hex_to_bytes(stmt_dig["domain_hex"], "stmt_digest.domain_hex"))
    emit_bytes_def(out, "jP0StmtDigestScaleLeBytes", hex_to_bytes(stmt_dig["scale_le_hex"], "stmt_digest.scale_le_hex", 4))
    out.append("/-- Joint boundary layout geometry words `[blocks, planes, sites, width_log, logical_rows, physical_rows, source_pads, source_code_log, fold_rounds]`. -/")
    out.append(f"def jP0StmtDigestGeometry : List Nat := {fmt_nat_list(stmt_dig['geometry_u64'])}")
    out.append("")
    dest_flat = [x for row in stmt_dig["destinations_u32"] for x in row]
    out.append("/-- Flattened joint boundary destination geometries (3 x 4 u32 words). -/")
    out.append(f"def jP0StmtDigestDestinationsFlat : List Nat := {fmt_nat_list(dest_flat)}")
    out.append("")
    emit_nat_def(out, "jP0StmtDigestSitesCount", stmt_dig["sites_count"])
    emit_bytes_def(out, "jP0StmtDigestAtZeroBindingBytes", hex_to_bytes(stmt_dig["zero_binding_digest_hex"], "zero_binding_digest_hex", 32))
    emit_bytes_def(out, "jP0SampleBindingBytes", hex_to_bytes(stmt_dig["sample_binding_hex"], "sample_binding_hex", 32))
    emit_bytes_def(out, "jP0StmtDigestAtSampleBindingBytes", hex_to_bytes(stmt_dig["sample_binding_digest_hex"], "sample_binding_digest_hex", 32))

    block_digests = [hex_to_bytes(h, f"block_digests_hex[{k}]", 32) for k, h in enumerate(p0["block_digests_hex"])]
    out.append("/-- The 26 deployed block public digests (`P0.blockDigest k`, `k < 26`). -/")
    out.append("def jP0BlockDigestsBytes : List (List UInt8) := [")
    for k, raw in enumerate(block_digests):
        comma = "," if k + 1 < len(block_digests) else ""
        out.append(f"  {fmt_byte_list(raw, indent='    ')}{comma}")
    out.append("]")
    out.append("")

    out.extend(["/-! ## 5. `R0` (`WireVerify.PublicRunData`) -/", ""])
    blocks_r0 = r0["blocks"]
    out.append("/-- Per-block `R0.load` digests (26 x 32 bytes). -/")
    out.append("def jR0BlockLoadDigestsBytes : List (List UInt8) := [")
    for k, b in enumerate(blocks_r0):
        raw = hex_to_bytes(b["load_digest_hex"], f"r0.blocks[{k}].load_digest_hex", 32)
        comma = "," if k + 1 < len(blocks_r0) else ""
        out.append(f"  {fmt_byte_list(raw, indent='    ')}{comma}")
    out.append("]")
    out.append("")
    out.append("def jR0BlockLoaded : List Bool := [" + ", ".join(fmt_bool(b["loaded"]) for b in blocks_r0) + "]")
    out.append("")
    out.append("def jR0BlockPassed : List Bool := [" + ", ".join(fmt_bool(b["passed"]) for b in blocks_r0) + "]")
    out.append("")
    out.append("def jR0BlockStageOk : List Bool := [" + ", ".join(fmt_bool(b["stage_ok"]) for b in blocks_r0) + "]")
    out.append("")
    out.append("def jR0BlockLayoutOk : List Bool := [" + ", ".join(fmt_bool(b["layout_ok"]) for b in blocks_r0) + "]")
    out.append("")
    out.append("def jR0BlockGateShifts : List Nat := " + fmt_nat_list([int(b["stage_gate_shift"]) for b in blocks_r0]))
    out.append("")
    emit_bool_def(out, "jR0AllBlocksLoaded", r0["all_blocks_loaded"])
    emit_bool_def(out, "jR0AllBlocksStageOk", r0["all_blocks_stage_ok"])
    emit_bool_def(out, "jR0AllBlocksLayoutOk", r0["all_blocks_layout_ok"])
    emit_bool_def(out, "jR0LegacyStack", r0["legacy_stack"])
    emit_bool_def(out, "jR0InputLayoutOk", r0["input_layout_ok"])
    emit_bool_def(out, "jR0OutputLayoutOk", r0["output_layout_ok"])
    emit_bool_def(out, "jR0TowerOk", r0["tower_ok"])
    emit_bool_def(out, "jR0WireOk", r0["wire_ok"])

    out.extend(["/-! ## 6. Entry Flags, Input Endpoint Geometry, IN-C Decoder and Part Length -/", ""])
    emit_bool_def(out, "jEntryRulingsBuilt", entry["rulings_built"])
    emit_bool_def(out, "jEntryTierOk", entry["tier_ok"])
    emit_nat_def(out, "jEntryFloorBits", entry["floor_bits"])
    emit_nat_def(out, "jEntryMinBitsFloor", entry["min_bits_floor"])
    emit_nat_def(out, "jEntryMinBits", entry["min_bits"])
    emit_nat_def(out, "jEntryBlockCount", entry["block_count"])
    emit_bool_def(out, "jEntryFitsNtt", entry["fits_ntt"])
    emit_nat_def(out, "jEntryNttLog", entry["ntt_log"])
    emit_bool_def(out, "jEntryTablesOk", entry["tables_ok"])
    emit_bool_def(out, "jEntryLegacyStack", entry["legacy_stack"])
    emit_bool_def(out, "jEntryIsJoint", entry["is_joint"])
    emit_bool_def(out, "jEntryFlagsAllOk", entry["entry_flags_all_ok"])

    emit_bool_def(out, "jCfgKeyPresent", ei["cfg_key_present"])
    emit_nat_def(out, "jRInpV", ei["r_inp_v"], "Vocabulary size `R.inp.V = 131072`.")

    emit_nat_def(out, "jInputEpLogCols", ep_geo["log_cols"], "`log2(message_cols) = 8` (`2^8 = 256`).")
    emit_nat_def(out, "jInputEpMessageCols", ep_geo["message_cols"])
    emit_nat_def(out, "jInputEpInvRate", ep_geo["inv_rate"], "Inverse RS rate (`8` -> rate `1/8`).")
    emit_nat_def(out, "jInputEpEncodedCols", ep_geo["encoded_cols"], "Encoded columns (`2048`).")
    emit_nat_def(out, "jInputEpCheckedCols", ep_geo["checked_cols"], "Checked columns (`256`).")
    emit_nat_def(out, "jInputEpMerkleDepth", ep_geo["merkle_depth"], "Merkle tree depth (`11`).")
    emit_nat_def(out, "jInputEpDataRows", ep_geo["data_rows"])
    emit_nat_def(out, "jInputEpCommitmentRows", ep_geo["commitment_rows"])
    emit_nat_def(out, "jInputEpWords", ep_geo["in_ep_words"])

    emit_nat_def(out, "jDecoderCanonModulusP", dec_p["canonicity_field_modulus_p"], "Goldilocks prime `P = 2^64 - 2^32 + 1 = 18446744069414584321`.")
    emit_bool_def(out, "jDecoderCanonEnforced", dec_p["canonicity_enforced_by_reader_fp"])
    emit_nat_def(out, "jDecoderJointInWireLimitBytes", dec_p["joint_in_wire_limit_bytes"])
    emit_nat_def(out, "jDecoderQueriesV1TwoStep", dec_p["decoder_query_count_v1_two_step"], "v1 TwoStep IN-C decoder query count (`15104`).")
    emit_nat_def(out, "jDecoderQueriesV2SaltedColumn", dec_p["decoder_query_count_v2_salted_column"], "v2 SaltedColumn IN-C decoder query count (`14080`).")
    emit_nat_def(out, "jDecoderQueriesActive", dec_p["decoder_query_count_active"])

    emit_nat_def(out, "jInCPreHeaderOps", inc_len["pre_header_ops"])
    out.append(f"def jInCPerSlotOps : List Nat := {fmt_nat_list(inc_len['per_slot_ops'])}")
    out.append("")
    emit_nat_def(out, "jInCSlotsOps", inc_len["slots_ops"])
    emit_nat_def(out, "jInCPreOps", inc_len["pre_ops"])
    emit_nat_def(out, "jInCMaskOps", inc_len["mask_ops"])
    emit_nat_def(out, "jInCAOps", inc_len["a_ops"])
    emit_nat_def(out, "jInCHOps", inc_len["h_ops"])
    emit_nat_def(out, "jInCEpOps", inc_len["ep_ops"])
    emit_nat_def(out, "jInCPartLen", inc_len["total_ops"], "IN-C part transcript operation count (`602`).")
    emit_nat_def(out, "jInCFarReplayOps", inc_len["far_replay_total_ops"], "Far replay operation count `1 + 8 + 2 + 602 = 613`.")

    if is_v2:
        render_d113(out, data["d113"])

    st_tk_head = hex_to_bytes(st_tag["transcript_key_hex"], "stage.transcript", 32)[:4]
    st_tk_head_lit = fmt_byte_list(st_tk_head)
    nv_section = "8" if is_v2 else "7"
    out.extend([
        f"/-! ## {nv_section}. Non-Vacuity Spec and Witness (`ZK60.Lib.NonVacuity`) -/",
        "",
        "/-- Non-vacuity spec tied to the exported deployed Profile J constants, with",
        "explicit failure controls (`domainLen != 35`, `inRow != 32` per FINDING-CFG-1,",
        "`stageLeafKey != stageNodeKey`, and `inCPartLen != 605`). -/",
        "def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where",
        "  Fixture := List UInt8 × Nat × Nat × Nat × Nat × Nat × Nat × List UInt8",
        "  premises cfg :=",
        "    cfg = (jRunDomainBytes, jRInpV, jInCPartLen, jP0InRow, jP0IoIn, jP0IoOut, jP0OutRow, jStageLeafKeyBytes) ∧",
        "    jEntryFlagsAllOk = true ∧",
        "    jR0AllBlocksLoaded = true ∧",
        "    jR0AllBlocksStageOk = true ∧",
        "    jR0AllBlocksLayoutOk = true ∧",
        "    jCfgKeyPresent = true ∧",
        "    jDecoderCanonEnforced = true ∧",
        "    jHdrFitsLhs ≤ jHdrFitsLqMin",
        "  honestAccepts cfg :=",
        "    let (dom, v, incLen, inR, ioIn, ioOut, outR, leafKey) := cfg",
        "    dom.length = jRunDomainLen ∧",
        "    dom.length ≠ 35 ∧",
        f"    v = {int(ei['r_inp_v'])} ∧",
        f"    incLen = {int(inc_len['total_ops'])} ∧",
        f"    inR = {int(p0['in_row'])} ∧ ioIn = {int(p0['io_in'])} ∧ ioOut = {int(p0['io_out'])} ∧ outR = {int(p0['out_row'])} ∧",
        "    inR ≠ 32 ∧",
        "    jP0RowPattern32_34Ok = false ∧",
        "    leafKey.length = 32 ∧",
        "    leafKey ≠ jStageNodeKeyBytes ∧",
        f"    jStageTranscriptKeyBytes.take 4 = {st_tk_head_lit} ∧",
        f"    jDecoderQueriesV1TwoStep = {int(dec_p['decoder_query_count_v1_two_step'])} ∧",
        f"    jDecoderQueriesV2SaltedColumn = {int(dec_p['decoder_query_count_v2_salted_column'])} ∧",
        f"    jP0BlockDigestsBytes.length = {len(block_digests)} ∧",
        f"    jR0BlockLoadDigestsBytes.length = {len(blocks_r0)} ∧",
        "    incLen ≠ 605",
        "",
        "/-- Non-vacuity witness for `nonVacuitySpec`, proved by `rfl` and `decide` (no extra axioms). -/",
        "theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=",
        "  ⟨(jRunDomainBytes, jRInpV, jInCPartLen, jP0InRow, jP0IoIn, jP0IoOut, jP0OutRow, jStageLeafKeyBytes),",
        "    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩,",
        "    ⟨rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, by decide⟩⟩",
        "",
        "end ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ",
        "",
    ])
    return "\n".join(out)


def generate_from_file(json_path: Path) -> str:
    raw = json_path.read_bytes()
    data = json.loads(raw.decode("utf-8"))
    return render_lean(raw, data)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate JDeployedConstsJ.lean from j_v2_config.json.")
    parser.add_argument("--input", type=Path, default=DEFAULT_JSON, help="Input config JSON path.")
    parser.add_argument("--output", type=Path, default=DEFAULT_OUT, help="Output Lean file path.")
    args = parser.parse_args(argv)

    rendered = generate_from_file(args.input)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(rendered.encode("utf-8"))
    out_sha = hashlib.sha256(rendered.encode("utf-8")).hexdigest()
    in_sha = hashlib.sha256(args.input.read_bytes()).hexdigest()
    print(f"generated {args.output.name} ({len(rendered.encode('utf-8'))} B, sha256={out_sha}) from {args.input.name} (sha256={in_sha})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
