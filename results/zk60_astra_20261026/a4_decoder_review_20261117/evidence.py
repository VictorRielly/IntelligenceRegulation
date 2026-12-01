"""Compare the native proof and replay logs against stored frames and numerical fixtures."""
import hashlib
import json
import re
from pathlib import Path

from receipt_audit import CASES, ROLES, inspect, require

HEX = r"[0-9a-f]{64}"


def events(log, tag):
    # libtest prefixes the first println! with its test name and three dots.
    return [line.partition(tag + " ")[2] for line in log.splitlines() if tag + " " in line]


def fields(row):
    pairs = [token.split("=", 1) for token in row.split()]
    require(all(len(pair) == 2 for pair in pairs), "malformed evidence field")
    mapping = dict(pairs)
    require(len(mapping) == len(pairs), "duplicate evidence field")
    return mapping


def single(log, tag):
    found = events(log, tag)
    require(len(found) == 1, f"expected one {tag} row")
    return fields(found[0])


def by_role(log, tag, case, roles):
    rows = [fields(row) for row in events(log, tag)]
    require([r["role"] for r in rows] == list(roles) and all(r["case"] == case for r in rows),
            f"incomplete {tag} coverage for {case}")
    return dict(zip(roles, rows))


def check_assigned(log, expected):
    trace = [fields(row) for row in events(log, "IMAGE_DECODER_PLANE")]
    references = [fields(row) for row in events(log, "IMAGE_DECODER_ASSIGNED_REFERENCE")]
    require([r["name"] for r in trace] == [r["name"] for r in references] == list(expected),
            "reference plane names or order changed")
    for before, after in zip(trace, references):
        entry = expected[after["name"]]
        require(int(before["matched_words"]) == int(after["words"]) == entry["words"] and
                after["sha256"] == entry["sha256"], "assigned numerical reference differs")
    planes = [fields(row) for row in events(log, "IMAGE_DECODER_ASSIGNED_PLANE")]
    require(planes and [int(r["index"]) for r in planes] == list(range(len(planes))),
            "assigned plane count or index sequence")
    require(len({p["name"] for p in planes}) == len(planes), "duplicate assigned plane name")
    empty_sha = hashlib.sha256(b"").hexdigest()
    require(all(int(p["words"]) >= 0 and re.fullmatch(HEX, p["sha256"]) and
                (int(p["words"]) == 0) == (p["sha256"] == empty_sha) for p in planes),
            "assigned plane extent or digest")
    summary = single(log, "IMAGE_DECODER_ASSIGNED")
    require(summary == dict(matched_words="40734216", assigned_planes=str(len(planes)), endpoint_input_words=str(256*4096),
            padded_exp_words=str(32*256*256), output_selector_checked="true", trace_read="false"),
            "assigned witness geometry differs")
    controls = single(log, "IMAGE_DECODER_ASSIGNED_AUDIT_CONTROLS")
    require(controls["positions"] == "first_and_last_active" and controls["endpoint_padding"] == "true"
            and controls["witness_restored"] == "true" and controls["forged_proof_claim"] == "false"
            and int(controls["word_checks"]) == 32 and int(controls["remainder_limbs"]) >= 18
            and int(controls["count"]) == 32 + 2 * int(controls["remainder_limbs"]) + 7,
            "witness sensitivity checks incomplete")
    return planes


def refusal_reasons(log, tag, case):
    reasons = {}
    for row in events(log, tag):
        head, sep, reason = row.partition(" reason=")
        meta = fields(head)
        require(sep and reason and meta["case"] == case and meta["role"] not in reasons,
                f"invalid {tag} refusal")
        reasons[meta["role"]] = reason
    require(list(reasons) == list(ROLES[1:]), "forged receipt coverage")
    slots = [15, 16, 16, 14, 18, 18, 14, 17, 15]
    for role, slot in zip(ROLES[1:10], slots):
        require(f"slot {slot} [" in reasons[role], f"{role} failed outside its declared slot")
    for role in ("Nr", "Ms"):
        require(reasons[role].startswith("H: pcs zk: group ") and
                reasons[role].endswith(": <v, c> != combined claim"), "range rejection location")
    return reasons


def audit_case(attempt, directory, case, expected):
    logs = [(attempt / f"{stage}_{case}" / "leaf.log").read_text()
            for stage in ("honest", "forgeries", "fresh")]
    honest, forged, fresh = logs
    planes = check_assigned(honest, expected)
    require(check_assigned(forged, expected) == planes, "honest witness before forgery differs")
    honest_summary = single(honest, "IMAGE_DECODER_PROOF")
    require(honest_summary["case"] == case and honest_summary["wire_controls"] == "12"
            and honest_summary["raw_receipts_retained"] == "true", "honest wire controls")
    require(single(forged, "IMAGE_DECODER_FORGERIES") == dict(case=case, count="15",
            scalar_preserving_global_lookup="2", endpoint_padding="4"), "forgery summary")
    saved = by_role(honest, "IMAGE_DECODER_SAVED", case, ROLES[:1])
    saved.update(by_role(forged, "IMAGE_DECODER_SAVED", case, ROLES[1:]))
    replayed = by_role(fresh, "IMAGE_DECODER_FRESH", case, ROLES)
    final = single(fresh, "IMAGE_DECODER_FRESH_CASE")
    fresh_pid = int(final.pop("pid"))
    require(final == dict(case=case, honest="1", forged="15", wire_controls="12",
            model_context_controls="2", table_controls="6", witness_loaded="false"), "fresh summary")
    tables = [fields(row) for row in events(fresh, "IMAGE_DECODER_TABLE_CONTROL")]
    require([r["table"] for r in tables] == ["rope_cos","rope_sin","exp","silu_0","silu_1","silu_2"]
            and [r["rejected_at"] for r in tables] == ["block_digest"]*3 + ["registered_member"]*3,
            "public table controls")
    errors = refusal_reasons(forged, "IMAGE_DECODER_FORGED", case)
    require(errors == refusal_reasons(fresh, "IMAGE_DECODER_FRESH_REFUSAL", case),
            "fresh verifier disagrees about a saved forgery")
    pids = {int(saved["honest"]["pid"]), int(saved["Rq"]["pid"]), fresh_pid}
    require(len(pids) == 3 and min(pids) > 0, "distinct proof, forgery and replay processes required")
    context = hashlib.sha256(b"Astra image decoder real149 T256 development/2").hexdigest()
    evidence = []
    for role in ROLES:
        row, replay = saved[role], replayed[role]
        info = inspect(directory / f"{case}.{role}.bin", case, role)
        keys = ["case", "role", "position", "frame_bytes", "file_bytes", "frame_sha256", "file_sha256",
                "model", "context", "input_root", "output_root"]
        require(all(str(info[k]) == row[k] for k in keys), "saved file and proof process disagree")
        require(all(str(info[k]) == replay[k] for k in ("frame_sha256","file_sha256","frame_bytes","file_bytes")),
                "saved file and fresh process disagree")
        require(row["pid"] == saved["honest" if role == "honest" else "Rq"]["pid"],
                "saving process changed")
        require(info["context"] == context and info["model"] == saved["honest"]["model"], "model or context")
        require(replay["verifier"] == ("ACCEPT" if role == "honest" else "REJECT") and
                replay["witness_loaded"] == replay["roots_independently_reconstructed"] == "false",
                "ordinary verifier outcome differs")
        if role == "honest":
            require(honest_summary["sha256"] == info["frame_sha256"] and
                    int(honest_summary["bytes"]) == info["frame_bytes"], "honest proof digest")
        evidence.append(info)
    return dict(case=case, assigned_planes=len(planes), reference_words=40734216,
                public_table_controls=tables, processes=sorted(pids), receipts=evidence,
                refusal_reasons=errors)
