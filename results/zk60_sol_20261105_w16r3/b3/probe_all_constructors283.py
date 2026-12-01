#!/usr/bin/env python3
"""All original constructor bodies and actual two-mode B2 field expressions."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

from native_all_constructor_source282 import native_source
from d78_block_geometry230 import derive_block_geometry, HOSTS
from d78_block_descriptors243 import logical_draw_counts
from d78_block_tables249 import derive_table_order
from d78_block_polynomials264 import evaluate_family
from d78_block_hosts232 import host_draw_plan
from d78_expression_cases271 import public_inputs
from d78_capture_program159 import ZERO, field, add, mul
from d78_public_transcript186 import require, Transcript
from d78_blake3_primitive184 import Blake3Primitive

HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def derive_case(case, scaled):
    native = case["all_case"]
    profile, base, gate, wrho = (case[k] for k in ("profile", "base", "gate", "wrho"))
    g = derive_block_geometry(profile, base=base, gate_shift=gate, wrho_s=wrho)
    counts = logical_draw_counts(g)
    require([len(v) for v in native["draws"]] == counts, "all native constructor draw counts")
    require(len(native["physical"]) == len(g["physical_slots"]), "all native physical schedule count")
    stage = {"arguments": []}
    for at, (observed, plan) in enumerate(zip(native["physical"], g["physical_slots"])):
        members = plan["members"]
        require([observed[k] for k in ("members", "main", "extension", "degree")] ==
                [members, plan["main"], plan["ext"], plan["degree"]], "all native physical geometry")
        stage["arguments"].append({"slot": at, "members": members, "main": plan["main"],
            "extension": plan["ext"], "degree": plan["degree"],
            "definition_challenges": [v for s in members for v in native["draws"][s]],
            "families": [{"logical_slot": s, "definition_challenges": native["draws"][s]} for s in members],
            "batch_weights": observed["weights"], "batch_point": observed["tau"],
            "rho": [[j + 5, j + 7] for j in range(plan["main"] + plan["ext"])]})
    g, index, draws, points, families = derive_table_order(stage, profile, base=base, gate_shift=gate,
        wrho_s=wrho, equality_scaled=scaled)
    points.update({k: field(native[k]) for k in ("alpha", "beta", "gamma", "g_exp", "g_act")})
    g["aligned"] = {"product": {"shift": 16}}
    return g, index, draws, points, families


def table_summary(table):
    kind = table["kind"]
    if kind in ("eq", "eq_scaled"):
        return {k: table[k] for k in ("kind", "point", "start", *(('scale',) if kind == "eq_scaled" else ()))}
    if kind == "public":
        return {"kind": kind, "len": 1 << table["local_main"]}
    return {"kind": kind}


def main():
    started = time.monotonic()
    out = HERE / "d78-all-constructors283"
    out.mkdir()
    root = HERE / "source-d78-188/hashline/src/private_block"
    source = out / "fixture.rs"
    source.write_text(native_source(root))
    previous = json.loads((HERE / "D78_W16_CONSTRUCTOR_NATIVE_PARITY_279.json").read_text())
    core = next(Path(p) for p in previous["pins"] if p.endswith(".rlib"))
    require(sha(core) == previous["pins"][str(core)], "pinned native core")
    build = subprocess.run(["rustc", "--edition=2021", "-O", "-C", "codegen-units=1", "-C", "lto=fat",
        "--extern", "zkp_core=" + str(core), "-L", "dependency=" + str(core.parent), str(source),
        "-o", str(out / "fixture")], capture_output=True, text=True, timeout=45)
    (out / "build.log").write_text(build.stdout + build.stderr)
    require(build.returncode == 0, build.stderr[-7000:])
    shapes = logical = physical = comparisons = native_draws = metadata_tables = 0
    paired = {}
    progress = out / "progress.jsonl"
    with progress.open("x") as stream, Blake3Primitive() as primitive:
        transcript = Transcript(primitive, b"public-native-all-283")
        expected_draws, expected_states = [], {0: list(transcript.state)}
        for i in range(2048):
            expected_draws.append(transcript.challenge_fp2())
            expected_states[i + 1] = list(transcript.state)
        for scaled in (False, True):
            label = "scaled" if scaled else "outer"
            run = subprocess.run([str(out / "fixture")], env={**os.environ, "HL_B2_EQ_SCALED": "1" if scaled else "0"},
                capture_output=True, text=True, timeout=45)
            (out / (label + ".jsonl")).write_text(run.stdout)
            (out / (label + ".log")).write_text(run.stderr)
            require(run.returncode == 0, run.stderr[-3000:])
            shape_at = 0
            for line in run.stdout.splitlines():
                case = json.loads(line)
                if not case["valid"]:
                    continue
                native = case["all_case"]
                require(native["scaled"] is scaled, "native complete constructor mode")
                g, index, draws, points, families = derive_case(case, scaled)
                flat = [field(v) for s in range(23) for v in native["draws"][s]]
                require(flat == expected_draws[:len(flat)] and native["counter"] == len(flat)
                        and native["state"] == expected_states[len(flat)], "native complete constructor challenge stream")
                native_draws += len(flat)
                require(len(native["logical"]) == 23, "native logical constructor census")
                by_member = {row["logical_slot"]: row for rows in families for row in rows}
                for member, observation in enumerate(native["logical"]):
                    require(observation["member"] == member, "native logical order")
                    row = by_member[member]
                    recipe = []
                    for t in row["tables"]:
                        t = dict(t)
                        if t["kind"] == "eq_scaled":
                            t["kind"] = "eq"
                            del t["scale"]
                        if member in (14, 15, 17, 21, 22) and t["label"] == "zero":
                            n = g["logical_slots"][member]["main"]
                            t["point"] = [list(v) for v in (draws[member][:n] if member == 17 else draws[member][-n:])]
                        recipe.append(t)
                    require(observation["tables"] == [table_summary(t) for t in recipe], "native logical table order/equalities")
                    require(sum(observation["requests"]) == len(draws[member]), "native logical challenge requests")
                    for trial, expected in enumerate(observation["values"]):
                        values = public_inputs(observation["vector_case"], trial, len(recipe))
                        value = evaluate_family(g, index, points, draws, member, recipe, values, native["norm"])
                        require(value == field(expected), f"native logical expression {member} trial{trial}")
                        comparisons += 1
                    logical += 1
                    metadata_tables += len(recipe)
                for at, (observation, rows) in enumerate(zip(native["physical"], families)):
                    recipe = [t for row in rows for t in row["tables"]]
                    require(observation["tables"] == [table_summary(t) for t in recipe], "native physical table order/equalities")
                    for trial in range(16):
                        values = public_inputs(observation["vector_case"], trial, len(recipe))
                        encoded = [mul(v, field(t["scale"])) if t["kind"] == "eq_scaled" else v for v, t in zip(values, recipe)]
                        answers = []
                        for inputs in (values, encoded):
                            value = ZERO
                            for row in rows:
                                part = evaluate_family(g, index, points, draws, row["logical_slot"], row["tables"],
                                    inputs[row["table_first"]:row["table_end"]], native["norm"])
                                value = add(value, mul(row["residual_weight"], part))
                            answers.append(value)
                        require(answers == [field(observation["raw"][trial]), field(observation["encoded"][trial])],
                                f"native actual physical expression {at} trial{trial}")
                        key = (shape_at, at, trial)
                        if scaled:
                            require(paired.pop(key) == answers[1], "actual native B2 mode equivalence")
                        else:
                            paired[key] = answers[1]
                        comparisons += 2
                    physical += 1
                    metadata_tables += len(recipe)
                shapes += 1
                shape_at += 1
                if shape_at % 64 == 0:
                    event = {"scaled": scaled, "shape": shape_at, "checks": comparisons,
                             "wall_seconds": time.monotonic() - started}
                    stream.write(json.dumps(event) + "\n")
                    stream.flush()
                    print(json.dumps(event), flush=True)
    require(shapes == 768 and logical == 17664 and physical == 15872 and not paired, "complete native constructor coverage")
    require(sha(core) == previous["pins"][str(core)], "cached core changed")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss + resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    require(peak < 1536 * 1024**2, "complete native constructor resource bound")
    files = [Path(__file__), HERE / "native_all_constructor_source282.py", HERE / "d78_block_polynomials264.py",
             HERE / "D78_W16_CONSTRUCTOR_NATIVE_PARITY_279.json", HERE / "D78_W16_CONSTRUCTOR_FALSIFIERS_281.json",
             HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_277.json", HERE / "SOURCE-d78-188.json", core,
             root / "argument.rs", root / "layout.rs", *[p for p in out.iterdir() if p.is_file()]]
    report = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "ALL_NATIVE_CONSTRUCTOR_BODIES_AND_ACTUAL_B2_EXPRESSIONS_PASS", "native_shape_mode_cases": shapes,
        "logical_constructors": logical, "actual_physical_definitions": physical, "field_expression_checks": comparisons,
        "constructor_challenges_replayed": native_draws, "table_metadata_entries": metadata_tables,
        "host_requests": 0, "wall_seconds": time.monotonic() - started,
        "combined_parent_child_peak_rss_upper_bound_bytes": peak, "proof_or_privacy_acceptance": False,
        "scope": "All23original logical constructor bodies execute sequentially: base match arms extracted verbatim plus original W16 changed functions. Fixture dispatcher and public Shape/Layout/model inputs bypass native admission; explicit zero-column accuracy_fold adapter replaces seven matrix folds, so model/matrix arithmetic is not qualified. Native B/private allocations,pad/Geom/lookup/public-column builders,compact F,logical polynomials and original compose_zero_batch execute. Actual definitions compose in both B2 modes and match source264 at arbitrary table inputs. No placeholder logical draws: all native constructor challenges and the final state are independently replayed from an unkeyed public definition-only stream,without proof absorbs. This is not the full proof FS schedule or a serialized generic proof. Model provenance,full native admission,matrix folds,rank/privacy/trained8B/project acceptance remain open.",
        "pins": {str(p.relative_to(HERE) if p.is_relative_to(HERE) else p): sha(p) for p in files}}
    with (HERE / "D78_ALL_CONSTRUCTOR_NATIVE_PARITY_283.json").open("x") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ("status", "native_shape_mode_cases", "logical_constructors",
        "actual_physical_definitions", "field_expression_checks", "wall_seconds", "combined_parent_child_peak_rss_upper_bound_bytes")}))


if __name__ == "__main__":
    main()
