#!/usr/bin/env python3
"""Stream native actual constructor descriptors against independent243/249.

No model/witness arrays are used. Native descriptor and fanout arithmetic run;
the synthetic descriptor point/claim counters do not qualify an actual proof
ledger. This checker executes only as a fixed guarded297 runtime leaf.
"""
import argparse
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

from probe_all_constructors283 import derive_case
from d78_block_geometry230 import BASE
from d78_token_descriptors227 import exact_equal
from d78_capture_program159 import field, complement, product
from d78_public_transcript186 import require

HERE = Path(__file__).resolve().parent
OUT = HERE / "d78-native-private297"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def private_parts(table):
    return table["parts"] if table["kind"] == "private_fanout" else [table]


def private_tables(tables):
    return [t for t in tables if t["kind"] in ("private", "private_fanout")]


def logical_recipe(tables):
    tables = copy.deepcopy(private_tables(tables))
    parts = [p for table in tables for p in private_parts(table)]
    starts = {}
    for p in parts:
        starts[p["role"]] = min(starts.get(p["role"], p["claim"]), p["claim"])
    terminal = min(p["terminal"] for p in parts)
    for p in parts:
        p["claim"] -= starts[p["role"]]
        p["terminal"] -= terminal
    return tables


def weight_trials(table, main):
    points = [[(0, 0)] * main, [(1, 0)] * main,
              [(0, 0) if j % 2 == 0 else (1, 0) for j in range(main)],
              [(j + 5, j + 7) for j in range(main)]]
    answers = []
    for point in points:
        feature = [field(c["fixed"]) if "fixed" in c else complement(point[c["flip"]]) if "flip" in c else point[c["rho"]]
                   for c in table["coordinates"][table["feature_start"]:]]
        answers.append([list(product(feature[j] if prefix["prefix"] >> (prefix["prefix_len"] - 1 - j) & 1 else complement(feature[j])
                                     for j in range(prefix["prefix_len"]))) for prefix in table["prefixes"]])
    return answers


def check_tables(observed, expected, main):
    require(type(observed) is list and len(observed) == len(expected), "native private descriptor table count")
    counts = {"parts": 0, "fanouts": 0, "fanout_parts": 0, "weight_trials": 0}
    for actual, source in zip(observed, expected):
        actual = copy.deepcopy(actual)
        wanted = {k: v for k, v in source.items() if k != "label"}
        if source["kind"] == "private_fanout":
            trials = actual.pop("native_weight_trials", None)
            require(exact_equal(trials, weight_trials(source, main)), "native fanout weight trials")
            counts["fanouts"] += 1
            counts["fanout_parts"] += len(source["parts"])
            counts["weight_trials"] += 4 * len(source["parts"])
        require(exact_equal(actual, wanted), "native private descriptor fields")
        counts["parts"] += len(private_parts(source))
    return counts


def check_case(case, scaled):
    native = case["all_case"]
    require(native["scaled"] is scaled, "native descriptor B2 mode")
    g, _, _, _, families = derive_case(case, scaled)
    by_member = {row["logical_slot"]: row for rows in families for row in rows}
    counts = {"logical_parts": 0, "physical_parts": 0, "logical_fanouts": 0, "physical_fanouts": 0,
              "logical_fanout_parts": 0, "physical_fanout_parts": 0, "native_weight_values": 0}
    physical = []
    require(len(native["logical"]) == 23 and len(native["physical"]) == len(families), "native descriptor definition census")
    for member, observation in enumerate(native["logical"]):
        require(type(observation["member"]) is int and observation["member"] == member, "native descriptor logical order")
        expected = logical_recipe(by_member[member]["tables"])
        actual = private_tables(observation["tables"])
        found = check_tables(actual, expected, g["logical_slots"][member]["main"])
        counts["logical_parts"] += found["parts"]
        counts["logical_fanouts"] += found["fanouts"]
        counts["logical_fanout_parts"] += found["fanout_parts"]
        counts["native_weight_values"] += found["weight_trials"]
    for at, (observation, rows) in enumerate(zip(native["physical"], families)):
        expected = private_tables([t for row in rows for t in row["tables"]])
        actual = private_tables(observation["tables"])
        found = check_tables(actual, expected, g["physical_slots"][at]["main"])
        require(found["parts"] == g["physical_slots"][at]["terms"], "native physical terminal census")
        physical.append(actual)
        counts["physical_parts"] += found["parts"]
        counts["physical_fanouts"] += found["fanouts"]
        counts["physical_fanout_parts"] += found["fanout_parts"]
        counts["native_weight_values"] += found["weight_trials"]
    return g, families, physical, counts


def controls(case, scaled):
    native = case["all_case"]
    changes = []
    # Controls mutate actual observations and retain all other generated fields.
    private_at = next((a, t) for a, obs in enumerate(native["physical"]) for t, tab in enumerate(obs["tables"]) if tab["kind"] == "private")
    a, t = private_at
    for key in ("claim", "terminal", "part", "local_main", "log_size", "mask_row", "extension_round"):
        changes.append(("physical " + key, a, t, lambda tab, key=key: tab.__setitem__(key, tab[key] + 1)))
    changes += [("physical role", a, t, lambda tab: tab.__setitem__("role", "H" if tab["role"] == "A" else "A")),
                ("slice offset", a, t, lambda tab: tab["slices"][0].__setitem__("offset", tab["slices"][0]["offset"] + 1)),
                ("slice coefficient", a, t, lambda tab: tab["slices"][0]["coefficient"].__setitem__(0, 2)),
                ("coordinate", a, t, lambda tab: tab["coordinates"].__setitem__(0, {"fixed": [0, 0]})),
                ("boolean claim", a, t, lambda tab: tab.__setitem__("claim", bool(tab["claim"])))]
    fanout = next(((a, t) for a, obs in enumerate(native["physical"]) for t, tab in enumerate(obs["tables"]) if tab["kind"] == "private_fanout"), None)
    if fanout:
        a, t = fanout
        for key in ("feature_start", "feature_log"):
            changes.append(("fanout " + key, a, t, lambda tab, key=key: tab.__setitem__(key, tab[key] + 1)))
        changes += [("fanout prefix", a, t, lambda tab: tab["prefixes"][0].__setitem__("prefix", 1)),
                    ("fanout part mask", a, t, lambda tab: tab["parts"][1].__setitem__("mask_row", tab["parts"][1]["mask_row"] + 1)),
                    ("fanout prefix weight", a, t, lambda tab: tab["weights"][0].__setitem__(0, 0)),
                    ("fanout native weight trial", a, t, lambda tab: tab["native_weight_trials"][0][0].__setitem__(0, 0))]
    traces = []
    for label, a, t, change in changes:
        altered = copy.deepcopy(case)
        change(altered["all_case"]["physical"][a]["tables"][t])
        try:
            check_case(altered, scaled)
        except ValueError as error:
            require(str(error) in ("native private descriptor fields", "native fanout weight trials"), "descriptor control failed elsewhere: " + str(error))
            traces.append({"control": label, "message": str(error)})
        else:
            raise ValueError("altered descriptor admitted: " + label)
    return traces


def main(mode):
    started = time.monotonic()
    output = OUT / (mode + ".qualification.json")
    require(not output.exists(), "descriptor qualification exists")
    scaled = mode == "scaled"
    spec = json.loads((HERE / "D78_NATIVE_PRIVATE_BATCH_297_SPEC.json").read_text())
    for name, expected in spec["pins"].items():
        path = Path(name) if Path(name).is_absolute() else HERE / name
        require(sha(path) == expected, "descriptor runtime input pin")
    require(sha(OUT / "fixture") == json.loads((OUT / "binary.json").read_text())["sha256"], "descriptor binary pin")
    counts = {}; cases = []; traces = []; samples = []
    with (OUT / (mode + ".native.log")).open("x") as stderr:
        env = {**os.environ, "HL_B2_EQ_SCALED": "1" if scaled else "0", "RAYON_NUM_THREADS": "1"}
        child = subprocess.Popen([str(OUT / "fixture")], stdout=subprocess.PIPE, stderr=stderr, text=True, env=env)
        try:
            stream_hash = hashlib.sha256()
            for line in child.stdout:
                stream_hash.update(line.encode())
                case = json.loads(line)
                if not case["valid"]:
                    continue
                try:
                    g, families, physical, found = check_case(case, scaled)
                    for key, value in found.items():
                        counts[key] = counts.get(key, 0) + value
                    descriptor_hash = hashlib.sha256(json.dumps(physical, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
                    cases.append({**{k: case[k] for k in ("profile", "base", "gate", "wrho")}, "physical_descriptor_sha256": descriptor_hash, **found})
                    if case["gate"] == 18 and case["wrho"] == 17 and case["base"] == BASE:
                        traces += [{"profile": case["profile"], **row} for row in controls(case, scaled)]
                        samples.append({**{k: case[k] for k in ("profile", "base", "gate", "wrho")}, "physical_private": physical})
                    if len(cases) % 64 == 0:
                        print(json.dumps({"mode": mode, "cases": len(cases), "wall_seconds": time.monotonic() - started}), flush=True)
                except BaseException:
                    with (OUT / (mode + ".failure.json")).open("x") as f:
                        json.dump(case, f)
                    raise
            require(child.wait(timeout=10) == 0, "native descriptor child failed")
        finally:
            if child.poll() is None:
                child.kill()
                child.wait(timeout=10)
            child.stdout.close()
    require(len(cases) == 384 and len(samples) == 3, "descriptor axis/sample coverage")
    require(counts["logical_fanouts"] == counts["physical_fanouts"] == 128, "native compact fanout cases")
    require(counts["logical_fanout_parts"] == counts["physical_fanout_parts"] == 384, "native compact part count")
    require(len(traces) == 42, "descriptor refusal coverage")
    sample_path = OUT / (mode + ".samples.json")
    with sample_path.open("x") as f:
        json.dump(samples, f)
        f.write("\n")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss + resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    require(peak < 1536 * 1024**2, "descriptor runtime resource cap")
    report = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "status": "ACTUAL_NATIVE_PRIVATE_DESCRIPTORS_AND_FANOUT_WEIGHTS_PASS",
              "mode": mode, "shape_cases": len(cases), **counts, "named_refusals": len(traces), "controls": traces,
              "case_metadata": cases, "native_output_sha256": stream_hash.hexdigest(),
              "wall_seconds": time.monotonic() - started, "combined_parent_child_peak_rss_upper_bound_bytes": peak,
              "scope": "All23original constructor bodies and native compose_zero_batch execute across384axes in this mode.243/249independently derive every private slice/role/coordinate/mask/extension/claim/terminal/part/local-main field.128compactdownfanouts/384parts match;native Priv::part_weights executes at4public points including Boolean corners and extension points. Logical claim/terminal indices are rebased per isolated constructor;physical indices accumulate across actual composed definitions in fixture order. Claim counters and rho points are synthetic;actual Acc/SlotProof/capture-ledger matching and native define/model admission remain open. Zero matrix-fold and synthetic model facades from282 remain explicit. No oracle/private input/model matrix is used or saved. No full proof FS/privacy/project acceptance.",
              "pins": {**spec["pins"], str((OUT / "fixture").relative_to(HERE)): sha(OUT / "fixture"),
                       str(sample_path.relative_to(HERE)): sha(sample_path)}}
    with output.open("x") as f:
        json.dump(report, f, indent=2)
        f.write("\n")
    print(json.dumps({k: report[k] for k in ("status", "mode", "shape_cases", "logical_parts", "physical_parts", "physical_fanouts", "native_weight_values", "named_refusals", "wall_seconds", "combined_parent_child_peak_rss_upper_bound_bytes")}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("outer", "scaled"), required=True)
    main(parser.parse_args().mode)
