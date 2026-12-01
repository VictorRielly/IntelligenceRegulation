"""Qualify the exact four-part speed/d84-3 commit, then measure both proof streams."""
import argparse
import fcntl
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_speed_batch2 as previous
import batch2_trained_controls as controls
import measure_d65_pair as stream
import d86_inference
from boundary_run import REPO, require, sha
from check_integration import NATIVE, extract_sources, git
from check_revision2_integration import read, suite_counts
from collect_batch2_gate import guard, parity, record
from profile_revision2 import CRATES
from run_trained import full_source_hash
import batch3_archive_gate as archives
import run_batch3_column_gate as column_gate
import run_batch3_cpu_profile as cpu_gate
from release_coin_checks import release_evidence

AGY = REPO/"results/zk60_agy_b6b_speed_20261129"
BASELINE = HERE/"D65_MATCHED_STREAM.json"
BF16 = HERE/"D86_BF16_RESULT.json"
BASE_GATE = HERE/"D84_BATCH2_INTEGRATION_GATE.json"
TEST_FILES = {"b6b_bat_metal_eq.rs":"aeb629a8176357cb547ffd956b0398b75703c6396c9f09394db286e9e52bd8f0",
              "b6b_first_fold_metal_eq.rs":"c8ba0debed5cbfbbf65b2f2c1d8952103e5d17ca7149b49eb1c3cb25e6dc2216"}
MATCHED_TEST = "b6b_first_fold_metal_eq_v2.rs"
MATCHED_TEST_SHA = "ce7279f39e869e6316d765ed4ae3e5faabd98411750e5f7a81c74bbe4f72d174"
MATCHED_COINS = "b6b_first_fold_metal_eq_seeded_coins_test_only.patch"
MATCHED_COINS_SHA = "4f82d2dd74f3667015119f9f4924aae4f61c04d94b1ceab82eec65b67f40f5cb"
MATCHED_HARDWARE = "0fb3976baac7c5e5620a625d76e8374ceaf8aa5e5ab26efc06d6d13249e6e9a2"
CPU_CASES = ("bat_selector_discipline_and_cpu_worker_invariance", "first_fold_edge_shapes_workers_and_refusals",
             "first_fold_selector_runtime_smoke","tower_cpu_worker_matrix_matched_coins_wire_parity")
METAL_CASES = ("bat_metal_matches_sol_cpu_word_for_word_on_edge_and_installed_shapes",
               "bat_metal_full_tower_round_trip_and_cpu_verifier_parity",
               "first_fold_installed_v2_geometry_parity_and_timing",
               "tower_combined_batch3_metal_equals_cpu_and_verifies_on_cpu")
FAULT_CASE = "metal_first_fold_matches_cpu_across_shapes_boundaries_and_fault_points"
SLOT_CASE = "fold_slot_gate_caps_concurrency_and_releases_after_drop_and_panic"
SLOT_PATCH = "022f3bbbfd36f69adce55034e0ec8b4149b8fd0e829a1001aad0fde937ca4a5a"
WITHDRAWN = "20ddffdff0d10614238d699bb23fcd6b747663d1a399b5a650e1a26bacc6d7c6"
COMPOSED = "ca51c5fce79168e0d9fd4c44cf1383e3c8e87c6ed9f798cf2e64d99931fc4b9e"
DELTA_HASHES = {
    "checked_owner":"bd3dc6f765ea229e4274167b0dc8159cbdf0395e50262503efacd7490c1a0b34",
    "dense_adapter":"ceff2d8837ae937b5b73ea664d48c70447d01f8d591a86c316fbca199c42ec75",
    "cpu_column_workspace":"b28998242f89d48d116e56444dfcbb5419c98f1f5cc2cfa7a43bc00065b5ede0",
    "metal_batching":"5e876d796ec307d7698e62f8ccb39e7e50ac5bf2eff65785f5d0dcaeec39edce",
    "metal_first_fold_on_dense":"d491e5ea1a1478a6d933eea0f664b2ec4a1cc90f99e8d9a82af0bbc23f772fbe",
    "metal_slot_limit":SLOT_PATCH}


def pin_baselines():
    require(sha(BASE_GATE) == "6c33ab51de86dc116ed01b2031c4eb3ba6a72846f2865b813329d2e047758a58" and
            sha(BASELINE) == "e38f6cff8103fabee65c3fcae73e19ccf53a33200702cd4231b5bf9ab468df22" and
            sha(BF16) == "8ebffa1c007b94992f509b2e7157214165591a22c30967b544b48370738a5a8a",
            "qualified 26-block reference, six-lane streams and isolated original BF16 baseline")
    return read(BASE_GATE)["all_26_trained_blocks"]


def rehearse(root, native):
    golden = pin_baselines()
    require(controls.inventory(native) == COMPOSED, "exact reviewed four-part rehearsal")
    revised_source(native)
    overlays = stage_controls(root,native)
    resident = {}
    for role in ("prover","guest"):
        dest = root/("stream-"+role)
        for crate in CRATES:
            shutil.copytree(native/crate,dest/NATIVE/crate,ignore=shutil.ignore_patterns("target"))
        resident[role] = stream.apply_resident_overlay(dest,role,COMPOSED)
    require(resident["prover"] == resident["guest"], "same benchmark source for both roles")
    tested = read(HERE/"D84_BATCH2_ARCHIVE_REPLAYS.json")["replays"]
    binaries = read(BASE_GATE)["release_build_sha256"]
    archive_pins = archives.expected()
    for role, rows in tested.items():
        for key,profile in (("W16R2","W16R2"),("v1","/1"),("v2","/2")):
            archives.result(profile,rows[key],archive_pins[profile],binaries[role])
    out = dict(scope="Batch 3 source preparation and replay-reader checks. No new build, proof or hardware measurement.",
               base_commit=archives.MERGE, four_part_native_inventory_sha256=COMPOSED,
               external_metal_tests=TEST_FILES, resident_sources=resident, **overlays,
               known_archive_records_rechecked=6, tagged_trained_blocks=len(golden),
               raw_bf16_sha256=sha(BF16), prior_stream_sha256=sha(BASELINE), batch2_six_lane_rss_gib=131.09,
               batch2_six_lane_gpu_mib=7548, raw_positions_per_second=read(BF16)["measurements"]["windows"]["steady"]["padded_positions_per_second"])
    previous.write(root/"preflight.json",out)
    return out


def revised_source(native):
    require(controls.inventory(native) != WITHDRAWN, "the structural-zero CPU draft was withdrawn")
    dense = (native/"wide/row_fold/dense.rs").read_text()
    metal = (native/"hashline/src/gpu/metal_first_fold.rs").read_text()
    require(sha(native/"wide/row_fold/dense.rs") == "0c99dec83659742b4cd328e5fa8d17200f9e0954d48174cfc57f084cb78c4b3c" and
            "CpuMessage" in dense and "Self::First" not in dense and
            "FoldSlotGate" in metal and "HL_B6B_FIRST_FOLD_SLOTS" in metal and SLOT_CASE in metal,
            "dense CPU adapter and reviewed Metal concurrency limit")


def stage_controls(root, native):
    target = root/"controls"
    target.mkdir(mode=0o700)
    staged = dict(controls.stage(target, native, COMPOSED))
    previous.write(target/"controls-source.json", dict(baseline=False, production_inventory=COMPOSED, staged=staged))
    previous.write(target/"reference.json", dict(source={"baseline":True}, blocks=pin_baselines()))
    hardware = root/"hardware-source"
    for crate in CRATES:
        shutil.copytree(native/crate, hardware/crate, ignore=shutil.ignore_patterns("target"))
    require(controls.inventory(hardware) == COMPOSED, "unmodified candidate before hardware test overlays")
    for name, pin in TEST_FILES.items():
        dest = hardware/"hashline/tests"/name
        require(not dest.exists() and sha(AGY/name) == pin, "reviewed independent Metal fixture "+name)
        shutil.copyfile(AGY/name, dest)
    return dict(fixed_seed_and_fault_sources=staged, hardware_inventory=controls.inventory(hardware))


def prepare(root, commit):
    pin_baselines()
    source = archives.prepare(root/"archive-source",commit,archives.PACKAGE)
    manifest = git("show",f"{commit}:{archives.PACKAGE/archives.MANIFEST}")
    package = json.loads(manifest)
    metal_gate = package["pre_packaging_metal_hardware_gate"]
    require(package["post_patch_native_sha256"] == COMPOSED and
            {v["sha256"] for v in package["exact_delta_inputs"].values()} == set(DELTA_HASHES.values()) and
            metal_gate["tested_native_sha256"] in (COMPOSED,"6340431715095ac017ef6ab4c8c23b5393f817e195148088fe434725203f6a20") and
            metal_gate["reviewed_metal_input_sha256"] == DELTA_HASHES["metal_first_fold_on_dense"],
            "reviewed deltas and hardware gate on the revised source")
    tests = git("ls-tree","-r","--name-only",commit,"--",NATIVE/"hashline/tests").decode().splitlines()
    require(len(tests) == 27 and git("rev-parse",f"{commit}:{NATIVE}/hashline/tests") ==
            git("rev-parse",f"{archives.MERGE}:{NATIVE}/hashline/tests"), "all original integration tests retained")
    metal, cpu = extract_sources(commit,root)
    require(full_source_hash(metal.parent,True) == full_source_hash(cpu.parent,False) == source["native_sha256"] == COMPOSED,
            "independent inventories of both release builds")
    native = metal.parent.parent
    revised_source(native)
    overlays = stage_controls(root,native)
    previous.stage_suite_fixtures(native,root)
    (root/"suite-tmp").mkdir(mode=0o700)
    previous.write(root/"source.json", dict(**source, original_tests=tests, changed_sources=package["changed_sources"], **overlays))


def component_results(clock, column):
    gold = dict(pin_baselines()[0])
    gold.pop("index")
    for root, name in ((clock,"D84_3_CPU_PROFILE_INPUTS.json"),(column,column_gate.INPUTS)):
        require(sha(root/name) == sha(archives.HERE/name), "same separately reviewed component inputs")
    cpu = cpu_gate.report(clock)
    col = column_gate.report(column)
    require(cpu["comparison"] == gold, "tagged trained first-block reference")
    rows = cpu["cases"]["owner"]
    owner_pin = read(clock/"D84_3_CPU_PROFILE_INPUTS.json")["variants"]["owner"]["fixture_source_sha256"]
    require(set(rows) == {"1","3","8"} and all(r["identity"] == gold and r["fixture_source_sha256"] == owner_pin
            for r in rows.values()), "independent checked-owner worker parity")
    ids = {"owner": {w:r["guard_run_id"] for w,r in rows.items()}}
    rows = col["workers"]
    require(set(rows) == {"reference-1","column-1","column-3","column-8"} and
            all(r["comparison"] == gold for r in rows.values()), "independent column-workspace parity")
    ids["column"] = {k:r["guard_id"] for k,r in rows.items()}
    return dict(first_block=gold, guard_ids=ids, column_inputs_sha256=col["inputs_sha256"],
                clock_inputs_sha256=sha(clock/"D84_3_CPU_PROFILE_INPUTS.json"))


def checked_case_log(raw, names):
    counts = suite_counts(raw)
    require(all(re.search(rb"^test (?:[\w:]+::)?"+name.encode()+rb" \.\.\. ok$",raw,re.M) for name in names),
            "every requested hardware control actually passed")
    return counts


def phase_evidence(root, name):
    stamp = read(root/(name+".completed.json"))
    log = root/(name+".log")
    capture = root/(name+".guard.json")
    require(stamp["source"]==sha(root/"source.json") and stamp["log_sha256"]==sha(log)
            and stamp["guard_sha256"]==sha(capture), "matching terminal evidence for "+name)
    return dict(log_sha256=stamp["log_sha256"], guard_sha256=stamp["guard_sha256"], **guard(capture))


def matched_hardware_source(root, source):
    original = root/"hardware-source"
    require(controls.inventory(original) == source["hardware_inventory"], "preserved original hardware fixture tree")
    fixture, coins = AGY/MATCHED_TEST, AGY/MATCHED_COINS
    require(sha(fixture)==MATCHED_TEST_SHA and sha(coins)==MATCHED_COINS_SHA,"exact matched-coin tower fixture and test-only constructor")
    native = root/("hardware-matched-source-"+MATCHED_HARDWARE[:12])
    if not native.exists():
        with tempfile.TemporaryDirectory(dir=root,prefix="matched-fixture-") as tmp:
            stage = Path(tmp)/"native"
            shutil.copytree(original,stage)
            for flags in (["--check"],[],["--reverse","--check"]):
                subprocess.run(["git","apply","-p4",*flags,coins],cwd=stage,check=True)
            shutil.copyfile(fixture,stage/"hashline/tests/b6b_first_fold_metal_eq.rs")
            require(controls.inventory(stage)==MATCHED_HARDWARE,"complete corrected hardware inventory before installation")
            stage.rename(native)
    require(controls.inventory(native)==MATCHED_HARDWARE,"pinned corrected hardware inventory")
    return native


def hardware(root, source):
    native = matched_hardware_source(root, source)
    jobs = {}
    for role in ("cpu","metal"):
        metal = role == "metal"
        args = ["env","-u","HL_B6B_FIRST_FOLD","-u","HL_B6B_BAT","HL_GPU="+str(int(metal)),"HL_GPU_REQUIRED=0",
                "cargo","test","--release","--offline","--locked","-j","3","--no-default-features",
                "--manifest-path",native/"hashline/Cargo.toml","--target-dir",root/("hardware-matched-target-"+role)]
        if metal:
            args.extend(["--features","gpu-metal"])
        name = "batch3-control-matched-"+role
        cmd = [*args,"--test","b6b_bat_metal_eq","--test","b6b_first_fold_metal_eq","--","--test-threads=1","--show-output"]
        raw = previous.run(root,name,cmd,"gpu" if metal else "build",16,48,2400)
        cases = CPU_CASES + (METAL_CASES if metal else ())
        checked_case_log(raw,cases)
        matrix = {}
        if metal:
            require(re.search(rb"INSTALLED_V2_FIRST_FOLD [^\n]*parity=EXACT\s*$",raw,re.M),
                    "installed 36+40-row first-fold Metal parity at full width")
            sizes = re.findall(rb"^TOWER_COMBINED_BATCH3_PARITY workers=1,3,8 wire_bytes=([1-9]\d*) attached_wire_bytes=([1-9]\d*) parity=EXACT$",raw,re.M)
            require(len(sizes)==1,"all three matched-coin CPU/Metal standalone and attached towers reached CPU verification")
            matrix = dict(workers=[1,3,8], standalone_wire_bytes=int(sizes[0][0]), attached_wire_bytes=int(sizes[0][1]))
        jobs[name] = dict(tests=cases,log_sha256=sha(root/(name+".log")),guard=guard(root/(name+".guard.json")),
                          hardware_inventory=MATCHED_HARDWARE,test_only_constructor_sha256=MATCHED_COINS_SHA,
                          fixture_sha256=MATCHED_TEST_SHA,**matrix)
        if metal:
            name = "batch3-first-fold-faults"
            raw = previous.run(root,name,[*args,"--lib",FAULT_CASE,"--","--test-threads=1","--show-output"],"gpu",16,48,1800)
            checked_case_log(raw,(FAULT_CASE,))
            jobs[name] = dict(test=FAULT_CASE,fault_sites=10,policies=["optional fallback","required refusal"],
                              log_sha256=sha(root/(name+".log")),guard=guard(root/(name+".guard.json")))
            name = "batch3-slot-lifetime"
            raw = previous.run(root,name,[*args,"--lib",SLOT_CASE,"--","--test-threads=1","--show-output"],"gpu",16,48,1800)
            checked_case_log(raw,(SLOT_CASE,))
            jobs[name] = dict(test=SLOT_CASE,log_sha256=sha(root/(name+".log")),guard=guard(root/(name+".guard.json")))
    previous.write(root/"hardware-results.json",jobs)


def regress(root, source, fixture):
    previous.builds(root,source)
    previous.suites(root,source)
    previous.samples(root,"archives",fixture)
    previous.samples(root,"trained",fixture)
    hardware(root,source)
    target = root/"controls"
    previous.run(root,"batch3-trained-controls",[sys.executable,"-IB",HERE/"batch2_trained_controls.py","run",target,
                 "--fixture",fixture,"--reference",target/"reference.json"],"gpu",32,100,6000)
    groups = read(root/"suites.json")["counts"]
    require(len(groups) == 8, "eight native release suites")
    for name,counts in groups.items():
        actual = suite_counts((root/("suite-"+name+".log")).read_bytes())
        require(all(actual[k] == counts[k] for k in ("passed","failed","ignored")), "native suite recount "+name)
    pins = archives.expected()
    binaries = read(root/"builds.json")
    replay = read(root/"archive-replays.json")
    for role,rows in replay.items():
        for key,profile in (("W16R2","W16R2"),("v1","/1"),("v2","/2")):
            archives.result(profile,rows[key],pins[profile],binaries[role])
    require(set(replay) == {"metal","cpu"} and binaries["metal"] != binaries["cpu"], "six independent archive checks")
    controls_result = parity(target,pin_baselines(),root/"batch3-trained-controls.guard.json")
    require(set(controls_result["modes"]) == set(read(BASE_GATE)["candidate_controls"]["modes"]), "all six trained controls")
    names = ["suite-"+name for name in groups]
    names.extend("frozen-"+tag+"-"+role for tag in ("legacy","v1","v2") for role in ("metal","cpu"))
    names.extend(("build-metal","build-cpu","registry-layout-golden-words","file-permissions",
                  "trained-prove","trained-verify","batch3-trained-controls","batch3-first-fold-faults",
                  "batch3-control-matched-metal","batch3-control-matched-cpu","batch3-slot-lifetime"))
    native_evidence = {name:phase_evidence(root,name) for name in names}
    checks = read(root/"suites.json")
    previous.write(root/"qualification.json",dict(commit=source["commit"],native_sha256=COMPOSED,builds=binaries,
                 source_sha256=sha(root/"source.json"),suite_counts=groups,phase_evidence=native_evidence,
                 additional_checks={k:checks[k] for k in ("named","permissions")},archive_replays=replay,
                 trained=read(root/"trained-result.json"),hardware=read(root/"hardware-results.json"),trained_controls=controls_result))


def compare(root, slots):
    paired = root/f"stream-slots-{slots}"
    source = read(root/"source.json")
    current = read(paired/"D65_MATCHED_STREAM.json")
    prior = read(BASELINE)["arms"]
    require(current["source"]["original_inventory"] == COMPOSED and current["source"]["commit"] == source["commit"],
            "stream was measured on the qualified candidate")
    for arm, a in current["arms"].items():
        old = prior[arm]
        require(a["source_commit"] == source["commit"] and a["source_overlay_sha256"] == sha(stream.PATCH) and
                a["first_fold_slots"] == slots and type(a["first_fold_slots"]) is int,
                "each measured arm ran the new commit and the reviewed resident overlay")
        for k in ("prover_lanes","prover_threads_per_lane","witness_workers","checker_lanes","checker_threads_per_lane",
                  "warm_requests","timed_requests","verified_receipts","input_sha256","profile"):
            require(a[k] == old[k], "same stream setting "+k)
        require(a["prover_lanes"] == 6 and [(r["post_index"],r["content_tokens"],r["verdict"]) for r in a["requests"]] ==
                [(r["post_index"],r["content_tokens"],r["verdict"]) for r in old["requests"]], "same 54 checked decisions")
        arrivals = a["requests"]
        for name, rows, end, start in (("steady",arrivals[6:],"proved_s",arrivals[6]["arrival_s"]),
                                        ("amortized",arrivals,"proved_s",0),("through_all_checks",arrivals,"checked_s",0)):
            duration = max(row[end] for row in rows)-start
            w = a["windows"][name]
            require(math.isclose(duration,w["seconds"],abs_tol=1e-5) and
                    math.isclose(w["proved_positions_per_second"],128*len(rows)/duration),
                    "observed request clock and proof throughput for "+name)
    record(paired/BF16.name,BF16.read_bytes())
    d86_inference.factors(paired,paired,retained_bf16=True)
    f = read(paired/"D86_3B_OVERHEAD.json")
    small, base = current["arms"]["small"]["guard"], prior["small"]["guard"]
    require(base["peak_rss_gib"] == 131.09 and base["peak_vram_mib"] == 7548, "measured six-lane compact memory reference")
    measures = {k:dict(batch2=base[k], batch3=small[k], change=small[k]-base[k]) for k in ("peak_rss_gib","peak_vram_mib")}
    return dict(stream_sha256=sha(paired/"D65_MATCHED_STREAM.json"), baseline_bf16_sha256=sha(BF16),
                prior_stream_sha256=sha(BASELINE), six_lane_compact_memory=measures, factors=f,
                profile_memory={k:{key:a["guard"][key] for key in measures} for k,a in current["arms"].items()})


def select_slots(comparisons):
    arms = {}
    for n, row in comparisons.items():
        mem = row["six_lane_compact_memory"]
        speed = row["factors"]["proof_profiles"]["small"]["windows"]["steady"]["proved_padded_positions_per_s"]
        arms[n] = (speed,mem["peak_rss_gib"]["batch3"],mem["peak_vram_mib"]["batch3"])
    require(set(arms) == {1,6} and all(math.isfinite(x) and x > 0 for a in arms.values() for x in a),
            "two finite positive measured speeds and memory peaks")
    fastest = max(a[0] for a in arms.values())
    eligible = [n for n,a in arms.items() if a[0] >= .98 * fastest]
    chosen = min(eligible,key=lambda n:(arms[n][1],arms[n][2],-arms[n][0],n))
    return dict(selected_slots=chosen,within_two_percent=sorted(eligible),fastest_positions_per_s=fastest,
                rule="Steady compact throughput at least 98% of the faster run, then lowest RSS. Ties use GPU memory, speed and slot count.")


def report(result):
    totals = [sum(g[k] for g in result["suite_counts"].values()) for k in ("passed","failed","ignored")]
    rows = []
    for n,m in result["slot_comparisons"].items():
        for arm,label in (("installed","Installed W16R2"),("small","Compact /2")):
            f = m["factors"]["proof_profiles"][arm]
            guard_peak = m["profile_memory"][arm]
            steady = f["windows"]["steady"]
            rows.append(f"| {n} | {label} | {steady['proved_padded_positions_per_s']:.2f} | "
                        f"{steady['raw_over_proved']:.2f}× | {f['windows']['amortized']['raw_over_proved']:.2f}× | "
                        f"{f['raw_over_through_all_separate_checks']:.2f}× | {guard_peak['peak_rss_gib']:.2f} GiB | "
                        f"{guard_peak['peak_vram_mib']:,} MiB |")
    trained = result["trained"]
    return ("# Shieldstral 3B batch 3 qualification\n\n"
            f"Commit `{result['commit']}` completed eight native suites with {totals[0]:,} passed, {totals[1]} failed "
            f"and {totals[2]} ignored. Both rebuilt verifiers accepted three 28-frame archives. The trained compact proof "
            f"occupied {trained['receipt']['proof_bytes']:,} bytes, proved in {trained['prove']['prove_seconds']:.3f} s "
            f"and verified on CPU in {trained['verify']['verify_seconds']:.3f} s.\n\n"
            "All five deterministic CPU, Metal and optional-fallback modes matched the 26 tagged block frames and transcripts. "
            "The mandatory-device publisher refused the injected failure and left no receipt. The exact-commit Metal tests "
            "checked installed first-fold geometry, BAT parity, CPU tower verification, and ten first-fold fault sites under "
            "both device policies. [Qualification and component checks](D84_BATCH3_INTEGRATION_GATE.json)\n\n"
            "Each six-lane arm produced and independently verified 54 fresh receipts. The numerator is the retained isolated "
            "BF16 measurement on the same machine and workload. Steady throughput uses 48 arrivals and 6,144 padded positions.\n\n"
            "| GPU fold slots | Profile | Steady positions/s | Steady overhead | Cold overhead | Through-verification overhead | Peak RSS | Peak GPU |\n"
            "| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |\n"+"\n".join(rows)+"\n\n"
            f"The measured default is **{result['slot_selection']['selected_slots']}**. The prior compact arm peaked at "
            "131.09 GiB RSS and 7,548 MiB GPU. The qualification record includes each signed change. "
            "[One-slot stream](D84_BATCH3_MATCHED_STREAM_SLOTS_1.json) · [Six-slot stream](D84_BATCH3_MATCHED_STREAM_SLOTS_6.json) · "
            "[Prior six-lane measurement](D65_MATCHED_STREAM.json) · "
            "[Retained raw BF16 baseline](D86_BF16_RESULT.json)\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase",choices=("rehearse","prepare","regression","components","stream-build","installed","small","collect"))
    parser.add_argument("work",type=Path)
    parser.add_argument("--commit")
    parser.add_argument("--fixture",type=Path)
    parser.add_argument("--native",type=Path)
    parser.add_argument("--clock-work",type=Path)
    parser.add_argument("--column-work",type=Path)
    parser.add_argument("--slots",type=int,choices=(1,6))
    args = parser.parse_args()
    root = args.work.resolve(strict=True)
    os.umask(0o077)
    require(root.is_dir() and not root.stat().st_mode & 0o077 and not root.is_relative_to(REPO), "private scratch outside the checkout")
    with (root/"batch3.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        if args.phase == "rehearse":
            require(args.native,"reviewed rehearsal source")
            print(json.dumps(rehearse(root,args.native.resolve(strict=True)),indent=2))
        elif args.phase == "prepare":
            require(args.commit, "full exact speed/d84-3 commit")
            prepare(root,args.commit)
        elif args.phase == "regression":
            require(args.fixture, "qualified 52-token trained fixture")
            regress(root,read(root/"source.json"),args.fixture.resolve(strict=True))
        elif args.phase == "components":
            require(args.clock_work and args.column_work, "separate component results from Sol")
            previous.write(root/"components.json",component_results(args.clock_work,args.column_work))
        else:
            source = read(root/"source.json")
            q = read(root/"qualification.json")
            require(q["source_sha256"] == sha(root/"source.json") and q["commit"] == source["commit"], "regression gate completed")
            combined = root/"stream"
            if args.phase == "stream-build":
                combined.mkdir(mode=0o700,exist_ok=True)
                if not (combined/"source.json").exists():
                    stream.prepare_inventory(combined,source["commit"],COMPOSED)
                prepared=read(combined/"source.json")
                require(prepared["commit"]==source["commit"] and prepared["original_inventory"]==COMPOSED,
                        "benchmark source belongs to this exact commit")
                if not (combined/"config.json").exists():
                    stream.build(combined)
                config=read(combined/"config.json")
                for role in ("prover","guest"):
                    guard(combined/("stream-build-"+role+".guard.json"))
                    binary=config["small"][role]
                    require(config["installed"][role]==binary and sha(Path(binary["path"]))==binary["sha256"],
                            "independently built stream binary retained")
            elif args.phase in ("installed","small"):
                require(args.slots in (1,6), "select the measured GPU first-fold slot count")
                if args.slots == 6:
                    guard(root/"stream-slots-1/stream-small.guard.json")
                group = root/f"stream-slots-{args.slots}"
                group.mkdir(mode=0o700,exist_ok=True)
                config = read(combined/"config.json")
                for arm_config in config.values():
                    arm_config["first_fold_slots"] = args.slots
                record(group/"source.json",(combined/"source.json").read_bytes())
                record(group/"config.json",(json.dumps(config,indent=2)+"\n").encode())
                if args.phase == "small":
                    guard(group/"stream-installed.guard.json")
                evidence=group/args.phase/"measurement.json"
                if not evidence.exists():
                    stream.arm(group,args.phase)
                guard(group/("stream-"+args.phase+".guard.json"))
                completed=read(evidence)
                require(completed["source_commit"]==source["commit"] and completed["verified_receipts"]==54 and
                        completed["first_fold_slots"] == args.slots,
                        "54 checked receipts from the selected benchmark build")
            else:
                comparisons = {}
                publications = []
                run_ids = set()
                for slots in (1,6):
                    group = root/f"stream-slots-{slots}"
                    stream.collect(group,verify_existing=True)
                    for arm in ("installed","small"):
                        run_id=guard(group/f"stream-{arm}.guard.json")["run_id"]
                        require(run_id not in run_ids,"each slot and profile has its own isolated completed run")
                        run_ids.add(run_id)
                    comparisons[slots] = compare(root,slots)
                    publications.append((f"D84_BATCH3_MATCHED_STREAM_SLOTS_{slots}.json",(group/"D65_MATCHED_STREAM.json").read_bytes()))
                final = dict(status="passed",**q,slot_comparisons=comparisons,slot_selection=select_slots(comparisons),
                             component_controls=read(root/"components.json"),
                             release_coin_checks=release_evidence(root,source["commit"],q["builds"]),
                             source_manifest_sha256=source["manifest_sha256"],native_git_tree=source["native_git_tree"])
                payload = (json.dumps(final,indent=2,allow_nan=False)+"\n").encode()
                require(re.search(rb"/(?:Users|private|tmp)/",payload) is None,"portable gate record")
                for name, data in (*publications,("D84_BATCH3_INTEGRATION_GATE.json",payload),
                                   ("D84_BATCH3_INTEGRATION_REPORT.md",report(final).encode())):
                    for folder in (root,HERE):
                        record(folder/name,data)
