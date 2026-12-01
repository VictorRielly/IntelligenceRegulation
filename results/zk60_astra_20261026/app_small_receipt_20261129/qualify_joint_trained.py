"""Qualify the integrated J patch on one fresh 52-token request after the batch 3 merge."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_speed_batch2 as release
import joint_trained_request as request
import joint_receipt_census as census
import replay_frozen
import replay_revision2
from boundary_run import PILOT, REPO, read, require, sha
from check_integration import NATIVE, git, extract_sources
from check_speed_batch3 import archives, COMPOSED
from collect_batch2_gate import guard
from profile_revision2 import qualified_fixture
from run_trained import full_source_hash
from trained_receipt import package
import release_coin_checks as coins

BATCH3 = "944936f35d0db17d9fc10c8076f6634642a54b82"
LINEAGE = "refs/heads/perf/zk-batch-optimizations"
NAMES = [f"segment-{i:03d}.bin" for i in range(28)] + ["statement/statement.json"]
STRUCTURE = HERE/"JOINT_RECEIPT_CENSUS_PREFLIGHT.json"
J3 = archives.HERE.parent/"joint_boundary/JOINT_J3_INSTRUMENTED_RESULT.json"
LEAF = HERE/"joint_trained_request.py"


def prepare(root, base, patch, patch_pin, source_pin, rehearsal=False):
    for pin in (patch_pin, source_pin):
        require(re.fullmatch("[0-9a-f]{64}", pin), "full reviewed SHA-256")
    require(re.fullmatch("[0-9a-f]{40}", base) and git("rev-parse",base+"^{commit}").decode().strip() == base
            and sha(patch) == patch_pin, "exact base and reviewed release patch")
    git("merge-base","--is-ancestor",BATCH3,base)
    if rehearsal:
        require(base == BATCH3, "source rehearsal on the exact batch 3 candidate")
    else:
        git("merge-base","--is-ancestor",base,LINEAGE)
    require(sha(J3) == "73b99fff35ce1b26d65f54e4d3d1f18d72f6863864b21c8311c9de10e8213831", "accepted native J3 result")
    spec = request.settings()
    release_manifest = patch.with_name("W16B6J_MANIFEST.json")
    m = read(release_manifest)
    require(m["base_commit"] == base and m["base_native_sha256"] == COMPOSED and m["native_sha256"] == source_pin
            and m["patch_sha256"] == patch_pin and m["approved_profile"] == spec["profile"]
            and m["approved_parameter_line_sha256"] == request.WORDS and m["approved_words_record_sha256"] == sha(request.APPROVED)
            and m["synthetic_j3_evidence_sha256"] == sha(J3), "release manifest binds identities, native inputs and J3")
    prover,guest = extract_sources(base,root)
    clean_sources = {}
    for manifest,metal in ((prover,True),(guest,False)):
        native = manifest.parent.parent
        require(full_source_hash(manifest.parent,metal) == COMPOSED, "qualified batch 3 native base")
        stage = root/("prover-source" if metal else "guest-source")
        for args in (["--check"],[],["--check","--reverse"]):
            subprocess.run(["git","apply",*args,patch],cwd=stage,check=True)
        require(full_source_hash(manifest.parent,metal) == source_pin != COMPOSED, "reproduced reviewed J inventory")
        clean_sources["metal" if metal else "cpu"] = coins.patched_source_evidence(native, source_pin)
        require(all(sha(native/n) == h for n,h in m["changed_sources"].items()), "every changed native source file")
        require((native/"hashline/src/private_block/token_io/classify_cli.rs").is_file(),"integrated trained classifier")
    release.write(root/"source.json",dict(base=base, batch3=BATCH3, native_sha256=source_pin, patch_sha256=patch_pin,
                  manifest_sha256=sha(release_manifest), source_rehearsal=rehearsal,
                  fixed_coin_checks_on_patched_sources=clean_sources,
                  j3_sha256=sha(J3), approved_words_sha256=request.WORDS, qualification_code={
                      p.name:sha(p) for p in (Path(__file__),LEAF,Path(coins.__file__),HERE/"joint_receipt_census.py",HERE/"boundary_run.py",HERE/"d86_inference.py")}))


def cross(work, guest, profile, archive, old_pin, jpin):
    flag = {"W16R2":"--dev-w16r2-public-content-only","/1":replay_frozen.FLAG,
            "/2":"--dev-w16b6b-v2-public-content-only"}[profile]
    label = archives.ARCHIVES[profile]
    rows = {}
    for name,packet,selector,pin in (("J-on-prior",work/"public/receipt",flag,old_pin),
                                     ("prior-on-J",archive,request.settings()["flag"],jpin)):
        event,_ = request.native(work,label+"-"+name,guest,"verify",selector,request.check_args(packet,pin),"refused")
        require(event["command"] == "classify-verify" and request.CANONICAL in event["error"],
                "cross-selector receipt reaches the canonical statement refusal")
        rows[name] = dict(selector=selector, expected_identity=pin, reason="canonical statement differs")
    return rows


def archive_job(work, guest, profile):
    pins = archives.expected()
    jpin = read(work/"pin-result.json")["trained_identity"]
    label = archives.ARCHIVES[profile]
    with tempfile.TemporaryDirectory(dir=work) as td:
        tmp = Path(td)
        if profile == "W16R2":
            folder = tmp/"legacy"
            cmd = [archives.OLD,folder,guest]
            original = read(PILOT/"native/c0.sexual.native.json")["verified"]["trained_statement_identity"]
            packet = folder/"receipt"
        else:
            v1 = profile == "/1"
            script = replay_frozen if v1 else replay_revision2
            cmd = [Path(script.__file__),guest,tmp]
            tarpath = replay_frozen.FROZEN if v1 else replay_revision2.ARCHIVE
            require(sha(tarpath) == pins[profile]["archive_sha256"], "frozen archive bytes")
            packet = tmp/"frozen"
            packet.mkdir(mode=0o700)
            with tarfile.open(tarpath,"r:") as tar:
                require(tar.getnames() == NAMES and all(m.isreg() for m in tar.getmembers()),"public archive inventory")
                tar.extractall(packet,filter="data")
            original = pins[profile]["trained_identity"]
        accepted = json.loads(subprocess.check_output([sys.executable,"-IB",*cmd]))
        ok = archives.result(profile,accepted,pins[profile],sha(guest))
        require(sha(packet/NAMES[-1]) == pins[profile]["statement_sha256"],"independently pinned public statement")
        refused = cross(work,guest,profile,packet,original,jpin)
        return dict(profile=profile, accepted=ok, refusals=refused, binary_sha256=sha(guest))


def reader(work):
    spec = request.settings()
    path = work/"public/receipt"
    receipt = census.inspect_receipt(path,spec["profile"],spec["qualified_input_request_parameter_line"])
    trained = read(work/"trained-result.json")
    statement = read(path/NAMES[-1])
    pins = read(work/"pin-result.json")
    require(statement["trained_statement_identity"] == pins["trained_identity"] == trained["trained_identity"]
            and statement["policy"] == request.base.POLICY and statement["content_length_n"] == 52
            and statement["verdict"] == trained["verdict"] == "not-flagged"
            and statement["whole_run_floor_bits"] == trained["floor_bits"] == 97
            and receipt["proof_bytes"] == trained["proof_bytes"] < 50_000_000
            and len(receipt["segment_sha256"]) == 28 and receipt["full_path_joint_bytes"] == 648432,
            "measured J statement, verified proof, endpoints and full joint attachment")
    return receipt


def preflight(work, fixture):
    from check_joint_receipt_census import structural_frame
    from candidate_spec import read_candidate
    spec = request.settings()
    prior = read(STRUCTURE)
    require(sha(replay_revision2.ARCHIVE) == prior["tagged_v2_archive_sha256"], "original frame fixture")
    item = request.prompt(request.base.garden_ids())
    pins = qualified_fixture(fixture)
    require(item == request.prompt(tuple(map(int,(fixture/"content.ids").read_text().strip().split(",")))),
            "the raw arm and qualified proof fixture construct identical tokens and decision position")
    with tempfile.TemporaryDirectory(dir=work) as td, tarfile.open(replay_revision2.ARCHIVE) as old:
        packet = Path(td)
        for stage,name in enumerate(NAMES[:-1]):
            (packet/name).write_bytes(structural_frame(old.extractfile(name).read(),stage))
        (packet/"statement").mkdir()
        release.write(packet/NAMES[-1], dict(run_profile=spec["profile"],parameter_line=spec["qualified_input_request_parameter_line"],
                                            T=128,blocks=26))
        readback = census.inspect_receipt(packet,spec["profile"],spec["qualified_input_request_parameter_line"])
        require(readback["proof_bytes"] == prior["synthetic_frame_bytes"] and readback["components"] == prior["components"],
                "structural packet matches prior estimate")
        damage_rows = {}
        for mode in request.DAMAGES:
            stage = 1 if mode == "interior-transcript" else 27
            path = packet/NAMES[stage]
            original = path.read_bytes()
            index, reason = request.damage(packet,mode)
            changed = path.read_bytes()
            require(index == stage and changed != original, "damage changed the intended frame")
            if mode == "missing-opening":
                require(len(original)-len(changed) == census.joint_bytes(), "removed exactly the final opening")
                try:
                    census.inspect_frame(changed,stage,read_candidate(replay_revision2.SPEC))
                except ValueError:
                    pass
                else:
                    raise ValueError("truncated synthetic output frame parsed")
            elif mode == "interior-transcript":
                require(changed[:-32] == original[:-32] and changed[-32:] == (packet/NAMES[2]).read_bytes()[-32:],
                        "copied only the other block transcript")
            else:
                require(changed[:-33] == original[:-33] and changed[-32:] == original[-32:] and changed[-33]^original[-33] == 1,
                        "only the last J authentication-path byte changed")
                census.inspect_frame(changed,stage,read_candidate(replay_revision2.SPEC))
            damage_rows[mode] = dict(frame=stage,native_reason_required=reason)
            path.write_bytes(original)
        require(census.inspect_receipt(packet,spec["profile"],spec["qualified_input_request_parameter_line"]) == readback,
                "reference packet restored after controls")
    return dict(scope="Source and structural rehearsal with an inert J attachment. No new native proof or inference measurement.",
                batch3_candidate=BATCH3, parameter_line_sha256=request.WORDS,
                prompt_sha256=request.prompt_hash(item), verdict_row=item["verdict_row"], fixture=pins,
                structural_frame_count=28, structural_estimate_bytes=readback["proof_bytes"],
                joint_root_and_opening_bytes=readback["full_path_joint_bytes"], damage_controls=damage_rows,
                frozen_reference_inputs=archives.expected(), code_sha256={p.name:sha(p) for p in (Path(__file__),LEAF)})


def qualify(root):
    source = read(root/"source.json")
    require(source["source_rehearsal"] is False, "prepared J source on the actual batch 3 merge")
    require(all(sha(HERE/n)==h for n,h in source["qualification_code"].items()),"qualification sources match preparation")
    release.builds(root,source)
    builds = read(root/"builds.json")
    prover,guest = (release.manifests(root)[r].parent/"target/release/examples/zk60_classify" for r in ("metal","cpu"))
    require(sha(prover) == builds["metal"] and sha(guest) == builds["cpu"],"two separate builds")
    release_coins = coins.release_evidence(root, source["base"], builds)
    env = [sys.executable,"-IB"]
    for phase,role,need,cap,extra in (("pin","cpu",12,22,["--guest",guest]),("raw","gpu",16,36,[]),
            ("trained","gpu",64,140,["--guest",guest,"--prover",prover]),("controls","cpu",12,24,["--guest",guest])):
        release.run(root,phase,[*env,LEAF,phase,root,*extra],role,need,cap,3600)
        lines = (root/(phase+".log")).read_bytes().splitlines()
        result_file = "trained-execution.json" if phase=="trained" else phase+"-result.json"
        result = read(root/result_file)
        require(lines and result == json.loads(lines[-1]), "same bounded native phase record")
        if phase=="trained":
            # The expensive proof and verify commands have terminal evidence at
            # this point. Retrying the reader can only revisit their saved bytes.
            trained = request.trained_readback(root,result,read(root/"pin-result.json")["trained_identity"])
            release.write(root/"trained-result.json",trained)
    receipt = reader(root)
    compatibility = {}
    for profile,label in archives.ARCHIVES.items():
        compatibility[profile] = json.loads(release.run(root,label,[*env,Path(__file__),"archive",root,
                          "--profile",profile,"--guest",guest],"cpu",12,22,1800))
    prior = read(STRUCTURE)
    require(prior["synthetic_frame_bytes"] == 31323492 and prior["canonical_geometry_ceiling"] == receipt["geometry_ceiling"],
            "original structural estimate and geometry ceiling")
    trained = read(root/"trained-result.json")
    raw = read(root/"raw-result.json")
    require(raw["prompt_sha256"] == trained["prompt_sha256"] and raw["positions"] == trained["positions"] == 128
            and raw["content_tokens"] == trained["content_tokens"] == 52 and not raw["flagged"], "equal batch-one raw and proof workload")
    clocks = {}
    for name,seconds in (("cold-through-proof",trained["through_proof_s"]),("cold-through-verification",trained["through_verified_s"])):
        clocks[name] = dict(raw_seconds=raw["seconds"], proof_seconds=seconds, raw_positions_per_s=128/raw["seconds"],
            proof_positions_per_s=128/seconds, raw_content_tokens_per_s=52/raw["seconds"], proof_content_tokens_per_s=52/seconds,
            overhead_factor=seconds/raw["seconds"])
    packet = root/"joint-public.tar"
    if not packet.exists():
        package(root/"public/receipt",packet,NAMES)
    with tarfile.open(packet,"r:") as tar:
        require(tar.getnames() == NAMES and all(m.isreg() for m in tar.getmembers()),"owner-free guest packet")
        hashes = [hashlib.sha256(tar.extractfile(n).read()).hexdigest() for n in NAMES]
        require(hashes == [*receipt["segment_sha256"],receipt["statement_sha256"]],"byte-identical verified public packet")
    names = ["build-metal","build-cpu","pin","raw","trained","controls",*archives.ARCHIVES.values()]
    result = dict(source=source, builds=builds, release_coin_checks=release_coins, receipt=receipt, measured_minus_estimate_bytes=receipt["proof_bytes"]-31323492,
        structural_estimate_bytes=31323492, archive_sha256=sha(packet), archive_bytes=packet.stat().st_size,
        fixture=trained, raw=raw, single_request_clocks=clocks, owner_and_damage=read(root/"controls-result.json"),
        frozen_and_cross_selector=compatibility, guards={n:guard(root/(n+".guard.json")) for n in names})
    release.write(root/"JOINT_TRAINED_QUALIFICATION.json",result)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase",choices=("preflight","rehearse","prepare","qualify","archive"))
    p.add_argument("work",type=Path)
    p.add_argument("--base")
    p.add_argument("--patch",type=Path)
    p.add_argument("--patch-sha256")
    p.add_argument("--native-sha256")
    p.add_argument("--profile",choices=tuple(archives.ARCHIVES))
    p.add_argument("--guest",type=Path)
    p.add_argument("--fixture",type=Path)
    a = p.parse_args()
    os.umask(0o077)
    work = a.work.resolve(strict=True)
    require(not work.is_relative_to(REPO) and work.is_dir() and not work.stat().st_mode & 0o077, "private qualification directory")
    if a.phase == "preflight":
        require(a.fixture, "original qualified 52-token fixture")
        print(json.dumps(preflight(work,a.fixture.resolve(strict=True)),indent=2))
    elif a.phase == "archive":
        require(a.profile and a.guest and sha(a.guest) == read(work/"builds.json")["cpu"], "archive replay with the independent guest")
        print(json.dumps(archive_job(work,a.guest,a.profile)))
    else:
        with (work/"joint.lock").open("a") as lock:
            fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
            if a.phase in ("rehearse","prepare"):
                require(all((a.base,a.patch,a.patch_sha256,a.native_sha256)), "reviewed patch, base and native digest")
                prepare(work,a.base,a.patch.resolve(strict=True),a.patch_sha256,a.native_sha256,a.phase=="rehearse")
            else:
                qualify(work)
