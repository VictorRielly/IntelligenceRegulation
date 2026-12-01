#!/usr/bin/env python3
"""Three fixed guarded leaves:cached worker build,primitive checks,identity parity."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import resource
import struct
import subprocess
import time

from d78_blake3_primitive184 import Blake3Primitive
from d78_large_blake3_primitive357 import LargeBlake3Primitive, BINARY
from d78_admission_identity354 import RUNS, RUNG, components, reconstruct, encode_model, DOMAIN
from d78_public_transcript186 import require
from probe_blake3183 import KNOWN, KEY, CONTEXT
from run_large_identity359 import HERE, OUT, SPEC, sha, write_new, verify


def inputs():
    spec = json.loads(SPEC.read_text())
    verify(spec)
    return spec


def report(name, status, values, paths):
    spec = inputs()
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss + resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    result = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "status": status, **values,
              "combined_parent_child_peak_rss_upper_bound_bytes": peak,
              "pins": {**spec["pins"], SPEC.name: sha(SPEC), **{str(p.relative_to(HERE)): sha(p) for p in paths}}}
    write_new(OUT / (name + ".qualification.json"), result)
    print(json.dumps({k: v for k, v in result.items() if k not in ("pins", "profiles")}), flush=True)


def build():
    spec = inputs()
    require(not BINARY.exists() and not BINARY.is_symlink(), "fresh separate larger hash worker required")
    command = spec["worker_build_command"]
    started = time.monotonic()
    child = subprocess.run(command, capture_output=True, text=True, timeout=90)
    log = OUT / "worker-build.native.log"
    with log.open("x") as stream:
        stream.write(child.stdout + child.stderr)
    require(child.returncode == 0 and BINARY.is_file() and not BINARY.is_symlink(), "cached larger hash worker build failed")
    write_new(BINARY.parent / "binary.json", {"sha256": sha(BINARY), "source_sha256": sha(HERE / "d78_blake3_worker356.rs"),
              "library_sha256": spec["blake3_library_sha256"], "rustc_version": spec["rustc_version"], "new_native_protocol_code": False})
    report("build", "SEPARATE_256MIB_BOUNDED_SAME_LIBRARY_WORKER_BUILD_PASS", {"wall_seconds": time.monotonic() - started,
           "binary_sha256": sha(BINARY), "scope": "Cached standardBLAKE3rlib only;356source differs from183only128to256MiBrequest bound.64KiBbuffer unchanged. No native protocol/field/proof code linked."}, [BINARY, BINARY.parent / "binary.json", log])


def repeating(total, size):
    block = bytes(range(251)) * ((size + 500) // 251)
    at = 0
    while at < total:
        count = min(size, total - at)
        offset = at % 251
        yield memoryview(block)[offset:offset + count]
        at += count


def primitive():
    inputs()
    started = time.monotonic()
    modes = ({}, {"key": KEY}, {"context": CONTEXT})
    kats = compatibility = large = 0
    with LargeBlake3Primitive(preparing=True) as new, Blake3Primitive() as old:
        for length, expected in KNOWN.items():
            data = bytes(range(length))
            for mode, want in zip(modes, expected):
                require(new.hash(data, **mode).hex() == want, "new primitive official known answer")
                kats += 1
        for length in (63, 64, 65, 1023, 1024, 1025, 65535, 65536, 65537, 1048579):
            for mode in modes:
                expected = old.hash_chunks(repeating(length, 32749), length, length=131, **mode)
                require(new.hash_chunks(repeating(length, 65536), length, length=131, **mode) == expected, "larger primitive unchanged old-compatible stream/XOF")
                compatibility += 1
        total = 129 * 1024**2 + 1
        for mode in modes:
            expected = new.hash_chunks(repeating(total, 65536), total, length=131, **mode)
            require(new.hash_chunks(repeating(total, 1000003), total, length=131, **mode) == expected, "above128MiB stream segmentation changed digest")
            large += 1
    malformed = [struct.pack("<BHQH", mode, parameter, total, length) + data for mode, parameter, total, length, data in
                 ((0, 0, 256 * 1024**2 + 1, 32, b""), (0, 257, 0, 32, b""), (0, 0, 0, 0, b""),
                  (0, 0, 0, 1025, b""), (3, 0, 0, 32, b""), (1, 31, 0, 32, bytes(31)),
                  (2, 0, 0, 32, b""), (2, 1, 0, 32, b"\xff"))]
    malformed.append(b"\x00\x00")
    for frame in malformed:
        child = subprocess.run([str(BINARY)], input=frame, capture_output=True, timeout=5)
        require(child.returncode == 2 and not child.stdout, "malformed bounded worker frame admitted")
    require(kats == 9 and compatibility == 30 and large == 3, "primitive coverage census")
    report("primitive", "SAME_BLAKE3_PRIMITIVE_256MIB_BOUND_KNOWN_ANSWERS_AND_STREAMING_PASS",
           {"binary_sha256": sha(BINARY), "official_known_answers": kats, "old_worker_compatible_stream_xof_cases": compatibility,
            "above128MiB_segmentation_cases": large, "malformed_native_frames_refused": len(malformed),
            "max_input_bytes": 256 * 1024**2, "fixed_native_stream_buffer_bytes": 65536,
            "wall_seconds": time.monotonic() - started, "scope": "SamepinnedBLAKE3algorithm/librarytrust as183.9officialanswers/30oldcompatibleXOFcases/3above128MiBtwo-segmentationcases/9nativeframingrefusals. Streaming self-consistency alone isnotanindependentlarge-messagealgorithmoracle;sourceonlyboundchange and subsequent nativefixtureparity remain explicit."}, [BINARY, BINARY.parent / "binary.json", OUT / "build.guard.json"])


def identities():
    inputs()
    started = time.monotonic()
    prepared_path = HERE / "D78_THREE_SYNTHETIC_ADMISSION_IDENTITY_PREPARATION_355.json"
    preparation = json.loads(prepared_path.read_text())
    predictions = {r["profile"]: r for r in preparation["profiles"]}
    paths, native = [prepared_path, BINARY, BINARY.parent / "binary.json", OUT / "primitive.qualification.json", OUT / "primitive.guard.json"], {}
    admission = HERE / "d78-native-admission346"
    for mode in ("outer", "scaled"):
        qualification_path = admission / (mode + ".qualification.json")
        qualification = json.loads(qualification_path.read_text())
        require(qualification["status"] == "FULL_NATIVE_DEFINE_AND_PUBLIC_SYNTHETIC_ADMISSION_PASS", "actual full admission qualification required")
        for name, expected in qualification["pins"].items():
            path = Path(name) if Path(name).is_absolute() else HERE / name
            require(path.is_file() and not path.is_symlink() and sha(path) == expected, "native admission evidence changed: " + name)
        path = admission / (mode + ".sanitized.json")
        native[mode] = json.loads(path.read_text())
        require(len(native[mode]) == 6, "actual native admission case count")
        paths.extend((path, qualification_path))
    results = []
    with LargeBlake3Primitive() as primitive:
        for profile in RUNS:
            model = reconstruct(primitive, profile)
            data = components(profile)
            preimage_hash = hashlib.sha256()
            from d78_admission_identity354 import block_chunks
            for chunk in block_chunks(data):
                preimage_hash.update(chunk)
            predicted = predictions[profile]
            require(model["block_preimage_bytes"] == predicted["block_preimage_bytes"] and preimage_hash.hexdigest() == predicted["block_preimage_sha256"], "actualBLAKE3input differs from355preimage prediction")
            layer = model["record"]["layers"][0]
            require([v.hex() for v in layer["word_sha256"]] == predicted["word_sha256"] and [v.hex() for v in layer["table_sha256"]] == predicted["table_sha256"], "word/tablepreimage prediction changed")
            expected = model["model_identity"].hex()
            for mode, cases in native.items():
                found = [r for r in cases if r["profile"] == profile]
                require(len(found) == 2 and all(type(r["registry_checked"]) is bool for r in found) and {r["registry_checked"] for r in found} == {False, True}, "native ordinary/covered case coverage")
                for case in found:
                    require(case["model_identity"] == expected and case["run_profile"] == RUNS[profile] and case["base"] == data["base"] and case["gate"] == data["gate"] and case["model_test_synthetic_waiver"] is (profile != RUNG), "independent public synthetic identity differs from native301: " + mode + ":" + profile)
            results.append({"profile": profile, "model_identity": expected, "block_digest": model["block_digest"].hex(),
                            "block_preimage_bytes": model["block_preimage_bytes"], "model_preimage_bytes": len(encode_model(model["record"])),
                            "native_cases_compared": 4, "native_test_synthetic_waiver": profile != RUNG})
    report("identities", "ALL_THREE_EXACT_PUBLIC_SYNTHETIC_NATIVE301_MODEL_IDENTITIES_INDEPENDENTLY_RECONSTRUCTED",
           {"profiles": results, "native_cases_compared": 12, "wall_seconds": time.monotonic() - started,
            "scope": "Exact publicsynthetic301fixtures only,threegeometries/tworegistrypaths/bothB2modes. AllblockpreimageBLAKE3andmodelrecordBLAKE3now independently generated from354recipe,including fixedShieldstralYaRNmetadata. NativeBLAKE3library issharedtrustedprimitive;IEEE754/libm portability/generalexternalcheckpoint/tiedmodelauth remainopen. No newnativeadmission/proof run orrawmatrix/preimagefile;not actualtrained8Bproof/wholeviewprivacy/formal/adoption/freeze."}, paths)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", choices=("build", "primitive", "identities"), required=True)
    {"build": build, "primitive": primitive, "identities": identities}[parser.parse_args().case]()
