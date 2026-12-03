"""Stage ordinary one-worker fixed-coin controls, optionally adding the T3a sentinel."""
import argparse
import importlib.util
import json
import re
from pathlib import Path
import shutil
import subprocess
import sys


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def relocate_registration(patch, tests):
    lines = tests.splitlines()
    if lines[-2:] != [b'#[path = "d101_j31_stream.rs"]', b"mod d101_j31_stream;"]:
        return patch
    old = b"@@ -8361,3 +8357,123 @@\n         }\n     }\n }\n+\n+const D89_ARM"
    assert lines[-3].startswith(b"#[cfg(") and patch.count(old) == 1
    n = len(lines) - 2
    header = f"@@ -{n},3 +{n-4},123 @@\n".encode()
    return patch.replace(old, header + b"".join(b" " + line + b"\n" for line in lines[-3:]) + b"+\n+const D89_ARM")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("timing_stage", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--sentinel-script", type=Path)
    parser.add_argument("--expect-wide-sha256")
    args = parser.parse_args()
    if bool(args.sentinel_script) != bool(args.expect_wide_sha256):
        parser.error("sentinel script and expected native file hash must be supplied together")
    stage = args.timing_stage.resolve()
    out = args.out.resolve()
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    repo = Path.cwd()
    package = repo / "results/zk60_astra_d100_20261202/reproduce"
    controls = repo / "results/zk60_astra_d101_20261202/reproduce"
    spec = importlib.util.spec_from_file_location("d100", package / "stage.py")
    d100 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(d100)
    source = json.loads((stage / "source-manifest.json").read_bytes())
    base = d100.snapshot(stage / "reference")
    assert d100.inventory(base) == source["reference"]["source_sha256"]
    save(out / "source-manifest.json", source)
    patches = json.loads((package / "patches/manifest.json").read_bytes())["arms"]
    manifests = {}
    tests = d100.NATIVE + "hashline/src/private_block/run_fork_tests.rs"
    for size in (3, 8):
        arm = f"parity{size}-reference"
        patch = (package / "patches" / (arm + ".patch")).read_bytes()
        sha = d100.sha(patch)
        assert sha == patches[arm]["patch_sha256"] and patches[arm]["parent"] == "reference"
        if size == 8:
            patch = relocate_registration(patch, base[tests])
        tree = d100.overlay(base, patch)
        for name, data in tree.items():
            p = out / arm / name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
        manifests[arm] = dict(original_patch_sha256=sha, patch_sha256=d100.sha(patch),
                              file_count=len(tree), source_sha256=d100.inventory(tree))
        assert d100.inventory(d100.snapshot(out / arm)) == manifests[arm]["source_sha256"]
    save(out / "fixed-coin-source-manifest.json", dict(revision=source["revision"], controls=manifests))
    subprocess.run([sys.executable, "-B", controls / "extend_controls.py", out], check=True)
    if args.sentinel_script:
        refusal_path = out / "refusal-source-manifest.json"
        refusal = json.loads(refusal_path.read_bytes())
        for arm, record in refusal.items():
            tree = out / arm
            wide = tree / d100.NATIVE / "hashline/src/gpu/metal_wide_commit.rs"
            name = wide.relative_to(tree).as_posix()
            plain = base[name]
            assert d100.sha(plain) == args.expect_wide_sha256
            fixed_file = wide.read_bytes()
            fixed_sha = d100.sha(fixed_file)
            original_patch = (package / "patches" / (arm + ".patch")).read_bytes()
            assert d100.sha(original_patch) == patches[arm]["patch_sha256"]
            selected = b"".join(h for h in re.split(rb"(?m)(?=^--- a/)", original_patch)
                                if h.startswith(b"--- a/" + name.encode() + b"\n"))
            def fixed(data):
                return d100.overlay({name: data}, selected)[name] if selected else data
            assert fixed(plain) == fixed_file
            poison_spec = importlib.util.spec_from_file_location("t3a_sentinel", args.sentinel_script)
            poison = importlib.util.module_from_spec(poison_spec)
            poison_spec.loader.exec_module(poison)
            native_poisoned = poison.overlay(plain.decode()).encode()
            changed = wide.with_suffix(".sentinel")
            subprocess.run([sys.executable, "-B", args.sentinel_script, wide, changed,
                            "--expect-sha256", fixed_sha], check=True)
            assert changed.read_bytes() == fixed(native_poisoned)
            changed.replace(wide)
            record.update(native_wide_sha256=args.expect_wide_sha256,
                          unpoisoned_fixed_wide_sha256=fixed_sha,
                          native_sentinel_wide_sha256=d100.sha(native_poisoned),
                          archived_wide_census_patch_sha256=d100.sha(selected) if selected else None,
                          sole_census_and_sentinel_overlays_commute=True)
            record["before_sentinel_inventory"] = record["source_sha256"]
            record["sentinel_script_sha256"] = d100.sha(args.sentinel_script.read_bytes())
            record["sentinel_wide_sha256"] = d100.sha(wide.read_bytes())
            record["source_sha256"] = d100.inventory(d100.snapshot(tree))
        save(refusal_path, refusal)
    for name in ("inputs.py", "parity_reader.py"):
        shutil.copyfile(package / "runners" / name, out / name)
    print(source["revision"], out.name, flush=True)


if __name__ == "__main__":
    main()
