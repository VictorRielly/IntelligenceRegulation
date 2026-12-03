"""Stage ordinary one-worker fixed-coin controls for a pinned native revision."""
import argparse
import importlib.util
import json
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
    args = parser.parse_args()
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
    for name in ("inputs.py", "parity_reader.py"):
        shutil.copyfile(package / "runners" / name, out / name)
    print(source["revision"], out.name, flush=True)


if __name__ == "__main__":
    main()
