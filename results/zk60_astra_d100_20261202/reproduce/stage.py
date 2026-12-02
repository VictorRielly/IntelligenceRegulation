"""Rebuild the six D100 source trees, or capture overlays from frozen source trees."""
import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
PIN = "07b1fefac36408d5a42721d4c09207073bdcb5cb"
NATIVE = "ops/zkp-mvp/gpu-metal/"
CRATES = ("hashline", "zkp-core", "wide", "multiproof", "private-block-kernel", "private-block-kernel-shaped")
RESIDENT = "results/zk60_agy_b6b_speed_20261129/j_stream/stream_resident_w16b6j.patch"
RESIDENT_SHA = "6c5e251fbc56d83f3e8aa3ec5b5aebc31289ba14aecd29ce07c238069e8599b0"
PARENTS = {"reference": "resident", "instrumented": "reference"}
for size in (3, 8):
    for arm in ("reference", "instrumented"):
        PARENTS[f"parity{size}-{arm}"] = arm

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def inventory(files):
    h = hashlib.sha256()
    for name in sorted(files):
        h.update(f"{sha(files[name])}  {name}\n".encode())
    return h.hexdigest()

def archive(path):
    files = {}
    with tarfile.open(path) as t:
        need(t.pax_headers.get("comment") == PIN, "expected git archive of the pinned commit")
        for entry in t:
            p = Path(entry.name)
            need(not p.is_absolute() and ".." not in p.parts, "unsafe archive path")
            if entry.isdir():
                continue
            need(entry.isfile() and entry.name not in files and
                 p.is_relative_to(NATIVE) and p.relative_to(NATIVE).parts[0] in CRATES, entry.name)
            files[entry.name] = t.extractfile(entry).read()
    return files

def snapshot(root):
    return {p.relative_to(root).as_posix(): p.read_bytes()
            for crate in CRATES for p in (root / NATIVE / crate).rglob("*") if p.is_file()}

def delta(a, b):
    lines = []
    for k in sorted(a.keys() | b.keys()):
        if a.get(k) == b.get(k):
            continue
        for line in difflib.diff_bytes(difflib.unified_diff, a.get(k,b"").splitlines(True),
                b.get(k,b"").splitlines(True), ("a/"+k if k in a else "/dev/null").encode(),
                ("b/"+k if k in b else "/dev/null").encode(), n=3):
            lines.append(line if line.endswith(b"\n") else line+b"\n\\ No newline at end of file\n")
    return b"".join(lines)

def overlay(files, data):
    """Apply unified hunks with zero fuzz; only touched files need a disk copy."""
    from tempfile import TemporaryDirectory
    # Materialize only touched paths. The upstream resident patch uses offsets on this baseline.
    names = {m.decode() for m in re.findall(rb"^(?:--- a/|\+\+\+ b/)([^\t\r\n]+)", data, re.M)}
    need(names and all(n.startswith(NATIVE) and ".." not in Path(n).parts for n in names), "invalid native patch paths")
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for name in names:
            p = tmp/name
            p.parent.mkdir(parents=True,exist_ok=True)
            if name in files:
                p.write_bytes(files[name])
        subprocess.run(["patch","-p1","-F","0","-E","--batch","-i","-"],input=data,cwd=tmp,check=True,
                       stdout=subprocess.PIPE)
        result = dict(files)
        for n in names:
            if (tmp/n).is_file():
                result[n] = (tmp/n).read_bytes()
            else:
                result.pop(n,None)
    return result

def resident(repo, base):
    patch = (repo/RESIDENT).read_bytes()
    need(sha(patch) == RESIDENT_SHA, "committed resident overlay identity")
    return overlay(base,patch)

def capture(base, repo, roots, dest):
    dest.mkdir(exist_ok=False)
    resident_tree = resident(repo,base)
    trees = {"resident": resident_tree}
    record = {"commit":PIN,"archive_native_sha256":inventory(base),"resident_sha256":inventory(resident_tree),"arms":{}}
    for arm, parent in PARENTS.items():
        tree = snapshot(roots/arm)
        need(len(tree) >= len(base), f"missing source files in {arm}")
        patch = delta(trees[parent],tree)
        need(overlay(trees[parent],patch) == tree, f"patch round trip: {arm}")
        (dest/(arm+".patch")).write_bytes(patch)
        record["arms"][arm] = dict(parent=parent,patch_sha256=sha(patch),source_sha256=inventory(tree),files=len(tree))
        trees[arm] = tree
    (dest/"manifest.json").write_text(json.dumps(record,indent=2)+"\n")

def stage(base, repo, dest, patches):
    record = json.loads((patches/"manifest.json").read_bytes())
    need(record["commit"] == PIN and inventory(base) == record["archive_native_sha256"], "archive inventory mismatch")
    trees = {"resident":resident(repo,base)}
    need(inventory(trees["resident"]) == record["resident_sha256"], "resident inventory mismatch")
    # Verify all six reconstructions before writing a runnable directory.
    for arm,parent in PARENTS.items():
        info = record["arms"][arm]
        patch = (patches/(arm+".patch")).read_bytes()
        need(sha(patch)==info["patch_sha256"] and parent==info["parent"], arm+" patch mismatch")
        trees[arm] = overlay(trees[parent],patch)
        need(inventory(trees[arm])==info["source_sha256"] and len(trees[arm])==info["files"],arm+" source mismatch")
    dest.mkdir(mode=0o700,parents=True,exist_ok=False)
    for arm in PARENTS:
        for name, data in trees[arm].items():
            p = dest/arm/name
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_bytes(data)
    for p in (HERE/"runners").glob("*.py"):
        shutil.copyfile(p,dest/p.name)
    for n in ("controls","study"):
        (dest/n).mkdir()
    record["runner_sha256"] = {p.name:sha(p.read_bytes()) for p in sorted((HERE/"runners").glob("*.py"))}
    record["stager_sha256"] = sha(Path(__file__).read_bytes())
    (dest/"source-manifest.json").write_text(json.dumps(record,indent=2)+"\n")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action",choices=("stage","capture"))
    ap.add_argument("--archive",required=True,type=Path)
    ap.add_argument("--repo",required=True,type=Path)
    ap.add_argument("--out",required=True,type=Path)
    ap.add_argument("--snapshots",type=Path,help="parent of reference, instrumented and the four fixed-coin trees")
    ap.add_argument("--patches",type=Path,default=HERE/"patches")
    a=ap.parse_args()
    os.umask(0o077)
    files=archive(a.archive)
    if a.action=="capture":
        need(a.snapshots and a.snapshots.is_dir(), "capture requires --snapshots")
        capture(files,a.repo,a.snapshots,a.out)
    else:
        stage(files,a.repo,a.out,a.patches)
    print(a.action,"complete",a.out)

if __name__=="__main__":
    main()
