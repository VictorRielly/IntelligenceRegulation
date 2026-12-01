"""The exact Batch 3 no-Metal archive leg. Only build mode executes a leaf."""

import argparse
from hashlib import file_digest, sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile

from prepare_speed_batch3_release import ASTRA, COMPOSED, CRATES, HERE, NATIVE_REL, ROOT, git, inventory, record_hash, require
from run_batch3_cpu_profile import read, require_guard, write

MERGE = "d46a0e5f72e0b516dbaf55fa1d9e8e70d51ed0f8"
PACKAGE = (HERE/"speed_batch3_release").relative_to(ROOT)
MANIFEST = "SPEED_D84_3_MANIFEST.json"
PATCH = "SPEED_D84_3_NATIVE.patch"
GUARD = ROOT/"scripts/zk60_resource_guard.py"
ARCHIVES = {"W16R2":"frozen-legacy", "/1":"frozen-v1", "/2":"frozen-v2"}
OLD = HERE.parent/"verify_legacy.py"
OLD_ARCHIVE_GATE = "bfe20f306af310d635f5e8561571738eea44325886e1cc87cca17336fa4cef28"


def sha(path):
    with path.open("rb") as f:
        return file_digest(f,"sha256").hexdigest()


def expected():
    v1 = read(ASTRA/"TRAINED_RESULT.json")
    v2 = read(ASTRA/"REVISION2_TRAINED_RESULT.json")
    path=ASTRA/"D84_BATCH2_ARCHIVE_REPLAYS.json"
    require(sha(path)==OLD_ARCHIVE_GATE,"original independent frozen verifier report")
    old=read(path)["replays"]["cpu"]["W16R2"]
    e={"W16R2":{k:old[k] for k in ("proof_bytes","profile","statement_sha256")},
       "/1":{k:v1[k] for k in ("proof_bytes","archive_sha256","statement_sha256","trained_identity")},
       "/2":{k:v2[k] for k in ("proof_bytes","archive_sha256","statement_sha256","trained_identity")}}
    require((e["/1"]["proof_bytes"],e["/2"]["proof_bytes"])==(45_808_552,46_175_696), "qualified frozen receipt extents")
    return e


def drivers():
    return {n:sha(path) for n,path in (("W16R2",OLD),("/1",ASTRA/"replay_frozen.py"),("/2",ASTRA/"replay_revision2.py"))}


def prepare(work, commit, package):
    require(re.fullmatch(r"[0-9a-f]{40}",commit) and git("rev-parse","--verify",commit+"^{commit}").decode().strip()==commit,
            "full exact committed Batch 3 candidate")
    require(git("rev-parse", "--verify", "refs/heads/speed/d84-3").decode().strip()==commit,
            "Claude’s exact speed/d84-3 branch head")
    git("merge-base","--is-ancestor",MERGE,commit)
    require(not package.is_absolute() and ".." not in package.parts,"package path is repository-relative")
    raw=git("show",f"{commit}:{package/MANIFEST}")
    manifest=json.loads(raw)
    packaged_patch=git("show",f"{commit}:{package/PATCH}")
    require(manifest["base_commit"]==MERGE and manifest["post_patch_native_sha256"]==COMPOSED and
            sha256(packaged_patch).hexdigest()==manifest["patch_sha256"] and manifest["pre_packaging_metal_hardware_gate"]["guard_id"],
            "the committed native handoff follows the merge and Metal qualification")
    paths=git("diff","--no-renames","--name-only",MERGE,commit,"--",NATIVE_REL).decode().splitlines()
    actual={p:sha256(git("show",f"{commit}:{p}")).hexdigest() for p in paths}
    require(actual==manifest["changed_sources"] and len(actual)==11,"the exact native scope under review")
    work.mkdir(mode=0o700)
    body=git("archive",commit,"--",*((NATIVE_REL/c).as_posix() for c in CRATES))
    with tarfile.open(fileobj=BytesIO(body)) as packet:
        packet.extractall(work/"guest-source",filter="data")
    native=work/"guest-source"/NATIVE_REL
    require(record_hash(inventory(native))==COMPOSED and not (native/"hashline/examples/d84_first_block_fixture.rs").exists(),
            "clean independently extracted six-crate native verifier, no seeded code")
    row=dict(commit=commit,base=MERGE,native_git_tree=git("rev-parse",f"{commit}:{NATIVE_REL}").decode().strip(),
             native_sha256=COMPOSED,manifest_sha256=sha256(raw).hexdigest(),patch_sha256=manifest["patch_sha256"],
             archive_pins=expected(),archive_driver_sha256=drivers())
    write(work/"source.json",row)
    return row


def exe(work):
    return work/"guest-target/release/examples/zk60_classify"


def build(work):
    rid=require_guard("build")
    pin=read(work/"source.json")
    tree=work/"guest-source"/NATIVE_REL
    require(record_hash(inventory(tree))==pin["native_sha256"]==COMPOSED, "unmodified exact committed verifier")
    cmd=["cargo","build","--release","--offline","--locked","-j","3","--no-default-features","--manifest-path",tree/"hashline/Cargo.toml",
         "--target-dir",work/"guest-target","--example","zk60_classify"]
    subprocess.run(cmd,check=True)
    libs=subprocess.check_output(["otool","-L",exe(work)])
    require(b"Metal.framework" not in libs,"the guest is separately compiled with no Metal linkage")
    row=dict(guard_id=rid,source_sha256=sha(work/"source.json"),binary_sha256=sha(exe(work)),
             linked_frameworks_sha256=sha256(libs).hexdigest(),metal_linked=False)
    write(work/"build.json",row)
    return row


def leaf(work, py, profile):
    if profile is None:
        return [str(py),"-B",__file__,"build",str(work)]
    front=[str(py),"-IB"]
    if profile=="W16R2":
        return front+[str(OLD),str(work/"legacy-guest-receipt"),str(exe(work))]
    if profile=="/1":
        return front+[str(ASTRA/"replay_frozen.py"),str(exe(work)),str(work)]
    return front+[str(ASTRA/"replay_revision2.py"),str(exe(work)),str(work),"--record",str(ASTRA/"REVISION2_TRAINED_RESULT.json")]


def job(work,py,profile):
    n=ARCHIVES[profile] if profile is not None else "build"
    label=f"sol-d84-3-guest-{n}"
    kind="build" if profile is None else "cpu"
    return [str(py),"-IB",str(GUARD),"run","--class",kind,"--label",label,"--need-gib","8","--cap-gib","16",
            "--wait-secs","7200","--max-secs","1800" if profile is None else "900","--log",str(work/f"{n}.log"),
            "--result-json",str(work/f"{n}.guard.json"),"--",*leaf(work,py,profile)]


def checked_terminal(work,py,profile):
    n=ARCHIVES[profile] if profile is not None else "build"
    p=work/f"{n}.guard.json"
    g=read(p)
    require(g["exit"]==g["child_rc"]==0 and not g["guard_killed"] and not g["guard_error"] and g["cmd"]==leaf(work,py,profile)[:8]
            and g["class"]==("build" if profile is None else "cpu") and g["label"]==f"sol-d84-3-guest-{n}",
            "original successful guard with exact no-Metal archive command")
    return g,sha(p)


def bound_guest(work,py):
    row=read(work/"build.json")
    g,_=checked_terminal(work,py,None)
    require(row["guard_id"]==g["run_id"] and row["source_sha256"]==sha(work/"source.json") and row["binary_sha256"]==sha(exe(work)) and
            row["metal_linked"] is False and read(work/"source.json")["archive_driver_sha256"]==drivers(),
            "one unchanged independently built no-Metal verifier and three archived drivers")
    return row


def result(profile,row,pin,binary_hash):
    require(row["proof_bytes"]==pin["proof_bytes"], "same frozen payload length")
    # /1's existing helper rehashes the statement from the pinned archive but
    # publishes only the archive hash and trained identity in its result.
    if profile!="/1" or "statement_sha256" in row:
        require(row["statement_sha256"]==pin["statement_sha256"],"same frozen statement")
    if profile=="W16R2":
        require(row["verified"] is True and row["legacy_frames_rehashed"]==28 and row["whole_run_floor_bits"]==97 and
                row["verifier_sha256"]==binary_hash and row["profile"]==pin["profile"],"legacy receipt accepted by this verifier")
    else:
        require(row["accepted"] is True and row["frames"]==28 and row["guest_binary_sha256"]==binary_hash and
                row["archive_sha256"]==pin["archive_sha256"],"tagged frozen archive accepted by this verifier")
        if profile=="/1":
            require(row.get("expected_identity",row.get("trained_statement_identity"))==pin["trained_identity"],"pinned /1 trained statement")
        else:
            require(row.get("whole_run_floor_bits",row.get("floor_bits"))==97,"pinned /2 proof floor")
    return dict(verified=True,frames=28,proof_bytes=row["proof_bytes"],statement_sha256=pin["statement_sha256"])


def report(work,py):
    source=read(work/"source.json")
    built=bound_guest(work,py)
    require(source["archive_pins"]==expected(), "same pinned public archives")
    rows={}
    ids={built["guard_id"]}
    for profile,n in ARCHIVES.items():
        g,terminal=checked_terminal(work,py,profile)
        require(g["run_id"] not in ids,"three independent guarded replays")
        ids.add(g["run_id"])
        log=work/f"{n}.log"
        rows[profile]={**result(profile,read(log),source["archive_pins"][profile],built["binary_sha256"]),
                       "guard_id":g["run_id"],"terminal_guard_sha256":terminal,"log_sha256":sha(log)}
    return dict(scope="Separately built no-Metal archive leg only, not the complete Batch 3 gate.",
                exact_candidate=source["commit"],native_sha256=source["native_sha256"],guest_sha256=built["binary_sha256"],replays=rows)


if __name__=="__main__":
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("prepare","build-command","build","replay-commands","report"))
    p.add_argument("work",type=Path)
    p.add_argument("--commit")
    p.add_argument("--package",type=Path,default=PACKAGE)
    p.add_argument("--python",type=Path,default=Path(sys.executable))
    a=p.parse_args()
    work=a.work.resolve(strict=a.mode!="prepare")
    py=a.python.absolute()
    if a.mode=="prepare" and a.commit:
        out=prepare(work,a.commit,a.package)
    else:
        require(not work.stat().st_mode & 0o077 and os.access(py,os.X_OK), "owner-only work and existing runtime")
        if a.mode=="build-command":
            require(read(work/"source.json")["native_sha256"]==COMPOSED,"exact committed source pin")
            out=job(work,py,None)
        elif a.mode=="build":
            out=build(work)
        elif a.mode=="replay-commands":
            bound_guest(work,py)
            out={n:job(work,py,n) for n in ARCHIVES}
        elif a.mode=="report":
            out=report(work,py)
        else:
            p.error("prepare needs --commit")
    print(json.dumps(out,indent=2))
