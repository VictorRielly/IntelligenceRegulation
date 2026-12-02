"""Dedicated, fixed-coin test artifact readers. Production receipts use the regular binaries."""
import hashlib
import json
import os
from pathlib import Path
import sys
from inputs import REPO, boundary_run, NATIVE_MODELS
from boundary_run import require as need
from proven_media.classifier_cli import CONTEXT
JOINT = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier/joint_boundary"
sys.path.insert(0, str(JOINT))
import run_joint_fixed_caller as original
GOLD = REPO / "results/zk60_agy_b6b_speed_20261129/j_exact_commit_gate/J_FIXED_CALLER_PARITY.json"
GOLD_SHA = "62372e80cc0582b9432b8efdff4b4c1a3d5a6ba0599caca3a1be2f890506c9f1"
PROFILES = {"legacy": ("w16r2-dev-only/2",669561472),"joint":("w16b6j-dev-only/1",31315188)}
FIELDS = ("frames","h","block","opening","j_cursors","source_cursor","j_trees")
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path):
    return json.loads(path.read_bytes())
def reference(profile):
    need(digest(GOLD) == GOLD_SHA, "historical oracle identity")
    key = "joint-cpu-8" if profile == "joint" else profile+"-candidate"
    return read(GOLD)["cases"][key]["markers"]

def device_events(log, arm, profile):
    # Require completed device counters in order before each particular block frame.
    pending, committed, frames = [], [], []
    for line in log.splitlines():
        if line.startswith("D89-METAL|"):
            parts = line.split("|")[1:]
            need(len(parts)==6 and all(x.isdecimal() for x in parts), "bad Metal counter")
            pending.append(list(map(int, parts)))
        if line.startswith("J-CALLER-FRAME|"):
            index = int(line.split("|")[1])
            frames.append(index)
            expected = []
            if arm=="candidate" and profile!="legacy" and 1<=index<=26:
                expected = [(36,21),(42,21),(68,20 if profile=="v1" else 18)]
            need([(r,d) for r,d,*_ in pending] == expected, f"{arm}/{profile} frame {index} committer path")
            need(all(calls==1 and completed==r and chunks>=1 and fb==0
                     for r,_,calls,completed,chunks,fb in pending), f"Metal incomplete/fallback at frame {index}")
            committed.extend(pending)
            pending = []
    need(not pending and frames==list(range(28)), "28 complete frames and no trailing calls")
    return committed

def match_reference(marks, profile):
    gold = reference(profile)
    for field in FIELDS:
        need(marks[field] == gold[field], f"{profile} historical fixed-coin {field} mismatch")
    total = sum(int(x[1]) for x in marks["frames"])
    need(total == PROFILES[profile][1], f"{profile} proof byte total")
    return total

def case_result(dest, arm, profile):
    text = (dest/"native.log").read_text()
    original.empty(dest)
    private, private_hash = original.owner_refusal(dest)
    loaded = [json.loads(s) for s in text.splitlines() if s.startswith('{"event":"loaded"')]
    need(len(loaded)==1 and loaded[0]["run_profile"]=="hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-"+PROFILES[profile][0]
         and loaded[0]["blocks"]==26 and loaded[0]["content_length_n"]==52 and loaded[0]["chunk"]==0,
         "wrong trained request/selector")
    need("test result: ok. 1 passed; 0 failed;" in text, "one exact trained test completed")
    # v4 distinguishes GPU/CPU for J. Its other selectors share the same reader.
    reader_case = "joint-metal-8" if profile=="joint" else profile+"-candidate"
    marks = original.decode(text,reader_case,private)
    dev = device_events(text,arm,profile)
    return dict(proof_bytes=match_reference(marks,profile), full_commits=len(dev),
                device_rows=sum(x[3] for x in dev), markers=marks, commits=dev,
                log_sha256=digest(dest/"native.log"), diagnostic_sha256=private_hash)

def clean_env(run):
    env = {k:v for k,v in os.environ.items() if not k.startswith(("HL_","DYLD_","A26_","RUSTFLAGS",
           "CARGO_ENCODED_RUSTFLAGS","RUSTC_WRAPPER","RUSTC_WORKSPACE_WRAPPER","D89_"))}
    env.update(TMPDIR=str(run/"tmp"), RAYON_NUM_THREADS="8", VECLIB_MAXIMUM_THREADS="2",
               OPENBLAS_NUM_THREADS="2", OMP_NUM_THREADS="2")
    return env


BLOCKS = 32
NAMES = ["head",*(f"fork-{k:03}" for k in range(BLOCKS)),"tail"]
TEST = "private_block::run::fork::tests::d89_exact_j31_8b"

def read_frames(reader):
    frames = []
    total = 0
    for i, name in enumerate(NAMES):
        raw = reader.read(8)
        need(len(raw) == 8, f"missing length for {name}")
        size = int.from_bytes(raw, "little")
        magic = b"HLFKJB01"
        if i == 0:
            need(size == 112, "invalid D90 head size")
            magic = b"HLFKJH01"
        elif i == len(NAMES) - 1:
            need(size == 2_180_772, "invalid D90 tail size")
            magic = b"HLFKJT01"
        need(48 <= size <= 39_500_000 - total, f"invalid {name} length {size}")
        frame = reader.read(size)
        need(len(frame) == size and frame.startswith(magic), f"incomplete or wrong {name}")
        need(int.from_bytes(frame[40:48], "little") == BLOCKS, f"wrong L in {name}")
        if 0 < i <= BLOCKS:
            need(int.from_bytes(frame[48:56], "little") == i - 1, f"wrong fork index in {name}")
        frames.append(frame)
        total += size
    need(reader.read(1) == b"", "unexpected trailing data after the tail")
    return frames


