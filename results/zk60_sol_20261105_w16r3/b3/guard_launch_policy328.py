"""Coordinator18:12 launch-time poll policy; never modifies a running process.

Every new guard uses0.05s until the two original Astra batches are confirmed
terminal together,then removes the override and restores the guard default.
The fixed parent terminal is written only after both child controllers exit.
Absence of that marker is not a claim that a process is currently live.
"""
import json
from pathlib import Path

from d78_public_transcript186 import require

ROOT = Path(__file__).resolve().parents[3]
ASTRA_TERMINAL = ROOT / "results/zk60_astra_20261026/a4_complete_image_validation_20261116/attempts/20261116T160226.739594Z/terminal.json"
ASTRA_PLAN_SHA = "510b2b430940a5e49494e6229b2e6ad5af75579dc6ff7566713d1614e4af9856"
JOBS = {"a4_decoder_chain_proof_20261115": 66627, "a4_complete_image_proof_20261116": 66628}


def choose_policy():
    if not ASTRA_TERMINAL.exists():
        require(not ASTRA_TERMINAL.is_symlink(), "Astra terminal symlink")
        return {"poll_seconds": "0.05", "reason": "coordinator18:12interim;both original Astra terminals not yet established", "evidence": str(ASTRA_TERMINAL)}
    require(ASTRA_TERMINAL.is_file() and not ASTRA_TERMINAL.is_symlink() and ASTRA_TERMINAL.stat().st_size <= 65536, "Astra fixed terminal record")
    terminal = json.loads(ASTRA_TERMINAL.read_text())
    require(terminal["controller_pid"] == 66626 and terminal["plan_sha256"] == ASTRA_PLAN_SHA and terminal["state"] in ("complete", "failed"), "Astra fixed parent terminal identity")
    require(len(terminal["jobs"]) == 2 and {row["name"]: row["pid"] for row in terminal["jobs"]} == JOBS, "Astra fixed child controller identities")
    require(all(row["state"] in ("complete", "failed") and type(row["exit"]) is int for row in terminal["jobs"]), "both Astra children must be terminal")
    return {"poll_seconds": None, "reason": "both original Astra controllers terminal;restore default guard polling", "evidence": str(ASTRA_TERMINAL)}


def guard_environment(base):
    env = dict(base)
    policy = choose_policy()
    env.pop("ZK60_GUARD_POLL_SECS", None)
    if policy["poll_seconds"] is not None:
        env["ZK60_GUARD_POLL_SECS"] = policy["poll_seconds"]
    return env, policy
