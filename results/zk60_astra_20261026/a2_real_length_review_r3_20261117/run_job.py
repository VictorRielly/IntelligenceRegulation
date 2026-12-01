"""Durable runner for one bounded, guarded benchmark/build leaf.

Run this controller detached; its child is the repository's existing guard.
Never edits the guard or launches a second leaf. Plans and attempts are immutable.
"""
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
GUARD = ROOT / "scripts/zk60_resource_guard.py"
GUARD_PIN = "ed8b5b38660c88f723be8c0293f48b6a38f54099d143f37ea2fcf9be4b410f17"


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def record(path, value):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(value, indent=2) + "\n")
    tmp.replace(path)


def controlled_environment(inherited, planned):
    # This batch waits for the current U/W and Y controllers to end. Its long leaves use
    # the guard's normal polling interval, including when the host inherited
    # the earlier temporary fast-poll setting. Fixture paths come only from
    # the sealed step plan; fresh verification cannot inherit prover paths.
    if "ZK60_GUARD_POLL_SECS" in planned:
        raise ValueError("A2 batch requires default guard polling")
    env = {k: v for k, v in inherited.items()
           if k != "ZK60_GUARD_POLL_SECS" and not k.startswith("ASTRA_")}
    env.update({str(k): str(v) for k, v in planned.items()})
    return env


def main():
    plan_path = Path(sys.argv[1]).resolve()
    plan_bytes = plan_path.read_bytes()
    plan = json.loads(plan_bytes)
    out = Path(plan["output"]).resolve()
    out.mkdir(parents=True, exist_ok=False)
    start = time.monotonic()
    state = {"started_at_utc": now(), "controller_pid": os.getpid(),
             "plan": str(plan_path), "plan_sha256": hashlib.sha256(plan_bytes).hexdigest(),
             "state": "preflight", "source_pins": plan.get("pins", {})}
    record(out / "state.json", state)
    try:
        assert hashlib.sha256(GUARD.read_bytes()).hexdigest() == GUARD_PIN, "guard changed"
        for path, expected in plan.get("pins", {}).items():
            with Path(path).open("rb") as stream:
                assert hashlib.file_digest(stream, "sha256").hexdigest() == expected, path
        for field in ("need_gib", "cap_gib", "max_secs", "wait_secs"):
            assert 0 < float(plan[field]) < 100000, field
        env = controlled_environment(os.environ, plan.get("env", {}))
        state["guard_poll_policy"] = "default"
        cmd = [sys.executable, str(GUARD), "run", "--class", plan["class"],
               "--label", plan["label"], "--need-gib", str(plan["need_gib"]),
               "--cap-gib", str(plan["cap_gib"]), "--max-secs", str(plan["max_secs"]),
               "--wait-secs", str(plan["wait_secs"]), "--log", str(out / "leaf.log"),
               "--done", str(out / "guard.done"), "--result-json", str(out / "guard.json"),
               "--", *plan["argv"]]
        for name, argv in (("host-before.txt", ["/bin/ps", "-axo", "pid,ppid,%cpu,rss,etime,comm", "-r"]),
                           ("guard-before.txt", [sys.executable, str(GUARD), "status"])):
            r = subprocess.run(argv, capture_output=True, text=True, timeout=20)
            (out / name).write_text(r.stdout + r.stderr)
        with (out / "guard.stderr").open("w") as err, (out / "telemetry.jsonl").open("w") as telem:
            child = subprocess.Popen(cmd, cwd=plan.get("cwd", str(ROOT)), env=env,
                                     stdout=err, stderr=subprocess.STDOUT)
            state.update(state="guard_running_or_queued", guard_pid=child.pid)
            record(out / "state.json", state)
            while child.poll() is None:
                r = subprocess.run(["/bin/ps", "-axo", "pid,ppid,%cpu,rss,etime,comm", "-r"],
                                   capture_output=True, text=True, timeout=15)
                telem.write(json.dumps({"at_utc": now(), "elapsed_s": time.monotonic() - start,
                                       "ps_rc": r.returncode, "top": r.stdout.splitlines()[:25]}) + "\n")
                telem.flush()
                time.sleep(2)
        result = json.loads((out / "guard.json").read_text())
        success = child.returncode == 0 and result.get("exit") == 0 and result.get("child_rc") == 0
        state.update(state="complete" if success else "failed", controller_rc=0 if success else 1,
                     guard_rc=child.returncode, guard_result=result)
    except Exception as exc:
        state.update(state="failed", controller_rc=1, error=f"{type(exc).__name__}: {exc}")
    state.update(ended_at_utc=now(), controller_wall_s=time.monotonic() - start)
    record(out / "terminal.json", state)
    record(out / "state.json", state)
    return state["controller_rc"]


if __name__ == "__main__":
    raise SystemExit(main())
