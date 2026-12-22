#!/usr/bin/env python3
"""Resource guard for heavy zk60 jobs on the shared 15.4 GiB / 8 GiB-VRAM box.

Why this exists.  On 2026-09-29 the WSL box froze hard at 17:40 PDT (journal
ends mid-run, no OOM line, no shutdown) while a 12-block GPU stack proof,
a 1B calibration run, a Rust build/test, the Python suite and several agent
sessions were all live.  A one-block CPU proof alone peaks near 10.5 GiB of
host RAM (2026-09-27 dense A/B), so heavy jobs cannot overlap on this box.
The old rule ("one heavy job under /tmp/zk-heavy.lock") was voluntary and did
not cover builds, calibration scripts or the "CPU-light" exemption.

INTERFACE (guard the leaf command, never a wrapper that guards its own steps):

  zk60_resource_guard.py run --class {light,build,cpu,gpu} [--label L]
        [--need-gib N] [--cap-gib N] [--wait-secs S] [--max-secs S]
        [--log PATH] [--done PATH] [--result-json PATH] [--no-cgroup]
        -- command args...
  zk60_resource_guard.py status [--json]      memory, budget, locks, GPU, top RSS
  zk60_resource_guard.py check --class C      dry run: would this start now?

What `run` does for one command:
  1. admission: waits, HOLDING NO LOCK, until the declared memory of all live
     guarded jobs plus this one fits the budget, live MemAvailable covers the
     job plus a margin, swap is unused, (gpu) the card reads idle and
     readable, and (cpu/gpu/build) the host drive holding the VM disk and the
     Windows page file has at least the disk floor free.  Optional, OFF by default:
     first-come-first-served for heavy jobs waiting only for the heavy slot,
     with separate budget reservations.
     Enable with `touch <state>/fifo.on` (this host, on the next poll) or set
     ZK60_GUARD_FIFO=1 for every participating guard (=0 opts one out).
     Waiting heavy jobs keep their place even while a heavy job is live. A
     ticket for heavy order alone does not reserve RAM from light jobs. Tickets
     are held under flock, so a dead waiter's ticket is reaped;
  2. then takes the flock files the detached-run protocol already uses, so
     guarded jobs and old-style `flock /tmp/zk-heavy.lock cmd` wrappers
     serialize together.  cpu, gpu AND build jobs all hold /tmp/zk-heavy.lock (a
     build never overlaps a proof); builds then also hold /tmp/zk-build.lock.
     Lock order is always heavy -> build.  Only `light` jobs (cap 1.5 GiB) run
     beside a heavy job.  Admission is decided again under the locks; if it
     fails there, the locks are released and the job goes back to step 1, so a
     job waiting for memory never blocks the heavy lock (2026-10-17 gap);
  3. runs the command in its own systemd scope (kernel MemoryMax, no swap,
     nested in zk60.slice, a 12 GiB group cap) when `systemd-run --user` works,
     so a runaway job is OOM-killed inside its cgroup instead of freezing the
     VM.  The scope has an explicit name (zk60-<run_id>.scope) and ONLY that
     exact unit is ever adopted for tracking or killing; a session scope the
     caller happens to be in is never trusted, and a cgroup that contains the
     guard or its parent is refused.  Inside it, children that call setsid or
     double-fork are still counted, capped and killed.  Without cgroups the
     guard follows the parent chain plus process group instead;
  4. watchdog (0.5 s): kills the whole job if host MemAvailable falls under the
     floor, its cgroup memory.current (or summed RSS without a cgroup) passes
     the cap, VRAM passes the cap or GPU telemetry is lost, the host drive
     falls under the disk kill floor (checked every 5 s), or --max-secs passes.
     A watchdog exception also kills the job;
  5. SIGTERM/SIGINT/SIGHUP to the guard = terminate the job (SIGTERM, grace,
     then SIGKILL), publish the terminal record, then release the locks.  The
     caller should send SIGTERM and WAIT, never SIGKILL the guard;
  6. after the command exits, stragglers still in the job's cgroup are killed
     and counted; for gpu jobs the heavy lock is kept until VRAM has drained;
  7. the lock and registry descriptors are inherited by the job, so if the guard
     itself is SIGKILLed the locks stay held until the job's processes are gone;
  8. EVERY path (refused, launch failed, killed, done) writes one terminal
     record to --result-json (atomic), --done and results/zk60_resource_guard/
     history.jsonl, which survives reboots unlike /tmp.

Terminal record fields callers rely on: exit, child_rc, guard_killed,
child_wall_seconds (Popen to command exit; excludes queue, setup and drain),
peak_rss_gib, peak_cgroup_gib, peak_vram_mib, enforcement, refused.

Exit codes: the command's own code; 70 refused; 71 guard error (job killed);
75 killed by the guard watchdog/signal; 76 command succeeded but the GPU did
not drain (do not start another GPU job until nvidia-smi reads idle); 127
launch failed; 137 from the kernel memory cap.

Nested calls: a guarded job that runs the guard again is refused (its parent
already holds the locks and the budget).  Environment strings are never
trusted as proof of inheritance: a stale ZK60_GUARD_JOB is ignored and the
call is treated as top level with full admission.  Code running inside a
guarded job that must take a lock itself should read ZK60_GUARD_HELD_LOCKS
(informational) and skip the ones listed.
"""
from __future__ import annotations

import argparse
import fcntl
import json
import math
import os
import re
import signal
import subprocess
import sys
import time
import uuid
from pathlib import Path

GIB = 1024 ** 3
MIB = 1024 ** 2
REPO = Path(__file__).resolve().parents[1]

# macOS backend (2026-10-31, the M3 Ultra Mac Studio: no /proc, no systemd, no
# nvidia-smi).  Every Linux probe keeps its body unchanged.  On Darwin a probe
# reads the macOS equivalent ONLY while its source is still the built-in default
# (MEMINFO, NVIDIA_SMI), so the regression tests' fakes keep exercising the Linux
# parsers on any host.  Process probes (ps instead of /proc) switch on Darwin
# alone: there is no fake /proc process table to honour.  Enforcement on Darwin
# is "watchdog-only" (no kernel memory cap exists to adopt).
DARWIN = sys.platform == "darwin"

STATE_DIR = Path(os.environ.get("ZK60_GUARD_DIR", "/tmp/zk-guard"))
HEAVY_LOCK = Path(os.environ.get("ZK60_HEAVY_LOCK", "/tmp/zk-heavy.lock"))
BUILD_LOCK = Path(os.environ.get("ZK60_BUILD_LOCK", "/tmp/zk-build.lock"))
LOCKS = {"heavy": HEAVY_LOCK, "build": BUILD_LOCK}
HISTORY = Path(os.environ.get(
    "ZK60_GUARD_HISTORY", str(REPO / "results/zk60_resource_guard/history.jsonl")))
MEMINFO = os.environ.get("ZK60_GUARD_MEMINFO", "/proc/meminfo")
NVIDIA_SMI = os.environ.get("ZK60_GUARD_NVIDIA_SMI", "nvidia-smi")
SLICE_UNIT = Path.home() / ".config/systemd/user/zk60.slice"
PROC_ROOT = Path("/proc")            # the regression tests point these at fakes
CG_ROOT = Path("/sys/fs/cgroup")

# Declared memory (need, for admission) and hard cap, in GiB, per job class.
# cpu/gpu numbers are the 2026-09-27 dense one-block A/B host high-water marks
# (10,524 / 4,411.5 MiB) with headroom; replace with history.jsonl peaks once
# 12-block and trained-stack runs have been measured.  Locks are taken in the
# listed order (heavy before build) and never reversed, so waiters cannot
# deadlock against legacy wrappers that nest build inside heavy.
CLASSES = {
    "light": {"need": 0.5, "cap": 1.5, "locks": []},
    "build": {"need": 4.0, "cap": 5.5, "locks": ["heavy", "build"]},
    "cpu": {"need": 11.0, "cap": 11.5, "locks": ["heavy"]},
    "gpu": {"need": 5.0, "cap": 6.5, "locks": ["heavy"]},
}
RESERVE_GIB = 3.5          # left for the OS, page cache, agent sessions
ADMIT_MARGIN_GIB = 1.0     # live MemAvailable must cover need + this
FLOOR_GIB = 1.2            # watchdog kills the job under this MemAvailable
VRAM_IDLE_MIB = 400        # card counts as idle at or below this
VRAM_CAP_MIB = 7400        # of 8,188: above this WSL starts thrashing the host
GPU_BLIND_LIMIT = 5        # consecutive unreadable GPU samples (2 s apart) = kill
PS_BLIND_LIMIT = 3         # Darwin: consecutive unreadable ps samples (0.5 s apart) = kill
VRAM_DRAIN_SECS = float(os.environ.get("ZK60_GUARD_DRAIN_SECS", "180"))
TERM_GRACE_SECS = float(os.environ.get("ZK60_GUARD_TERM_GRACE_SECS", "15"))


def _env_secs(name: str, default: float) -> float:
    try:
        v = float(os.environ.get(name, default))
    except ValueError:
        return default
    return v if math.isfinite(v) and v > 0 else default


# Admission wait and FIFO queue (2026-10-21).  A waiting job re-checks admission
# every ADMIT_POLL_SECS. A fresh ticket (TICKET_STALE_SECS) can reserve a place
# in heavy order and/or the declared memory budget, for at most
# FIFO_MAX_PRIORITY_SECS total. READY_GRACE_SECS only limits the separate
# budget reservation once a job's own verdict says "go".
ADMIT_POLL_SECS = _env_secs("ZK60_GUARD_POLL_SECS", 5.0)
TICKET_STALE_SECS = _env_secs("ZK60_GUARD_TICKET_STALE_SECS", 60.0)
FIFO_MAX_PRIORITY_SECS = _env_secs("ZK60_GUARD_FIFO_MAX_PRIORITY_SECS", 3600.0)
READY_GRACE_SECS = 5.0
# FIFO is OFF unless switched on: `touch <state>/fifo.on` (all guards, at their next
# poll) or ZK60_GUARD_FIFO=1 (this process).  ZK60_GUARD_FIFO=0 keeps this process
# out of the queue even when the file exists.
FIFO_ENV = os.environ.get("ZK60_GUARD_FIFO", "")
# Concurrent build slots (2026-12-04).  Default 1 (legacy strict single-slot).
# Write an integer > 1 to `<state>/build_slots` (all guards, at their next poll)
# or set ZK60_GUARD_BUILD_SLOTS=N (=1 opts one process back to single-slot).
# Only `build` jobs share slots (via LOCK_SH on heavy/build locks); `cpu`, `gpu`,
# and legacy flock wrappers keep strict LOCK_EX mutual exclusion and FIFO priority.
BUILD_SLOTS_ENV = os.environ.get("ZK60_GUARD_BUILD_SLOTS", "")


def _env_gib(name: str, default: float) -> float:
    try:
        v = float(os.environ.get(name, default))
    except ValueError:
        return default
    return v if math.isfinite(v) and v >= 0 else default


# Host drive (2026-10-30).  On the laptop C: holds the WSL disk file and Windows'
# page file.  2026-10-29 it ran full and the laptop crashed: the page file could not
# grow to back memory.  Heavy jobs wait while it is under DISK_FLOOR_GIB; a live job
# of any class is killed under DISK_KILL_GIB.  A missing path (plain Linux box) or an
# empty ZK60_GUARD_HOST_DRIVE switches both checks off.  On Darwin the default is
# /System/Volumes/VM, the APFS volume holding the swap files (it shares its
# container's free space with the Data volume, so a full disk stops swap growth
# exactly as a full C: stopped the Windows page file).
HOST_DRIVE = os.environ.get("ZK60_GUARD_HOST_DRIVE",
                            "/System/Volumes/VM" if DARWIN else "/mnt/c")
DISK_FLOOR_GIB = _env_gib("ZK60_GUARD_DISK_FLOOR_GIB", 40.0)
DISK_KILL_GIB = _env_gib("ZK60_GUARD_DISK_KILL_GIB", 8.0)
DISK_POLL_SECS = 5.0

EXIT_REFUSED = 70
EXIT_GUARD_ERROR = 71
EXIT_KILLED = 75
EXIT_GPU_DRAIN = 76
EXIT_LAUNCH_FAILED = 127


def now() -> float:
    return time.time()


def iso(t: float | None = None) -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t if t else now()))


def log(msg: str) -> None:
    print(f"[zk60-guard {time.strftime('%H:%M:%S')}] {msg}", file=sys.stderr, flush=True)


def write_atomic(path: str | Path, text: str) -> None:
    tmp = Path(str(path) + f".tmp{os.getpid()}")
    tmp.write_text(text)
    os.replace(tmp, path)


def append_history(rec: dict) -> None:
    try:
        HISTORY.parent.mkdir(parents=True, exist_ok=True)
        with open(HISTORY, "a") as h:
            h.write(json.dumps(rec) + "\n")
    except OSError as e:
        log(f"history not written: {e}")


def identity() -> dict:
    """Evidence that survives reboots and pid namespaces (a bare pid does not)."""
    out: dict = {"guard_pid": os.getpid()}
    for key, path in (("boot_id", "/proc/sys/kernel/random/boot_id"),):
        try:
            out[key] = Path(path).read_text().strip()
        except OSError:
            out[key] = None
    try:
        out["pid_ns"] = os.readlink("/proc/self/ns/pid")
    except OSError:
        out["pid_ns"] = None
    try:
        stat = Path("/proc/self/stat").read_text()
        out["guard_starttime_ticks"] = int(stat[stat.rindex(")") + 2:].split()[19])
    except (OSError, ValueError, IndexError):
        out["guard_starttime_ticks"] = None
    if DARWIN:
        # macOS has one pid namespace (pid_ns stays None), the per-boot UUID
        # kern.bootsessionuuid, and a whole-second process start time.  On
        # Darwin guard_starttime_ticks therefore holds epoch SECONDS, not
        # ticks since boot: an opaque identity value used with boot_id and the
        # pid, never compared across hosts (the record shape is frozen, so the
        # unit is documented here rather than in a new key).
        try:
            out["boot_id"] = _sysctl("kern.bootsessionuuid")
        except OSError:
            out["boot_id"] = None
        out["guard_starttime_ticks"] = _darwin_start_epoch(os.getpid())
    ids = {}
    for name, p in LOCKS.items():
        try:
            st = os.stat(p)
            ids[name] = f"{st.st_dev}:{st.st_ino}"
        except OSError:
            ids[name] = None
    out["lock_ids"] = ids
    return out


# ---------------------------------------------------------------- probes ----

_PROBE_ENV = dict(os.environ, LC_ALL="C")   # ps lstart, decimal points: parse in the C locale


def _run_text(argv: list[str], timeout: float = 5) -> str:
    """stdout of a short probe command (C locale, undecodable bytes replaced, as
    the Linux /proc reads do); OSError when it cannot start, fails or times out."""
    try:
        r = subprocess.run(argv, capture_output=True, timeout=timeout, env=_PROBE_ENV)
    except subprocess.TimeoutExpired as e:
        raise OSError(f"{argv[0]} timed out") from e
    if r.returncode != 0:
        raise OSError(f"{' '.join(argv)} exited {r.returncode}")
    return r.stdout.decode("utf-8", "replace")


def _sysctl(name: str) -> str:
    v = _run_text(["/usr/sbin/sysctl", "-n", name]).strip()
    if not v:
        raise OSError(f"sysctl {name} is empty")
    return v


def _darwin_start_epoch(pid: int) -> int | None:
    try:
        lstart = _run_text(["/bin/ps", "-o", "lstart=", "-p", str(pid)]).strip()
        return int(time.mktime(time.strptime(lstart, "%a %b %d %H:%M:%S %Y")))
    except (OSError, ValueError):
        return None


_DARWIN_MEMSIZE: int | None = None
_SIZE_UNITS = {"K": 1024, "M": MIB, "G": GIB, "T": 1024 * GIB}


def _darwin_meminfo() -> dict[str, int]:
    """/proc/meminfo's keys, in bytes, from vm_stat and sysctl.

    MemAvailable = free + speculative + min(inactive, file-backed - speculative)
    pages.  The
    inactive queue also holds anonymous pages, which the kernel can reclaim only
    by compressing or swapping them, so inactive pages are counted only up to the
    file-backed total (droppable without I/O to swap).  This is at or below the
    kernel's own available-memory figure (free + speculative + all file-backed),
    and under anonymous-memory pressure it falls with free memory, so the kill
    floor still fires (review of 2026-10-31).  Swap comes from vm.swapusage; macOS
    grows swap on demand, so SwapTotal is the current size, not a configured
    maximum.  Any unreadable or unparsable source raises OSError, as a missing
    /proc/meminfo does."""
    global _DARWIN_MEMSIZE
    try:
        text = _run_text(["/usr/bin/vm_stat"])
        lines = text.splitlines()
        page = int(re.search(r"page size of (\d+) bytes", lines[0]).group(1))
        pages: dict[str, int] = {}
        for line in lines[1:]:
            k, _, v = line.partition(":")
            v = v.strip().rstrip(".")
            if v.isdigit():
                pages[k.strip().strip('"')] = int(v)
        if _DARWIN_MEMSIZE is None:
            _DARWIN_MEMSIZE = int(_sysctl("hw.memsize"))
        swap = _sysctl("vm.swapusage")  # "total = 0.00M  used = 0.00M  free = 0.00M ..."

        def size(key: str) -> int:
            m = re.search(key + r" = ([\d.]+)([KMGT])", swap)
            return int(float(m.group(1)) * _SIZE_UNITS[m.group(2)])

        free = pages["Pages free"]
        spec = pages.get("Pages speculative", 0)
        # file-backed pages include the speculative ones: subtract them so no page
        # is counted twice
        avail = free + spec + min(pages["Pages inactive"],
                                  max(0, pages["File-backed pages"] - spec))
        return {"MemTotal": _DARWIN_MEMSIZE, "MemFree": free * page,
                "MemAvailable": avail * page,
                "SwapTotal": size("total"), "SwapFree": size("free")}
    except (KeyError, ValueError, AttributeError, IndexError) as e:
        raise OSError(f"macOS memory statistics unparsable: {e}") from e


def meminfo() -> dict[str, int]:
    if DARWIN and MEMINFO == "/proc/meminfo":
        return _darwin_meminfo()
    out: dict[str, int] = {}
    with open(MEMINFO) as f:
        for line in f:
            k, _, v = line.partition(":")
            parts = v.split()
            if parts:
                out[k] = int(parts[0]) * 1024
    return out


def host_drive_free_gib() -> float | None:
    """Free GiB on HOST_DRIVE, or None when there is none to check on this box."""
    if not HOST_DRIVE:
        return None
    try:
        st = os.statvfs(HOST_DRIVE)
    except OSError:
        return None
    return st.f_bavail * st.f_frsize / GIB


def darwin_gpu_source() -> bool:
    """True when GPU telemetry comes from the Apple GPU (ioreg), not nvidia-smi."""
    return DARWIN and NVIDIA_SMI == "nvidia-smi"


_DARWIN_GPU_BUDGET_MIB: int | None = None


def _darwin_gpu_budget_mib() -> int:
    """The Apple GPU's working-set budget in unified memory, MiB:
    ZK60_GUARD_GPU_BUDGET_MIB, else iogpu.wired_limit_mb when an administrator
    set it, else 3/4 of RAM (macOS's default GPU working-set limit on large-memory
    Macs [MODEL]; a Metal backend should record recommendedMaxWorkingSetSize)."""
    global _DARWIN_GPU_BUDGET_MIB
    if _DARWIN_GPU_BUDGET_MIB is None:
        env = os.environ.get("ZK60_GUARD_GPU_BUDGET_MIB", "")
        if env.isdigit() and int(env) > 0:
            budget = int(env)
        else:
            try:
                wired = int(_sysctl("iogpu.wired_limit_mb"))
            except (OSError, ValueError):
                wired = 0
            try:
                budget = wired if wired > 0 else int(_sysctl("hw.memsize")) * 3 // 4 // MIB
            except (OSError, ValueError):
                return 0           # not cached: the next call probes again
        _DARWIN_GPU_BUDGET_MIB = budget
    return _DARWIN_GPU_BUDGET_MIB


def _darwin_gpu_mib() -> tuple[int, int] | None:
    """(used, budget) MiB for the Apple GPU.  `used` is IOAccelerator's
    PerformanceStatistics "In use system memory": GPU allocations of every
    process in unified memory, readable without root.  It is never zero: the
    window server alone held about 1.2 GiB at idle on 2026-10-31, which is why
    the Darwin idle threshold is higher (vram_idle_mib)."""
    try:
        text = _run_text(["/usr/sbin/ioreg", "-r", "-d", "1", "-w", "0", "-c", "IOAccelerator"],
                         timeout=8)
    except OSError:
        return None
    vals = [int(v) for v in re.findall(r'"In use system memory"=(\d+)', text)]
    budget = _darwin_gpu_budget_mib()
    if not vals or budget <= 0:
        return None
    return sum(vals) // MIB, budget


def vram_idle_mib() -> int:
    """GPU memory at or below which the device counts as idle."""
    if darwin_gpu_source():
        return int(_env_gib("ZK60_GUARD_VRAM_IDLE_MIB", 4096))
    return VRAM_IDLE_MIB


def vram_cap_mib() -> int:
    """GPU memory above which a live gpu job is killed.  On Darwin it is 90% of
    the GPU working-set budget; there the host MemAvailable floor also applies,
    because GPU allocations come out of the same unified memory."""
    if darwin_gpu_source():
        return int(_env_gib("ZK60_GUARD_VRAM_CAP_MIB", _darwin_gpu_budget_mib() * 9 // 10))
    return VRAM_CAP_MIB


def gpu_used_mib() -> tuple[int, int] | None:
    """(used, total) MiB from nvidia-smi (on Darwin by default: the Apple GPU's
    in-use unified memory against its working-set budget), or None if it cannot
    be read."""
    if darwin_gpu_source():
        return _darwin_gpu_mib()
    try:
        r = subprocess.run(
            [NVIDIA_SMI, "--query-gpu=memory.used,memory.total",
             "--format=csv,noheader,nounits"],
            capture_output=True, text=True, timeout=8)
        if r.returncode != 0:
            return None
        used, total = (int(x) for x in r.stdout.strip().splitlines()[0].split(","))
        return used, total
    except (OSError, ValueError, IndexError, subprocess.TimeoutExpired):
        return None


def _darwin_ps(fields: str) -> list[list[str]]:
    """Rows of `ps -Axo <fields>` (all processes, no header).  The last field may
    contain spaces (command).  Raises OSError when ps cannot run: unlike reading
    /proc, ps needs a fork, which fails exactly when a job exhausts the process
    limit, so an empty table must never stand in for an unreadable one."""
    text = _run_text(["/bin/ps", "-Axo", fields])
    n = fields.count(",") + 1
    return [line.split(None, n - 1) for line in text.splitlines() if line.strip()]


def _darwin_proc_table() -> dict[int, tuple[int, int, int]]:
    table: dict[int, tuple[int, int, int]] = {}
    for row in _darwin_ps("pid=,ppid=,pgid=,rss="):
        try:
            pid, ppid, pgid, rss_kib = (int(x) for x in row)
        except ValueError:
            continue
        table[pid] = (ppid, pgid, rss_kib * 1024)   # ps reports RSS in KiB
    return table


def _darwin_alive_pids() -> set[int]:
    """Every existing process that is not a zombie."""
    out = set()
    for row in _darwin_ps("pid=,stat="):
        if len(row) == 2 and row[0].isdigit() and not row[1].startswith("Z"):
            out.add(int(row[0]))
    return out


def proc_table() -> dict[int, tuple[int, int, int]]:
    """pid -> (ppid, pgrp, rss_bytes) for every visible process."""
    if DARWIN:
        return _darwin_proc_table()
    table: dict[int, tuple[int, int, int]] = {}
    page = os.sysconf("SC_PAGE_SIZE")
    try:
        names = [p for p in os.listdir("/proc") if p.isdigit()]
    except OSError:
        return table
    for p in names:
        try:
            with open(f"/proc/{p}/stat") as f:
                stat = f.read()
            # comm may contain spaces/parens: split after the last ')'
            fields = stat[stat.rindex(")") + 2:].split()  # [state, ppid, pgrp, ...]
            with open(f"/proc/{p}/statm") as f:
                rss = int(f.read().split()[1]) * page
            table[int(p)] = (int(fields[1]), int(fields[2]), rss)
        except (OSError, ValueError, IndexError):
            continue
    return table


def top_processes(n: int = 6) -> list[dict]:
    rows = []
    if DARWIN:
        try:
            listing = _darwin_ps("pid=,rss=,command=")
        except OSError:
            return rows        # status display only
        for row in listing:
            if len(row) == 3 and row[0].isdigit() and row[1].isdigit():
                rss = int(row[1]) * 1024
                if rss >= 200 * MIB:
                    rows.append({"pid": int(row[0]), "rss_mib": rss // MIB, "cmd": row[2][:110]})
        rows.sort(key=lambda r: -r["rss_mib"])
        return rows[:n]
    for pid, (_pp, _pg, rss) in proc_table().items():
        if rss < 200 * MIB:
            continue
        try:
            with open(f"/proc/{pid}/cmdline", "rb") as f:
                cmd = f.read().replace(b"\0", b" ").decode("utf-8", "replace")[:110]
        except OSError:
            continue
        rows.append({"pid": pid, "rss_mib": rss // MIB, "cmd": cmd})
    rows.sort(key=lambda r: -r["rss_mib"])
    return rows[:n]


def systemd_scope_ok() -> bool:
    if DARWIN:
        return False   # no systemd and no cgroups: watchdog-only enforcement
    try:
        r = subprocess.run(
            ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=64M", "true"],
            capture_output=True, timeout=10)
        return r.returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        return False


def _alive(pid: int) -> bool:
    """Exists and is not a zombie."""
    if DARWIN:
        try:
            os.kill(pid, 0)      # existence without a fork
        except ProcessLookupError:
            return False
        except PermissionError:
            pass                 # exists, owned by someone else
        try:
            st = _run_text(["/bin/ps", "-o", "stat=", "-p", str(pid)]).strip()
        except OSError:          # vanished meanwhile, or ps cannot run: say alive,
            return True          # so a kill is still attempted (fails closed)
        return not st.startswith("Z")
    try:
        with open(f"/proc/{pid}/stat") as f:
            stat = f.read()
        return stat[stat.rindex(")") + 2] != "Z"
    except (OSError, ValueError, IndexError):
        return False


class Tracker:
    """Everything the job has started, however it detached.

    In cgroup mode the job lives in ONE systemd scope whose name the guard chose
    (`zk60-<run_id>.scope`).  Only that exact unit is ever adopted: the caller's own
    session scope, or any other cgroup the launched process happens to be in, is
    never trusted, however plausible it looks, and a cgroup that contains the guard
    or its parent is refused even if the name matches.  Inside the unit,
    cgroup.procs is the source of truth, which setsid, double forks and
    reparenting cannot escape.  Without cgroups it is the union of the
    parent-chain descendants and the process group of the root.  The guard's own
    pid and its parent's are never in a kill set."""

    def __init__(self, root_pid: int, unit: str | None):
        self.root = root_pid
        self.unit = unit                       # exact expected unit name, or None
        self.cg: Path | None = None
        self.peak_cgroup = 0
        self.cgroup_current: int | None = None
        self.systemctl_tries = 0
        self.refused_cgroups: set[str] = set()
        self.ps_failures = 0                   # Darwin: consecutive unreadable ps samples
        self.last_sample: tuple[int, set[int]] = (0, {root_pid})

    def _accept(self, cand: Path) -> bool:
        if cand.name != self.unit or not (cand / "cgroup.procs").exists():
            return False
        try:
            members = {int(x) for x in (cand / "cgroup.procs").read_text().split()}
        except (OSError, ValueError):
            return False
        if os.getpid() in members or os.getppid() in members:
            self.refused_cgroups.add(str(cand))
            return False
        return True

    def _discover_cgroup(self) -> None:
        if self.cg or not self.unit:
            return
        # 1. what the launched process reports, only if it is exactly our unit
        try:
            path = (PROC_ROOT / str(self.root) / "cgroup").read_text().strip().split(":", 2)[2]
            cand = CG_ROOT / path.lstrip("/")
            if self._accept(cand):
                self.cg = cand
                return
        except (OSError, IndexError):
            pass
        # 2. by unit identity, independent of any process (the launcher may have exited)
        uid = os.getuid()
        base = CG_ROOT / "user.slice" / f"user-{uid}.slice" / f"user@{uid}.service"
        for sub in ("zk60.slice", "app.slice", ""):
            cand = base / sub / self.unit if sub else base / self.unit
            if self._accept(cand):
                self.cg = cand
                return
        # 3. ask the user manager (bounded number of tries)
        if self.systemctl_tries < 3:
            self.systemctl_tries += 1
            try:
                r = subprocess.run(
                    ["systemctl", "--user", "show", "-p", "ControlGroup", "--value", self.unit],
                    capture_output=True, text=True, timeout=5)
                p = r.stdout.strip()
                if r.returncode == 0 and p and self._accept(CG_ROOT / p.lstrip("/")):
                    self.cg = CG_ROOT / p.lstrip("/")
            except (OSError, subprocess.TimeoutExpired):
                pass

    def pids(self, table: dict) -> set[int]:
        self._discover_cgroup()
        mine = {os.getpid(), os.getppid()}
        if self.cg:
            try:
                return {int(x) for x in (self.cg / "cgroup.procs").read_text().split()} - mine
            except (OSError, ValueError):
                pass
        found = {self.root}
        frontier = [self.root]
        kids: dict[int, list[int]] = {}
        for pid, (ppid, _pg, _r) in table.items():
            kids.setdefault(ppid, []).append(pid)
        while frontier:
            for c in kids.get(frontier.pop(), []):
                if c not in found:
                    found.add(c)
                    frontier.append(c)
        found |= {pid for pid, (_pp, pg, _r) in table.items() if pg == self.root}
        return found - mine

    def sample(self) -> tuple[int, set[int]]:
        if DARWIN:
            # ps can fail where /proc never does (fork exhaustion, a timeout).  A
            # short blip reuses the last good sample; PS_BLIND_LIMIT in a row raise,
            # which the watchdog turns into a kill (fails closed, as GPU blindness does).
            try:
                table = proc_table()
            except OSError as e:
                self.ps_failures += 1
                if self.ps_failures >= PS_BLIND_LIMIT:
                    raise OSError(f"process table unreadable {self.ps_failures} times: {e}") from e
                return self.last_sample
            self.ps_failures = 0
        else:
            table = proc_table()
        pids = self.pids(table)
        self.cgroup_current = None
        if self.cg:
            try:
                cur = int((self.cg / "memory.current").read_text())
                self.cgroup_current = cur
                self.peak_cgroup = max(self.peak_cgroup, cur)
            except (OSError, ValueError):
                pass
            try:
                self.peak_cgroup = max(self.peak_cgroup, int((self.cg / "memory.peak").read_text()))
            except (OSError, ValueError):
                pass
        self.last_sample = (sum(table[p][2] for p in pids if p in table), pids)
        return self.last_sample

    def live(self) -> set[int]:
        if DARWIN:   # one ps call for the whole tree; raises OSError when ps cannot run
            return self.pids(proc_table()) & _darwin_alive_pids()
        return {p for p in self.pids(proc_table()) if _alive(p)}

    def _live_or_assumed(self) -> set[int]:
        """live(); on Darwin, when ps cannot run, the root is assumed alive while
        kill(2) still finds it, so a kill is never skipped for want of a ps."""
        if not DARWIN:
            return self.live()
        try:
            return self.live()
        except OSError:
            return {self.root} if _alive(self.root) else set()

    def _signal_all(self, sig: int) -> None:
        for pid in self._live_or_assumed():
            try:
                os.kill(pid, sig)
            except (ProcessLookupError, PermissionError):
                pass
        if DARWIN:
            # the job runs in its own session (start_new_session), so its process
            # group reaches every member that did not setsid, with no ps at all
            try:
                os.killpg(self.root, sig)
            except (ProcessLookupError, PermissionError):
                pass

    def kill(self) -> int:
        """SIGTERM the tree, wait a grace period, then SIGKILL what is left.
        Returns how many processes needed the hard kill."""
        self._signal_all(signal.SIGTERM)
        t = now()
        while now() - t < TERM_GRACE_SECS:
            if not self._live_or_assumed():
                return 0
            time.sleep(0.2)
        left = self._live_or_assumed()
        if not left:
            return 0
        if self.cg:
            try:
                (self.cg / "cgroup.kill").write_text("1")
            except OSError:
                self._signal_all(signal.SIGKILL)
        else:
            self._signal_all(signal.SIGKILL)
            try:
                os.killpg(self.root, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
        t = now()
        while now() - t < 5 and self._live_or_assumed():
            time.sleep(0.1)
        return len(left)


# --------------------------------------------------------------- registry ---

class Stopped(Exception):
    """The guard received a termination signal while still waiting."""


def _ensure_dirs() -> Path:
    jobs = STATE_DIR / "jobs"
    jobs.mkdir(parents=True, exist_ok=True)
    try:
        os.chmod(STATE_DIR, 0o1777)
        os.chmod(jobs, 0o1777)
    except OSError:
        pass
    return jobs


def _file_held(path: Path) -> bool:
    """True if some process holds an flock on `path` (i.e. the job is live)."""
    try:
        fd = os.open(path, os.O_RDONLY)
    except OSError:
        return False
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        fcntl.flock(fd, fcntl.LOCK_UN)
        return False
    except BlockingIOError:
        return True
    finally:
        os.close(fd)


def _live_jobs(jobs_dir: Path) -> list[dict]:
    """Jobs whose guard (or job process) is alive.  A job file is held under
    LOCK_EX for the job's lifetime, so a file that can be locked is stale."""
    live = []
    for p in sorted(jobs_dir.glob("*.json")):
        try:
            fd = os.open(p, os.O_RDONLY)
        except OSError:
            continue
        try:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                try:
                    live.append(json.loads(p.read_text()))
                except (OSError, ValueError):
                    pass
                continue
            try:
                p.unlink()
            except OSError:
                pass
        finally:
            os.close(fd)
    return live


def budget_gib(mem: dict[str, int]) -> float:
    return max(1.0, mem["MemTotal"] / GIB - RESERVE_GIB)


HEAVY_CLASSES = ("cpu", "gpu", "build")
# Reason kinds a waiter may have and still reserve its place: it must be blocked by
# the declared budget (its own or older waiters'); live MemAvailable alone (often
# unguarded processes) and non-memory reasons (GPU busy, a heavy job live) never
# reserve, so they cannot stall newer jobs that would not delay this one anyway.
_RESERVING_KINDS = {"budget", "fifo-budget", "mem", "swap", "fifo-heavy"}
_HEAVY_ORDER_KINDS = {"heavy", "fifo-heavy", "budget", "fifo-budget", "gpu-holder"}


def _admission_reasons(cls: str, need_gib: float, jobs_dir: Path,
                       ahead: list[dict] | tuple = ()) -> list[tuple[str, str]]:
    """(kind, text) reasons the job cannot start right now; empty list = admit.
    `ahead` are older waiters with separate budget and heavy-order reservations.
    Neither reservation consumes live MemAvailable."""
    mem = meminfo()
    reasons: list[tuple[str, str]] = []
    live = _live_jobs(jobs_dir)
    slots = _build_slots()
    live_heavy = any(j["class"] in HEAVY_CLASSES for j in live)
    live_builds = sum(1 for j in live if j["class"] == "build")
    live_nonbuild_heavy = any(j["class"] in ("cpu", "gpu") for j in live)
    # A GPU job waiting behind a registered GPU holder can keep its ticket
    # while that holder is still consuming VRAM. Only let it precede a runnable
    # newcomer after the heavy slot opens if telemetry independently clears.
    recheck_gpu = not live_heavy and any("gpu_idle_limit_mib" in t for t in ahead)
    gpu = gpu_used_mib() if recheck_gpu else None
    if recheck_gpu:
        ahead = [t for t in ahead if "gpu_idle_limit_mib" not in t
                 or (gpu is not None and gpu[0] <= t["gpu_idle_limit_mib"])]
    committed = sum(j["need_gib"] for j in live)
    budget_ahead = [t for t in ahead if t.get("budget_priority", True)]
    heavy_ahead = [t for t in ahead if t["class"] in HEAVY_CLASSES and t.get("heavy_order", True)]
    reserved = sum(t["need_gib"] for t in budget_ahead)
    budget = budget_gib(mem)
    if committed + need_gib > budget + 1e-9:
        who = ", ".join(f"{j['label']}({j['class']},{j['need_gib']:g}G)" for j in live)
        reasons.append(("budget", f"budget: {committed:g}+{need_gib:g} GiB > {budget:.1f} GiB "
                                  f"with live [{who}]"))
    elif committed + reserved + need_gib > budget + 1e-9:
        who = ", ".join(f"{t['label']}({t['class']},{t['need_gib']:g}G)" for t in budget_ahead)
        reasons.append(("fifo-budget", f"fifo: {committed:g}+{reserved:g} reserved+{need_gib:g} "
                                       f"GiB > {budget:.1f} GiB; older queued jobs go first [{who}]"))
    avail = mem["MemAvailable"] / GIB
    if avail < need_gib + ADMIT_MARGIN_GIB:
        reasons.append(("mem", f"MemAvailable {avail:.1f} GiB < need {need_gib:g} + "
                               f"margin {ADMIT_MARGIN_GIB:g}"))
    # S8 candidate: stale swapped-out pages alone do not establish pressure.
    # Reserve enough available RAM to page ALL current swap back in, as well
    # as the new job's declared need and the unchanged admission margin.
    swap_used = max(0, mem.get("SwapTotal", 0) - mem.get("SwapFree", 0)) / GIB
    swap_headroom = need_gib + ADMIT_MARGIN_GIB + swap_used
    if swap_used > 1.0 and avail < swap_headroom:
        reasons.append(("swap", f"swap in use {swap_used:.2f} GiB and MemAvailable "
                                f"{avail:.2f} GiB < need {need_gib:g} + margin "
                                f"{ADMIT_MARGIN_GIB:g} + full swap reserve {swap_used:.2f}"))
    if cls == "gpu":
        if not recheck_gpu:
            gpu = gpu_used_mib()
        if gpu is None:
            reasons.append(("gpu", ("Apple GPU statistics (ioreg) unreadable" if darwin_gpu_source()
                                    else "nvidia-smi unreadable")
                                   + ": cannot verify the card is idle"))
        elif gpu[0] > vram_idle_mib():
            reasons.append(("gpu", f"VRAM {gpu[0]} MiB in use > idle {vram_idle_mib()} MiB"))
        if any(j["class"] == "gpu" for j in live):
            reasons.append(("gpu-holder", "another guarded gpu job is live"))
    if cls != "light":
        free = host_drive_free_gib()
        if free is not None and free < DISK_FLOOR_GIB:
            reasons.append(("disk", f"host drive {HOST_DRIVE} has {free:.1f} GiB free < floor "
                                    f"{DISK_FLOOR_GIB:g} GiB " + (
                                        "(its APFS container holds the swap files: free space "
                                        "there first)" if DARWIN else
                                        "(it holds the VM disk and the Windows page file: "
                                        "free space there first)")))
        if cls == "build" and slots > 1:
            exclusive_ahead = [t for t in heavy_ahead
                               if t["class"] != "build" or not t.get("shared_ok", False)]
            shared_build_ahead = [t for t in heavy_ahead
                                  if t["class"] == "build" and t.get("shared_ok", False)]
            if live_nonbuild_heavy:
                reasons.append(("heavy", "another heavy guarded job is live (cpu/gpu is exclusive)"))
            elif live_builds >= slots:
                reasons.append(("heavy", f"all {slots} build slots are in use ({live_builds} live builds)"))
            elif exclusive_ahead:
                who = ", ".join(t["label"] for t in exclusive_ahead)
                reasons.append(("fifo-heavy", f"fifo: an older queued exclusive job goes first [{who}]"))
            elif live_builds + len(shared_build_ahead) >= slots:
                who = ", ".join(t["label"] for t in shared_build_ahead)
                reasons.append(("fifo-heavy", f"fifo: older queued build jobs fill remaining slots [{who}]"))
        else:
            if live_heavy:
                reasons.append(("heavy", "another heavy guarded job is live (one heavy job at a time)"))
            elif heavy_ahead:
                who = ", ".join(t["label"] for t in heavy_ahead)
                reasons.append(("fifo-heavy", f"fifo: an older queued heavy job goes first [{who}]"))
    return reasons


def admission_verdict(cls: str, need_gib: float, jobs_dir: Path,
                      ahead: list[dict] | tuple = ()) -> list[str]:
    """Reasons the job cannot start right now (empty list = admit)."""
    return [text for _kind, text in _admission_reasons(cls, need_gib, jobs_dir, ahead)]


def _reserves(kinds: set[str]) -> bool:
    return bool(kinds) and kinds <= _RESERVING_KINDS and bool(kinds & {"budget", "fifo-budget"})


def _fifo_on() -> bool:
    if FIFO_ENV == "0":
        return False
    return FIFO_ENV == "1" or (STATE_DIR / "fifo.on").exists()


def _build_slots() -> int:
    raw = BUILD_SLOTS_ENV.strip()
    if not raw:
        try:
            raw = (STATE_DIR / "build_slots").read_text().strip()
        except OSError:
            return 1
    try:
        n = int(raw)
    except ValueError:
        return 1
    return max(1, n)


def _queue_ahead(my_name: str | None) -> list[dict]:
    """Waiters older than `my_name` (all of them if None) that currently hold a FIFO
    reservation. A ticket counts only while its guard holds its flock (the kernel
    drops it when the guard dies; such tickets are reaped here) and its heartbeat
    is fresh. Ready grace applies only to the declared budget reservation."""
    if not _fifo_on():
        return []
    qdir = STATE_DIR / "queue"
    try:
        names = sorted(os.listdir(qdir))
    except OSError:
        return []
    out = []
    t_now = now()
    for n in names:
        p = qdir / n
        if n.startswith(".new-"):  # a guard died between creating and publishing its ticket
            try:
                if t_now - p.stat().st_mtime > TICKET_STALE_SECS and not _file_held(p):
                    p.unlink()
            except OSError:
                pass
            continue
        if not n.endswith(".ticket") or (my_name is not None and n >= my_name):
            continue
        try:
            fd = os.open(p, os.O_RDONLY)
        except OSError:
            continue
        try:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:  # its guard is alive and waiting
                try:
                    t = json.loads(os.read(fd, 1 << 16).decode())
                    need = float(t["need_gib"])
                    until = t.get("priority_until")
                    budget_priority = t.get("priority") is True and (until is None or t_now <= float(until))
                    cls = str(t.get("class"))
                    # Old tickets can still reserve the budget and were already
                    # treated as ordered heavy waiters when they reserved it.
                    heavy_order = cls in HEAVY_CLASSES and (budget_priority or t.get("heavy_order") is True)
                    if ((budget_priority or heavy_order) and math.isfinite(need) and need > 0
                            and t_now - float(t["heartbeat"]) <= TICKET_STALE_SECS):
                        row = {"label": str(t.get("label")), "class": cls,
                               "need_gib": need, "run_id": t.get("run_id"),
                               "budget_priority": budget_priority, "heavy_order": heavy_order,
                               "shared_ok": t.get("shared_ok") is True}
                        limit = t.get("gpu_idle_limit_mib")
                        if cls == "gpu" and type(limit) is int and limit >= 0:
                            row["gpu_idle_limit_mib"] = limit
                        out.append(row)
                except (ValueError, TypeError, KeyError, AttributeError, UnicodeDecodeError):
                    pass  # half-written or foreign: never reserves
                continue
            try:
                p.unlink()
            except OSError:
                pass
        finally:
            os.close(fd)
    return out


class _Ticket:
    """This waiter's place in the FIFO queue: <state>/queue/<number>-<run_id>.ticket,
    created under a temporary name, locked, then renamed (so a published ticket is always
    locked by a live guard), updated in place under the admission lock, and removed at
    admission or exit.  Older guard versions never read this directory.  Any failure here
    only disables FIFO for this one job; it never stops the job."""

    def __init__(self, run_id: str, label: str, cls: str, need: float, enq_ns: int,
                 ident: dict):
        self.name: str | None = None
        self.fd: int | None = None
        self.path: Path | None = None
        self.broken = False
        self.last_update: float | None = None
        self.rec = {"run_id": run_id, "label": label, "class": cls, "need_gib": need,
                    "pid": os.getpid(), "boot_id": ident.get("boot_id"),
                    "pid_ns": ident.get("pid_ns"),
                    "guard_starttime_ticks": ident.get("guard_starttime_ticks"),
                    "enqueued": iso(enq_ns / 1e9), "enqueued_ns": enq_ns, "state": "new",
                    "priority": False, "heavy_order": False, "priority_until": None, "priority_secs": 0.0,
                    "priority_expired": False, "heartbeat": now(), "reasons": []}

    def _create(self) -> None:
        qdir = STATE_DIR / "queue"
        qdir.mkdir(parents=True, exist_ok=True)
        try:
            os.chmod(qdir, 0o1777)
        except OSError:
            pass
        # Publication runs under admit.lock. Allocate above every existing
        # ticket even if the wall clock moved backward, without a counter file.
        number = time.time_ns()
        for old in qdir.iterdir():
            prefix, sep, suffix = old.name.partition("-")
            if sep and suffix.endswith(".ticket") and len(prefix) == 20 and prefix.isascii() and prefix.isdecimal():
                number = max(number, int(prefix) + 1)
        name = f"{number:020d}-{self.rec['run_id']}.ticket"
        tmp = qdir / f".new-{self.rec['run_id']}"
        fd = os.open(tmp, os.O_RDWR | os.O_CREAT | os.O_EXCL, 0o666)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            os.write(fd, json.dumps(self.rec).encode())
            os.rename(tmp, qdir / name)  # same inode: the lock comes along
        except BaseException:
            os.close(fd)
            try:
                tmp.unlink()
            except OSError:
                pass
            raise
        self.name, self.fd, self.path = name, fd, qdir / name

    def publish(self, state: str, kinds: set[str], reasons: list[str]) -> None:
        """Record this waiter's latest verdict.  Call under the admission lock."""
        if self.broken:
            return
        t = now()
        if (self.rec["priority"] or self.rec["heavy_order"]) and self.last_update is not None:
            self.rec["priority_secs"] = round(self.rec["priority_secs"] + t - self.last_update, 1)
        # Preserve light backfill behind a live heavy holder even if that
        # holder accounts for enough declared RAM to hit the budget as well.
        # The mixed case still keeps its heavy-order ticket below.
        prio = state == "ready" or (state == "waiting" and _reserves(kinds))
        gpu_holder = self.rec["class"] == "gpu" and "gpu-holder" in kinds
        # Actual GPU telemetry can be busy because of that holder. Preserve
        # the old ticket number across its drain, conditional on a fresh idle
        # check before applying its reservation to a runnable newcomer.
        order_kinds = kinds - {"gpu"} if gpu_holder else kinds
        # Keep the existing work-conserving policy for waiters blocked by
        # standalone live RAM, disk or GPU telemetry rather than the holder.
        ordered = self.rec["class"] in HEAVY_CLASSES and (
            state == "ready" or (state == "waiting" and bool(order_kinds) and order_kinds <= _HEAVY_ORDER_KINDS)
        )
        if (prio or ordered) and self.rec["priority_secs"] > FIFO_MAX_PRIORITY_SECS:
            if not self.rec["priority_expired"]:
                log(f"fifo: reservation released after {self.rec['priority_secs']:.0f}s "
                    "(FIFO_MAX_PRIORITY_SECS); newer jobs may start first again")
            self.rec["priority_expired"] = True
        if self.rec["priority_expired"]:
            prio = ordered = False
        self.rec.update(state=state, priority=prio, heavy_order=ordered,
                        shared_ok=(self.rec["class"] == "build" and _build_slots() > 1),
                        gpu_idle_limit_mib=(vram_idle_mib() if gpu_holder and (prio or ordered) else None),
                        heartbeat=t,
                        reasons=[r[:300] for r in reasons[:6]],
                        priority_until=(t + READY_GRACE_SECS) if state == "ready" else None)
        self.last_update = t
        try:
            if self.fd is None:
                self._create()
            else:
                data = json.dumps(self.rec).encode()
                os.ftruncate(self.fd, 0)
                os.pwrite(self.fd, data, 0)
        except OSError as e:
            log(f"fifo ticket unavailable ({e}); this job waits without a queue place")
            self.broken = True
            self.remove()

    def remove(self) -> None:
        if self.fd is None:
            return
        try:
            if self.path is not None:
                self.path.unlink()
        except OSError:
            pass
        os.close(self.fd)
        self.name = self.fd = self.path = None


def _flock_wait(path: Path, deadline: float | None, what: str, stop: dict, *,
                try_once: bool = False, shared: bool = False):
    """Acquire an exclusive (or shared when `shared=True`) flock on `path`,
    polling so a timeout or a termination signal can interrupt the wait.
    Returns the fd, or None on timeout or a failed one-shot try; raises Stopped on a signal."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(path, os.O_RDWR | os.O_CREAT, 0o666)
    try:
        os.chmod(path, 0o666)
    except OSError:
        pass
    mode = (fcntl.LOCK_SH if shared else fcntl.LOCK_EX) | fcntl.LOCK_NB
    t0, last = now(), 0.0
    while True:
        if stop["sig"]:
            os.close(fd)
            raise Stopped()
        try:
            fcntl.flock(fd, mode)
            return fd
        except BlockingIOError:
            if try_once or (deadline and now() >= deadline):
                os.close(fd)
                return None
            if now() - last > 60:
                log(f"waiting for {what} ({now() - t0:.0f}s)")
                last = now()
            time.sleep(min(1.0, max(0.05, deadline - now())) if deadline else 1.0)


def _bad_number(name: str, v: float | None, allow_zero: bool) -> str | None:
    if v is None:
        return None
    if not math.isfinite(v) or v < 0 or (v == 0 and not allow_zero):
        return f"--{name} must be a finite {'non-negative' if allow_zero else 'positive'} number, got {v!r}"
    return None


def _memory_cap_reason(rss: int, cgroup_current: int | None, cap_gib: float) -> str | None:
    """Compare cgroup memory.current against cap when the job runs in its own
    cgroup (avoiding double-counting shared mmaps across processes); fall back
    to summed process RSS in watchdog-only mode (macOS / --no-cgroup) or when
    memory.current cannot be read."""
    limit = cap_gib * GIB * 1.02
    if cgroup_current is not None:
        if cgroup_current > limit:
            return f"job cgroup memory {cgroup_current / GIB:.2f} GiB > cap {cap_gib:g} GiB"
        return None
    if rss > limit:
        return f"job RSS {rss / GIB:.2f} GiB > cap {cap_gib:g} GiB"
    return None


# --------------------------------------------------------------------- run --

def cmd_run(args: argparse.Namespace) -> int:
    cls = args.cls
    spec = CLASSES[cls]
    command = list(args.command)
    if command and command[0] == "--":
        command = command[1:]
    label = args.label or (Path(command[0]).name if command else "none")
    run_id = uuid.uuid4().hex[:12]
    need = args.need_gib if args.need_gib is not None else spec["need"]
    cap = args.cap_gib if args.cap_gib is not None else max(spec["cap"], need)
    if args.need_gib is None and args.cap_gib is not None and math.isfinite(cap) and 0 < cap < need:
        need = cap  # a caller that only tightens the cap is asking for a smaller job
    ident = identity()
    stop = {"sig": None}

    def terminal(exit_code: int, **fields) -> int:
        rec = {"ts_end": iso(), "run_id": run_id, "label": label, "class": cls,
               "cmd": command[:8], "need_gib": need, "cap_gib": cap, "exit": exit_code,
               "child_rc": None, "guard_killed": None, "child_wall_seconds": None,
               "refused": None, "guard_error": None, **ident, **fields}
        append_history(rec)
        try:
            if args.result_json:
                write_atomic(args.result_json, json.dumps(rec, indent=1) + "\n")
            if args.done:
                write_atomic(args.done, f"{exit_code}\n")
        except OSError as e:
            log(f"terminal record not written to caller paths: {e}")
        return exit_code

    def refuse(why: str) -> int:
        log(f"REFUSED: {why}")
        return terminal(EXIT_REFUSED, refused=why)

    if not command:
        return refuse("no command given")
    for name, v, zero_ok in (("need-gib", args.need_gib, False), ("cap-gib", args.cap_gib, False),
                             ("wait-secs", args.wait_secs, True), ("max-secs", args.max_secs, True)):
        bad = _bad_number(name, v, zero_ok)
        if bad:
            return refuse(bad)
    if cap < need:
        return refuse(f"--cap-gib {cap:g} is below --need-gib {need:g}")

    parent_job = os.environ.get("ZK60_GUARD_JOB")
    if parent_job and _file_held(Path(parent_job)):
        return refuse("nested guard call: this process is inside a live guarded job "
                      f"({parent_job}), which already holds the locks and the budget; "
                      "guard the leaf command from the outside instead")

    try:
        jobs_dir = _ensure_dirs()
        mem0 = meminfo()
    except OSError as e:
        return refuse(f"guard state unavailable: {e}")
    inherited = {x for x in os.environ.get("ZK60_GUARD_HELD_LOCKS", "").split(",") if x}
    deadline = now() + args.wait_secs if args.wait_secs else None
    if need > budget_gib(mem0):
        return refuse(f"need {need:g} GiB exceeds the whole job budget "
                      f"{budget_gib(mem0):.1f} GiB (MemTotal {mem0['MemTotal'] / GIB:.1f} - "
                      f"reserve {RESERVE_GIB:g}); this job cannot run on this box")

    def on_signal(signum, _frame):
        stop["sig"] = signum
    old_handlers = {s: signal.signal(s, on_signal)
                    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP)}

    lock_fds: list[int] = []
    job_fd = None
    job_path = jobs_dir / f"{run_id}.json"
    tracker: Tracker | None = None
    proc = None
    terminal_written = False
    t_queue = now()
    ticket = _Ticket(run_id, label, cls, need, time.time_ns(), ident) if FIFO_ENV != "0" else None

    def admit_once(final: bool, *, shared_locks: bool = False) -> tuple[list[str], bool]:
        """One admission decision under the admission lock.  `final` (no locks needed,
        or all locks held): register the job if admitted.  Otherwise only record the
        verdict.  Returns (reasons, registered)."""
        nonlocal job_fd
        adm_fd = _flock_wait(STATE_DIR / "admit.lock", None, "admission lock", stop)
        try:
            ahead = _queue_ahead(ticket.name if ticket else None)
            tagged = _admission_reasons(cls, need, jobs_dir, ahead)
            if final and shared_locks and _build_slots() <= 1:
                tagged.append(("heavy", "build_slots reduced to 1; reacquiring exclusive lock"))
            reasons = [text for _kind, text in tagged]
            if not reasons and final:
                rec = {"run_id": run_id, "label": label, "class": cls, "need_gib": need,
                       "cap_gib": cap, "pid": os.getpid(), "started": iso(),
                       "boot_id": ident["boot_id"], "pid_ns": ident["pid_ns"],
                       "cmd": command[:6]}
                job_fd = os.open(job_path, os.O_RDWR | os.O_CREAT, 0o666)
                fcntl.flock(job_fd, fcntl.LOCK_EX)
                os.write(job_fd, json.dumps(rec).encode())
                if ticket:  # same critical section: never counted both as live and as queued
                    ticket.remove()
                return [], True
            if ticket and _fifo_on():
                ticket.publish("waiting" if reasons else "ready",
                               {kind for kind, _text in tagged}, reasons)
            elif ticket:
                ticket.remove()  # FIFO switched off: hold no queue place (re-created if back on)
            return reasons, False
        finally:
            fcntl.flock(adm_fd, fcntl.LOCK_UN)
            os.close(adm_fd)

    def release_locks() -> None:
        while lock_fds:
            os.close(lock_fds.pop())

    try:
        # ---- admission holding no lock; then the locks; then admission again under them.
        # A job waiting for memory never holds the heavy lock, so smaller heavy jobs that
        # fit are not blocked behind it (2026-10-17 gap).  Re-checked every ADMIT_POLL_SECS.
        try:
            for name in spec["locks"]:
                if name in inherited:  # env strings are not proof: the lock is taken for real
                    log(f"ignoring ZK60_GUARD_HELD_LOCKS entry {name!r} (no live parent job)")
            last = 0.0
            while True:
                lock_refusal = None
                reasons, registered = admit_once(final=not spec["locks"])
                if registered:
                    break
                if not reasons:
                    # In FIFO mode return to admission between external lock
                    # attempts. This refreshes the ticket without leaving it
                    # stale behind a legacy wrapper holding a flock.
                    try_once = ticket is not None and not ticket.broken and _fifo_on()
                    use_shared = (cls == "build" and _build_slots() > 1)
                    for name in spec["locks"]:  # order heavy -> build, as always
                        fd = _flock_wait(LOCKS[name], deadline, str(LOCKS[name]), stop,
                                         try_once=try_once, shared=use_shared)
                        if fd is None:
                            lock_refusal = f"could not take {LOCKS[name]} within {args.wait_secs:g}s"
                            if not try_once:
                                return refuse(lock_refusal)
                            reasons = [f"{LOCKS[name]} is held"]
                            break
                        lock_fds.append(fd)
                    else:
                        reasons, registered = admit_once(final=True, shared_locks=use_shared)
                        if registered:
                            break
                    release_locks()  # release any partial or raced acquisition
                if deadline and now() >= deadline:
                    return refuse(lock_refusal or ("after waiting: " + "; ".join(reasons)))
                if now() - last > 60:
                    log("admission waiting: " + "; ".join(reasons))
                    last = now()
                t = now()
                while now() - t < (min(ADMIT_POLL_SECS, max(0.1, deadline - now()))
                                   if deadline else ADMIT_POLL_SECS):
                    if stop["sig"]:
                        raise Stopped()
                    time.sleep(0.1)
        except Stopped:
            return refuse(f"terminated by signal {stop['sig']} while waiting to start")
        finally:
            if ticket:
                ticket.remove()
        waited = now() - t_queue

        # ---- launch ----
        use_cgroup = (not args.no_cgroup) and systemd_scope_ok()
        unit = f"zk60-{run_id}.scope" if use_cgroup else None
        argv = command
        if use_cgroup:
            pre = ["systemd-run", "--user", "--scope", "--quiet", f"--unit={unit}"]
            if SLICE_UNIT.exists():
                pre.append("--slice=zk60.slice")
            pre += ["-p", f"MemoryMax={int(cap * GIB)}", "-p", "MemorySwapMax=0", "--"]
            argv = pre + command
        enforcement = "cgroup+watchdog" if use_cgroup else "watchdog-only"
        log(f"START {label} class={cls} need={need:g}G cap={cap:g}G "
            f"enforce={enforcement} waited={waited:.0f}s run={run_id}")
        out = None
        if args.log:
            Path(args.log).parent.mkdir(parents=True, exist_ok=True)
            out = open(args.log, "ab")
        # The job inherits the lock/registry descriptors (same open file descriptions):
        # if this guard is killed, they stay held until the job's own processes are gone.
        held = tuple(lock_fds) + ((job_fd,) if job_fd is not None else ())
        child_env = dict(os.environ)
        child_env["ZK60_GUARD_HELD_LOCKS"] = ",".join(sorted(inherited | set(spec["locks"])))
        child_env["ZK60_GUARD_JOB"] = str(job_path)
        child_env["ZK60_GUARD_RUN_ID"] = run_id
        t0 = now()
        try:
            proc = subprocess.Popen(argv, stdout=out or None,
                                    stderr=subprocess.STDOUT if out else None,
                                    start_new_session=True, pass_fds=held, env=child_env)
        except OSError as e:
            if out:
                out.close()
            log(f"LAUNCH FAILED: {e}")
            terminal_written = True
            return terminal(EXIT_LAUNCH_FAILED, guard_error=f"launch failed: {e}",
                            enforcement=enforcement, waited_s=round(waited, 1))
        tracker = Tracker(proc.pid, unit)

        peak_rss = 0
        peak_vram = None  # None = never sampled; 0 = sampled and idle
        min_avail = mem0["MemAvailable"]
        killed_reason = None
        guard_error = None
        gpu_blind = 0
        gpu_lost = False
        hard_killed = 0
        last_gpu = 0.0
        last_disk = 0.0
        try:
            while True:
                try:
                    proc.wait(timeout=0.5)  # returns the instant the command exits
                    break
                except subprocess.TimeoutExpired:
                    pass
                reason = None
                if stop["sig"]:
                    reason = f"guard received signal {stop['sig']}"
                mem = meminfo()
                min_avail = min(min_avail, mem["MemAvailable"])
                rss, _pids = tracker.sample()
                peak_rss = max(peak_rss, rss)
                if not reason and mem["MemAvailable"] < FLOOR_GIB * GIB:
                    reason = (f"host MemAvailable {mem['MemAvailable'] / GIB:.2f} GiB "
                              f"< floor {FLOOR_GIB:g} GiB")
                elif not reason:
                    reason = _memory_cap_reason(rss, tracker.cgroup_current, cap)
                if cls == "gpu" and now() - last_gpu >= 2:
                    last_gpu = now()
                    g = gpu_used_mib()
                    if g:
                        gpu_blind = 0
                        peak_vram = max(peak_vram or 0, g[0])
                        if g[0] > vram_cap_mib() and not reason:
                            reason = f"VRAM {g[0]} MiB > cap {vram_cap_mib()} MiB"
                    else:
                        gpu_blind += 1
                        if gpu_blind >= GPU_BLIND_LIMIT and not reason:
                            gpu_lost = True
                            reason = f"GPU telemetry lost ({gpu_blind} unreadable samples)"
                if now() - last_disk >= DISK_POLL_SECS:
                    last_disk = now()
                    free = host_drive_free_gib()
                    if free is not None and free < DISK_KILL_GIB and not reason:
                        reason = (f"host drive {HOST_DRIVE} free {free:.1f} GiB "
                                  f"< kill floor {DISK_KILL_GIB:g} GiB")
                if not reason and args.max_secs and now() - t0 > args.max_secs:
                    reason = f"exceeded --max-secs {args.max_secs:g}"
                if reason:
                    killed_reason = reason
                    log(f"KILL {label}: {reason}")
                    hard_killed += tracker.kill()
                    break
        except Exception as e:  # the watchdog must never leave a job running unobserved
            guard_error = f"watchdog failed: {type(e).__name__}: {e}"
            log(f"KILL {label}: {guard_error}")
            hard_killed += tracker.kill()
        rc = proc.wait()
        child_wall = now() - t0
        # The command has exited; whatever it left running (setsid daemons, orphans)
        # is still ours to clean up before the locks are released.
        stragglers = 0
        try:
            leftover = {p for p in tracker.sample()[1] if p != proc.pid and _alive(p)}
            if leftover:
                stragglers = len(leftover)
                log(f"{label}: {stragglers} straggler process(es) outlived the command; killing")
                hard_killed += tracker.kill()
        except Exception as e:
            guard_error = guard_error or f"straggler sweep failed: {type(e).__name__}: {e}"
            if DARWIN:
                # ps could not run: the job's process group outlives its leader and
                # keeps its id reserved, so killpg still reaches what is left
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
        if out:
            out.close()
        if rc < 0:  # died from a signal: report it the way a shell does (128+N)
            rc = 128 - rc

        # ---- GPU drain: hold the heavy lock until the card is idle again ----
        drained = None
        drain_failed = False
        if cls == "gpu":
            t = now()
            while now() - t < VRAM_DRAIN_SECS:
                g = gpu_used_mib()
                if g and g[0] <= vram_idle_mib():
                    drained = round(now() - t, 1)
                    break
                time.sleep(2 if VRAM_DRAIN_SECS > 10 else 0.5)
            if drained is None:
                drain_failed = True
                log(f"WARNING: VRAM not idle/readable {VRAM_DRAIN_SECS:g}s after exit; "
                    "do not start another GPU job until "
                    + ("`zk60_resource_guard.py status` shows the Apple GPU idle"
                       if darwin_gpu_source() else "nvidia-smi reads idle"))

        if guard_error:
            exit_code = EXIT_GUARD_ERROR
        elif killed_reason:
            exit_code = EXIT_KILLED
        elif drain_failed and rc == 0:
            exit_code = EXIT_GPU_DRAIN
        else:
            exit_code = rc
        terminal_written = True
        code = terminal(
            exit_code, child_rc=rc, guard_killed=killed_reason, guard_error=guard_error,
            enforcement=enforcement, waited_s=round(waited, 1),
            guard_wall_s=round(now() - t0, 1), child_wall_seconds=child_wall,
            stragglers_killed=stragglers, hard_killed=hard_killed,
            scope_unit=unit, scope_adopted=str(tracker.cg) if tracker.cg else None,
            foreign_cgroups_refused=sorted(tracker.refused_cgroups),
            peak_rss_gib=round(peak_rss / GIB, 2),
            peak_cgroup_gib=round(tracker.peak_cgroup / GIB, 2) if tracker.peak_cgroup else None,
            peak_vram_mib=peak_vram, min_mem_available_gib=round(min_avail / GIB, 2),
            vram_drain_s=drained, gpu_drain_failed=drain_failed, gpu_telemetry_lost=gpu_lost,
            note=("exit 137 with no guard reason = kernel memory cap or an outside kill. "
                  "peak_rss is the sum of process RSS sampled at 0.5 s (can under-read a "
                  "fast spike); peak_cgroup is the kernel high-water mark and includes "
                  "reclaimable page cache"))
        log(f"END {label} exit={exit_code} child_wall={child_wall:.0f}s "
            f"peak_rss={peak_rss / GIB:.2f}G min_avail={min_avail / GIB:.2f}G"
            + (f" peak_vram={peak_vram}MiB" if peak_vram is not None else ""))
        return code
    except BaseException as e:
        # Anything unexpected between launch and the terminal record: kill the job,
        # say so, and only then let the locks go.
        if proc is not None and tracker is not None:
            try:
                tracker.kill()
            except Exception:
                pass
        if not terminal_written:
            terminal_written = True
            return terminal(EXIT_GUARD_ERROR,
                            guard_error=f"unexpected {type(e).__name__}: {e}")
        raise
    finally:
        for s, h in old_handlers.items():
            signal.signal(s, h)
        # Darwin: live() raises when ps cannot run; _live_or_assumed() never does
        if proc is not None and tracker is not None and tracker._live_or_assumed():
            try:
                tracker.kill()
            except Exception:
                pass
        if job_fd is not None:
            try:
                job_path.unlink()
            except OSError:
                pass
            os.close(job_fd)
        for fd in lock_fds:
            os.close(fd)


# ------------------------------------------------------------ status/check --

def _lock_free(p: Path, *, shared: bool = False) -> bool | None:
    try:
        fd = os.open(p, os.O_RDWR | os.O_CREAT, 0o666)
    except OSError:
        return None
    try:
        mode = (fcntl.LOCK_SH if shared else fcntl.LOCK_EX) | fcntl.LOCK_NB
        fcntl.flock(fd, mode)
        fcntl.flock(fd, fcntl.LOCK_UN)
        return True
    except BlockingIOError:
        return False
    finally:
        os.close(fd)


def snapshot() -> dict:
    jobs_dir = _ensure_dirs()
    mem = meminfo()
    live = _live_jobs(jobs_dir)
    g = gpu_used_mib()
    return {
        "mem_total_gib": round(mem["MemTotal"] / GIB, 2),
        "mem_available_gib": round(mem["MemAvailable"] / GIB, 2),
        "swap_used_gib": round((mem.get("SwapTotal", 0) - mem.get("SwapFree", 0)) / GIB, 2),
        "job_budget_gib": round(budget_gib(mem), 2),
        "committed_gib": round(sum(j["need_gib"] for j in live), 2),
        "live_guarded_jobs": live,
        "heavy_lock_free": _lock_free(HEAVY_LOCK),
        "build_lock_free": _lock_free(BUILD_LOCK),
        "gpu_used_mib": g[0] if g else None,
        "gpu_total_mib": g[1] if g else None,
        "top_processes": top_processes(),
        "kernel_memory_cap_available": systemd_scope_ok(),
    }


def cmd_status(args: argparse.Namespace) -> int:
    s = snapshot()
    if args.json:
        print(json.dumps(s, indent=1))
        return 0
    print(f"RAM   {s['mem_available_gib']} GiB available of {s['mem_total_gib']}; "
          f"swap used {s['swap_used_gib']} GiB")
    print(f"BUDGET {s['committed_gib']} of {s['job_budget_gib']} GiB committed by guarded jobs")
    for j in s["live_guarded_jobs"]:
        print(f"  job  {j['label']:<28} {j['class']:<5} need {j['need_gib']:g}G "
              f"since {j['started']}")
    slots = _build_slots()
    slots_note = f" (build_slots={slots})" if slots > 1 else ""
    print(f"LOCKS heavy {'free' if s['heavy_lock_free'] else 'HELD'}, "
          f"build {'free' if s['build_lock_free'] else 'HELD'}{slots_note}")
    print(f"GPU   {s['gpu_used_mib']} of {s['gpu_total_mib']} MiB used"
          if s["gpu_used_mib"] is not None else "GPU   unreadable")
    free = host_drive_free_gib()  # text only: the JSON keeps the S3 status shape
    if free is not None:
        print(f"DISK  {HOST_DRIVE} {free:.1f} GiB free (heavy jobs wait under "
              f"{DISK_FLOOR_GIB:g}, any job is killed under {DISK_KILL_GIB:g})")
    else:
        print("DISK  no host drive to check")
    print(f"kernel memory cap available: {s['kernel_memory_cap_available']}")
    for p in s["top_processes"]:
        print(f"  rss {p['rss_mib']:>6} MiB  pid {p['pid']:<7} {p['cmd']}")
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    spec = CLASSES[args.cls]
    need = args.need_gib if args.need_gib is not None else spec["need"]
    if _bad_number("need-gib", need, False):
        print("REFUSE: " + _bad_number("need-gib", need, False))
        return 1
    jobs_dir = _ensure_dirs()
    reasons = admission_verdict(args.cls, need, jobs_dir, _queue_ahead(None))
    use_shared = (args.cls == "build" and _build_slots() > 1)
    for name in spec["locks"]:
        if _lock_free(LOCKS[name], shared=use_shared) is False:
            reasons.append(f"{LOCKS[name]} is held")
    if reasons:
        print("WOULD WAIT/REFUSE: " + "; ".join(reasons))
        return 1
    print("OK to start now")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="sub", required=True)

    r = sub.add_parser("run", help="run a command under admission control and caps")
    r.add_argument("--class", dest="cls", choices=sorted(CLASSES), required=True)
    r.add_argument("--label")
    r.add_argument("--need-gib", type=float, help="declared host RAM for admission")
    r.add_argument("--cap-gib", type=float, help="hard cap (kernel + watchdog)")
    r.add_argument("--wait-secs", type=float, default=0,
                   help="give up (exit 70) after this long; 0 = wait indefinitely")
    r.add_argument("--max-secs", type=float, default=0, help="kill the job after this long")
    r.add_argument("--log", help="append the job's stdout+stderr here")
    r.add_argument("--done", help="write the exit code here when finished (also on refusal)")
    r.add_argument("--result-json", help="write the terminal record here (also on refusal)")
    r.add_argument("--no-cgroup", action="store_true",
                   help="watchdog only (also used by the unit tests)")
    r.add_argument("command", nargs=argparse.REMAINDER)
    r.set_defaults(fn=cmd_run)

    s = sub.add_parser("status", help="memory, budget, locks, GPU and top processes")
    s.add_argument("--json", action="store_true")
    s.set_defaults(fn=cmd_status)

    c = sub.add_parser("check", help="dry run: would a job of this class start now?")
    c.add_argument("--class", dest="cls", choices=sorted(CLASSES), required=True)
    c.add_argument("--need-gib", type=float)
    c.set_defaults(fn=cmd_check)

    args = ap.parse_args(argv)
    return args.fn(args)


if __name__ == "__main__":
    sys.exit(main())
