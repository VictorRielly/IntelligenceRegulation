"""Isolated regression tests for the resource guard's optional heavy FIFO."""

import fcntl
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


SPEC = importlib.util.spec_from_file_location(
    "zk60_resource_guard_fifo_test", Path(__file__).resolve().parents[1] / "scripts" / "zk60_resource_guard.py")
guard = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = guard
SPEC.loader.exec_module(guard)


class HeavyFifoTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        env = patch.multiple(guard, STATE_DIR=self.root, FIFO_ENV="1")
        env.start()
        self.addCleanup(env.stop)
        for name, val in {
            "meminfo": {"MemTotal": 32 * guard.GIB, "MemAvailable": 32 * guard.GIB},
            "budget_gib": 10.0,
            "_live_jobs": [],
            "host_drive_free_gib": None,
        }.items():
            probe = patch.object(guard, name, return_value=val)
            probe.start()
            self.addCleanup(probe.stop)

    def ticket(self, label, run_id, need=9.5, kind="build", reasons=None):
        # The test serializes publish calls just as the guard does under admit.lock.
        t = guard._Ticket(run_id, label, kind, need, guard.time.time_ns(), {})
        self.addCleanup(t.remove)
        t.publish("waiting", {"heavy"} if reasons is None else reasons, ["waiting"])
        return t

    def reasons(self, cls, need, ticket):
        return [kind for kind, _ in guard._admission_reasons(
            cls, need, self.root / "jobs", guard._queue_ahead(ticket.name))]

    def test_younger_polls_first_after_heavy_releases(self):
        with patch.object(guard, "_live_jobs", return_value=[{"class": "build", "label": "holder", "need_gib": 0.2}]):
            older = self.ticket("older", "000000000001")
            younger = self.ticket("younger", "000000000002", need=1.0)
            self.assertIn("heavy", self.reasons("build", 1.0, younger))
        self.assertLess(older.name, younger.name)
        # No active holder any more. Explicitly poll the younger one first.
        self.assertEqual(self.reasons("build", 1.0, younger), ["fifo-heavy"])
        self.assertEqual(self.reasons("build", 9.5, older), [])
        # A heavy-order ticket alone must not consume capacity from a light job.
        self.assertEqual(self.reasons("light", 1.0, younger), [])
        older.remove()
        self.assertEqual(self.reasons("build", 1.0, younger), [])

    def test_memory_and_device_waiters_do_not_block_runnable_heavy_jobs(self):
        self.ticket("older-memory", "000000000001", kind="cpu", reasons={"mem"})
        self.ticket("older-gpu", "000000000002", kind="gpu", reasons={"gpu"})
        younger = self.ticket("younger", "000000000003", need=1.0)
        self.assertEqual(self.reasons("build", 1.0, younger), [])

    def test_mixed_live_budget_and_heavy_blockers_keep_order_and_light_backfill(self):
        holder = {"class": "build", "label": "holder", "need_gib": 2.0}
        with patch.object(guard, "_live_jobs", return_value=[holder]):
            kinds = {k for k, _ in guard._admission_reasons("cpu", 9.5, self.root / "jobs")}
            self.assertEqual(kinds, {"heavy", "budget"})
            older = self.ticket("older-budget", "000000000001", kind="cpu", reasons=kinds)
            younger = self.ticket("younger", "000000000002", need=0.25)
        # This younger job fits even after the reservation. It still must
        # not take the heavy slot before the older, now-runnable job.
        ahead = guard._queue_ahead(younger.name)
        self.assertEqual([(t["budget_priority"], t["heavy_order"]) for t in ahead], [(False, True)])
        self.assertEqual(self.reasons("build", 0.25, younger), ["fifo-heavy"])
        self.assertEqual(self.reasons("light", 0.25, younger), [])
        self.assertEqual(self.reasons("light", 1.0, younger), [])
        self.assertEqual(self.reasons("cpu", 9.5, older), [])

    def test_gpu_waiter_keeps_place_through_holder_drain_not_external_gpu_pressure(self):
        holder = {"class": "gpu", "label": "holder", "need_gib": 0.5}
        with patch.object(guard, "vram_idle_mib", return_value=128), \
             patch.object(guard, "gpu_used_mib", return_value=(256, 8192)) as gpu:
            with patch.object(guard, "_live_jobs", return_value=[holder]):
                kinds = {k for k, _ in guard._admission_reasons("gpu", 2.0, self.root / "jobs")}
                self.assertIn("gpu", kinds)   # actual telemetry, in addition to the live holder
                self.assertIn("heavy", kinds)
                older = self.ticket("older-gpu", "000000000001", need=2.0, kind="gpu", reasons=kinds)
                younger = self.ticket("younger", "000000000002", need=1.0)
            # The younger build polls before the GPU waiter can republish
            # after drain. Stale busy telemetry must not lose its number.
            gpu.return_value = (0, 8192)
            self.assertEqual(self.reasons("build", 1.0, younger), ["fifo-heavy"])
            self.assertEqual(self.reasons("gpu", 2.0, older), [])
            # If the GPU is independently blocked after the holder has
            # released, continue to let a runnable build pass. Unknown
            # telemetry cannot admit the GPU holder itself.
            gpu.return_value = (256, 8192)
            # The queued GPU job and newer build may have different idle
            # threshold settings. Use the older GPU job's own setting.
            with patch.object(guard, "vram_idle_mib", return_value=512):
                self.assertEqual(self.reasons("build", 1.0, younger), [])
            self.assertEqual(self.reasons("gpu", 2.0, older), ["gpu"])
            gpu.return_value = None
            self.assertEqual(self.reasons("build", 1.0, younger), [])
            self.assertEqual(self.reasons("gpu", 2.0, older), ["gpu"])

    def test_published_order_survives_a_wall_clock_step_back(self):
        with patch.object(guard.time, "time_ns", return_value=200):
            older = self.ticket("older", "000000000001")
        with patch.object(guard.time, "time_ns", return_value=100):
            younger = self.ticket("younger", "000000000002")
        self.assertLess(older.name, younger.name)
        self.assertEqual([row["label"] for row in guard._queue_ahead(younger.name)], ["older"])

    def test_dead_tickets_are_reaped(self):
        queue = self.root / "queue"
        queue.mkdir()
        dead = queue / "00000000000000000100-000000000001.ticket"
        child_code = """
import fcntl, json, sys, time
with open(sys.argv[1], 'w') as f:
    fcntl.flock(f, fcntl.LOCK_EX)
    json.dump({'heavy_order': True, 'need_gib': 2, 'label': 'exiting', 'class': 'build',
               'run_id': '000000000001', 'heartbeat': time.time()}, f)
    f.flush()
    print('ready', flush=True)
    sys.stdin.read()
"""
        child = subprocess.Popen([sys.executable, "-c", child_code, str(dead)],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        with child:
            try:
                self.assertEqual(child.stdout.readline().strip(), "ready")
                younger = self.ticket("younger", "000000000002", need=1.0)
                self.assertEqual(self.reasons("build", 1.0, younger), ["fifo-heavy"])
            finally:
                if child.poll() is None:
                    child.terminate()
                child.wait(timeout=5)
        self.assertEqual(self.reasons("build", 1.0, younger), [])
        self.assertFalse(dead.exists())

    def test_fifo_can_be_disabled(self):
        older = self.ticket("older", "000000000001")
        with patch.object(guard, "FIFO_ENV", "0"):
            (self.root / "fifo.on").touch()
            self.assertEqual(guard._queue_ahead(None), [])
        self.assertIsNotNone(older.name)

    def test_one_shot_lock_attempt_returns_to_admission(self):
        lock = self.root / "heavy.lock"
        fd = os.open(lock, os.O_CREAT | os.O_RDWR, 0o600)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            self.assertIsNone(guard._flock_wait(lock, None, "test", {"sig": 0}, try_once=True))
        finally:
            os.close(fd)
        got = guard._flock_wait(lock, None, "test", {"sig": 0}, try_once=True)
        self.assertIsNotNone(got)
        os.close(got)

    def test_build_slots_allows_concurrent_builds_while_keeping_cpu_gpu_exclusive(self):
        (self.root / "build_slots").write_text("3\n")
        self.assertEqual(guard._build_slots(), 3)
        b1 = {"class": "build", "label": "b1", "need_gib": 2.0}
        b2 = {"class": "build", "label": "b2", "need_gib": 2.0}
        b3 = {"class": "build", "label": "b3", "need_gib": 2.0}
        c1 = {"class": "cpu", "label": "c1", "need_gib": 2.0}
        # Up to 3 builds fit (budget 10.0), while cpu/gpu remain strictly exclusive.
        with patch.object(guard, "_live_jobs", return_value=[b1]):
            self.assertEqual(guard._admission_reasons("build", 2.0, self.root / "jobs"), [])
            self.assertIn("heavy", [k for k, _ in guard._admission_reasons("cpu", 2.0, self.root / "jobs")])
        with patch.object(guard, "_live_jobs", return_value=[b1, b2]):
            self.assertEqual(guard._admission_reasons("build", 2.0, self.root / "jobs"), [])
        with patch.object(guard, "_live_jobs", return_value=[b1, b2, b3]):
            self.assertIn("heavy", [k for k, _ in guard._admission_reasons("build", 2.0, self.root / "jobs")])
        with patch.object(guard, "_live_jobs", return_value=[c1]):
            self.assertIn("heavy", [k for k, _ in guard._admission_reasons("build", 2.0, self.root / "jobs")])

    def test_build_slots_fifo_prevents_cpu_starvation_and_orders_builds(self):
        (self.root / "build_slots").write_text("3\n")
        b1 = {"class": "build", "label": "b1", "need_gib": 1.0}
        with patch.object(guard, "_live_jobs", return_value=[b1]):
            older_cpu = self.ticket("older-cpu", "000000000001", need=1.0, kind="cpu")
            younger_b = self.ticket("younger-b", "000000000002", need=1.0, kind="build")
            # Older queued cpu job blocks younger builds from cutting ahead.
            self.assertEqual(self.reasons("build", 1.0, younger_b), ["fifo-heavy"])
            older_cpu.remove()
            younger_b.remove()
            # With 1 live build and 1 older queued build (1 + 1 < 3), younger build can also run.
            older_b1 = self.ticket("older-b1", "000000000003", need=1.0, kind="build")
            younger_b2 = self.ticket("younger-b2", "000000000004", need=1.0, kind="build")
            self.assertEqual(self.reasons("build", 1.0, younger_b2), [])
            # With 1 live build and 2 older queued builds (1 + 2 >= 3), younger build waits.
            older_b2 = self.ticket("older-b2", "000000000005", need=1.0, kind="build")
            younger_b3 = self.ticket("younger-b3", "000000000006", need=1.0, kind="build")
            self.assertEqual(self.reasons("build", 1.0, younger_b3), ["fifo-heavy"])
            older_b1.remove()
            older_b2.remove()

    def test_build_slots_mixed_version_old_build_ticket_not_starved(self):
        (self.root / "build_slots").write_text("3\n")
        b1 = {"class": "build", "label": "b1", "need_gib": 1.0}
        # Simulate an older guard process (pre-build_slots) that omits `shared_ok` in its ticket.
        with patch.object(guard, "BUILD_SLOTS_ENV", "1"):
            old_ver = self.ticket("old-ver-build", "000000000001", need=1.0, kind="build")
        with patch.object(guard, "_live_jobs", return_value=[b1]):
            new_ver = self.ticket("new-ver-build", "000000000002", need=1.0, kind="build")
            # Even with 2 free build slots, new-version builds must wait behind the older
            # exclusive-lock build ticket so mixed-version FIFO never starves old worktrees.
            self.assertEqual(self.reasons("build", 1.0, new_ver), ["fifo-heavy"])
        old_ver.remove()
        with patch.object(guard, "_live_jobs", return_value=[b1]):
            self.assertEqual(self.reasons("build", 1.0, new_ver), [])

    def test_shared_flock_concurrent_with_shared_and_exclusive_against_ex(self):
        lock = self.root / "heavy.lock"
        fd1 = guard._flock_wait(lock, None, "sh1", {"sig": 0}, try_once=True, shared=True)
        self.assertIsNotNone(fd1)
        try:
            fd2 = guard._flock_wait(lock, None, "sh2", {"sig": 0}, try_once=True, shared=True)
            self.assertIsNotNone(fd2)
            try:
                self.assertTrue(guard._lock_free(lock, shared=True))
                self.assertFalse(guard._lock_free(lock, shared=False))
                self.assertIsNone(guard._flock_wait(lock, None, "ex", {"sig": 0}, try_once=True, shared=False))
            finally:
                os.close(fd2)
        finally:
            os.close(fd1)
        fd_ex = guard._flock_wait(lock, None, "ex", {"sig": 0}, try_once=True, shared=False)
        self.assertIsNotNone(fd_ex)
        try:
            self.assertFalse(guard._lock_free(lock, shared=True))
            self.assertIsNone(guard._flock_wait(lock, None, "sh3", {"sig": 0}, try_once=True, shared=True))
        finally:
            os.close(fd_ex)


if __name__ == "__main__":
    unittest.main()
