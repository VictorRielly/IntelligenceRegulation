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


if __name__ == "__main__":
    unittest.main()
