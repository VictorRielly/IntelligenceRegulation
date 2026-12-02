"""Fast process and input controls; no Lean installation required."""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

spec=importlib.util.spec_from_file_location("replay",Path(__file__).with_name("rlt_replay_modules.py"))
replay=importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)

class ReplayTests(unittest.TestCase):
    def test_large_output(self):
        with tempfile.TemporaryDirectory() as d:
            status,rc,_,_,text=replay.run_one([sys.executable,"-c","print('a'*200000); print('done')"],d,1024*1024,10)
            self.assertEqual((status,rc),("ok",0))
            self.assertIn("done",text)
    def test_failed_process(self):
        with tempfile.TemporaryDirectory() as d:
            status,rc,*_=replay.run_one([sys.executable,"-c","raise SystemExit(7)"],d,1024*1024,10)
            self.assertEqual((status,rc),("failed",7))
    def test_timeout(self):
        with tempfile.TemporaryDirectory() as d:
            status,rc,*_=replay.run_one([sys.executable,"-c","import time; time.sleep(20)"],d,1024*1024,1)
            self.assertEqual(status,"timeout")
            self.assertNotEqual(rc,0)

if __name__=="__main__":
    unittest.main()
