"""Portable parity-reader controls. This file does not run a prover."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
from run_joint_fixed_caller import (BUILDS, CASES, OPAQUE_REFUSAL, STOP, TREES,
                                    compare, decode as native_decode, empty, owner_refusal)
from stage_joint_fixed_caller import SEED_FIXTURE_MARKERS, require_no_seed_fixture


def h(i): return f'{i:064x}'


def mock_refusal(name):
    detail='joint boundary claim adapter: Backend' if CASES[name][3]=='required' else STOP
    return dict(command='classify-prove',detail=detail,pid=123,unix_s=1773100000)


def decode(log,name):
    return native_decode(log,name,mock_refusal(name))


def mock(name):
    role,profile,_,fault=CASES[name]
    fail=fault=='required'
    gpu=BUILDS[role][1]
    rows=[f'J-CALLER-FRAME|{i}|1200|{h(i+1)}' for i in range(27 if fail else 28)]
    rows += [f'J-CALLER-H|2048|{h(i+30)}|{h(i+60)}|{h(i+90)}|{i+1}|12' for i in range(26)]
    rows += [f'J-CALLER-BLOCK|{i}|{h(i+120)}|{i+50}|{i+26}|9' for i in range(1,27)]
    if profile=='joint':
        rows.append('J-CALLER-SOURCE-CURSOR|11|5')
        for key,n in (dict(Joint=1<<20) if fail else TREES).items():
            levels=','.join(h(i+500) for i in range(n.bit_length()))
            rows.append(f'J-CALLER-TREE|{key}|{n}|{h(400)}|{levels}')
        if fault: rows.append('J-CALLER-W2-FAULT|before-first-copy-back')
        rows.append('J-CALLER-W2|'+ ('0|0|1|0|false' if fail else '0|0|1|1|true' if fault else
                                     '1|68|0|0|true' if gpu else '0|0|0|0|true'))
        if not fail:
            rows += [f'J-CALLER-J-CURSOR|{h(150)}|54|120|30',f'J-CALLER-OPENING|648432|{h(160)}']
        if not gpu:
            rows.append('J-CALLER-CPU-GUEST|verified-28-in-memory-frames')
    rows.append(json.dumps(OPAQUE_REFUSAL,separators=(',',':')))
    return '\n'.join(rows)+'\n'


class CallerParityReadback(unittest.TestCase):
    def records(self):
        return {n:dict(fixture={'public_input':'same'},markers=decode(mock(n),n)) for n in CASES}

    def test_all_fourteen_prover_cases(self):
        self.assertEqual(len(CASES),14)
        compare(self.records())

    def test_prior_selector_frame_drift(self):
        for name in ('legacy-candidate','v1-candidate','v2-candidate'):
            with self.subTest(name=name):
                rows=self.records(); rows[name]['markers']['frames'][5][-1]=h(999)
                with self.assertRaises(ValueError): compare(rows)

    def test_j_h_cursor_and_tree_drift(self):
        for field in ('h','block','j_cursors','source_cursor','j_trees','opening'):
            with self.subTest(field=field):
                rows=self.records(); rows['joint-metal-3']['markers'][field][0][-1]=h(999)
                with self.assertRaises(ValueError): compare(rows)

    def test_same_fixed_prefix_then_required_abort(self):
        rows=self.records(); rows['joint-required-w2-fault']['markers']['frames'][3][-1]=h(999)
        with self.assertRaises(ValueError): compare(rows)
        with self.assertRaises(ValueError): decode(mock('joint-required-w2-fault')+'J-CALLER-FRAME|27|1|'+h(1), 'joint-required-w2-fault')

    def test_missing_real_metal_and_cpu_guest_not_accepted(self):
        name='joint-metal-8'
        with self.assertRaises(ValueError): decode(mock(name).replace('W2|1|68|0|0|true','W2|0|0|1|1|true'),name)
        name='joint-cpu-8'
        with self.assertRaises(ValueError): decode(mock(name).replace('J-CALLER-CPU-GUEST|verified-28-in-memory-frames\n',''),name)

    def test_extra_j_on_prior_selector_and_duplicate_h_refused(self):
        name='v2-candidate'; log=mock(name)
        for bad in ('J-CALLER-W2|0|0|0|0|true',next(l for l in log.splitlines() if 'J-CALLER-H|' in l)):
            with self.assertRaises(ValueError): decode(log+bad+'\n',name)

    def test_required_failed_attempt_is_not_a_decline(self):
        name='joint-required-w2-fault'; log=mock(name)
        self.assertEqual(decode(log,name)['w2'],[['0','0','1','0','false']])
        for bad in ('0|0|0|false','0|0|0|0|false','0|0|1|1|false','1|68|1|0|false'):
            with self.subTest(marker=bad), self.assertRaises(ValueError):
                decode(log.replace('W2|0|0|1|0|false','W2|'+bad),name)

    def test_optional_failed_attempt_must_decline_to_host(self):
        name='joint-optional-w2-fault'; log=mock(name)
        self.assertEqual(decode(log,name)['w2'],[['0','0','1','1','true']])
        with self.assertRaises(ValueError): decode(log.replace('W2|0|0|1|1|true','W2|0|0|1|0|true'),name)

    def test_no_fixture_seeds_or_diagnostic_output(self):
        require_no_seed_fixture('release',b'clean symbol table')
        for marker in SEED_FIXTURE_MARKERS:
            with self.subTest(marker=marker), self.assertRaises(ValueError):
                require_no_seed_fixture('release',b'prefix\x00'+marker+b'\x00suffix')
        with TemporaryDirectory() as tmp:
            root=Path(tmp)
            (root/'diagnostic').mkdir()
            empty(root)
            (root/'diagnostic'/'forbidden-frame').write_bytes(b'not a proof')
            with self.assertRaises(ValueError): empty(root)

    def test_opaque_public_line_and_private_reason_are_independently_required(self):
        name='joint-required-w2-fault'; log=mock(name); correct=mock_refusal(name)
        self.assertTrue(native_decode(log,name,correct)['refused_device'])
        detailed=log.replace('"error":"refused"','"error":"'+correct['detail']+'"')
        for modified, reason in ((detailed,correct), (log+correct['detail']+'\n',correct),
                                  (log,mock_refusal('joint-cpu-1')), (log,{}), (log,[])):
            with self.subTest(modified=modified!=log,reason_type=type(reason).__name__), self.assertRaises(ValueError):
                native_decode(modified,name,reason)

    def test_expected_private_refusal_file_and_digest_only(self):
        name='joint-cpu-1'
        with TemporaryDirectory() as tmp:
            root=Path(tmp)
            folder=root/'diagnostic'
            folder.mkdir(mode=0o700)
            p=folder/'refusals.log'
            with self.assertRaises(ValueError): owner_refusal(root)
            p.write_text(json.dumps(mock_refusal(name))+'\n')
            p.chmod(0o600)
            empty(root)
            detail,digest=owner_refusal(root)
            self.assertEqual(detail,mock_refusal(name))
            self.assertRegex(digest,r'^[0-9a-f]{64}$')
            self.assertFalse(native_decode(mock(name),name,detail)['refused_device'])
            p.chmod(0o644)
            with self.assertRaises(ValueError): owner_refusal(root)
            p.chmod(0o600)
            p.write_bytes(p.read_bytes()*2)
            with self.assertRaises(ValueError): owner_refusal(root)


if __name__=='__main__':
    unittest.main()
