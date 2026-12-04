"""Authenticate accepted trained and synthetic frames against both native cross-check reports."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path


def read(path):return json.loads(path.read_bytes())

def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()


def verify(work, repo):
    b3file=repo/'results/zk60_device_commit_check/keyed_blake3_vectors.py'
    spec=importlib.util.spec_from_file_location('b3_spec',b3file);b3=importlib.util.module_from_spec(spec);spec.loader.exec_module(b3)
    arms={};all_sets=set();all_gate_ids=set()
    for arm,cross in [('ordinary','cross'),('observed','observed-cross')]:
        root=work/cross;summary=read(root/'CROSS_CPU.json');guard=read(root/'guard.json');profiles=summary['profiles']
        assert guard['exit']==0 and guard['run_id']==summary['guard'] and not any(guard.get(k) for k in ('refused','guard_killed','guard_error','gpu_telemetry_lost','gpu_drain_failed','stragglers_killed','hard_killed'))
        assert set(profiles)=={'legacy','v1','v2','joint','J31'}
        rows=[]
        for label in ('legacy','v1','v2','joint'):
            item=profiles[label];receipt=item['receipt'];folder=root/'requests'/(label+'-0')/'public/receipt'
            verify=item['frozen_cpu_event']
            assert verify['event']=='content-checked' and verify['verdict']=='not-flagged' and verify['range']==[0,52]
            assert sha(folder/'statement/statement.json')==receipt['verified_statement_sha256']
            assert read(folder/'statement/statement.json')['whole_run_floor_bits']==receipt['verified']['whole_run_floor_bits']>=97
            assert sorted(p.name for p in folder.glob('segment-*.bin'))==[f'segment-{i:03}.bin' for i in range(28)]
            assert len(receipt['ordered_frames'])==28
            digests=[]
            for index,frame in enumerate(receipt['ordered_frames']):
                path=folder/f'segment-{index:03}.bin'
                assert index==frame['index'] and path.stat().st_size==frame['size'] and sha(path)==frame['sha256']
                digests.append(frame['sha256'])
            inv=hashlib.sha256(''.join(digests).encode()).hexdigest()
            assert inv==receipt['frame_inventory_sha256'] and inv not in all_sets
            all_sets.add(inv);rows.append(dict(profile=label,frames=28,inventory=inv,floor=receipt['verified']['whole_run_floor_bits'],parent_log_sha256=item['frozen_cpu_log_sha256']))
        syn=profiles['J31'];cpu={int(row['request']):row for row in syn['parent_cpu']};assert set(cpu)==set(range(4))
        for r in syn['receipts']:
            i=r['request'];checked=cpu[i];folder=root/'requests/j31/reference'/f'q{i}'
            assert r['accepted'] and checked['receipt_id']==r['receipt_id'] and (folder/'receipt.id').read_text()==r['receipt_id']
            names=['d55-head.bin',*[f'd55-fork-{j:03}.bin' for j in range(32)],'d55-tail.bin']
            assert len(r['ordered_frames'])==r['frames']==int(checked['frames'])==34
            assert sorted(names)==sorted(p.name for p in (folder/'frames').iterdir())
            inputs=bytearray(b'D100 J31 public frame inventory v1');digests=[]
            for name,f in zip(names,r['ordered_frames'],strict=True):
                file=folder/'frames'/name
                assert f['name']==name and f['sha256']==sha(file) and f['size']==file.stat().st_size
                inputs.extend(f['size'].to_bytes(8,'little'));inputs.extend(f['sha256'].encode('ascii'));digests.append(f['sha256'])
            assert b3.spec_hash_unkeyed(bytes(inputs)).hex()==r['receipt_id']
            inv=hashlib.sha256(''.join(digests).encode()).hexdigest()
            assert inv==r['frame_inventory_sha256'] and inv not in all_sets and r['floor_bits']==int(checked['floor'])>=97
            all_sets.add(inv);rows.append(dict(profile='J31',request=i,receipt_id=r['receipt_id'],frames=34,inventory=inv,floor=r['floor_bits'],parent_log_sha256=syn['native_log_sha256']))
        assert len(rows)==8 and sum(v['frames'] for v in rows)==248
        assert guard['run_id'] not in all_gate_ids;all_gate_ids.add(guard['run_id'])
        arms[arm]=dict(guard=guard['run_id'],peak_rss_gib=guard['peak_rss_gib'],peak_guard_vram_mib=guard['peak_vram_mib'],receipts=rows,
                       programs=summary['candidate_programs'],parent_cpu=summary['trained_parent_binary'],synthetic_parent_cpu=summary['synthetic_parent_binary'])
    assert len(all_sets)==16 and len(all_gate_ids)==2
    return dict(unique_fresh_receipts=len(all_sets),verified_frames=496,minimum_floor_bits=min(r['floor'] for v in arms.values() for r in v['receipts']),arms=arms)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('work',type=Path);p.add_argument('output',type=Path);p.add_argument('--repo',type=Path,default=Path.cwd());a=p.parse_args()
    a.output.write_text(json.dumps(verify(a.work.resolve(),a.repo.resolve()),indent=2)+'\n')
