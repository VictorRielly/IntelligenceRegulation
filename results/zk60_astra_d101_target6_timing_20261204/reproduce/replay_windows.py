"""Recheck all window inventories against retained native events, statements, and resource logs."""
import argparse
import hashlib
import json
from pathlib import Path
from receipt_window import ORDER,read,sha,window,persist,release_excluded

EXPECTED = {'J': (48, 1344), 'J31': (56, 1904), 'W16R2': (48, 1344), 'STREAM': (32, 1088)}

def replay(repo,work,selected):
    w=work/'timing-run'
    timing=w/'timing'
    source=read(w/'SOURCE.json')['arms']
    all_ids=set();guards=set();total_frames=0;streams=[];profiles={};excluded=[]
    for profile in selected:
        rows=read(timing/(profile+'-results.json'))
        assert len(rows)==4
        group=[]
        for i,(side,row) in enumerate(zip(ORDER,rows,strict=True),1):
            assert row['revision']==source[side]['revision'] and row['order']==i and row['setting']==side
            guard=row['admission']['guard']['run_id']
            if profile=='STREAM':
                run,=[p for p in timing.glob(f't6-ordinary-stream-{i}-{side}-*') if (p/'guard.json').is_file() and read(p/'guard.json')['run_id']==guard]
                assert row['driver']['binary_sha256']==source[side]['stream']['binary_sha256']
            else:
                meta=read(timing/f'{profile}-{i}-{side}-native.json')
                assert meta['guard']==guard
                run=work/'timing-stages'/side/'study'/meta['run']
            record=window(repo,run,row,profile,timing/'receipts')
            for prior in row.get('excluded',[]):
                if 'run' in prior:
                    old_id=prior['guard'];old=run.parent/prior['run']
                    assert old.parent==run.parent and read(old/'guard.json')['run_id']==old_id
                else:
                    old_id=prior['run_id']
                    old,=[q for q in timing.glob(f't6-ordinary-stream-{i}-{side}-*') if (q/'guard.json').is_file() and read(q/'guard.json')['run_id']==old_id]
                invalid=release_excluded(repo,old,profile,side,i,row['revision'],timing/'receipts',release=False)
                rel=f'excluded/{profile}-{i}-{side}-{old_id}.json'
                excluded.append(dict(profile=profile,order=i,setting=side,guard=old_id,contested_samples=invalid['contested_samples'],reason=invalid['reason'],
                                     inventory=rel,inventory_sha256=sha(timing/'receipts'/rel),verified_receipts=len(invalid['receipts'])))
            assert guard not in guards
            guards.add(guard)
            refs=record['receipts']
            size=len(refs);expected=8 if profile=='STREAM' else (14 if profile=='J31' else 12)
            assert size==expected
            for r in refs:
                assert r['receipt_id'] not in all_ids
                all_ids.add(r['receipt_id'])
                total_frames+=len(r['frames'])
            if profile=='STREAM':
                streams.append(dict(order=i,revision=row['revision'],guard=guard,receipts=refs))
            filename=f'{profile}-{i}-{side}.json'
            group.append(dict(order=i,setting=side,run_id=guard,rss_gib=record['rss_gib'],gpu_gib=record['gpu_gib'],
                              guard_sha256=record['guard_sha256'],activity_sha256=record['activity_sha256'],
                              inventory=filename,inventory_sha256=sha(timing/'receipts'/filename),
                              floor_bits=min(r['floor_bits'] for r in refs),verified_receipts=size,frames=sum(len(r['frames']) for r in refs)))
        assert (sum(r['verified_receipts'] for r in group), sum(r['frames'] for r in group)) == EXPECTED[profile]
        profiles[profile]=group
    checks=[r for rows in profiles.values() for r in rows]
    assert len(guards)==4*len(selected)
    assert len(all_ids)==sum(EXPECTED[tag][0] for tag in selected)
    assert total_frames==sum(EXPECTED[tag][1] for tag in selected)
    persist(w/'AUDIT.json',dict(unique_verified=len(all_ids),verified_frames=total_frames,minimum_floor_bits=min(r['floor_bits'] for r in checks),
                               max_rss_gib=max(r['rss_gib'] for r in checks),max_gpu_gib=max(r['gpu_gib'] for r in checks),profiles=profiles,excluded_attempts=excluded))
    if streams:
        persist(w/'STREAM-INVENTORY.json',dict(verified_receipts=32,verified_frames=1088,blake3_reference_sha256=sha(repo/'results/zk60_device_commit_check/keyed_blake3_vectors.py'),windows=streams))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('work',type=Path)
    p.add_argument('--profile',choices=tuple(EXPECTED))
    a=p.parse_args();replay(Path.cwd().resolve(),a.work.resolve(),[a.profile] if a.profile else tuple(EXPECTED))
