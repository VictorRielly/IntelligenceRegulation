"""Guarded leaves and strict readback for the separate J trained fixed-coin overlay."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from prepare_joint_release import ASTRA, NATIVE_REL, inventory, record_hash, require, sha
from stage_joint_fixed_caller import (EXAMPLE, STOP, check_clean_release_source,
                                      require_no_seed_fixture)
from run_batch3_cpu_profile import require_guard

sys.path.insert(0,str(ASTRA))
ROOT = next(p for p in HERE.parents if (p/'ops/zkp-mvp').is_dir())
SCRIPT = Path(__file__).resolve()
GUARD = ROOT/'scripts/zk60_resource_guard.py'
INPUTS = 'J_FIXED_CALLER_INPUTS.json'
IDS = 'cf37c7a269936c015c568effa5d3058a9951be34822438ef05adb80fd5144136'
PLANES = '8558a181a336bee9eafae00ca5b62096f478abaa52951ba03f0f5ec523d9b83c'
BUILDS = {'batch3-cpu':('batch3',False),'candidate-cpu':('candidate',False),'candidate-metal':('candidate',True)}
CASES = {f'{flavor}-{arm}':(arm+'-cpu',flavor,1,None) for flavor in ('legacy','v1','v2') for arm in ('batch3','candidate')}
CASES.update({f'joint-{backend}-{workers}':('candidate-'+backend,'joint',workers,None)
              for backend in ('cpu','metal') for workers in (1,3,8)})
CASES.update({f'joint-{mode}-w2-fault':('candidate-metal','joint',8,mode) for mode in ('optional','required')})
HEX = r'[a-f0-9]{64}'
TREES = dict(Joint=1<<20, W2=1<<18, W3=1<<14, W4=1<<15, BaseMask=1<<15)
OPAQUE_REFUSAL = dict(event='refused',command='classify-prove',error='refused',detail='owner-private')


def read(p): return json.loads(p.read_bytes())
def digest(p): return sha(p.read_bytes())


def save(p,v):
    with p.open('x') as f:
        json.dump(v,f,indent=2,sort_keys=True); f.write('\n')


def source(work,role):
    m=read(work/INPUTS)
    arm,_=BUILDS[role]
    src=work/(arm+'-fixture')/NATIVE_REL
    seen=record_hash(inventory(src))
    require(m['test_only'] is True and seen==m['arms'][arm]['source_sha256']
            and m['stager_sha256']==digest(HERE/'stage_joint_fixed_caller.py')
            and m['fixture_example_sha256']==digest(HERE/(EXAMPLE+'.rs')),'exact reviewed overlay source')
    return seen,src


def fixture_pin(path):
    from profile_revision2 import qualified_fixture
    f=qualified_fixture(path)
    require(f['input_token_sequence_sha256']==IDS and f['activation_file_inventory_sha256']==PLANES,
            'exact 52-token public fixture and all tagged activation planes')
    return f


def executable(work,role): return work/f'target-{role}'/'release/examples'/EXAMPLE


def check_release_binary(path):
    require(path.is_file() and EXAMPLE not in path.name,'release executable, not a fixture')
    require(b'EXECUTE' in subprocess.check_output(['otool','-hv',path]),'release input is a Mach-O executable')
    blob=path.read_bytes()
    require_no_seed_fixture(path.name,blob)
    symbol_scan=subprocess.run(['nm','-a',path],stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    require_no_seed_fixture(path.name,symbol_scan.stdout)
    return dict(name=path.name,sha256=sha(blob),seed_fixtures_absent=True,scanned_binary_and_symbols=True)


def release_seed_absence(work, batch3, candidate):
    m=read(work/INPUTS)
    require(m['test_only'] is True and batch3 and candidate,'both clean release arms supplied')
    seen=set()
    seen_hashes=set()
    result={}
    roots={'batch3':work/'before'/NATIVE_REL,'candidate':work/'candidate'/NATIVE_REL}
    for arm, paths in (('batch3',batch3),('candidate',candidate)):
        expected=m['release_source_seed_absence'][arm]
        clean=check_clean_release_source(roots[arm],expected['native_sha256'])
        require(clean==expected,'retained release source absence agrees with exact staged tree')
        binaries=[]
        for path in paths:
            path=path.resolve(strict=True)
            require(path not in seen,'distinct release executable')
            seen.add(path)
            binary=check_release_binary(path)
            require(binary['sha256'] not in seen_hashes,'different builds must not reuse one release binary')
            seen_hashes.add(binary['sha256'])
            binaries.append(binary)
        result[arm]=dict(source=clean,binaries=binaries)
    return result


def build(work,role):
    gid=require_guard('build')
    active,tree=source(work,role)
    _,metal=BUILDS[role]
    subprocess.run(['cargo','build','--release','--locked','--offline','-j','3','--no-default-features',
                    '--target-dir',work/f'target-{role}','--manifest-path',tree/'hashline/Cargo.toml',
                    '--example',EXAMPLE,*(('--features','gpu-metal') if metal else ())],check=True)
    exe=executable(work,role)
    require((b'Metal.framework' in subprocess.check_output(['otool','-L',exe]))==metal,'correct fixture link boundary')
    row=dict(guard_id=gid,binary_sha256=digest(exe),source_sha256=active,metal_linked=metal)
    save(work/(role+'-build.json'),row)
    return row


def decode(log, name, owner_diagnostic):
    role,profile,_,fault=CASES[name]
    fail=fault=='required'
    is_j=profile=='joint'
    gpu=BUILDS[role][1]
    def matches(marker, pattern):
        lines=re.findall(r'^J-CALLER-'+marker+r'\|([^\n]+)$',log,re.M)
        require(all(re.fullmatch(pattern,line) for line in lines),f'malformed {marker} marker')
        return [x.split('|') for x in lines]
    frames=matches('FRAME',rf'\d+\|\d+\|{HEX}')
    block=matches('BLOCK',rf'\d+\|{HEX}\|\d+\|\d+\|\d+')
    h=matches('H',rf'\d+\|{HEX}\|{HEX}\|{HEX}\|\d+\|\d+')
    require([int(x[0]) for x in frames]==list(range(27 if fail else 28)) and all(int(x[1])>0 for x in frames)
            and [int(x[0]) for x in block]==list(range(1,27)) and len(h)==26,'all trained block and frame records')
    require(all(int(x[0])>0 and x[2]!=x[3] for x in h), 'separately observed nonzero H zero-sum rows')
    decisions=[json.loads(line) for line in log.splitlines() if line.startswith('{"event":"refused"')]
    require(decisions==[OPAQUE_REFUSAL], 'one constant public D65 refusal with no private reason')
    require(isinstance(owner_diagnostic,dict),'structured owner refusal diagnostic')
    detail=owner_diagnostic.get('detail')
    require(set(owner_diagnostic)=={'command','detail','pid','unix_s'} and
            owner_diagnostic['command']=='classify-prove' and isinstance(detail,str) and
            type(owner_diagnostic['pid']) is int and owner_diagnostic['pid']>0 and
            type(owner_diagnostic['unix_s']) is int and owner_diagnostic['unix_s']>0 and
            (detail.startswith('joint boundary claim adapter: Backend') if fail else detail==STOP),
            'owner privately records the expected controlled stop or required-device abort')
    require(detail not in log,'private reason does not appear in the public native output')
    require('"event":"proved"' not in log, 'no publish path in the fixed-coin overlay')
    guest=matches('CPU-GUEST','verified-28-in-memory-frames')
    require(len(guest)==int(is_j and not gpu),'only independent no-Metal J fixtures verify all carried frames in memory')
    opening=matches('OPENING',rf'648432\|{HEX}')
    cursor=matches('J-CURSOR',rf'{HEX}\|\d+\|\d+\|\d+')
    source_cursor=matches('SOURCE-CURSOR',r'\d+\|\d+')
    trees=matches('TREE',rf'(?:Joint|W2|W3|W4|BaseMask)\|\d+\|{HEX}\|{HEX}(?:,{HEX})+')
    w2=matches('W2',r'\d+\|\d+\|\d+\|\d+\|(?:true|false)')
    forced=matches('W2-FAULT','before-first-copy-back')
    if not is_j:
        require(not any((opening,cursor,source_cursor,trees,w2,forced)), 'no J stage ran under any prior selector')
    else:
        # Batch 3 increments the failed-attempt counter before checking
        # required mode. Only optional mode records a device decline and
        # reaches the host encoder. Successful GPU runs encode all 68 rows.
        expected_w2=(['0','0','1','0','false'] if fail else ['0','0','1','1','true'] if fault else
                     ['1','68','0','0','true'] if gpu else ['0','0','0','0','true'])
        require(w2==[expected_w2] and len(forced)==int(fault is not None), 'actual J W2 device or targeted fallback census')
        require(len(opening)==len(cursor)==(0 if fail else 1) and len(source_cursor)==1,'J attachment and RNG boundaries')
        require({v[0]:int(v[1]) for v in trees}==({'Joint':TREES['Joint']} if fail else TREES)
                and len(trees)==(1 if fail else len(TREES))
                and all(len(v[3].split(','))==int(v[1]).bit_length() for v in trees),'every ordered leaf and node level of the expected full J trees')
    return dict(frames=frames,block=block,h=h,opening=opening,j_cursors=cursor,source_cursor=source_cursor,
                j_trees=trees,w2=w2,refused_device=fail,in_memory_cpu_guest=bool(guest))


def empty(folder):
    allowed=folder/'diagnostic/refusals.log'
    roots=[folder/name for name in ('public','owner','diagnostic')]
    require(not any(root.is_symlink() for root in roots) and
            not any(x.is_symlink() or x.is_file() and x!=allowed
                    for root in roots for x in root.rglob('*')),
            'no fixed-coin proof, statement, or decommitment on disk')


def owner_refusal(folder):
    p=folder/'diagnostic/refusals.log'
    require(p.is_file() and not p.is_symlink() and not p.parent.is_symlink() and
            p.stat().st_mode&0o077==0 and p.parent.stat().st_mode&0o077==0,
            'one owner-only D65 refusal log outside public and owner artifacts')
    raw=p.read_bytes()
    lines=raw.splitlines()
    require(len(lines)==1,'strictly one private refusal for this fixture invocation')
    return json.loads(lines[0]),sha(raw)


def case(work,name,fixture):
    role,profile,workers,fault=CASES[name]
    metal=BUILDS[role][1]
    gid=require_guard('gpu' if metal else 'cpu')
    from boundary_run import local_export
    from proven_media.classifier_cli import CONTEXT
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS
    pinned=fixture_pin(fixture)
    active,_=source(work,role)
    build_record=work/(role+'-build.json')
    built=read(build_record)
    exe=executable(work,role)
    require(built['binary_sha256']==digest(exe) and built['source_sha256']==active and built['metal_linked']==metal,'bound fixture executable')
    dest=work/name
    dest.mkdir(mode=0o700)
    (dest/'public').mkdir(mode=0o700)
    env={k:v for k,v in os.environ.items() if not k.startswith(('HL_','DYLD_'))}
    env.update(HL_GPU=str(int(metal)), HL_GPU_REQUIRED=str(int(metal and fault!='optional')),
               HL_B6B_WIDE_NTT='metal' if metal else 'cpu', HL_CLASSIFY_HOST_FAST='0', HL_HOST_FAST='1',
               HL_METAL_FUSED_RS='1', HL_METAL_SPARSE_FOLD='1', HL_PB_ORACLE='0',
               HL_OWNER_PRIVATE_DIR=str(dest/'diagnostic'), RAYON_NUM_THREADS=str(workers), ZK60_MODELS=str(NATIVE_MODELS))
    if fault:
        env['HL_J_CALLER_W2_FAULT']='1'
    log=dest/'native.log'
    with log.open('xb') as f:
        rc=subprocess.run([exe,local_export('prove'),fixture,dest,CONTEXT,profile],env=env,stdout=f,stderr=subprocess.STDOUT).returncode
    require(rc==1,'native CLI terminates through the defined no-output refusal')
    empty(dest)
    private,private_sha=owner_refusal(dest)
    row=dict(name=name,guard_id=gid,fixture=pinned,binary_sha256=built['binary_sha256'],
             build_sha256=digest(build_record),log_sha256=digest(log),owner_refusal_sha256=private_sha,
             markers=decode(log.read_text(),name,private))
    save(dest/'case.json',row)
    return row


def compare(rows):
    require(set(rows)==set(CASES) and len({json.dumps(r['fixture'],sort_keys=True) for r in rows.values()})==1,'same trained fixture in all cases')
    def marks(name): return rows[name]['markers']
    common=('frames','block','h','opening','j_cursors','source_cursor','j_trees')
    parity=lambda entry: {key:entry[key] for key in common}
    for profile in ('legacy','v1','v2'):
        require(parity(marks(profile+'-batch3'))==parity(marks(profile+'-candidate')),f'unchanged all 28 {profile} frames, H and cursor')
    reference=marks('joint-cpu-1')
    for name in CASES:
        if name.startswith('joint-') and name!='joint-required-w2-fault':
            require(parity(marks(name))==parity(reference),f'fixed-coin parity at {name}')
    abort=marks('joint-required-w2-fault')
    require(abort['frames']==reference['frames'][:-1] and abort['block']==reference['block'] and abort['h']==reference['h']
            and abort['source_cursor']==reference['source_cursor'] and abort['j_trees']==reference['j_trees'][:1]
            and abort['refused_device'], 'required device abort after the same honest prefix, no final frame or publication')


def report(work, release_batch3, release_candidate):
    release=release_seed_absence(work,release_batch3,release_candidate)
    gpath=work/'guards'
    records={}
    ids=set()
    def guarded(name,cls,expected):
        raw=gpath/(name+'.json'); g=read(raw)
        require(g['run_id']==expected not in ids and g['class']==cls and g['exit']==g['child_rc']==0
                and not any(g.get(k) for k in ('guard_killed','guard_error','hard_killed','refused')),'exact completed guarded phase')
        ids.add(expected)
    for role,(_,metal) in BUILDS.items():
        b=read(work/(role+'-build.json'))
        guarded(role+'-build','build',b['guard_id'])
        require(b['source_sha256']==source(work,role)[0] and b['binary_sha256']==digest(executable(work,role))
                and b['metal_linked']==metal,'retained exact build')
    for name,(role,_,_,_) in CASES.items():
        folder=work/name; log=folder/'native.log'; b=work/(role+'-build.json'); row=read(folder/'case.json')
        guarded(name,'gpu' if BUILDS[role][1] else 'cpu',row['guard_id'])
        empty(folder)
        private,private_sha=owner_refusal(folder)
        require(row['name']==name and row['markers']==decode(log.read_text(),name,private)
                and row['owner_refusal_sha256']==private_sha and row['log_sha256']==digest(log)
                and row['build_sha256']==digest(b) and row['binary_sha256']==read(b)['binary_sha256'],'retained exact case')
        records[name]=row
    compare(records)
    out=dict(verdict='pass',scope='Fixed-coin trained caller parity only. Proof bytes held only in memory when checked.',
             overlay_sha256=digest(work/INPUTS),reader_sha256=digest(SCRIPT),
             release_seed_absence=release,cases=records)
    save(work/'J_FIXED_CALLER_PARITY.json',out)
    return out


def plan(work,fixture):
    pinned=fixture_pin(fixture)
    for role in BUILDS: source(work,role)
    guards=work/'guards'; guards.mkdir(mode=0o700,exist_ok=True)
    py=sys.executable
    def job(name,cls,mode,argv):
        need,cap=(8,20) if cls=='build' else (12,24)
        return [py,'-IB',str(GUARD),'run','--class',cls,'--label','sol-j-caller-'+name,'--need-gib',str(need),
                '--cap-gib',str(cap),'--max-secs','1800','--wait-secs','120','--log',str(guards/(name+'.log')),
                '--result-json',str(guards/(name+'.json')),'--',py,'-IB',str(SCRIPT),mode,str(work),*argv]
    leaves=[job(role+'-build','build','build',['--role',role]) for role in BUILDS]
    leaves += [job(name,'gpu' if BUILDS[entry[0]][1] else 'cpu','case',['--case',name,'--fixture',str(fixture)])
               for name,entry in CASES.items()]
    return dict(inputs_sha256=digest(work/INPUTS),reader_sha256=digest(SCRIPT),
                fixture=pinned,sequential_commands=leaves,
                report_command=[py,'-IB',str(SCRIPT),'report',str(work)],
                report_requires_release_binaries=['--release-batch3','--release-candidate'],
                launched=False)


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=('plan','build','case','release-check','report'))
    p.add_argument('work',type=Path)
    p.add_argument('--role',choices=tuple(BUILDS))
    p.add_argument('--case',choices=tuple(CASES))
    p.add_argument('--fixture',type=Path)
    p.add_argument('--release-batch3',type=Path,action='append')
    p.add_argument('--release-candidate',type=Path,action='append')
    a=p.parse_args(); w=a.work.resolve(strict=True)
    require(not w.stat().st_mode&0o077,'private overlay work')
    if a.mode=='plan' and a.fixture: row=plan(w,a.fixture.resolve(strict=True))
    elif a.mode=='build' and a.role: row=build(w,a.role)
    elif a.mode=='case' and a.case and a.fixture: row=case(w,a.case,a.fixture.resolve(strict=True))
    elif a.mode in ('report','release-check') and a.release_batch3 and a.release_candidate:
        if a.mode=='report': row=report(w,a.release_batch3,a.release_candidate)
        else:
            row=release_seed_absence(w,a.release_batch3,a.release_candidate)
            save(w/'J_FIXED_CALLER_RELEASE_SEED_ABSENCE.json',row)
    else: p.error('plan needs fixture; build needs role; case needs case and fixture; '
                  'release-check and report need --release-batch3 and --release-candidate')
    print(json.dumps(row,indent=2,sort_keys=True))
