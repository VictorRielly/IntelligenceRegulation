"""Build, run, and reconcile independent D84-3 first-block controls.

The build and case modes are leaf commands for the existing shared guard.
This tool never queues a guard job. The project slot follows Astra's matched
stream. Stack probes are optional separate cases and never enter the clocks.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

from prepare_batch3_cpu_profile import BASE, CASE_ROLES, EXAMPLE, NATIVE_REL, PIN, inventory, record_hash, require
from run_seeded_gate import FINISHED, FIXTURE, FRAME, TRANSCRIPT

PHASE = re.compile(rb'^D84-FOLD-CPU\|([a-z-]+)\|(\d+)\|(\d+)\|(\d+)$', re.M)
TILES = re.compile(rb'^D84-FOLD-TILE-CPU\|(\d+)\|(\d+)$', re.M)
MARK = re.compile(rb'^D84-FOLD-STACK\|(begin|end)\|(\d+)$', re.M)


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def write(path, row):
    with path.open('x') as out:
        json.dump(row,out,indent=2)
        out.write('\n')


def require_guard(kind):
    f = Path(os.environ['ZK60_GUARD_JOB']).resolve(strict=True)
    g = read(f)
    require(g['run_id']==os.environ['ZK60_GUARD_RUN_ID'] and g['class']==kind and
            'heavy' in os.environ['ZK60_GUARD_HELD_LOCKS'].split(','), 'run this leaf under the assigned shared guard')
    return g['run_id']


def source(work, role):
    manifest = read(work/'D84_3_CPU_PROFILE_INPUTS.json')
    require(manifest['base_commit']==BASE and manifest['source_preflight_sha256']==PIN, 'expected held profile manifest')
    role_source = work/role/NATIVE_REL
    expected = manifest['variants'][role]['fixture_source_sha256']
    require(record_hash(inventory(role_source))==expected, 'exact role source assigned to this build')
    return role_source,expected


def binary(work, role):
    return work/(role+'-target')/'release/examples'/EXAMPLE


def build(work,role):
    run = require_guard('build')
    tree,pin = source(work,role)
    record = work/(role+'-build.json')
    require(not record.exists(), 'do not overwrite a completed build result')
    cmd = ['cargo','build','--release','--offline','--locked','-j','3','--no-default-features',
           '--manifest-path',tree/'hashline/Cargo.toml','--target-dir',work/(role+'-target'),'--example',EXAMPLE]
    subprocess.run(cmd,env={**os.environ,'CARGO_PROFILE_RELEASE_DEBUG':'1'},check=True)
    exe = binary(work,role)
    row = {'role':role,'guard_run_id':run,'source_sha256':pin,'binary_sha256':digest(exe),
           'build_profile':'release, offline lock, no default features, diagnostic symbols level 1'}
    write(record,row)
    return row


def decode(raw,role):
    (extent, frame),=FRAME.findall(raw)
    (state, draws),=TRANSCRIPT.findall(raw)
    identity={'frame_bytes':int(extent),'frame_sha256':frame.decode(),'transcript_state':state.decode(),
              'transcript_draws':int(draws)}
    require(identity['frame_bytes']>1_000_000 and identity['transcript_draws']>0,'native measured frame and transcript')
    event=PHASE.findall(raw)
    fields={k.decode():dict(calls=int(n),wall_ns=int(w),process_cpu_ns=int(c)) for k,n,w,c in event}
    require(len(event)==5 and set(fields)=={'total','scan','sparse','dense','terminal-pads'},'one complete timed first fold')
    expected={'total':1,'scan':1,'sparse':7,'dense':7,'terminal-pads':int(role=='structural')}
    require({k:v['calls'] for k,v in fields.items()}==expected,'source stage and seven-round census')
    for axis in ('wall_ns','process_cpu_ns'):
        require(sum(fields[k][axis] for k in fields if k!='total')<=fields['total'][axis], 'exclusive fold clocks')
    (tile_count, tile_ns),=TILES.findall(raw)
    tile_count,tile_ns=int(tile_count),int(tile_ns)
    require(tile_count==2863 and 0<tile_ns<=fields['sparse']['process_cpu_ns'],'expected physical tiles and bounded task CPU')
    return {'identity':identity,'phases':fields,'sparse_tile_count':tile_count,'sparse_tile_thread_cpu_ns':tile_ns,
            'unattributed_sparse_process_cpu_ns':fields['sparse']['process_cpu_ns']-tile_ns}


def case(work,role,workers,fixture,stacks):
    run = require_guard('cpu')
    require(workers in CASE_ROLES[role] and (not stacks or role=='reference'), 'approved role and worker matrix')
    from boundary_run import local_export
    from profile_revision2 import qualified_fixture
    from proven_media.classifier_cli import CONTEXT
    from proven_media.shieldstral_fast_runtime import NATIVE_MODELS
    pins=qualified_fixture(fixture)
    require(pins['input_token_sequence_sha256']==FIXTURE,'the pinned public first-block source')
    _,pin=source(work,role)
    exe = binary(work,role)
    built=read(work/(role+'-build.json'))
    require(built['source_sha256']==pin and built['binary_sha256']==digest(exe),'binary from the matching fixture tree')
    folder=work/('stack-cases' if stacks else 'cases')/f'{role}-{workers}'
    folder.mkdir(parents=True,mode=0o700)
    (folder/'public').mkdir(mode=0o700)
    # Native no-publication fixture. All printed identities are hashes, not
    # receipts, transcript coins, or private owner values.
    env={k:v for k,v in os.environ.items() if not k.startswith(('HL_','DYLD_','ZK60_D84_','A26_FIXED_'))}
    env.update(ZK60_MODELS=str(NATIVE_MODELS),HL_GPU='0',HL_GPU_REQUIRED='0',HL_PB_ORACLE='0',
               HL_CLASSIFY_HOST_FAST='0',RAYON_NUM_THREADS=str(workers),HL_OWNER_PRIVATE_DIR=str(folder/'diagnostics'))
    if stacks:
        env['ZK60_D84_PROFILE_STACKS']='1'
    cmd=[exe,local_export('prove'),fixture,folder,CONTEXT]
    log=folder/'native.log'
    sample=None
    sample_path=folder/'stack.txt'
    wall_start=time.monotonic_ns()
    with log.open('xb') as out:
        if not stacks:
            code=subprocess.run(cmd,env=env,stdout=out,stderr=subprocess.STDOUT).returncode
        else:
            with subprocess.Popen(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as child:
                assert child.stdout is not None
                with (folder/'sampler.log').open('xb') as err:
                    for line in child.stdout:
                        out.write(line)
                        if sample is None and line.startswith(b'D84-FOLD-STACK|begin|') and Path('/usr/bin/sample').is_file():
                            sample=subprocess.Popen(['/usr/bin/sample',str(child.pid),'1','1','-mayDie','-file',sample_path],
                                                    stdout=err,stderr=subprocess.STDOUT)
                    code=child.wait()
                    if sample is not None:
                        sample.wait(timeout=10)
    wall=time.monotonic_ns()-wall_start
    raw=log.read_bytes()
    refusal=folder/'diagnostics/refusals.log'
    require(code==1 and (FINISHED in raw or refusal.is_file() and FINISHED in refusal.read_bytes()),
            'the supplied binary must stop after fingerprinting one trained block')
    require(not any(p.is_file() for q in ('public','owner') for p in (folder/q).rglob('*')), 'no receipt or owner file')
    row={'role':role,'workers':workers,'sampled_stack_repetition':stacks,'guard_run_id':run,
         'native_exit':code,'fixture_source_sha256':pin,'binary_sha256':built['binary_sha256'],
         'fixture':pins,'native_log_sha256':digest(log),'child_wall_ns_includes_setup':wall,**decode(raw,role)}
    if stacks:
        markers={k.decode():int(v) for k,v in MARK.findall(raw)}
        require(set(markers)=={'begin','end'} and markers['end']>markers['begin'],'measured sampler attachment interval')
        row['diagnostic_sampling']={'sampler_exit':None if sample is None else sample.returncode,'marker_unix_ns':markers,
           'sample_sha256':digest(sample_path) if sample_path.is_file() and sample_path.stat().st_size else None,
           'scope':'Target-process wall-stack samples, not exact on-CPU scheduler attribution. Private native stacks are not published.'}
    write(folder/'case.json',row)
    return row


def report(work):
    settings = {}
    guards=set()
    for role,counts in CASE_ROLES.items():
        setup=read(work/(role+'-build.json'))
        settings[role]={}
        for w in counts:
            name=f'{role}-{w}'
            folder=work/'cases'/name
            row=read(folder/'case.json')
            g=read(work/'guards'/(name+'.json'))
            require(row['role']==role and row['workers']==w and not row['sampled_stack_repetition']
                    and row['guard_run_id']==g['run_id'] not in guards,'one separate nonsampling run per role and worker')
            guards.add(g['run_id'])
            require(g['class']=='cpu' and g['exit']==g['child_rc']==0 and not g['guard_killed'], 'case guard clean exit')
            require(row['binary_sha256']==setup['binary_sha256'] and row['fixture_source_sha256']==setup['source_sha256'],
                    'case matches the guarded build manifest')
            require(row['native_log_sha256']==digest(folder/'native.log'),'retained first-block evidence digest')
            require(all(row[k]==v for k,v in decode((folder/'native.log').read_bytes(),role).items()), 'native clocks and parity recount')
            settings[role][str(w)]={**row,'sampled_guard_peak_rss_gib':g['peak_rss_gib'],
                                     'guard_record_sha256':digest(work/'guards'/(name+'.json'))}
    ref=settings['reference']['1']
    require(all(r['identity']==ref['identity'] and r['fixture']==ref['fixture'] for group in settings.values() for r in group.values()),
            'both independent gates must reproduce the same trained block and transcript')
    delta={role:{str(w): {k:settings[role][str(w)]['phases'][k]['process_cpu_ns']-
                             settings['reference'][str(w)]['phases'][k]['process_cpu_ns']
                            for k in ('total','scan','sparse','dense','terminal-pads')}
                 for w in (1,8)} for role in ('owner','structural')}
    stacks={}
    for w in (1,8):
        name=f'reference-{w}'
        folder=work/'stack-cases'/name
        if not (folder/'case.json').is_file():
            stacks[str(w)]={'status':'not-run'}
            continue
        row=read(folder/'case.json')
        g=read(work/'guards'/(name+'-stack.json'))
        require(row['role']=='reference' and row['workers']==w and row['sampled_stack_repetition']
                and row['guard_run_id']==g['run_id'] not in guards and g['class']=='cpu'
                and g['exit']==g['child_rc']==0 and not g['guard_killed'], 'separate guarded stack case')
        guards.add(g['run_id'])
        require(row['identity']==ref['identity'] and row['fixture']==ref['fixture']
                and row['binary_sha256']==ref['binary_sha256'] and row['native_log_sha256']==digest(folder/'native.log'),
                'stack repetition of the exact same native fixture')
        sampled=row['diagnostic_sampling']
        ok=sampled['sampler_exit']==0 and sampled['sample_sha256'] is not None
        if ok:
            require(sampled['sample_sha256']==digest(folder/'stack.txt'),'retained sample digest')
        stacks[str(w)]={'status':'wall-stack-sample' if ok else 'unavailable', 'guard_run_id':g['run_id'],
                        **sampled}
    return {'scope':'Single trained /2 block, CPU only, matched guards. Not a throughput or production proof run.',
            'both_independent_seeded_gates_passed':True,'comparison':ref['identity'],'cases':settings,
            'process_cpu_ns_delta_at_matched_workers':delta,
            'separate_stack_samples':stacks,
            'spin_interpretation':'Per-thread sparse tile CPU measures time inside the kernel-scope closure. Remaining sparse process CPU includes scheduling, timing/atomic overhead, non-tile work, and possible spin. Stack-only repetitions are not timing inputs and wall stacks do not directly meter runnable CPU.'}


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=('build','case','report'))
    p.add_argument('work',type=Path)
    p.add_argument('--role',choices=tuple(CASE_ROLES))
    p.add_argument('--workers',type=int)
    p.add_argument('--fixture',type=Path)
    p.add_argument('--stacks',action='store_true')
    a=p.parse_args()
    w=a.work.resolve(strict=True)
    if a.mode=='report':
        answer=report(w)
    elif a.mode=='build' and a.role:
        answer=build(w,a.role)
    elif a.mode=='case' and a.role and a.workers and a.fixture:
        answer=case(w,a.role,a.workers,a.fixture.resolve(strict=True),a.stacks)
    else:
        p.error('build requires a role; case requires a role, workers, and fixture')
    print(json.dumps(answer,indent=2))
