"""Produce J3 guard argument vectors and build the exact test-only harness.

This tool does not queue a case or run a proof. The project order is after
Astra's matched stream. Run acceptance first, then the matched timed cases.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

# The guarded build uses Python isolated mode. Load only the helpers from the
# known source directory rather than relying on the omitted script-directory entry.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_joint_j3_results import check_shape, events, exactly_one, guard_and_command, native_command, natural
from prepare_joint_j3_acceptance import HERE, inventory, record_hash, require

ROOT = next(p for p in HERE.parents if (p/'ops/zkp-mvp').is_dir())
GUARD = ROOT/'scripts/zk60_resource_guard.py'
SCRIPT = Path(__file__).resolve()
MANIFEST_NAME = 'JOINT_J3_ACCEPTANCE_INPUTS.json'
BUILD_NAME = 'build.json'
PIN = '9368ddb0230d342b0988b7cc47c0052a1a9540852ca5540452a45a95a4228599'


def digest(path):
    with path.open('rb') as f:
        return sha256(f.read()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def staged(work):
    path=work/MANIFEST_NAME
    require(digest(path)==PIN, 'exact approved J3 timing and acceptance source manifest')
    m=read(path)
    require(record_hash(inventory(work/'native'))==m['fixture_source_sha256'], 'detached fixture source inventory')
    return m


def prefix(work, role, kind):
    return [sys.executable, '-IB', str(GUARD), 'run', '--class', kind, '--label', f'sol-j3-{role}',
            '--need-gib', '8', '--cap-gib', '16', '--max-secs', '1800' if kind=='build' else '600',
            '--wait-secs', '7200', '--log', str(work/(role+'.log')),
            '--result-json', str(work/(role+'.guard.json')), '--']


def build_command(work, kind):
    staged(work)
    return prefix(work,'build','build')+[sys.executable,'-IB',str(SCRIPT),'build',str(work),'--backend',kind]


def executable_from_cargo(lines, output_root):
    candidates=set()
    for line in lines:
        try:
            event=json.loads(line)
        except json.JSONDecodeError:
            continue
        target=event.get('target',{})
        if (event.get('reason')=='compiler-artifact' and target.get('name')=='hashline'
                and 'lib' in target.get('kind',[]) and event.get('profile',{}).get('test') is True
                and event.get('executable')):
            candidates.add(Path(event['executable']).resolve(strict=True))
    require(len(candidates)==1, 'Cargo linked exactly one Hashline library test executable')
    chosen,=candidates
    require(chosen.is_relative_to(output_root.resolve(strict=True)) and os.access(chosen,os.X_OK), 'expected detached binary')
    return chosen


def build(work, kind):
    m=staged(work)
    guard=read(Path(os.environ['ZK60_GUARD_JOB']))
    require(guard['class']=='build' and guard['run_id']==os.environ['ZK60_GUARD_RUN_ID']
            and {'heavy','build'}<=set(os.environ['ZK60_GUARD_HELD_LOCKS'].split(',')), 'build with the shared guard')
    require(not (work/BUILD_NAME).exists(), 'do not replace a bound build record')
    target=work/'target'
    mode=['--features','gpu-metal'] if kind=='metal' else []
    command=['cargo','test','--lib','--no-run','--release','--offline','--locked','-j','3','--no-default-features',
             *mode,'--manifest-path',work/'native/hashline/Cargo.toml','--target-dir',target,'--message-format=json']
    messages=work/'cargo-build.jsonl'
    if messages.exists():
        messages.rename(work/f'cargo-build-before-{guard["run_id"]}.jsonl')
    with messages.open('xb') as out:
        subprocess.run(command,stdout=out,check=True)
    exe=executable_from_cargo(messages.read_text().splitlines(),target)
    record={'manifest_sha256':PIN,'fixture_source_sha256':m['fixture_source_sha256'],'backend':kind,
            'guard_run_id':guard['run_id'],'cargo_output_sha256':digest(messages),
            'test_binary_rel':exe.relative_to(work).as_posix(),'test_binary_sha256':digest(exe)}
    with (work/BUILD_NAME).open('x') as f:
        json.dump(record,f,indent=2)
        f.write('\n')
    return record


def bound(work):
    m=staged(work)
    record=read(work/BUILD_NAME)
    g=read(work/'build.guard.json')
    require(g['class']=='build' and g['run_id']==record['guard_run_id'] and g['exit']==g['child_rc']==0
            and not g['guard_killed'], 'completed build under the expected guard')
    require(record['manifest_sha256']==PIN and record['fixture_source_sha256']==m['fixture_source_sha256'], 'exact test build')
    require(record['backend'] in ('metal','cpu') and digest(work/'cargo-build.jsonl')==record['cargo_output_sha256'],
            'retained build backend and output identity')
    exe=(work/record['test_binary_rel']).resolve(strict=True)
    require(exe.is_relative_to(work/'target') and digest(exe)==record['test_binary_sha256'],'recorded executable')
    return m,record['backend'],exe


def read_acceptance(work, manifest, exe):
    g,_=guard_and_command((work/'acceptance.guard.json').read_bytes(),exe,'acceptance',manifest['tests']['acceptance'])
    log=(work/'acceptance.log').read_text()
    native=exactly_one(log,'J3-HONEST')
    shape=check_shape(native,manifest['fixture'])
    total=natural(native,'root_plus_payload_bytes')
    require(native.get('accepted')=='true' and total==natural(native,'payload_bytes')+32,'honest proof accepted and size read')
    controls=events(log,'J3-CONTROL')
    names={x.get('name') for x in controls if x.get('rejected')=='true'}
    correct=len(controls)==len(manifest['expected_refusals']) and names==set(manifest['expected_refusals'])
    lim=manifest['limits']
    if total>lim['stop_root_plus_payload_bytes_above']:
        verdict='stop-size'
    elif not correct:
        verdict='test-failure'
    elif total>lim['pass_root_plus_payload_bytes']:
        verdict=('review-size' if g['exit']==101 and 'J3 exceeded the 650,000-byte pass line' in log else 'test-failure')
    elif g['exit']==0 and '\ntest result: ok. 1 passed; 0 failed;' in log:
        verdict='native-acceptance-pass'
    else:
        verdict='test-failure'
    return {'verdict':verdict,'root_plus_payload_bytes':total,'shape':shape,'seven_controls_passed':correct,
            'guard_run_id':g['run_id'],'test_log_sha256':digest(work/'acceptance.log')}


def case_command(work, role):
    m,kind,exe=bound(work)
    if role!='acceptance':
        require(read_acceptance(work,m,exe)['verdict']=='native-acceptance-pass',
                'time paired cases only after honest proof, all mutations, and the size pass line')
    role_class='gpu' if kind=='metal' else 'cpu'
    # The resource guard persists only command[:8]. This leaf execs the test
    # immediately and preserves its complete command, including the clean env.
    return prefix(work,role,role_class)+native_command(sys.executable,exe,role_class,m['tests'][role])


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=('build-command','build','case-command','read-acceptance'))
    p.add_argument('work',type=Path)
    p.add_argument('--backend',choices=('metal','cpu'),default='metal')
    p.add_argument('--role',choices=('acceptance','joint','sequential'),default='acceptance')
    a=p.parse_args()
    w=a.work.resolve(strict=True)
    if a.mode=='build-command':
        out=build_command(w,a.backend)
    elif a.mode=='build':
        out=build(w,a.backend)
    elif a.mode=='case-command':
        out=case_command(w,a.role)
    else:
        m,_,exe=bound(w)
        out=read_acceptance(w,m,exe)
    print(json.dumps(out,indent=2))
