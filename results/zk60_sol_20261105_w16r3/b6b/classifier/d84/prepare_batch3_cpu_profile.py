"""Prepare three test-only first-block clock and byte-parity sources. No build or launch."""

import argparse
import json
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess

from check_a12_residency import EXAMPLE, seed_profile
from prepare_batch3_checked_owner import BASE, BASE_SHA, FOLD, HERE, NATIVE_REL, inputs, inventory, once, record_hash, require

CASE_ROLES = {'reference': (1, 8), 'owner': (1, 3, 8), 'structural': (1, 3, 8)}
PATCH = {'owner': 'D84_3_CHECKED_OWNER', 'structural': 'D84_3_STRUCTURAL_FOLD'}
OVERLAY = 'wide/row_fold/d84_cpu_probe.rs'
KERNEL = 'wide/row_fold/round_kernel.rs'
PIN = '274237189eb8aea4079149e07a94308c92454ea5fadfea2fa6737b85bd22b4aa'


def digest(raw):
    return sha256(raw).hexdigest()


def instrument(tree, role):
    path = tree / FOLD
    raw = once(path.read_text(),'mod round_kernel;','mod round_kernel;\nmod d84_cpu_probe;')
    if role == 'structural':
        current = '            round_tile_scaled(&self.terms[start..end], prefix, half, &word, &scale)'
    else:
        current = '            round_tile(&self.terms[start..end], prefix, half, &word)'
    raw = once(raw, current, '            d84_cpu_probe::tile(|| '+current.strip()+')')
    # The raw input validation and checked source admission have the same clock
    # boundaries. Geometry checks still run before the timed admission.
    scan_end = '    let u = Mask::new(batch.k, mask)?;\n    let sum = u.total();'
    if role=='owner':
        raw = once(raw, '    input.admit_words()?;\n'+scan_end,
                   '    let mut d84_probe = d84_cpu_probe::Probe::start();\n'
                   '    let d84_scan = d84_cpu_probe::Stamp::now();\n'
                   '    input.admit_words()?;\n'
                   '    d84_probe.scan(d84_scan);\n'+scan_end)
    else:
        scan = '    if [\n        source.a_message,\n        source.h_message,\n        source.a_pads,\n        source.h_pads,\n    ]'
        raw = once(raw, scan, '    let mut d84_probe = d84_cpu_probe::Probe::start();\n'
                   '    let d84_scan = d84_cpu_probe::Stamp::now();\n'+scan)
        raw = once(raw, scan_end, '    d84_probe.scan(d84_scan);\n'+scan_end)
    if role=='structural':
        sparse = '        let q = message.round(batch, &point);'
    else:
        sparse = '        let q = if round == 0 {'
    raw = once(raw,sparse,'        let d84_sparse = d84_cpu_probe::Stamp::now();\n'+sparse)
    raw = once(raw,'        let mask_q = u.round(&point);',
               '        d84_probe.sparse(d84_sparse);\n        let mask_q = u.round(&point);')
    advance = '        let (x, next) = advance(msg, target, tr)?;\n'
    raw = once(raw,advance,advance+'        let d84_dense = d84_cpu_probe::Stamp::now();\n')
    tick = '        point.push(x);\n        proof.rounds.push(msg);'
    raw = once(raw,tick,'        d84_probe.dense(d84_dense);\n'+tick)
    if role=='structural':
        pad = '    let pads = dense::BaseRows::new(source.a_pads, source.h_pads, a.rows, batch.union.rows, pad)'
        raw = once(raw,pad,'    let d84_pad = d84_cpu_probe::Stamp::now();\n'+pad)
        end = '    Ok((proof, pending, FoldedSource { message: message.finish(), pads }))'
        raw = once(raw,end,'    d84_probe.terminal_pads(d84_pad);\n    d84_probe.finish();\n'+end)
    else:
        end = '    Ok((proof, pending, FoldedSource { message, pads }))'
        raw = once(raw,end,'    d84_probe.finish();\n'+end)
    path.write_text(raw)
    shutil.copyfile(HERE/'batch3_fold_clock.rs',tree/OVERLAY)


def prepare(work):
    pin = (HERE/'D84_3_WORK_PREFLIGHT.json').read_bytes()
    require(digest(pin)==PIN,'exact reviewed D84-3 work preflight')
    baseline = inputs(work)
    profile = json.loads(pin)
    variants = {}
    for role,worker_counts in CASE_ROLES.items():
        root=work/role
        tree=root/NATIVE_REL
        shutil.copytree(baseline,tree)
        origin = BASE_SHA
        if role in PATCH:
            stem=PATCH[role]
            path=HERE/(stem+'.patch')
            pinned=profile['independent_work_patches'][stem]
            require(digest(path.read_bytes())==pinned['patch_sha256'],'exact independent reduction patch')
            subprocess.run(['git','apply','--check',path],cwd=root,check=True)
            subprocess.run(['git','apply',path],cwd=root,check=True)
            origin=pinned['candidate_source_sha256']
        before=inventory(tree)
        require(record_hash(before)==origin,'exact role before clocks and test-only seeding')
        seed_profile(tree,'2')
        example=tree/f'hashline/examples/{EXAMPLE}.rs'
        example.write_text(once(example.read_text(),'"--dev-w16b6b-public-content-only".into()',
                                '"--dev-w16b6b-v2-public-content-only".into()'))
        instrument(tree,role)
        after=inventory(tree)
        require((tree/KERNEL).is_file() and set(before)<=set(after), 'instrumentation cannot drop source')
        changed={k:after[k] for k in sorted(after) if before.get(k)!=after[k]}
        require(all(v==after[k] for k,v in before.items() if k.startswith('hashline/tests/')),
                'all original integration sources unchanged')
        require(b'D84 fixture completed the first block without writing a receipt' in
                (tree/'hashline/src/private_block/wire.rs').read_bytes(),'seeded release must stop before writing a block')
        variants[role]={'uninstrumented_source_sha256':origin,'fixture_source_sha256':record_hash(after),
                        'worker_counts':worker_counts,'fixture_overlays':changed}
    manifest={'scope':'Scratch first-block proof with fixed test-only randomness, CPU clocks, and a no-publication sink. Source preparation only.',
              'base_commit':BASE,'base_native_sha256':BASE_SHA,
              'source_preflight_sha256':PIN,'profile':'/2','variants':variants,
              'runtime_policy':{'gpu':False,'host_fast_classifier':False,'fixed_seed_fixture':True,
                'clock_run':'8 separate eligible CPU cases, reference at 1/8 and each reduction at 1/3/8',
                'stack_diagnosis':'two separate sampler-enabled reference repetitions; never mix with timing runs',
                'shared_guard_order':'only after Astra’s matched proof stream and practical inference comparison if in the same assigned slot'},
              'accounting':'total, scan, sparse rounds, dense message/pads, and terminal pads with process clocks. Accumulate actual thread CPU clock inside each fixed sparse tile; unassigned sparse CPU is not necessarily spin.'}
    (work/'D84_3_CPU_PROFILE_INPUTS.json').write_text(json.dumps(manifest,indent=2)+'\n')
    return manifest


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work',type=Path)
    args=parser.parse_args()
    print(json.dumps(prepare(args.work.resolve()),indent=2))
