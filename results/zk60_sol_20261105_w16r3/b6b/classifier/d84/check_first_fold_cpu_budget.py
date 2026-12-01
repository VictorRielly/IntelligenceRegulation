"""Reconcile native CPU clock records and price read-only first-fold work reductions."""

import argparse
from collections import defaultdict
from decimal import Decimal
from hashlib import sha256
import json
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
ASTRA = HERE.parents[4] / 'results/zk60_astra_20261026/app_small_receipt_20261129'


def check_fold_identities():
    """Check exact arithmetic on the real row shape with small synthetic columns."""
    p = 0xffffffff00000001
    zero, one = (0,0),(1,0)
    add = lambda a,b: ((a[0]+b[0])%p,(a[1]+b[1])%p)
    sub = lambda a,b: ((a[0]-b[0])%p,(a[1]-b[1])%p)
    mul = lambda a,b: ((a[0]*b[0]+7*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
    interp = lambda a,b,r: add(a,mul(r,sub(b,a)))
    rnd = Random(0x0D8403)
    fp2 = lambda: (rnd.randrange(p),rnd.randrange(p))

    def dot(ws,vs):
        x = zero
        for w,v in zip(ws,vs,strict=True):
            x = add(x,mul(w,v))
        return x

    cases = scalars = dot_cases = 0
    for r0 in (zero,one,fp2(),fp2()):
        for r1 in (zero,one,fp2(),fp2()):
            base = [[(rnd.randrange(p),0) for _ in range(5)] for row in range(76)]+[[zero]*5 for _ in range(52)]
            first = [[interp(a,b,r0) for a,b in zip(base[i],base[i+64],strict=True)] for i in range(64)]
            a0 = sub(one,r0)
            l1, r1_scale = sub(one,r1), mul(r1,a0)
            l1_scale = mul(l1,a0)
            weights = [fp2() for _ in range(5)]
            for i in range(12,64):
                assert dot(weights,first[i])==mul(a0,dot(weights,base[i]))
                dot_cases += 1
            for i in range(32):
                left = first[i] if i<12 else base[i]
                left_scale = l1 if i<12 else l1_scale
                out = [add(mul(left_scale,a),mul(r1_scale,b)) for a,b in zip(left,base[i+32],strict=True)]
                assert out == [interp(a,b,r1) for a,b in zip(first[i],first[i+32],strict=True)]
                scalars += len(out)
            challenges = [r0,r1,*[fp2() for _ in range(5)]]
            pads = [row[0] for row in base]
            folded = pads.copy()
            for r in challenges:
                half = len(folded)//2
                folded = [interp(a,b,r) for a,b in zip(folded[:half],folded[half:],strict=True)]
            factors = []
            for row in range(76):
                e = one
                for bit,r in enumerate(challenges):
                    e = mul(e,r if row & (1<<(6-bit)) else sub(one,r))
                factors.append(e)
            assert folded==[dot(factors,pads[:76])]
            cases += 1
    return {'synthetic_challenge_pairs':cases,'exact_dense_outputs_compared':scalars,
            'row_dot_scale_checks':dot_cases,'terminal_pad_checks':cases,'includes_zero_and_one_challenges':True}


def bucket(kind, label):
    if kind == 'slot':
        return 'slots'
    assert kind == 'block', kind
    prefixes = [('A: commit (','source_A'),('H: commit (','source_H'),('M: mask commit (','M'),('open M (','M'),
                ('run: boundary B_k commitment','boundary'),('run: boundary B_(k-1) opening','boundary'),
                ('compact: attached tower','tower'),('compact: encode tower','tower_wire'),
                ('frame:','stage_wire'),('sink:','stage_wire'),('frame+sink:','stage_wire')]
    return next((group for prefix,group in prefixes if label.startswith(prefix)), 'other')


def reconcile(native, seeded):
    phase_path = ASTRA / 'REVISION2_PHASES.json'
    phase_raw = phase_path.read_bytes()
    phase = json.loads(phase_raw, parse_float=Decimal)
    raw = native.read_bytes()
    scope = phase['prove']
    assert sha256(raw).hexdigest() == scope['raw_log_sha256'], 'raw /2 phase metrics source mismatch'
    detail = defaultdict(lambda: [0,Decimal(0)])
    groups = defaultdict(lambda: [0,Decimal(0)])
    for line in raw.decode().splitlines():
        if line.startswith('B6B-CPU|'):
            _, kind, label, value = line.split('|')
            ts = Decimal(value)
            assert ts.is_finite() and ts >= 0, 'bad CPU clock sample'
            for entry in (detail[(kind,label)],groups[bucket(kind,label)]):
                entry[0] += 1
                entry[1] += ts
    count = sum(n for n,t in groups.values())
    total = sum(t for n,t in groups.values())
    assert (len(detail),count,total)==(43,1118,Decimal('329.289586'))
    assert set(groups) == set(scope['groups'])
    for k,(n,t) in groups.items():
        assert abs(t-scope['groups'][k]['process_cpu_seconds'])<Decimal('.000000001'), k
        assert n == scope['groups'][k]['intervals']-(2 if k=='boundary' else 0), k
    rows = {k:{'cpu_seconds':float(t),'cpu_percent':float(100*t/total),'cpu_marks':n,
               'wall_seconds_as_published':float(scope['groups'][k]['seconds'])}
            for k,(n,t) in sorted(groups.items(),key=lambda x:-x[1][1])}
    assert rows['tower']['cpu_seconds']==221.481539
    parity_path = HERE / 'ROUND1_SEEDED_PARITY.json'
    parity_raw = parity_path.read_bytes()
    parity = json.loads(parity_raw)
    measurements = {}
    for w in (1,3,8):
        name = f'tiled-w{w}'
        raw_seed = (seeded/name/'fixture.log').read_bytes()
        block = parity['tiled'][name]
        assert block['workers']==w and parity['comparison']['frame_sha256'].encode() in raw_seed
        assert not any(term in raw_seed.lower() for term in
                      (b'cpu_seconds',b'process cpu',b'user time',b'system time',b'b6b-cpu|'))
        measurements[str(w)] = {'elapsed_seconds':block['elapsed_seconds'],'process_cpu_seconds':None,
                                'retained_log_sha256':sha256(raw_seed).hexdigest()}
    assert len({x['binary_sha256'] for x in parity['tiled'].values()})==1
    launches = scope['kernel_workers']['row_fold.rs:139']
    assert launches=={'launches':182,'with_external_caller':0,'with_8_pool_workers':182}
    sub = scope['subphases']
    round_wall = sub['first_batch_round']['seconds']
    modeled_worker_window = 8*round_wall
    fp2_width = (1<<20)+275
    dense_before = (2*64+5*32)*fp2_width
    dense_after = (2*12+7*12+4*20)*fp2_width
    assert dense_before-dense_after==100*fp2_width
    exact_source = HERE / 'FIRST_FOLD_BATCH3_PRICE.json'
    result = {
       'scope':'Read-only. Earlier native clocks and parity records, plus modeled operation counts. No new proof, build, profiling, or conversion.',
       'source_commit':phase['source']['commit'], 'proof_guard_run_id':phase['guards']['prove']['run_id'],
       'evidence_sha256':{'published_phase_summary':sha256(phase_raw).hexdigest(),'tagged_raw_phase_log':sha256(raw).hexdigest(),
                          'parity_summary':sha256(parity_raw).hexdigest(),'prior_source_scope_price':sha256(exact_source.read_bytes()).hexdigest()},
       'tagged_revision2_marked_process_cpu_seconds':float(total),'raw_cpu_mark_count':count,
       'read_only_arithmetic_checks':check_fold_identities(),
       'cpu_by_phase':rows,
       'cpu_label_detail':[{'kind':kind,'label':label,'marks':n,'cpu_seconds':float(t)}
                           for (kind,label),(n,t) in sorted(detail.items(),key=lambda x:-x[1][1])],
       'serial_vs_spin':{'measured_spinning_cpu_seconds':None, 'measured_useful_work_cpu_seconds':None,
          'older_first_block_same_binary_worker_comparison':measurements,
          'older_first_block_wall_speedup_8_over_1':measurements['1']['elapsed_seconds']/measurements['8']['elapsed_seconds'],
          'old_worker_gate_scope':'Earlier /1 seeded full first block with host-only backends and different runtime settings. Uses wall clocks, not CPU clocks.',
          'tagged_sparse_round_worker_participation':launches,
          'tagged_sparse_round_wall_seconds':float(round_wall),
          'max_cpu_seconds_of_eight_rayon_threads_inside_those_sparse_windows':float(modeled_worker_window),
          'min_tower_cpu_seconds_not_execution_of_those_eight_threads_inside_those_windows':float(groups['tower'][1]-modeled_worker_window),
          'interpretation':'Process clock includes useful work, scheduling, spin, helpers and any overlapping writer. Worker bitmap proves participation, not occupancy. Neither the window bound nor the wall ratio identifies spin.',
          'measurement_needed':'Matched isolated exact /2 first block at 1 and 8 workers, with process CPU measured across the same sparse, source-scan and dense regions and profile samples of scheduler versus kernel stacks. One versus eight process clocks alone estimate net scaling overhead, not the spin fraction.'},
       'less_work_candidates':{
          'canonical_owner_reuse':{'bytes_of_duplicate_scan_per_block':8*76*fp2_width,'bytes_of_duplicate_scan_per_26_blocks':26*8*76*fp2_width,
                'precondition':'Use a private internal entry that accepts the immutable checked CommittedSource, whose every message and pad word passed prepare_coeffs. Preserve raw public proof-source validation and shape/length checks. No production source changed.'},
          'defer_zero_partner_lift_one_round':{'live_column_rows':76, 'first_round_pairs_with_two_live_rows':12,
                'first_round_pairs_with_absent_right_row':52,'multiply_by_common_scale_outside_next_sparse_row_dot':True,
                'modeled_first_two_dense_passes_fp_mul_equiv_before':dense_before,
                'modeled_first_two_dense_passes_fp_mul_equiv_after':dense_after,
                'modeled_fp_mul_equiv_saved_per_block':dense_before-dense_after,
                'first_round_output_write_bytes_avoided':52*fp2_width*16,
                'modeled_two_pass_peak_dense_buffer_bytes_before':64*fp2_width*16,
                'modeled_two_pass_peak_dense_buffer_bytes_after':44*fp2_width*16,
                'accounting_scope':'Source-level two-base mixed operation, five-base full Fp2 multiply model. Group L=(1-r1)*(1-r0), R=r1*(1-r0) once. Not an allocation or throughput measurement. The next dot factoring and extra descriptor reads are not priced in the dense count.'},
          'fold_pads_only_after_all_challenges':{'dense_pad_interpolations_current':(128-1)*275,'new_direct_mixed_products':76*275,
                'reason_permitted_by_dependency':'Sparse round messages read the message plane, not the pads. Keep the evaluation order as a documented exact-field equivalent and test switch/proof bytes. This only affects a small pad component.'}},
       'throughput':{'illustrative_same_tagged_cpu_on_32_cores_seconds_per_request':float(total/32),
           'illustrative_same_tagged_cpu_on_32_cores_padded_positions_per_second':float(128*32/total),
           'proof_only_note':'This is conditional on the same marked process CPU in stream. It is not a measured throughput limit for D84-2 or an estimate of useful CPU work. Endpoint and unmarked intervals, witness creation outside the core, and independent verification are not fully counted.'},
    }
    return result


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('tagged_native_prove_log',type=Path)
    p.add_argument('first_block_worker_log_directory',type=Path)
    args = p.parse_args()
    print(json.dumps(reconcile(args.tagged_native_prove_log,args.first_block_worker_log_directory),indent=2))
