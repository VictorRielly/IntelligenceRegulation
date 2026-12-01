"""Compare the two BAT kernels with tagged loops at installed A/H dimensions.

Give this the frozen and clean candidate crate roots and an unwind-enabled
Rayon rlib from the existing Cargo debug cache. No model or proof is loaded.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


TEST = "installed_w2_kernels_equal_tagged_reference_word_for_word"
PROBE = r'''
struct Draws { pairs: Vec<(usize, Fp2, Fp2)> }

#[test]
fn installed_w2_kernels_equal_tagged_reference_word_for_word() {
    use bat_kernel::Term;
    const SOURCE_CODE_LOG: u32 = 21;
    const N: usize = 1 << 20;
    const DOMAIN: usize = 1 << SOURCE_CODE_LOG;
    let n = N;
    let ntt = NttTables::new(SOURCE_CODE_LOG);
    let coset = Fp::new(field::GENERATOR);
    let f = |x: u64| Fp2::new(Fp::new(x.wrapping_mul(0x587d_0195)), Fp::new(x.wrapping_mul(0x792b_01b7)));
    let pairs: Vec<_> = (0..275).map(|i| {
        let at = if i == 274 { 0 } else { (i * 65537) % DOMAIN };
        (at, f((i + 1) as u64), f((i + 32) as u64))
    }).collect();
    let draws = Draws { pairs: pairs.clone() };
    let mut weights = vec![Fp2::ZERO; N];
    let mut scratch = vec![Fp::ZERO; DOMAIN];
TAGGED_NTT_LOOP
    drop(scratch);
    let mut tiled = vec![Fp2::ZERO; N];
    bat_kernel::generator_message(&mut tiled, &mut vec![Fp::ZERO; 2 * DOMAIN], &pairs, &ntt, coset);
    assert_eq!(tiled, weights);

    let point: Vec<_> = (1..=19).map(f).collect();
    let terms = [Term { column: 0, len: N / 2, point: Some(&point), amount: f(300) },
        Term { column: N / 2 - 613, len: 1 << 16, point: Some(&point[..16]), amount: f(301) },
        Term { column: N - 17437, len: 15323, point: None, amount: f(302) },
        Term { column: N - 1, len: 1, point: Some(&[]), amount: f(303) }];
    for t in &terms {
        let dst = &mut weights[t.column..t.column + t.len];
        if let Some(point) = t.point { add_eq(dst, point, t.amount); }
        else { for cell in dst { *cell = cell.add(t.amount); } }
    }
    bat_kernel::add_terms(&mut tiled, &terms);
    assert_eq!(tiled, weights);
    println!("BAT-WORD-EQUALITY|{}|{}|{}", rayon::current_num_threads(), pairs.len(), tiled.len());
}
'''


def check(frozen, candidate, rayon, work):
    old = (frozen / 'wide/row_fold/native/bat.rs').read_text()
    loop = old[old.index('    for lane in 0..2 {'):old.index('    drop(scratch);')]
    add_eq = old[old.index('fn add_eq('):old.index('fn add_powers(')]
    paths = {n: candidate / f'zkp-core/src/{n}.rs' for n in ('field', 'kernel', 'ntt')}
    paths['bat_kernel'] = candidate / 'wide/row_fold/native/bat_kernel.rs'
    imports = ''.join(f'#[path={json.dumps(str(p))}] pub mod {n};\n' for n, p in paths.items())
    tree = 'extern crate self as zkp_core;\n' + imports + '''
use field::{Fp, Fp2};
use ntt::NttTables;
fn eq(point: &[Fp2], index: usize) -> Fp2 {
    point.iter().enumerate().fold(Fp2::ONE, |acc, (i, &x)| {
        let bit = (index >> (point.len() - i - 1)) & 1;
        acc.mul(if bit == 0 { Fp2::ONE.sub(x) } else { x })
    })
}
''' + add_eq + PROBE.replace('TAGGED_NTT_LOOP', loop)
    source, binary = (work / n for n in ('bat_installed.rs', 'bat_installed'))
    source.write_text(tree)
    subprocess.run(['rustc', '--edition=2021', '--test', '-O', '-L', f'dependency={rayon.parent}',
                    '--extern', f'rayon={rayon}', source, '-o', binary], check=True)
    # Measure one fresh child's peak at a time. Darwin reports bytes; most
    # other Unix platforms, including Linux, report KiB.
    witness = ('import resource,subprocess,sys; p=subprocess.run(sys.argv[1:],capture_output=True,text=True,check=True); '
               'print(p.stdout,end=""); print(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)')
    records = []
    for workers in (1, 3, 8):
        env = {**os.environ, 'RAYON_NUM_THREADS': str(workers)}
        run = subprocess.check_output([sys.executable, '-B', '-c', witness, binary,
                                       '--test-threads=1', '--nocapture', '--exact', TEST], env=env, text=True)
        if f'BAT-WORD-EQUALITY|{workers}|275|1048576' not in run or '1 passed; 0 failed' not in run:
            raise RuntimeError(f'installed BAT comparison did not execute at {workers} workers')
        peak = int(run.strip().splitlines()[-1]) * (1 if sys.platform == 'darwin' else 1024)
        records.append({'workers': workers, 'peak_rss_bytes': peak, 'word_for_word_equal': True})
    return {'scope': 'Generated field data at installed dimensions. Peak RSS includes both reference and candidate arrays.',
            'a_h_source_log_n': 21, 'generator_samples_including_repeat': 275, 'message_words': 1 << 20,
            'frozen_bat_sha256': sha256(old.encode()).hexdigest(),
            'candidate_kernel_sha256': sha256(paths['bat_kernel'].read_bytes()).hexdigest(), 'runs': records}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frozen', type=Path)
    parser.add_argument('candidate', type=Path)
    parser.add_argument('rayon_rlib', type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix='d84-bat-installed-') as tmp:
        result = check(args.frozen.resolve(strict=True), args.candidate.resolve(strict=True),
                       args.rayon_rlib.resolve(strict=True), Path(tmp))
    print(json.dumps(result, indent=2))
