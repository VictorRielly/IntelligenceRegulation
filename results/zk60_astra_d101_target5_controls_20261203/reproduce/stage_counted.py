"""Bind operator-level counters and actual public block ownership to a pinned, isolated candidate."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
HERE=Path(__file__).resolve().parent
REPO=Path.cwd()
BASE=REPO/"results/zk60_astra_d101_target5_baseline_20261203"
PB=Path("ops/zkp-mvp/gpu-metal/hashline/src/private_block")
NATIVE=Path("ops/zkp-mvp/gpu-metal/wide/row_fold/native")
BAT="db2758f694623fe159013236a7c9896d52da8ceb9514475074122044ff446477"
KERNEL="ca0fc6337464b1279e66c7a5d7fdd11ed6112dda3ce39736adb4734274c32807"
SOL="e915b27df9371f0467c440cf205622545446ab37f86ce34d50b9294e34c74739"
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p): return json.loads(p.read_bytes())
def save(p,x): p.write_text(json.dumps(x,indent=2)+"\n")
def one(s,old,new):
    if s.count(old)!=1: raise ValueError((s.count(old),old))
    return s.replace(old,new)
def observe_leaf(s):
    first=s.index("fn add_eq_slice(")
    end=s.index("\npub(super) fn add_terms",first)
    body=s[first:end].strip()
    signature="fn add_eq_slice(dst: &mut [Fp2], skip: usize, span: usize, point: &[Fp2], scale: Fp2) {"
    body=one(body,signature, "fn add_eq_observed(dst: &mut [Fp2], skip: usize, span: usize, point: &[Fp2], scale: Fp2, offset: usize, tap: &mut impl FnMut(usize, Fp2)) {")
    for args,index in (("left, skip, mid, rest, scale.mul(Fp2::ONE.sub(x))","offset"),
                       ("left, skip, mid, rest, scale.sub(right_scale)","offset"),
                       ("right, skip + split - mid, mid, rest, right_scale","offset + split")):
        body=one(body,f"add_eq_slice({args});",f"add_eq_observed({args}, {index}, tap);")
    body=one(body,"        dst[0] = dst[0].add(scale);","        dst[0] = dst[0].add(scale);\n        tap(offset, scale);")
    wrapper=signature+"\n    add_eq_observed(dst, skip, span, point, scale, 0, &mut |_, _| {});\n}\n\n"
    return s[:first]+wrapper+body+"\n"+s[end:]
def extended(s):
    s=one(s,"let totals = [const { AtomicUsize::new(0) }; 4];","let totals = [const { AtomicUsize::new(0) }; 10];")
    s=one(s,"let [deposits, occupied, flushes, zeroes]","let [deposits, occupied, flushes, zeroes, actual_deposits, actual_cells, zero_deposits, cancelled, all_zero, empty_slots]")
    old='eprintln!("D101_T5_ACTUAL keys={} deposits={} occupied={} flushes={} zero_skips={} redundant={}",\n        keys.len(), deposits, occupied, flushes, zeroes, deposits - occupied);'
    s=one(s,old,'''assert_eq!(deposits, actual_deposits);
    assert_eq!(occupied, actual_cells);
    assert_eq!(zeroes, cancelled + all_zero);
    assert_eq!(occupied + empty_slots, keys.len() * (weights.len() / MICROTILE_WORDS));
    super::t5_emit(format_args!("D101_T5_ACTUAL keys={} deposits={} occupied={} flushes={} zero_skips={} redundant={} actual_deposits={} actual_cells={} zero_deposits={} cancelled={} all_zero={} empty_slots={}",
        keys.len(), deposits, occupied, flushes, zeroes, deposits - occupied, actual_deposits, actual_cells, zero_deposits, cancelled, all_zero, empty_slots));''')
    s=one(s,"keys: &[&[Fp2]]) -> [usize; 4]","keys: &[&[Fp2]]) -> [usize; 10]")
    s=one(s,"    let (mut deposits, mut occupied, mut flushes, mut zeroes)",'''    let mut per_cell = [[0u32; MICROTILES_PER_TILE]; MAX_GROUPS];
    let mut had_nonzero = [[false; MICROTILES_PER_TILE]; MAX_GROUPS];
    let (mut zero_deposits, mut cancelled, mut all_zero, mut empty_slots) = (0, 0, 0, 0);
    let (mut deposits, mut occupied, mut flushes, mut zeroes)''')
    s=one(s,'''            add_eq_slice(
                &mut scales[group][(lo - start) / MICROTILE_WORDS..(hi - start) / MICROTILE_WORDS],''','''            let left = (lo - start) / MICROTILE_WORDS;
            let right = (hi - start) / MICROTILE_WORDS;
            add_high_observed(
                &mut scales[group][left..right],
                &mut per_cell[group][left..right],
                &mut had_nonzero[group][left..right],''')
    s=one(s,"                high,\n                t.amount,\n            );","                high,\n                t.amount,\n                &mut zero_deposits,\n            );")
    s=one(s,"            let scale = scales[g][b];","            assert_eq!(touched[g][b], per_cell[g][b] != 0);\n            let scale = scales[g][b];")
    s=one(s,"                zeroes += 1;\n            }","                zeroes += 1;\n                if had_nonzero[g][b] { cancelled += 1; } else { all_zero += 1; }\n            } else {\n                empty_slots += 1;\n            }")
    s=one(s,"    [deposits, occupied, flushes, zeroes]","""    let actual_deposits = per_cell.iter().flatten().map(|n| *n as usize).sum();
    let actual_cells = per_cell.iter().flatten().filter(|n| **n != 0).count();
    [deposits, occupied, flushes, zeroes, actual_deposits, actual_cells, zero_deposits, cancelled, all_zero, empty_slots]""")
    s=one(s,"    launch_tiles(weights, TILE_WORDS, |tile, dst| {\n        let counts", """    let live = AtomicUsize::new(0);
    let peak = AtomicUsize::new(0);
    let tiles_seen = AtomicUsize::new(0);
    launch_tiles(weights, TILE_WORDS, |tile, dst| {
        let now = live.fetch_add(1, Ordering::Relaxed) + 1;
        peak.fetch_max(now, Ordering::Relaxed);
        tiles_seen.fetch_add(1, Ordering::Relaxed);
        let counts""")
    s=one(s,"            total.fetch_add(n, Ordering::Relaxed);\n        }\n    });","            total.fetch_add(n, Ordering::Relaxed);\n        }\n        live.fetch_sub(1, Ordering::Relaxed);\n    });")
    s=one(s,"    assert_eq!(deposits, actual_deposits);","""    assert_eq!(live.into_inner(), 0);
    let tiles = tiles_seen.into_inner();
    assert_eq!(tiles, weights.len() / TILE_WORDS);
    let scratch_bytes = std::mem::size_of::<[[Fp2; MICROTILES_PER_TILE]; MAX_GROUPS]>();
    let key_storage = keys.capacity() * std::mem::size_of::<&[Fp2]>();
    let group_storage = groups.capacity() * std::mem::size_of::<u8>();
    super::t5_emit(format_args!("D101_T5_STORAGE tiles={} peak_tiles={} scratch_per_tile={} key_capacity={} key_bytes={} group_capacity={} group_bytes={}",
        tiles, peak.into_inner(), scratch_bytes, keys.capacity(), key_storage, groups.capacity(), group_storage));
    assert_eq!(deposits, actual_deposits);""")
    s=one(s,"    let mut touched = [[false;", "    assert_eq!(std::mem::size_of_val(&scales), std::mem::size_of::<[[Fp2; MICROTILES_PER_TILE]; MAX_GROUPS]>());\n    let mut touched = [[false;")
    return observe_leaf(s)+"\n"+(HERE/"count_high.rs.txt").read_text()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ("ordinary","parent","baseline","overlay","out"): ap.add_argument(k,type=Path)
    a=ap.parse_args();a.out.mkdir(parents=True,mode=0o700,exist_ok=False)
    sp=importlib.util.spec_from_file_location("d100_stage",REPO/"results/zk60_astra_d100_20261202/reproduce/stage.py")
    d=importlib.util.module_from_spec(sp);sp.loader.exec_module(d)
    assert sha(a.overlay)==SOL
    before=read(a.ordinary/"refusal-source-manifest.json")
    guide=read(BASE/"SOURCE.json")["source"]
    for name in ("source-manifest.json","fixed-coin-source-manifest.json","inputs.py","parity_reader.py"):
        shutil.copyfile(a.ordinary/name,a.out/name)
    for sz in (3,8):
        tag=f"parity{sz}-reference";tree=a.out/tag
        shutil.copytree(a.ordinary/tag,tree)
        record=before[tag];assert d.inventory(d.snapshot(tree))==record["source_sha256"]
        b=a.baseline/tag
        assert d.inventory(d.snapshot(b))==guide["staged"][tag]["after"]
        scope_files=[NATIVE.with_suffix(".rs"),PB/"run_fork.rs",PB/"token_io/classify_run.rs",PB/"token_io/classify_joint_run.rs",
                     PB/("token_io/classify_cli.rs" if sz==3 else "run_fork_tests.rs")]
        for rel in scope_files:
            assert sha(tree/rel)==sha(a.parent/tag/rel)
            shutil.copyfile(b/rel,tree/rel)
        temp=a.out/("markers-"+str(sz));temp.mkdir()
        subprocess.run([sys.executable,"-B",a.overlay,tree/NATIVE,temp,"--bat-sha",BAT,"--kernel-sha",KERNEL],check=True)
        sol_sha={k:sha(temp/k) for k in ("bat.rs","bat_kernel.rs")}
        kernel=extended((temp/"bat_kernel.rs").read_text());(tree/NATIVE/"bat_kernel.rs").write_text(kernel)
        bat=(temp/"bat.rs").read_text()
        i=bat.index("use super::{")
        owner=(BASE/"reproduce/owner.rs.txt").read_text()
        bat=bat[:i]+owner+'\npub(super) fn t5_emit(args: std::fmt::Arguments<\'_>) { t5_line!("{}", args); }\n'+bat[i:]
        assert bat.count('eprintln!("D101_T5_ROUTE')==2
        (tree/NATIVE/"bat.rs").write_text(bat.replace('eprintln!("D101_T5_ROUTE','t5_line!("D101_T5_ROUTE'))
        record.update(ordinary_source_sha256=record["source_sha256"],source_sha256=d.inventory(d.snapshot(tree)),
                      sol_overlay=SOL,sol_observed=sol_sha,combined_bat=sha(tree/NATIVE/"bat.rs"),combined_kernel=sha(tree/NATIVE/"bat_kernel.rs"))
    save(a.out/"refusal-source-manifest.json",before)
if __name__=="__main__":main()
