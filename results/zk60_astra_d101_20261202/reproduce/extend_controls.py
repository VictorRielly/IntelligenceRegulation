"""Add identical verifier regression observations to D100's private fixed-coin test builds."""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

def replace_once(s,needle,replacement):
    assert s.count(needle)==1,needle
    return s.replace(needle,replacement)

head=r'''        use sha2::{Digest as _, Sha256};
        for label in ["truncated_head", "damaged_block", "damaged_tail"] {'''
classifier=head+r'''
            let (index, truncate) = match label {
                "truncated_head" => (0, true),
                "damaged_block" => (1, false),
                _ => (fixture_frames.len() - 1, false),
            };
            let frame = &mut fixture_frames[index];
            let pos = if truncate { frame.len() - 1 } else { frame.len() / 2 };
            let saved = frame[pos];
            if truncate { frame.pop(); } else { frame[pos] ^= 1; }
            let input_hash = format!("{:x}", Sha256::digest(&*frame));
            let error = super::classify_run::verify_classify_run_with(&st, run_blocks, bound,
                &fixture_frames, VerifierPolicy { min_whole_run_bits: 97 })
                .expect_err("regression fixture requires damaged receipt refusal");
            let encoded: String = error.bytes().map(|b| format!("{b:02x}")).collect();
            eprintln!("D101-REFUSAL|{label}|{input_hash}|{encoded}");
            if truncate { fixture_frames[index].push(saved); } else { fixture_frames[index][pos] = saved; }
        }'''
j31=head+r'''
            let mut damaged = rc.clone();
            let frame = match label {
                "truncated_head" => &mut damaged.head,
                "damaged_block" => &mut damaged.forks[0],
                _ => &mut damaged.tail,
            };
            if label == "truncated_head" {
                frame.pop();
            } else {
                let pos = frame.len() / 2;
                frame[pos] ^= 1;
            }
            let input_hash = format!("{:x}", Sha256::digest(&*frame));
            let error = verify_run_with_forks(&fr, &public, &damaged, 1)
                .expect_err("regression fixture requires damaged receipt refusal");
            let encoded: String = error.bytes().map(|b| format!("{b:02x}")).collect();
            eprintln!("D101-REFUSAL|{label}|{input_hash}|{encoded}");
        }'''
def main(root):
    package=Path.cwd()/'results/zk60_astra_d100_20261202/reproduce'
    spec=importlib.util.spec_from_file_location('d100',package/'stage.py')
    stage=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(stage)
    manifest=json.loads((root/'fixed-coin-source-manifest.json').read_bytes())
    record={}
    for size in (3,8):
        arm=f'parity{size}-reference'
        tree=root/arm
        assert stage.inventory(stage.snapshot(tree))==manifest['controls'][arm]['source_sha256']
        name='token_io/classify_cli.rs' if size==3 else 'run_fork_tests.rs'
        path=tree/stage.NATIVE/'hashline/src/private_block'/name
        before=path.read_text()
        if size==3:
            old='let retain_for_cpu_guest = !cfg!(feature = "gpu-metal") && p.profile.contains("w16b6j-dev-only/1");'
            absent='let refusal_controls = std::env::var_os("D101_REFUSALS").is_some();'
            after=replace_once(before,old,absent+'\n    '+old)
            after=replace_once(after,'if retain_for_cpu_guest { fixture_frames.push(bytes); }',
                               'if retain_for_cpu_guest || refusal_controls { fixture_frames.push(bytes); }')
            anchor='    Err("J-CALLER completed without a receipt".into())'
            verify='''        super::classify_run::verify_classify_run_with(&st, run_blocks, bound, &fixture_frames,
            VerifierPolicy { min_whole_run_bits: 97 }).expect("intact trained receipt must verify");
        eprintln!("D101-HONEST|accepted");'''
            after=replace_once(after,anchor,'    if refusal_controls {\n'+verify+'\n'+classifier+'\n    }\n'+anchor)
        else:
            anchor='    verify_run_with_forks(&fr, &public, &rc, 1).expect("D90 verifier");'
            after=replace_once(before,anchor,anchor+'\n    if std::env::var_os("D101_REFUSALS").is_some() {\n        eprintln!("D101-HONEST|accepted");\n'+j31+'\n    }')
        path.write_text(after)
        record[arm]=dict(file=name,file_before_sha256=hashlib.sha256(before.encode()).hexdigest(),
            file_after_sha256=hashlib.sha256(after.encode()).hexdigest(),source_sha256=stage.inventory(stage.snapshot(tree)))
    (root/'refusal-source-manifest.json').write_text(json.dumps(record,indent=2)+'\n')
if __name__=='__main__':
    main(Path(sys.argv[1]))
