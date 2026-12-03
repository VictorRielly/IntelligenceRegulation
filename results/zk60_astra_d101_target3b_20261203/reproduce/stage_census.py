"""Add Sol's term census and one intact-verifier boundary to fixed control copies."""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def load(name, file):
    spec=importlib.util.spec_from_file_location(name,file)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("variant",choices=("parent","candidate"))
    p.add_argument("source",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("recipe",type=Path)
    args=p.parse_args()
    repo=Path.cwd()
    d100=load("d100_stage",repo/"results/zk60_astra_d100_20261202/reproduce/stage.py")
    normal=args.source.resolve()
    dst=args.out.resolve()
    dst.mkdir(mode=0o700,parents=True,exist_ok=False)
    for n in ("source-manifest.json","inputs.py","parity_reader.py","fixed-coin-source-manifest.json"):
        shutil.copyfile(normal/n,dst/n)
    records=json.loads((normal/"refusal-source-manifest.json").read_bytes())
    pin=json.loads((normal/"source-manifest.json").read_bytes())["revision"]
    for size in (3,8):
        arm=f"parity{size}-reference"
        tree=dst/arm
        shutil.copytree(normal/arm,tree)
        note=records[arm]
        assert d100.inventory(d100.snapshot(tree))==note["source_sha256"]
        bn=Path(d100.NATIVE)/"wide/row_fold/native"
        hashes={}
        for name in ("bat.rs","bat_kernel.rs"):
            raw=(tree/bn/name).read_bytes()
            assert raw==subprocess.check_output(["git","show",pin+":"+(bn/name).as_posix()])
            hashes[name]=d100.sha(raw)
        with tempfile.TemporaryDirectory() as tmp:
            output=Path(tmp)/"observed"
            subprocess.run([sys.executable,"-B",args.recipe,args.variant,tree/bn,output,
                            "--bat-sha256",hashes["bat.rs"],"--kernel-sha256",hashes["bat_kernel.rs"]],check=True)
            census={}
            for name in hashes:
                shutil.copyfile(output/name,tree/bn/name)
                census[name]=d100.sha((tree/bn/name).read_bytes())
        if args.variant=="parent":
            # This baseline does not contain 3a. Record validated caller fields before backend dispatch.
            wide=tree/d100.NATIVE/"hashline/src/gpu/metal_wide_commit.rs"
            source=wide.read_text()
            a="        let (rows, domain) = input.validate(ntt)?;\n        match self.commit_oracle_device(input, rows, domain, ntt) {"
            b="""        let (rows, domain) = input.validate(ntt)?;
        eprintln!("D101-AH-GEOMETRY base={} extra={} prefix={} physical={} width={} depth={} pads={}",
            input.base_rows, input.extra_rows, input.extra_prefix, rows, input.width, input.code_log, input.pads_per_row);
        match self.commit_oracle_device(input, rows, domain, ntt) {"""
            assert source.count(a)==1
            wide.write_text(source.replace(a,b))
            note.update(geometry_wide_original=d100.sha(source.encode()),geometry_wide_observer=d100.sha(wide.read_bytes()))
        fixture=(tree/d100.NATIVE/"hashline/src/private_block"/
                 ("token_io/classify_cli.rs" if size==3 else "run_fork_tests.rs"))
        src=fixture.read_text()
        anchor=("    if refusal_controls {\n        super::classify_run::verify_classify_run_with"
                if size==3 else '    verify_run_with_forks(&fr, &public, &rc, 1).expect("D90 verifier");')
        assert src.count(anchor)==1
        if size==3:
            replacement=anchor.replace("        super::", '        eprintln!("D101-T3B-INTACT-VERIFY-BEGIN");\n        super::')
        else:
            replacement='    eprintln!("D101-T3B-INTACT-VERIFY-BEGIN");\n'+anchor
        fixture.write_text(src.replace(anchor,replacement))
        note.update(before_census_inventory=note["source_sha256"],source_sha256=d100.inventory(d100.snapshot(tree)),
                    file_after_sha256=d100.sha(fixture.read_bytes()),census_before=hashes,census_after=census,
                    census_script_sha256=d100.sha(args.recipe.read_bytes()))
    (dst/"refusal-source-manifest.json").write_text(json.dumps(records,indent=2)+"\n")

if __name__=="__main__":
    main()
