"""Install the frozen BAT subphase clocks and drain each resident classifier after shutdown."""
import json
from pathlib import Path
import re
import sys
from stage_census import load


def replace(text,a,b):
    if text.count(a)!=1:
        raise ValueError("Expected one timing anchor: "+str(a[:70]))
    return text.replace(a,b)


def main():
    work=Path(sys.argv[1]).resolve()
    repo=Path.cwd()
    d100=load("d100",repo/"results/zk60_astra_d100_20261202/reproduce/stage.py")
    sol=repo/"results/zk60_sol_d101_ah_20261203"
    patch=(sol/"reproduce/subphases.patch").read_bytes()
    frozen=d100.sha(patch)
    assert frozen==json.loads((sol/"source-evidence.json").read_bytes())["patch_sha256"]
    patch=replace(patch,b'super::ah_trace::span("bat_claim_terms")',b'super::ah_trace::span("w2_bat_claim_terms")')
    patch=replace(patch,b'= ah_trace::span("bat_claim_terms")',b'= ah_trace::span("later_bat_claim_terms")')
    chunks=re.split(rb"(?m)(?=^--- )",patch)
    omitted=[v for v in chunks if v.startswith(b"--- a/") and b"s25_tests.rs" in v.splitlines()[0]]
    assert len(omitted)==1
    patch=b"".join(v for v in chunks if v not in omitted)
    tree=work/"instrumented"
    standard=json.loads((work/"source-manifest.json").read_bytes())
    files=d100.snapshot(tree)
    before=d100.inventory(files)
    assert before==standard["instrumented"]["source_sha256"]
    observed=d100.overlay(files,patch)
    ex=d100.NATIVE+"hashline/examples/zk60_classify.rs"
    anchor=b"    std::process::exit(code);"
    new=b"""    if let Some(path) = std::env::var_os("D101_AH_SUBPHASE") {
        let writer = std::io::BufWriter::new(std::fs::File::create_new(path).unwrap());
        zk60_b6b_opening_dev::row_fold::native::ah_trace::dump_tsv(writer).unwrap();
    }
    std::process::exit(code);"""
    observed[ex]=replace(observed[ex],anchor,new)
    changed={k:d100.sha(data) for k,data in observed.items() if files.get(k)!=data}
    for k in changed:
        dest=tree/k
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(observed[k])
    assert d100.inventory(d100.snapshot(tree))==d100.inventory(observed)
    updates={}
    for name,a,b in (
        ("threeb.py","        env['D100_PHASE_FILE']=",
         "        env['D101_AH_SUBPHASE']=str(path/(role+'.w2.tsv'))\n        env['D100_PHASE_FILE']="),
        ("j31.py","    if mode=='serial':env['D100_PHASE_FILE']",
         "    if mode=='serial':env['D101_AH_SUBPHASE']=str(work/'serial.w2.tsv')\n    if mode=='serial':env['D100_PHASE_FILE']"),
        ("run_window.py","'--cap-gib','96'","'--cap-gib','64'")):
        path=work/name
        src=path.read_text()
        path.write_text(replace(src,a,b))
        updates[name]=dict(before=d100.sha(src.encode()),after=d100.sha(path.read_bytes()))
    out=dict(revision=standard["revision"],standard_source_sha256=before,instrumented_source_sha256=d100.inventory(observed),
             archived_subphase_patch_sha256=frozen,applied_subphase_patch_sha256=d100.sha(patch),
             omitted_s25_inventory_hunk_sha256=d100.sha(omitted[0]),changed=changed,runners=updates)
    (work/"timers.json").write_text(json.dumps(out,indent=2)+"\n")
    print(work.name,out["instrumented_source_sha256"], len(changed),flush=True)


if __name__=="__main__":
    main()
