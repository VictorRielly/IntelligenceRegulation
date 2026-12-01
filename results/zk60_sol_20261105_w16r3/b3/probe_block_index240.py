#!/usr/bin/env python3
"""D78 plane index versus exact native metadata, with named refusals."""
import copy
import datetime
import hashlib
import json
from pathlib import Path
import re
import resource
import subprocess
import time

from prepare_capture_index146 import item
from probe_block_native231 import source_code as geometry_source,RUST as GEOMETRY_RUST
from d78_block_index239 import derive_block_index,check_block_index
from d78_block_geometry230 import BASE
from probe_actual_programs204 import BLOCK

HERE=Path(__file__).resolve().parent


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def source_code(root):
    layout=(root/"layout.rs").read_text();accuracy=(root/"accuracy_layout.rs").read_text()
    ranges=(root/"range16.rs").read_text();plane=(root/"plane_index.rs").read_text()
    original=geometry_source(root);assert original.endswith(GEOMETRY_RUST)
    code=original[:-len(GEOMETRY_RUST)]
    constants="\n".join(re.findall(r"^pub\(crate\) const (?:A_[A-Z_0-9]+|N_A|N_LIMBS|LN_TOY|LS_TOY|LP_TOY):[^\n]+;",layout,re.M))
    start=layout.index("pub(crate) const SLOT_NAMES:");end=layout.index("\n];",start)+3
    extra=constants+"\n"+layout[start:end]+"\n"
    extra+="#[derive(Clone,Debug)]\n"+item(layout,"pub(crate) struct Lk")+"\n"+item(layout,"impl Lk")+"\n"
    extra+=item(layout,"pub(crate) struct Ids")+"\nimpl Ids {\n"
    ids_body=item(layout,"impl Ids")
    for name in ("new","at","sg","accuracy","domain_range","n_a","dom"):
        extra+=item(ids_body,"    pub(crate) fn "+name+"(")+"\n"
    extra+="}\n"+item(layout,"pub(crate) struct HIds")+"\n"+item(layout,"impl HIds")+"\n"
    extra+=LAYOUT_FACADE
    # Both allocation loops are copied verbatim from Layout's source body.
    astart=layout.index("        let mut row = 0usize;",layout.index("        let a_doms = sh.a_plane_doms();"))
    aend=layout.index("        // NATIVE R9: the prefix",astart)
    hstart=layout.index("        let mut row = 0usize;",aend)
    hend=layout.index("        let h_mask_base",hstart)
    extra=extra.replace("ALLOCATION_LOOPS",layout[astart:aend]+layout[hstart:hend])
    code=code.replace("pub mod layout {\n","pub mod layout {\n"+extra,1)
    range_extra="use super::layout::Lk;\n"
    for name in ("lk_tag","d78_rem_lookups","rem_lookups","word16","word24","direct"):
        range_extra+=item(ranges,"pub(crate) fn "+name+"(")+"\n"
    code=code.replace("pub mod range16 {","pub mod range16 {"+range_extra,1)
    code=code.replace("#[derive(Clone,Copy,Debug)]\npub(crate) struct Fam","#[derive(Clone,Copy,Debug,PartialEq,Eq)]\npub(crate) struct Fam")
    a_code=accuracy[accuracy.index("use super::accuracy_precision"):accuracy.index("#[cfg(test)]")]
    p_code="use super::layout::*;use super::shape::Shape;use std::io::Write;\n"
    for marker in ("pub(super) enum Ref","impl Ref","pub(super) struct APlane","pub(super) struct HPlane","pub(super) struct PlaneIndex"):
        if marker.endswith("enum Ref"):p_code+="#[derive(Clone,Copy,PartialEq,Eq,Debug)]\n"
        p_code+=item(plane,marker)+"\n"
    p_code+="type Seg=(&'static str,bool,usize,Dom);\n"
    for marker in ("fn a_segments(","fn h_segments(","fn expand(","fn slot_planes(","pub(super) fn build_d78(","fn d78_slot_refs("):
        p_code+=item(plane,marker)+"\n"
    p_code+="impl PlaneIndex {"+item(plane,"    fn name_of(")+"}\n"
    p_code+=plane[plane.index("impl PlaneIndex {\n    pub(super) fn locate_d78"):]
    extra_modules="pub mod accuracy_layout {\n"+a_code+"\n}\npub mod plane_index {\n"+p_code+"\n}\n"
    extra_modules+="impl shape::Shape {pub fn hash_tag(&self) {}}\n"
    extra_modules+='pub fn render_index(sh:&shape::Shape)->String{let lay=layout::Layout::metadata(sh);let index=plane_index::build_d78(&lay).unwrap();let bytes=index.render_d78(&lay).unwrap();format!("{{{}}}",String::from_utf8(bytes).unwrap())}\n'
    assert code.endswith("}\n");code=code[:-2]+extra_modules+"}\n"
    # A constant adapter replaces only the row-encoding selector: every admitted
    # profile here is already fixed to coefficient encoding. This probe does
    # not qualify native hash-tag selection or full trained-model admission.
    code+='mod pcs {#[derive(Debug)]pub enum Encoding{Coefficients}pub fn row_encoding_for_tag(_: &())->Encoding{Encoding::Coefficients}}\n'
    rust=GEOMETRY_RUST.replace('"geometry\\\":{}','"index\\\":{}').replace("base_json(b),geometry(&sh)","base_json(b),private_block::render_index(&sh)")
    assert '"index\\\":{}'in rust
    return code+rust


LAYOUT_FACADE=r'''
pub struct Layout<'a>{sh:&'a super::shape::Shape,ids:Ids,hids:HIds,pub a_off:Vec<usize>,pub h_off:Vec<(usize,usize)>,
 pub a_data_rows:usize,pub h_data_rows:usize,physical_plan:Vec<ProofSlotPlan>,a_sites:[usize;MAX_SLOTS],h_sites:[usize;MAX_SLOTS]}
impl<'a> Layout<'a>{
 pub fn metadata(sh:&'a super::shape::Shape)->Self{
  let ids=Ids::new(sh).unwrap();let hids=HIds::new(sh).unwrap();let n=1usize<<sh.log_cols;
  let a_doms=sh.a_plane_doms();let h_doms=sh.h_plane_doms();let(a_sites,h_sites)=sh.claim_sites();
  let physical_plan=active_proof_plan(sh);
  ALLOCATION_LOOPS
  Self{sh,ids,hids,a_off,h_off,a_data_rows,h_data_rows,physical_plan,a_sites,h_sites}
 }
 pub fn shape(&self)->&super::shape::Shape{self.sh}
 pub fn ids(&self)->&Ids{&self.ids}pub fn hids(&self)->&HIds{&self.hids}pub fn n(&self)->usize{1<<self.sh.log_cols}
 pub fn proof_plan(&self)->&[ProofSlotPlan]{&self.physical_plan}
 pub fn a_sites(&self)->&[usize]{&self.a_sites[..self.sh.n_slots()]}
 pub fn h_sites(&self)->&[usize]{&self.h_sites[..self.sh.n_slots()]}
 pub fn mask_specs(&self)->Vec<(usize,usize)>{self.physical_plan.iter().map(|p|(p.main+p.ext,p.degree)).collect()}
}
'''


def controls(expected,label):
    """Changes cover each allocation/role/alias/order/compact metadata family."""
    rows=[]
    def refuse(name,mutate):
        altered=copy.deepcopy(expected);mutate(altered)
        try:check_block_index(altered,expected)
        except ValueError as error:
            assert str(error).startswith("source-derived block plane index: "),error
            rows.append({"case":label,"control":name,"exception":type(error).__name__,"message":str(error)})
        else:raise AssertionError(name+" admitted")
    def field(path,value):
        def mutate(obj):
            for key in path[:-1]:obj=obj[key]
            obj[path[-1]]=value
        return mutate
    cases=[("coordinate system",["coordinate_system"],"legacy"),("row encoding",["row_encoding"],"Evaluations"),
        ("A row total",["a_data_rows"],expected["a_data_rows"]+1),("H row total",["h_data_rows"],expected["h_data_rows"]+1),
        ("A id",["a_planes",0,"id"],1),("A name",["a_planes",0,"name"],"A_WRONG"),("A domain",["a_planes",0,"domain"],"D"),
        ("A row gap",["a_planes",1,"first_row"],2),("A overlap",["a_planes",1,"offset"],0),
        ("A rows",["a_planes",0,"rows"],2),("H re row",["h_planes",0,"re_first_row"],1),
        ("H im row",["h_planes",0,"im_first_row"],0),("H re offset",["h_planes",0,"re_offset"],1),
        ("H im offset",["h_planes",0,"im_offset"],0),("functional count",["functionals"],expected["functionals"]+1),
        ("alias id",["helper_aliases",0,"id"],expected["helper_aliases"][0]["id"]+1),
        ("alias pairing",["helper_aliases",1,"paired"],not expected["helper_aliases"][1]["paired"]),
        ("logical role",["logical_slot_planes",0,"planes",0,"role"],"H"),
        ("logical id",["logical_slot_planes",0,"planes",0,"id"],0),
        ("physical geometry",["slot_planes",14,"main"],expected["slot_planes"][14]["main"]+1),
        ("physical degree",["slot_planes",14,"degree"],1),
        ("mask degree",["mask_specs",14,1],1),("mask rounds",["mask_specs",14,0],0),
        ("integer boolean",["a_planes",0,"id"],False),("integer float",["a_planes",0,"id"],0.0),
        ("boolean integer",["helper_aliases",0,"paired"],int(expected["helper_aliases"][0]["paired"]))]
    for name,path,value in cases:refuse(name,field(path,value))
    refuse("logical push order",lambda p:p["logical_slot_planes"][2]["planes"].reverse())
    refuse("physical push order",lambda p:p["slot_planes"][14]["planes"].reverse())
    refuse("physical member order",lambda p:p["slot_planes"][14]["members"].append(0))
    refuse("missing plane",lambda p:p["a_planes"].pop())
    refuse("extra field",lambda p:p.update(untrusted=True))
    f=next(p for p in expected["a_planes"]if p["domain"]=="F")
    at=f["id"]
    if "pieces"in f:
        for key in ("offset","rows","log_size","word_offset","first_feature","features","prefix","prefix_len"):
            refuse("compact "+key,field(["a_planes",at,"pieces",1,key],f["pieces"][1][key]+1))
        hf=next(p for p in expected["h_planes"]if p["domain"]=="F")
        refuse("compact H imaginary offset",field(["h_planes",hf["id"],"pieces",1,"im_offset"],hf["pieces"][1]["im_offset"]+1))
        refuse("compact logical extent",field(["a_planes",at,"logical_log_size"],f["logical_log_size"]-1))
    else:refuse("ordinary log extent",field(["a_planes",at,"log_size"],f["log_size"]-1))
    return rows


def main():
    started=time.monotonic();out=HERE/"d78-block-index240";out.mkdir()
    root=HERE/"source-d78-188/hashline/src/private_block";source=out/"fixture.rs"
    source.write_text(source_code(root))
    build=subprocess.run(["rustc","--edition=2021","-O","-C","codegen-units=1",str(source),"-o",str(out/"fixture")],capture_output=True,text=True,timeout=45)
    (out/"build.log").write_text(build.stdout+build.stderr);assert build.returncode==0,build.stderr[-7000:]
    run=subprocess.run([str(out/"fixture")],capture_output=True,text=True,timeout=30)
    (out/"fixture.jsonl").write_text(run.stdout);(out/"native.log").write_text(run.stderr);assert run.returncode==0,run.stderr[-3000:]
    passed=0;traces=[];seen=set();planes=logical_refs=physical_refs=compact=0
    for line in run.stdout.splitlines():
        case=json.loads(line)
        if not case["valid"]:continue
        expected=derive_block_index(case["profile"],base=case["base"],gate_shift=case["gate"],wrho_s=case["wrho"])
        check_block_index(case["index"]["plane_index"],expected)
        passed+=1;planes+=len(expected["a_planes"])+len(expected["h_planes"])
        logical_refs+=sum(len(s["planes"])for s in expected["logical_slot_planes"])
        physical_refs+=sum(len(s["planes"])for s in expected["slot_planes"])
        compact+=any("pieces"in p for p in expected["a_planes"])
        key=(case["profile"],expected["helper_aliases"][0]["paired"],expected["helper_aliases"][1]["paired"])
        if key not in seen:
            seen.add(key);traces.extend(controls(expected,str(key)))
    assert passed==384 and compact==128
    # Actual public capture parity is separate from the parameter facades.
    actual_path=HERE/"D78_SAVED_TOKEN_11090/capture/run.json";actual=json.loads(actual_path.read_text())
    expected=derive_block_index(BLOCK,base=BASE,gate_shift=18,wrho_s=actual["shape"]["wrho_s"])
    check_block_index(actual["plane_index"],expected)
    (out/"control_refusals.json").write_text(json.dumps(traces,indent=2)+"\n")
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss+resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    assert peak<1536*1024*1024
    files=[Path(__file__),HERE/"d78_block_index239.py",HERE/"probe_block_native231.py",HERE/"D78_BLOCK_GEOMETRY_NATIVE_PARITY_231.json",
        HERE/"D78_INDEPENDENT_INTEGRATION_REVIEW_238.json",HERE/"SOURCE-d78-188.json",actual_path,
        *[root/p for p in ("shape.rs","layout.rs","accuracy_layout.rs","accuracy_precision.rs","plane_index.rs","range16.rs","b3_features.rs")],
        *[p for p in out.iterdir()if p.is_file()]]
    report={"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"status":"SOURCE_DERIVED_D78_BLOCK_PLANE_INDEX_NATIVE_AND_ACTUAL_PARITY_PASS",
        "native_metadata_cases":passed,"profiles":3,"compact_cases":compact,"plane_records_compared":planes,
        "logical_terminal_references_compared":logical_refs,"physical_terminal_references_compared":physical_refs,
        "actual_saved_capture_matches":True,"alterations_refused":len(traces),"alias_combination_profile_cases":len(seen),
        "control_traces":"d78-block-index240/control_refusals.json","host_requests":0,"wall_seconds":time.monotonic()-started,
        "combined_parent_child_peak_rss_upper_bound_bytes":peak,"proof_or_privacy_acceptance":False,
        "scope":"239independently derives AccuracyIds W16R3 names/ids/domains/rowtiling, H pairedaliases, logical pushorder including repeated terminals, physicalB2 member concatenation, B3piece coordinates, Mspecs/functionals. Matches exactnative188 metadata functions across384public parametercases and saved190 rung index. Std-only Shape/Layout metadata facades bypass fulltrainedmodel/calibration admission; native allocationloops and planeindex/accuracy/lookup/helpermethods are extracted verbatim. Coefficientrowencoding selector is a constant adapter for these three fixedprofiles, not a native hash-tag test. Controltraces name each refusal and path, including strictbool/int/float grammar. No captured block polynomial, private slice map, model/publictable, fullschedule, nonlinear/rank/privacy admission follows.",
        "pins":{str(p.relative_to(HERE)):sha(p)for p in files}}
    with(HERE/"D78_BLOCK_INDEX_NATIVE_PARITY_240.json").open("x")as f:json.dump(report,f,indent=2);f.write("\n")
    print(json.dumps({k:report[k]for k in ("status","native_metadata_cases","compact_cases","alterations_refused","wall_seconds","combined_parent_child_peak_rss_upper_bound_bytes")}))


if __name__=="__main__":main()
