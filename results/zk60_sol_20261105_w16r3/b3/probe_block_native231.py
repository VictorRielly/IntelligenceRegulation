#!/usr/bin/env python3
"""Independent D78 block geometry versus exact native metadata functions."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import resource
import subprocess
import time

from prepare_capture_index146 import item
from d78_block_geometry230 import derive_block_geometry,precision,BASE

HERE=Path(__file__).resolve().parent


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def source_code(root):
    shape=(root/"shape.rs").read_text();layout=(root/"layout.rs").read_text();ranges=(root/"range16.rs").read_text()
    b3=(root/"b3_features.rs").read_text();prec=(root/"accuracy_precision.rs").read_text()
    code='#![allow(dead_code,unused_imports)]\nmod private_block {\npub mod accuracy_precision {\n'+prec[:prec.index("#[cfg(test)]")]+"\n}\n"
    code+="pub mod layout {\n"
    code+="\n".join(re.findall(r"^pub\(crate\) const (?:SC_[A-Z_]+|MAX_SLOTS|N_SLOTS|N_FUNCTIONALS|F_P|SH_ROPE):[^\n]+;",layout,re.M))+"\n"
    for marker in ("pub(crate) enum Dom","pub(crate) enum SlotKind","pub(crate) enum LkTag","pub(crate) struct ZeroBatchGroup","pub(crate) struct ProofSlotPlan"):
        code+="#[derive(Clone,Copy,Debug,PartialEq,Eq)]\n"if "enum"in marker else "#[derive(Clone,Debug,PartialEq,Eq)]\n"
        code+=item(layout,marker)+"\n"
    code+=item(layout,"pub(crate) fn domain_log_at(")+"\nimpl Dom {"+item(layout,"    pub(crate) fn carries_h_planes(")+"}\n"
    start=layout.index("pub(crate) const SLOT_KINDS:");end=layout.index("\n];",start)+3;code+=layout[start:end]+"\n"
    for marker in ("pub(crate) fn zero_batch_groups(","pub(crate) fn b2_proof_plan(","pub(crate) fn b2_batch_descriptor(","pub(crate) fn b2_enabled(","pub(crate) fn active_proof_plan("):
        code+=item(layout,marker)+"\n"
    code+="}\npub mod range16 {use super::accuracy_precision::{Stack,Precision};use super::layout::{LkTag,SH_ROPE};const SCORE255_ENTRIES:usize=255;\n"
    for marker in ("pub(crate) fn limbs_of(","pub(crate) fn d78_limbs_of(","pub(crate) fn widths_d78("):
        code+=item(ranges,marker)+"\n"
    code+="#[derive(Clone,Copy,Debug)]\n"+item(ranges,"pub(crate) struct Fam")+"\n"+item(ranges,"impl Fam")+"\n"
    for marker in ("pub(crate) fn families(","pub(crate) fn families_d78(","pub(crate) fn sub_planes("):code+=item(ranges,marker)+"\n"
    code+="}\npub mod shape {use super::layout::*;\n"
    code+="\n".join(re.findall(r"^pub\(crate\) const W16R3_(?:RUNG_H24|SHIELD_T128_H24|8B_T128_H24):[^\n]+;",shape,re.M))+"\n"
    code+='struct Profile{profile:&\'static str}const W16R3_PROFILES:[Profile;3]=[Profile{profile:W16R3_RUNG_H24},Profile{profile:W16R3_SHIELD_T128_H24},Profile{profile:W16R3_8B_T128_H24}];\n'
    code+=item(shape,"pub(crate) fn is_w16r3_profile(")+"\nconst LIMBS_ISQRT:usize=3;const U8_LEN:usize=256;\n"
    for marker in ("const BASE_DEGREE:","const INDICATOR_SLOT_DOMAIN:"):
        start=shape.index(marker);end=shape.index(";",shape.index("=",start))+1;code+=shape[start:end]+"\n"
    code+=item(shape,"fn clog2(")+"\n"+SHAPE_FACADE+"\nimpl Shape {\n"
    methods=["q_pad","accuracy_base","accuracy_precision","range_families","w16_windows","f_p","limbs_norm","norm_top_is_full_byte","limbs_sigma_s","limbs_p",
        "natural_log","true_size","log","size","rows_of","pads","a_plane_doms","lookups_per_position","d78_bundle","functional_helper_paired","helpers","h_plane_doms",
        "a_planes_on","claim_sites","slot_terms","slots","a_groups","h_groups","n_slots","m_rows","n_functionals"]
    for name in methods:
        marker=("fn "if name=="w16_windows"else "pub(crate) fn ")+name+"("
        code+=item(shape,marker)+"\n"
    code+='pub fn windows(&self)->Vec<usize>{let(a,b,c,d,e)=self.w16_windows().unwrap();vec![a,b,c,d,e]}\n}\n}\n'
    code+="pub mod b3_features {use super::{shape::Shape,layout::Dom};\n#[derive(Clone,Copy,Debug)]\n"+item(b3,"pub(crate) struct FeaturePiece")+"\n"
    code+=item(b3,"pub(crate) fn pieces(")+"\nimpl Shape {"+item(b3,"    pub(crate) fn storage_size(")+"}\n}\n}\n"
    return code+RUST


def main():
    started=time.monotonic();out=HERE/"d78-block-native231";out.mkdir();root=HERE/"source-d78-188/hashline/src/private_block"
    source=out/"fixture.rs";source.write_text(source_code(root))
    build=subprocess.run(["rustc","--edition=2021","-O","-C","codegen-units=1",str(source),"-o",str(out/"fixture")],capture_output=True,text=True,timeout=45)
    (out/"build.log").write_text(build.stdout+build.stderr);assert build.returncode==0,build.stderr[-6000:]
    run=subprocess.run([str(out/"fixture")],capture_output=True,text=True,timeout=30)
    (out/"fixture.jsonl").write_text(run.stdout);(out/"native.log").write_text(run.stderr);assert run.returncode==0,run.stderr[-3000:]
    cases=[json.loads(line)for line in run.stdout.splitlines()];assert len(cases)==394
    passed=refused=0;logical=physical=0;natural_cases=compact_cases=paired_s=0
    for case in cases:
        if not case["valid"]:
            try:precision(case["base"])
            except ValueError:refused+=1
            else:raise AssertionError("native-invalid LowH24 base admitted")
            continue
        expected=derive_block_geometry(case["profile"],base=case["base"],gate_shift=case["gate"],wrho_s=case["wrho"])
        for key,observed in case["geometry"].items():
            want=expected[key]
            if key=="zero_groups":want=[{k:v for k,v in g.items()if k in ("members","main","ext","degree")}for g in want]
            assert observed==want,(case["profile"],case["base"],case["gate"],case["wrho"],key,observed,want)
        passed+=1;logical+=len(expected["logical_slots"]);physical+=len(expected["physical_slots"])
        natural_cases+=expected["natural_group_order"];compact_cases+=bool(expected["feature_pieces"]);paired_s+=expected["paired"]["S"]
    assert passed==384 and refused==10
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss+resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    assert peak<1536*1024*1024
    files=[Path(__file__),HERE/"d78_block_geometry230.py",HERE/"D78_INDEPENDENT_INTEGRATION_REVIEW_229.json",HERE/"SOURCE-d78-188.json",*[root/p for p in ["shape.rs","layout.rs","range16.rs","accuracy_precision.rs","b3_features.rs"]],*[p for p in out.iterdir()if p.is_file()]]
    report={"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"status":"INDEPENDENT_NATIVE_D78_BLOCK_GEOMETRY_PARITY_PASS",
        "native_geometry_cases":passed,"native_invalid_calibrations_refused":refused,"logical_slots_compared":logical,"physical_slots_compared":physical,
        "natural_order_cases":natural_cases,"compact_feature_cases":compact_cases,"paired_s_cases":paired_s,"profiles":3,
        "host_requests":0,"wall_seconds":time.monotonic()-started,"combined_parent_child_peak_rss_upper_bound_bytes":peak,"proof_or_privacy_acceptance":False,
        "scope":"Exactnative188metadatafunctions forLowH24precision,rangefamilies/domains/lookupqueries/helpers/planeextent/claims/slotdegrees/B2groups/physicalordering/B3pieces/PCSgroupcounts/Mrows/functionals matchedindependentPython230.3registered profile axes x4baseclasses x8gate shifts x4softmaxwindows=384publicmetadata cases;10invalidprecisionclassesrefuse. PublicShape/profileparameter facade bypassesfulltrainedcalibration admission; no field/proof code ornativeverifier. Nativephysical minimum-fusion order sorts byMAXlogicalmember; runggrouporder isdifferent. Modelprovenance/blockprogram/private maps/fullschedule/rank/privacy remainopen.",
        "pins":{str(p.relative_to(HERE)):sha(p)for p in files}}
    with(HERE/"D78_BLOCK_GEOMETRY_NATIVE_PARITY_231.json").open("x")as f:json.dump(report,f,indent=2);f.write("\n")
    print(json.dumps({k:report[k]for k in ["status","native_geometry_cases","native_invalid_calibrations_refused","logical_slots_compared","physical_slots_compared","wall_seconds","combined_parent_child_peak_rss_upper_bound_bytes"]}))


SHAPE_FACADE=r'''
pub struct Shape{pub profile:&'static str,pub tokens:usize,pub width:usize,pub hidden:usize,pub q_heads:usize,pub kv_heads:usize,pub head_dim:usize,
 pub t_pad:usize,pub d_pad:usize,pub h_pad:usize,pub f_pad:usize,pub log_cols:usize,pub dd_cap:usize,pub norm_wrho:u32,pub wrho_s:u32,pub accuracy_gate_shift:u32,
 pub norm_tn:u32,pub sh_qkv:u32,pub sh_s:u32,pub sh_o:u32,pub sh_ao:u32,pub sh_g:u32,pub sh_h:u32,pub sh_z:u32}
impl Shape{
 pub fn accuracy_stack(&self)->super::accuracy_precision::Stack{super::accuracy_precision::Stack::LowH24}
 pub fn range16(&self)->bool{is_w16r3_profile(self.profile)}
 pub fn carries_pad_rule(&self)->bool{true}
}
'''

RUST=r'''
use private_block::{shape::Shape,accuracy_precision::{BaseShifts,Stack},layout::{self,Dom},range16,b3_features};
fn obj(entries:Vec<(&str,String)>)->String{format!("{{{}}}",entries.into_iter().map(|(k,v)|format!("{k:?}:{v}")).collect::<Vec<_>>().join(","))}
fn arr(entries:Vec<String>)->String{format!("[{}]",entries.join(","))}
fn j<T:std::fmt::Debug>(v:T)->String{format!("{v:?}")}
fn base_json(b:BaseShifts)->String{obj(vec![("norm_tn",j(b.norm_tn)),("qkv",j(b.qkv)),("score",j(b.score)),("pv",j(b.pv)),("ao",j(b.ao)),("gate",j(b.gate)),("up",j(b.up)),("product",j(b.product)),("down",j(b.down))])}
fn plan_json(members:&[usize],main:usize,ext:usize,degree:usize,terms:Option<usize>,kind:Option<layout::SlotKind>)->String{
 let mut pairs=vec![("members",j(members)),("main",j(main)),("ext",j(ext)),("degree",j(degree))];
 if let Some(v)=terms{pairs.push(("terms",j(v)));}if let Some(v)=kind{pairs.push(("kind",j(format!("{v:?}"))));}obj(pairs)
}
fn geometry(sh:&Shape)->String{
 let doms=[Dom::T,Dom::Ht,Dom::L,Dom::D,Dom::Q,Dom::Kv,Dom::S,Dom::F,Dom::Tab];let mut entries=Vec::new();
 let mut domains=Vec::new();let mut queries=Vec::new();let mut paired=Vec::new();let mut helpers=Vec::new();
 for dom in doms{let name=format!("{dom:?}");domains.push((name.clone(),obj(vec![("natural_log",j(sh.natural_log(dom))),("true_size",j(sh.true_size(dom))),
  ("log",j(sh.log(dom))),("size",j(sh.size(dom))),("storage_size",j(sh.storage_size(dom))),("rows",j(sh.rows_of(dom))),("pads",j(sh.pads(dom)))])));
  queries.push((name.clone(),j(sh.lookups_per_position(dom))));paired.push((name.clone(),j(sh.functional_helper_paired(dom))));helpers.push((name,j(sh.helpers(dom))));}
 let dyn_obj=|v:Vec<(String,String)>|format!("{{{}}}",v.into_iter().map(|(k,v)|format!("{k:?}:{v}")).collect::<Vec<_>>().join(","));
 entries.push(("domains",dyn_obj(domains)));entries.push(("queries",dyn_obj(queries)));entries.push(("paired",dyn_obj(paired)));entries.push(("helpers",dyn_obj(helpers)));
 entries.push(("windows",j(sh.windows())));
 let fam=sh.range_families();entries.push(("range_families",arr(fam.iter().map(|f|obj(vec![("name",j(f.label())),("width",j(f.width)),("entries",j(f.entries)),("sub",j(f.sub))])).collect())));
 entries.push(("range_subplanes",j(range16::sub_planes(&fam).len())));
 let parts=b3_features::pieces(sh);entries.push(("feature_pieces",arr(parts.as_ref().map(|p|p.iter().map(|p|obj(vec![("first_feature",j(p.first_feature)),("features",j(p.features)),("word_offset",j(p.word_offset)),("words",j(p.words)),("log",j(p.log)),("prefix",j(p.prefix)),("prefix_len",j(p.prefix_len))])).collect::<Vec<_>>()).unwrap_or_default())));
 let ad=sh.a_plane_doms();let hd=sh.h_plane_doms();entries.push(("a_plane_domains",j(ad.iter().map(|d|format!("{d:?}")).collect::<Vec<_>>())));entries.push(("h_plane_domains",j(hd.iter().map(|d|format!("{d:?}")).collect::<Vec<_>>())));
 let(a,h)=sh.claim_sites();entries.push(("a_sites",j(&a[..23])));entries.push(("h_sites",j(&h[..23])));
 let slots=sh.slots();let terms=sh.slot_terms();entries.push(("logical_slots",arr((0..23).map(|s|plan_json(&[s],slots[s].0,slots[s].1,slots[s].2,Some(terms[s]),Some(layout::SLOT_KINDS[s]))).collect())));
 let groups=layout::zero_batch_groups(sh);entries.push(("zero_groups",arr(groups.iter().map(|g|plan_json(&g.members,g.main,g.ext,g.degree,None,None)).collect())));
 let physical=layout::active_proof_plan(sh);entries.push(("physical_slots",arr(physical.iter().map(|p|plan_json(&p.members,p.main,p.ext,p.degree,Some(p.terms),Some(p.kind))).collect())));
 let natural=groups.len()==3&&groups[0].members==[14]&&groups[1].members==[15,17]&&groups[2].members==[21,22];entries.push(("natural_group_order",j(natural)));
 let ar:usize=ad.iter().map(|&d|sh.rows_of(d)).sum();let hr:usize=2*hd.iter().map(|&d|sh.rows_of(d)).sum::<usize>();let ac:usize=a.iter().sum();let hc:usize=h.iter().sum();
 entries.extend(vec![("a_data_rows",j(ar)),("h_data_rows",j(hr)),("a_rows",j(ar+2*ac+2)),("h_rows",j(hr+2*hc+2)),("a_prox",j(ar+2*ac)),("h_prox",j(hr+2*hc)),("a_groups",j(sh.a_groups())),("h_groups",j(sh.h_groups())),("mask_rows",j(sh.m_rows())),("functionals",j(sh.n_functionals()))]);obj(entries)
}
fn main(){
 use private_block::shape::{W16R3_RUNG_H24,W16R3_SHIELD_T128_H24,W16R3_8B_T128_H24};
 let base=BaseShifts{norm_tn:10,qkv:8,score:6,pv:9,ao:7,gate:8,up:0,product:14,down:6};
 let bases=[base,BaseShifts{score:5,ao:3,down:3,..base},BaseShifts{score:8,ao:8,down:8,..base},BaseShifts{norm_tn:9,qkv:2,pv:13,product:16,..base}];
 for(profile,tokens,width,hidden,qheads,kv,dh)in[(W16R3_RUNG_H24,32usize,384usize,768usize,16usize,8usize,64usize),(W16R3_SHIELD_T128_H24,128,3072,9216,32,8,128),(W16R3_8B_T128_H24,128,4096,14336,32,8,128)]{
  for b in bases{assert!(private_block::accuracy_precision::derive(Stack::LowH24,b).is_ok());for gate in 17..=24{for wrho in[9,16,17,24]{
   let sh=Shape{profile,tokens,width,hidden,q_heads:qheads,kv_heads:kv,head_dim:dh,t_pad:tokens.next_power_of_two(),d_pad:width.next_power_of_two(),h_pad:qheads.next_power_of_two(),f_pad:hidden.next_power_of_two(),log_cols:14,dd_cap:0,norm_wrho:31,wrho_s:wrho,accuracy_gate_shift:gate,
      norm_tn:b.norm_tn,sh_qkv:b.qkv,sh_s:b.score,sh_o:b.pv,sh_ao:b.ao,sh_g:b.gate,sh_h:b.product,sh_z:b.down};
   println!("{{\"valid\":true,\"profile\":{profile:?},\"base\":{},\"gate\":{gate},\"wrho\":{wrho},\"geometry\":{}}}",base_json(b),geometry(&sh));
  }}}
 }
 for b in[BaseShifts{norm_tn:8,..base},BaseShifts{qkv:0,..base},BaseShifts{qkv:1,..base},BaseShifts{score:4,..base},BaseShifts{pv:14,..base},BaseShifts{ao:2,..base},BaseShifts{gate:0,..base},BaseShifts{up:1,..base},BaseShifts{product:12,..base},BaseShifts{down:2,..base}]{
  assert!(private_block::accuracy_precision::derive(Stack::LowH24,b).is_err());println!("{{\"valid\":false,\"base\":{}}}",base_json(b));
 }
}
'''

if __name__=="__main__":main()
