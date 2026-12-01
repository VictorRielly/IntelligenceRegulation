#!/usr/bin/env python3
"""Exact native B/Priv metadata versus independent block private derivation.

The structural driver omits model tables and polynomial closures. Its vectors
are public test inputs, not transcript or full native define qualifications.
"""
import datetime
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import time

from prepare_capture_index146 import item
from probe_block_index240 import source_code as index_source
from probe_block_native231 import RUST as GEOMETRY_RUST
from d78_block_descriptors243 import derive_descriptors
from d78_token_descriptors227 import exact_equal

HERE=Path(__file__).resolve().parent


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def native_source(root):
    arg=(root/"argument.rs").read_text();layout=(root/"layout.rs").read_text()
    capture=(root/"run_capture.rs").read_text();b3=(root/"b3_features.rs").read_text()
    ending=GEOMETRY_RUST.replace('"geometry\\\":{}','"index\\\":{}').replace("base_json(b),geometry(&sh)","base_json(b),private_block::render_index(&sh)")
    code=index_source(root);assert code.endswith(ending);code=code[:-len(ending)]
    code=code.replace("#![allow(dead_code,unused_imports)]","#![allow(dead_code,unused_imports)]\nextern crate zkp_core;pub mod field{pub use zkp_core::field::*;}",1)
    code=code.replace("h_sites:[usize;MAX_SLOTS]}","h_sites:[usize;MAX_SLOTS],a_mask_base:usize,h_mask_base:usize,a_prefix:Vec<usize>,h_prefix:Vec<usize>,io_mask_row:[usize;2]}",1)
    start=layout.index("        let ns = sh.n_slots();",layout.index("        let a_doms = sh.a_plane_doms();"))
    end=layout.index("        let a_mask_base",start)
    allocation=layout[start:end]+"let a_mask_base=a_data_rows;let h_mask_base=h_data_rows;let data=(sh.t_pad*sh.d_pad)>>sh.log_cols;let io_mask_row=[data+2,data];\n"
    old="Self{sh,ids,hids,a_off,h_off,a_data_rows,h_data_rows,physical_plan,a_sites,h_sites}"
    assert old in code
    code=code.replace(old,allocation+"Self{sh,ids,hids,a_off,h_off,a_data_rows,h_data_rows,physical_plan,a_sites,h_sites,a_mask_base,h_mask_base,a_prefix,h_prefix,io_mask_row}",1)
    extra="impl<'a> Layout<'a>{\n"
    for name in ("a_site","h_site","io_mask_row"):
        extra+=item(layout,"    pub(crate) fn "+name+"(")+"\n"
    extra+="}\n"
    code=code.replace("pub mod layout {\n","pub mod layout {\n"+extra,1)
    code=code.replace("pub mod b3_features {","pub mod b3_features {use crate::field::Fp2;"+item(b3,"impl FeaturePiece"),1)
    a="use super::layout::*;use super::shape::Shape;use crate::field::Fp2;use std::io::Write;\n"
    for marker,derive in (("pub(crate) enum Cm","Clone,Copy,Debug,PartialEq,Eq"),("pub(crate) enum Coord","Clone,Debug"),
        ("pub(crate) struct Priv","Clone"),("pub(crate) struct PrivateFanout","Clone")):
        a+="#[derive("+derive+")]\n"+item(arg,marker)+"\n"
    a+=item(arg,"impl Priv")+"\n"+item(arg,"pub(crate) enum Tab")+"\n"+item(arg,"struct B<'a>")+"\n"
    a+=item(arg,"fn rho(")+"\n"+item(arg,"fn fixed(")+"\n"+item(arg,"fn lg(")+"\n"+item(arg,"fn claim_point(")+"\n"
    a+="impl<'a> B<'a>{\n";body=item(arg,"impl<'a> B<'a>")
    for name in ("new","for_f_piece","push","eq","a_slice","a_log","a_at","a","a_range","h","endpoint"):
        a+=item(body,"    fn "+name+"(")+"\n"
    a+="}\n"+item(arg,"pub(super) struct D78CapturePart<'a>")+"\n"
    a+=item(capture,"fn d78_coordinates(")+"\n"+item(capture,"fn d78_private(")+"\n"
    a=a.replace("&'a Layout","&'a Layout<'a>")
    a+=DRIVER
    # Keep the root pcs adapter from240; add the argument module within its
    # original parent, without changing any frozen source file.
    needle="}\nmod pcs {";assert needle in code
    code=code.replace(needle,"pub mod argument {\n"+a+"\n}\n"+needle,1)
    ending=ending.replace('"index\\\":{}','"private_case\\\":{}').replace("private_block::render_index(&sh)","private_block::argument::render_case(&sh)")
    return code+ending


DRIVER=r'''
fn fp2(v:Fp2)->[u64;2]{[v.c0.0,v.c1.0]}
fn pair_array(v:&[Fp2])->String{format!("{:?}",v.iter().map(|&x|fp2(x)).collect::<Vec<_>>())}
fn structural_counts(sh:&Shape)->Vec<usize>{
 let(lt,lh,ldh,ld,lf,lkv)=(lg(sh.t_pad),lg(sh.h_pad),lg(sh.head_dim),lg(sh.d_pad),lg(sh.f_pad),lg(sh.kv_heads));
 let mut n=vec![0;23];n[0]=lt;n[1]=lt;n[2]=sh.log(Dom::T)+6+usize::from(sh.pads(Dom::T))+2+usize::from(sh.pads(Dom::T));
 n[3]=sh.log(Dom::L)+2*usize::from(sh.pads(Dom::L));n[4]=sh.log(Dom::Ht)+1;
 n[5]=lt+lg(sh.q_pad());n[6]=lkv+ldh;n[7]=lkv+ldh;n[8]=lh+2*lt;n[9]=lh+lt+ldh;n[10]=lt+ld;
 n[11]=lt+lf;n[12]=lf;n[13]=lt+ld;
 n[14]=6+sh.helpers(Dom::D)+usize::from(sh.pads(Dom::D))+2+usize::from(sh.pads(Dom::D))+sh.log(Dom::D);
 for(s,dom)in[(15,Dom::Q),(16,Dom::Kv)]{n[s]=1+sh.helpers(dom)+usize::from(sh.pads(dom))+2+usize::from(sh.pads(dom))+sh.log(dom);}
 let pad=usize::from(sh.pads(Dom::S)||sh.pads(Dom::Ht));n[17]=sh.log(Dom::S)+3+sh.helpers(Dom::S)+usize::from(!sh.functional_helper_paired(Dom::S))+pad+2+pad;
 let head=if sh.functional_helper_paired(Dom::F){1}else{2};
 n[18]=if let Some(parts)=super::b3_features::pieces(sh){2+parts.iter().map(|p|head+sh.helpers(Dom::F)+p.log).sum::<usize>()}
  else{head+sh.helpers(Dom::F)+usize::from(sh.pads(Dom::F))+2+usize::from(sh.pads(Dom::F))+sh.log(Dom::F)};
 n[19]=sh.log(Dom::Tab)+3+super::range16::sub_planes(&sh.range_families()).len()+2;n[20]=0;n[21]=sh.log(Dom::D);n[22]=sh.log(Dom::D);n
}
fn helpers(b:&mut B<'_>,dom:Dom){let sh=b.lay.shape();let h=b.lay.hids();for j in 0..sh.helpers(dom){b.h(h.helper(dom,j)).unwrap();}
 if dom==Dom::S&&!sh.functional_helper_paired(dom){b.h(h.sexp()).unwrap();}if dom==Dom::F&&!sh.functional_helper_paired(dom){b.h(h.fact()).unwrap();}}
fn domain(b:&mut B<'_>,dom:Dom){let r=b.lay.ids().domain_range(dom).unwrap();b.a_range(r.start,r.end-1).unwrap();}
fn logical<'a>(lay:&'a Layout<'a>,draws:&[Vec<Fp2>])->Vec<Vec<(Priv,usize)>>{
 let sh=lay.shape();let ids=lay.ids();let hids=lay.hids();let(lt,lh,ldh,ld,lf,lkv)=(lg(sh.t_pad),lg(sh.h_pad),lg(sh.head_dim),lg(sh.d_pad),lg(sh.f_pad),lg(sh.kv_heads));
 let mut out=Vec::new();let mut rq=Vec::new();let mut rtf=Vec::new();
 for slot in 0..23{let mut b=B::new(lay,slot);let v=&draws[slot];let main=sh.slots()[slot].0;
  if slot==18{if let Some(pieces)=super::b3_features::pieces(sh){let mut own=Vec::new();
   for(index,piece)in pieces.iter().copied().enumerate(){let mut bp=B::for_f_piece(lay,index,piece);domain(&mut bp,Dom::F);helpers(&mut bp,Dom::F);
    for t in bp.tabs{if let Tab::Priv(p)=t{own.push((p,piece.log));}}}
   out.push(own);continue;}}
  match slot{
   0=>{b.a(ids.at(A_X)).unwrap();},1=>{b.a(ids.at(A_X1)).unwrap();},
   2=>{b.a(ids.at(A_D)).unwrap();b.a(ids.at(A_DSQ)).unwrap();for k in 0..N_LIMBS{b.a_slice(lay.a_off[ids.at(A_LIMB)]+k*sh.t_pad,lt,rho(0..lt),0).unwrap();}
    b.a(ids.at(A_DM)).unwrap();b.a(ids.at(A_DSQM)).unwrap();for k in 0..N_LIMBS{b.a_slice(lay.a_off[ids.at(A_LIMBM)]+k*sh.t_pad,lt,rho(0..lt),0).unwrap();}},
   3=>{domain(&mut b,Dom::L);helpers(&mut b,Dom::L);},4=>{b.a(ids.at(A_E)).unwrap();b.a(ids.at(A_ZSEL)).unwrap();},
   5|6|7|10=>{if slot==5||slot==10{rq=v[..lt].to_vec();}let inner=if slot==10{lg(sh.q_pad())}else{ld};let plane=if slot==10{A_O8}else{A_Y};
    let mut coords=fixed(&rq);coords.extend(rho(0..inner));b.a_at(ids.at(plane),coords,0).unwrap();},
   8=>{let rh=&v[..lh];let rt=&v[lh..lh+lt];let rj=&v[lh+lt..];let rhj=&rh[lkv..];
    let mut cq=fixed(rt);cq.extend(rho(0..lkv));cq.extend(fixed(rhj));cq.extend(rho(lkv..lkv+ldh));b.a_at(ids.at(A_QR8),cq,0).unwrap();
    let mut ck=fixed(rj);ck.extend(rho(0..lkv));ck.extend(rho(lkv..lkv+ldh));b.a_at(ids.at(A_KR8),ck,1).unwrap();},
   9=>{let rh=&v[..lh];let rt=&v[lh..lh+lt];let ri=&v[lh+lt..];let mut cp=rho(0..lkv);cp.extend(fixed(&rh[lkv..]));cp.extend(fixed(rt));cp.extend(rho(lkv..lkv+lt));b.a_at(ids.at(A_P),cp,0).unwrap();
    let mut cv=rho(lkv..lkv+lt);cv.extend(rho(0..lkv));cv.extend(fixed(ri));b.a_at(ids.at(A_V8),cv,1).unwrap();},
   11|12|13=>{if slot==11{rtf=v[..lt].to_vec();}let row=if slot==13{&v[..lt]}else{rtf.as_slice()};let mut coords=fixed(row);coords.extend(rho(0..if slot==13{lf}else{ld}));
    b.a_at(ids.at(if slot==13{A_H16}else{A_YM}),coords,0).unwrap();},
   14=>{domain(&mut b,Dom::D);b.a_slice(lay.a_off[ids.at(A_D)],lt,rho(0..lt),0).unwrap();b.a_slice(lay.a_off[ids.at(A_DM)],lt,rho(0..lt),0).unwrap();helpers(&mut b,Dom::D);},
   15|16=>{let dom=if slot==15{Dom::Q}else{Dom::Kv};domain(&mut b,dom);let n=sh.log(dom);let mut cf=rho(0..n);cf[n-lg(sh.head_dim)]=Coord::Flip(n-lg(sh.head_dim));
    b.a_at(ids.at(if slot==15{A_Q8}else{A_K8}),cf,0).unwrap();helpers(&mut b,dom);},
   17=>{domain(&mut b,Dom::S);let n=sh.log(Dom::Ht);b.a_slice(lay.a_off[ids.at(A_MX)],n,rho(0..n),0).unwrap();b.a_slice(lay.a_off[ids.at(A_SUM)],n,rho(0..n),0).unwrap();helpers(&mut b,Dom::S);},
   18=>{domain(&mut b,Dom::F);helpers(&mut b,Dom::F);},
   19=>{let th=hids.table_helpers();for(old,hp)in[A_MU8,A_MEXP,A_MACT].into_iter().zip(th){b.a(ids.at(old)).unwrap();b.h(hp).unwrap();}
    for((_,_,plane),hp)in ids.accuracy().unwrap().range_planes().into_iter().zip(hids.range_helpers()){b.a(plane).unwrap();b.h(hp).unwrap();}},
   20=>{b.h(hids.u()).unwrap();},21|22=>{b.a(ids.at(if slot==21{A_X}else{A_X2})).unwrap();b.endpoint(if slot==21{Cm::In}else{Cm::Out});},_=>unreachable!()
  }
  out.push(b.tabs.into_iter().filter_map(|t|if let Tab::Priv(p)=t{Some((p,main))}else{None}).collect());
 }out
}
pub fn render_case(sh:&Shape)->String{
 let lay=Layout::metadata(sh);let counts=structural_counts(sh);let draws:Vec<Vec<Fp2>>=(0..23).map(|s|(0..counts[s]).map(|j|
  Fp2{c0:crate::field::Fp::new(((s+1)*1000+j+2)as u64),c1:crate::field::Fp::new(((s+1)*2000+j+3)as u64)}).collect()).collect();
 let defs=logical(&lay,&draws);let plans=active_proof_plan(sh);let mut role_counts=[0usize;4];let mut args=Vec::new();let mut expected=Vec::new();
 for(at,plan)in plans.iter().enumerate(){let rho:Vec<Fp2>=(0..plan.main+plan.ext).map(|j|Fp2{c0:crate::field::Fp::new((at*100+j+2)as u64),c1:crate::field::Fp::new((at*200+j+3)as u64)}).collect();
  let all=plan.members.iter().flat_map(|&s|draws[s].iter().copied()).collect::<Vec<_>>();
  let families=plan.members.iter().map(|&s|format!("{{\"logical_slot\":{s},\"definition_challenges\":{}}}",pair_array(&draws[s]))).collect::<Vec<_>>().join(",");
  args.push(format!("{{\"slot\":{at},\"members\":{:?},\"main\":{},\"extension\":{},\"degree\":{},\"definition_challenges\":{},\"families\":[{families}],\"rho\":{}}}",plan.members,plan.main,plan.ext,plan.degree,pair_array(&all),pair_array(&rho)));
  let mut tables=Vec::new();let mut terminal=0;
  for &member in &plan.members{for(p,local)in &defs[member]{let mut parts=Vec::new();for(part,descriptor)in p.parts().iter().enumerate(){let cm=descriptor.cm as usize;let mut out=Vec::new();
    let item=D78CapturePart{table:0,part,terminal,claim:role_counts[cm],descriptor,weight:Fp2::ONE};d78_private(&mut out,&item,*local);role_counts[cm]+=1;terminal+=1;parts.push(String::from_utf8(out).unwrap());}
    if let Some(f)=&p.fanout{let mut coords=Vec::new();d78_coordinates(&mut coords,&p.coords);let prefixes=f.prefixes.iter().map(|p|format!("{{\"prefix\":{},\"prefix_len\":{}}}",p.prefix,p.prefix_len)).collect::<Vec<_>>().join(",");
      tables.push(format!("{{\"kind\":\"private_fanout\",\"local_main\":{local},\"feature_start\":{},\"feature_log\":{},\"coordinates\":{},\"weights\":{},\"prefixes\":[{prefixes}],\"parts\":[{}]}}",f.feature_start,f.feature_log,String::from_utf8(coords).unwrap(),pair_array(&p.part_weights(&rho[..plan.main])),parts.join(",")));
    }else{tables.push(parts.remove(0));}
  }}assert_eq!(terminal,plan.terms);expected.push(format!("[{}]",tables.join(",")));
 }
 format!("{{\"arguments\":[{}],\"private\":[{}]}}",args.join(","),expected.join(","))
}
'''


def main():
    started=time.monotonic();out=HERE/"d78-block-private-native245";out.mkdir()
    root=HERE/"source-d78-188/hashline/src/private_block";source=out/"fixture.rs";source.write_text(native_source(root))
    artifacts={}
    for line in (HERE/"logs/d78-build-190.log").read_text().splitlines():
        try:r=json.loads(line)
        except json.JSONDecodeError:continue
        name=r.get("target",{}).get("name")
        if r.get("reason")=="compiler-artifact"and name=="zkp_core":artifacts[name]=next(Path(p)for p in r["filenames"]if p.endswith(".rlib"))
    assert set(artifacts)=={"zkp_core"};before={k:sha(p)for k,p in artifacts.items()}
    core=artifacts["zkp_core"]
    build=subprocess.run(["rustc","--edition=2021","-O","-C","codegen-units=1","-C","lto=fat","--extern","zkp_core="+str(core),
        "-L","dependency="+str(core.parent),str(source),"-o",str(out/"fixture")],capture_output=True,text=True,timeout=45)
    (out/"build.log").write_text(build.stdout+build.stderr);assert build.returncode==0,build.stderr[-7000:]
    run=subprocess.run([str(out/"fixture")],capture_output=True,text=True,timeout=30)
    (out/"fixture.jsonl").write_text(run.stdout);(out/"native.log").write_text(run.stderr);assert run.returncode==0,run.stderr[-3000:]
    assert before=={k:sha(p)for k,p in artifacts.items()}
    passed=descriptors=fanouts=compact_parts=0
    for line in run.stdout.splitlines():
        case=json.loads(line)
        if not case["valid"]:continue
        fixture=case["private_case"]
        _,_,expected,_=derive_descriptors(case["profile"],base=case["base"],gate_shift=case["gate"],wrho_s=case["wrho"],arguments=fixture["arguments"])
        assert exact_equal(fixture["private"],expected),(case["profile"],case["base"],case["gate"],case["wrho"],"private maps")
        passed+=1
        for tables in expected:
            for t in tables:
                descriptors+=len(t["parts"])if t["kind"]=="private_fanout"else 1
                if t["kind"]=="private_fanout":fanouts+=1;compact_parts+=len(t["parts"])
    assert passed==384 and fanouts==128 and compact_parts==384
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss+resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    assert peak<1536*1024*1024
    files=[Path(__file__),HERE/"d78_block_descriptors243.py",HERE/"probe_block_index240.py",HERE/"D78_BLOCK_PRIVATE_FALSIFIERS_244.json",
        HERE/"D78_INDEPENDENT_INTEGRATION_REVIEW_242.json",HERE/"SOURCE-d78-188.json",*artifacts.values(),
        *[root/p for p in ("argument.rs","argument_accuracy.rs","layout.rs","shape.rs","b3_features.rs","run_capture.rs")],
        *[p for p in out.iterdir()if p.is_file()]]
    report={"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"status":"NATIVE_BUILDER_D78_PRIVATE_DESCRIPTOR_PARITY_PASS",
        "native_builder_cases":passed,"profiles":3,"private_descriptors_compared":descriptors,"compact_fanout_tables":fanouts,
        "restricted_fanout_parts":compact_parts,"host_requests":0,"wall_seconds":time.monotonic()-started,
        "combined_parent_child_peak_rss_upper_bound_bytes":peak,"proof_or_privacy_acceptance":False,
        "scope":"384 public structural cases exercise exact native188 B and Priv methods, native logical site-row functions, source FeaturePiece prefix weights/restricted points and exact capture descriptor renderer against independent243.128 compact cases include one down virtual factor each and three restricted terminals, plus shifted F piece coordinates and separate logical mask sites. Driver manually reproduces the private call schedule and supplies deterministic public vectors; it does not execute native define closures, FS or model/public-table folds. Structural count inputs are hand-written, so generic native definition draw-count qualification is not inferred;40 actual native draw vectors are separately matched by244. Public Shape/Layout facades bypass full calibration/model admission. No polynomial/full-proof/rank/privacy/trained8B acceptance.",
        "pins":{str(p.relative_to(HERE)if p.is_relative_to(HERE)else p):sha(p)for p in files}}
    with(HERE/"D78_BLOCK_PRIVATE_NATIVE_PARITY_245.json").open("x")as f:json.dump(report,f,indent=2);f.write("\n")
    print(json.dumps({k:report[k]for k in ("status","native_builder_cases","private_descriptors_compared","compact_fanout_tables","wall_seconds","combined_parent_child_peak_rss_upper_bound_bytes")}))


if __name__=="__main__":main()
