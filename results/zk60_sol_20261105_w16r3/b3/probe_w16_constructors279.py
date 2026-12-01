#!/usr/bin/env python3
"""Original native W16 D/Q/KV/S/TAB constructors versus independent ports."""
import datetime
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import time

from prepare_capture_index146 import item
from probe_block_f_native272 import native_source as f_source, PAD as F_PAD, MODEL as F_MODEL, SUPPORT as F_SUPPORT, DRIVER as F_DRIVER
from d78_constructor_cases278 import constructor_case
from d78_expression_cases271 import public_inputs
from d78_block_polynomials264 import evaluate_family
from d78_capture_program159 import field
from d78_public_transcript186 import require

HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def declaration(text, marker):
    start = text.index(marker)
    return text[start:text.index(";", text.index("=", start)) + 1]


def native_source(root):
    arg, accuracy, layout, shape, ranges, pad, witness, act = [
        (root / name).read_text() for name in ("argument.rs", "argument_accuracy.rs", "layout.rs", "shape.rs",
                                             "range16.rs", "pad.rs", "witness.rs", "accuracy_act.rs")]
    code = f_source(root)
    require(code.count(F_DRIVER) == code.count(F_PAD) == code.count(F_MODEL) == code.count(F_SUPPORT) == 1,
            "native F adapter boundaries")
    code = code.replace(F_DRIVER, "").replace(F_SUPPORT, SUPPORT).replace(F_MODEL, MODEL)
    code = code.replace("pub norm_tn:u32,", "pub norm_cn_a:i64,pub norm_cn_m:i64,pub norm_tn:u32,", 1)
    code = code.replace("norm_tn:b.norm_tn,", "norm_cn_a:4000+b.norm_tn as i64,norm_cn_m:5000+b.qkv as i64,norm_tn:b.norm_tn,", 1)
    shape_methods = "\n".join(item(shape, "    pub(crate) fn " + name + "(")
                              for name in ("slots_per_kv_group", "head_slot", "slot_is_true_head"))
    code = code.replace("impl Shape{", "impl Shape{" + shape_methods, 1)
    layout_extra = "\n".join(declaration(layout, "pub(crate) const " + name + ":")
                            for name in ("U8_LEN", "MASK_SCORE", "ALL_DOMS"))
    layout_extra += "\nimpl Ids {" + item(layout, "    pub(crate) fn is_multiplicity(") + "}\n"
    code = code.replace("pub mod layout {\n", "pub mod layout {\n" + layout_extra, 1)
    range_extra = "\n".join(item(ranges, "pub(crate) fn " + name + "(")
                            for name in ("support", "full", "value", "table_column", "support_column"))
    code = code.replace("pub mod range16 {", "pub mod range16 {" + range_extra, 1)
    # Original pad rules, closed forms and Geom support now replace F272's
    # F-only pad adapter. No alternate support or padding rule is supplied.
    pad_code = "pub mod pad {use super::{layout::*,shape::Shape,witness::Geom};const LIMBS_ISQRT:usize=3;\n"
    for marker, derives in (("pub(crate) enum BitForm", "Clone,Debug,PartialEq,Eq"),
                            ("pub(crate) enum Rule", "Clone,Copy,Debug,PartialEq,Eq")):
        pad_code += "#[derive(" + derives + ")]\n" + item(pad, marker) + "\n"
    pad_code += item(pad, "impl BitForm") + "\n"
    for name in ("support_indicator", "closed_form_indicator", "indicator_table", "pad_zero_host",
                 "a_rule", "h_rule", "zero_rule_a_planes", "zero_rule_h_planes"):
        pad_code += item(pad, "pub(crate) fn " + name + "(") + "\n"
    pad_code += "}\n"
    geom = "pub mod witness {use super::{shape::Shape,layout::*};const LIMBS_ISQRT:usize=3;\n"
    geom += item(witness, "pub(super) struct Geom<'a>") + "\nimpl<'a> Geom<'a>{\n"
    geom_body = item(witness, "impl<'a> Geom<'a>")
    for name in ("new", "support", "slot"):
        geom += item(geom_body, "    pub(super) fn " + name + "(") + "\n"
    for name in ("dix", "qix", "kvix", "six", "fix", "htix", "lix"):
        geom += item(geom_body, "    fn " + name + "(") + "\n"
    geom += "}\n" + item(witness, "pub(super) fn half(") + "}\n"
    code = code.replace(F_PAD, pad_code + geom, 1)
    act_extra = item(act, "pub(crate) struct ActTable") + "\n" + item(act, "pub(crate) fn table(") + "\n"
    code = code.replace("pub mod accuracy_act {", "pub mod accuracy_act {" + act_extra, 1)
    extra = F_DRIVER[:F_DRIVER.index("pub fn render_f_case(")]
    for name in ("rope_tables_at", "causal_mask_at", "table_values_u8_at", "table_values_exp_at", "tab_group_is_declared"):
        marker = ("pub(super) fn " if name == "rope_tables_at" else "pub(crate) fn ") + name + "("
        extra += item(arg, marker) + "\n"
    changed = "\n".join(item(accuracy, "fn " + name + "(") for name in ("dzc_w16", "qzc_w16", "szc_w16", "tab_w16"))
    bridge = "pub(super) fn w16(slot:usize,ctx:&Ctx<'_>,pts:&Points,tr:&mut Transcript)->Result<SlotDef,String>{match slot{SC_DZC=>dzc_w16(ctx,pts,tr),SC_QZC|SC_KVZC=>qzc_w16(slot,ctx,pts,tr),SC_SZC=>szc_w16(ctx,pts,tr),SC_TAB=>tab_w16(ctx,tr),_=>Err(\"fixture member\".into())}}"
    code = code.replace("mod accuracy {use super::*;", "mod accuracy {use super::*;" + changed + bridge, 1)
    code = code.replace("pub mod argument {\n", "pub mod argument {\n" + extra + DRIVER, 1)
    code = code.replace("private_block::argument::render_f_case(&sh)", "private_block::argument::render_w16_case(&sh)")
    return code.replace('"f_case\\\":{}', '"w16_case\\\":{}')


SUPPORT = r'''
struct AttentionPublic{gamma_a:Vec<i16>,rope_cos:Vec<i64>,rope_sin:Vec<i64>,exp:Vec<i64>}
struct FeedForwardPublic{gamma_m:Vec<i16>}
struct Ctx<'a>{lay:&'a Layout<'a>,accuracy:Option<&'a super::accuracy_public::AccuracyPublic>,public:&'a AttentionPublic,ff:&'a FeedForwardPublic,alpha:Fp2,beta:Fp2,g_u8:Fp2,g_exp:Fp2,g_act:Fp2}
struct Transcript{inner:zkp_core::transcript::Transcript,draws:Vec<Fp2>,requests:Vec<usize>}
impl Transcript{fn challenge_fp2_vec(&mut self,n:usize)->Vec<Fp2>{let v=self.inner.challenge_fp2_vec(n);self.draws.extend_from_slice(&v);self.requests.push(n);v}}
'''

MODEL = r'''
pub mod accuracy_public {
 #[derive(Clone,Copy,Debug,PartialEq,Eq)]pub struct Geometry{pub width:usize,pub query_width:usize,pub kv_width:usize,pub hidden:usize}
 pub struct Folded{pub shift:u32}pub struct GroupFolds{pub product:Folded}
 pub struct AccuracyPublic{pub geometry:Geometry,pub ids:Vec<usize>,pub folds:GroupFolds,pub groups:Vec<usize>,pub tables:Vec<Vec<i64>>}
 impl AccuracyPublic{pub fn geometry(&self)->Geometry{self.geometry}pub fn group_ids(&self)->&[usize]{&self.ids}pub fn folds(&self)->&GroupFolds{&self.folds}pub fn groups(&self)->&[usize]{&self.groups}pub fn scaled_tables(&self)->&[Vec<i64>]{&self.tables}}
}
'''

DRIVER = r'''
pub fn render_w16_case(sh:&Shape)->String{
 let lay=Layout::metadata(sh);let(lt,lh,lf,ld,ldh,lkv)=(lg(sh.t_pad),lg(sh.h_pad),lg(sh.f_pad),lg(sh.d_pad),lg(sh.head_dim),lg(sh.kv_heads));
 let mut inner=zkp_core::transcript::Transcript::new(b"public-native-W16-279-points");
 let rq=inner.challenge_fp2_vec(lt);let mut pq=rq.clone();pq.extend(inner.challenge_fp2_vec(lh+ldh));
 let mut pk=rq.clone();pk.extend(inner.challenge_fp2_vec(lkv+ldh));let mut pv=rq;pv.extend(inner.challenge_fp2_vec(lkv+ldh));
 let pa=inner.challenge_fp2_vec(lt+ld);let pz=inner.challenge_fp2_vec(lt+ld);let po=inner.challenge_fp2_vec(lt+lh+ldh);
 let pht=inner.challenge_fp2_vec(lh+lt);let ps=inner.challenge_fp2_vec(lh+2*lt);let lam=inner.challenge_fp2();
 let points=format!("{{\"pa\":{},\"pz\":{},\"pq\":{},\"pk\":{},\"pv\":{},\"po\":{},\"pht\":{},\"ps\":{},\"lam\":{:?}}}",pair_array(&pa),pair_array(&pz),pair_array(&pq),pair_array(&pk),pair_array(&pv),pair_array(&po),pair_array(&pht),pair_array(&ps),fp2(lam));
 let pts=Points{p_a:pa,p_z:pz,pq,pk,pv,p_o:po,p_ht:pht,p_s:ps,lam_z:lam,..Points::default()};
 let data=super::accuracy_public::AccuracyPublic{geometry:super::accuracy_public::Geometry{width:sh.width,query_width:sh.q_width(),kv_width:sh.kv_heads*sh.head_dim,hidden:sh.hidden},ids:(0..sh.hidden).map(|i|i%2).collect(),folds:super::accuracy_public::GroupFolds{product:super::accuracy_public::Folded{shift:16}},groups:vec![0,1],tables:vec![vec![0;4096];2]};
 let public=AttentionPublic{gamma_a:vec![64;sh.d_pad],rope_cos:vec![127;sh.tokens*sh.head_dim/2],rope_sin:vec![7;sh.tokens*sh.head_dim/2],exp:vec![4096;256]};let ff=FeedForwardPublic{gamma_m:vec![63;sh.d_pad]};
 let(alpha,beta,gamma)=(Fp2::new(Fp::new(7),Fp::new(11)),Fp2::new(Fp::new(13),Fp::new(15)),Fp2::new(Fp::new(17),Fp::new(19)));
 let(g_exp,g_act)=(gamma.mul(Fp2::from_i64(129)),gamma.mul(Fp2::from_i64(134)));
 let ctx=Ctx{lay:&lay,accuracy:Some(&data),public:&public,ff:&ff,alpha,beta,g_u8:gamma.mul(Fp2::from_i64(133)),g_exp,g_act};
 let mut cases=Vec::new();
 for member in [SC_DZC,SC_QZC,SC_KVZC,SC_SZC,SC_TAB]{
  let seed=format!("public-native-W16-279-slot{member}");let mut tr=Transcript{inner:zkp_core::transcript::Transcript::new(seed.as_bytes()),draws:vec![],requests:vec![]};
  let def=accuracy::w16(member,&ctx,&pts,&mut tr).unwrap();let local=sh.slots()[member].0;
  assert_eq!(tr.inner.counter(),tr.draws.len()as u64);let mut tabs=Vec::new();let mut terminal=0;let mut claims=[0usize;4];
  for(at,tab)in def.tabs.iter().enumerate(){tabs.push(match tab{
   Tab::Eq{point,start}=>format!("{{\"kind\":\"eq\",\"local_main\":{local},\"point\":{},\"start\":{start}}}",pair_array(point)),
   Tab::Pub(values)=>format!("{{\"kind\":\"public\",\"local_main\":{local},\"len\":{}}}",values.len()),
   Tab::Priv(p)=>{let cm=p.cm as usize;let mut bytes=Vec::new();let part=D78CapturePart{table:at,part:0,terminal,claim:claims[cm],descriptor:p,weight:Fp2::ONE};d78_private(&mut bytes,&part,local);terminal+=1;claims[cm]+=1;String::from_utf8(bytes).unwrap()},_=>unreachable!()});}
  let case=(if sh.width==384{0}else if sh.width==3072{1}else{2})*100+member;
  let values:Vec<[u64;2]>=(0..16).map(|trial|fp2((def.poly)(&vector(case as u64,trial,def.tabs.len())))).collect();
  let hosts=def.hosted.iter().map(|&(h,c)|format!("[{h},{:?}]",fp2(c))).collect::<Vec<_>>().join(",");
  cases.push(format!("{{\"member\":{member},\"draws\":{},\"requests\":{:?},\"counter_delta\":{},\"points\":{points},\"alpha\":{:?},\"beta\":{:?},\"gamma\":{:?},\"g_exp\":{:?},\"g_act\":{:?},\"norm\":{{\"cn_a\":{},\"cn_m\":{},\"ceps\":1}},\"tables\":[{}],\"hosted\":[{hosts}],\"values\":{:?},\"vector_case\":{case}}}",pair_array(&tr.draws),tr.requests,tr.inner.counter(),fp2(alpha),fp2(beta),fp2(gamma),fp2(g_exp),fp2(g_act),sh.norm_cn_a,sh.norm_cn_m,tabs.join(","),values));
 }
 format!("[{}]",cases.join(","))
}
'''


def main():
    started = time.monotonic()
    out = HERE / "d78-w16-constructors279"
    out.mkdir()
    root = HERE / "source-d78-188/hashline/src/private_block"
    source = out / "fixture.rs"
    source.write_text(native_source(root))
    previous = json.loads((HERE / "D78_BLOCK_F_NATIVE_PARITY_272.json").read_text())
    core = next(Path(p) for p in previous["pins"] if p.endswith(".rlib"))
    require(sha(core) == previous["pins"][str(core)], "pinned native core")
    build = subprocess.run(["rustc", "--edition=2021", "-O", "-C", "codegen-units=1", "-C", "lto=fat",
        "--extern", "zkp_core=" + str(core), "-L", "dependency=" + str(core.parent), str(source),
        "-o", str(out / "fixture")], capture_output=True, text=True, timeout=45)
    (out / "build.log").write_text(build.stdout + build.stderr)
    require(build.returncode == 0, build.stderr[-7000:])
    run = subprocess.run([str(out / "fixture")], capture_output=True, text=True, timeout=45)
    (out / "fixture.jsonl").write_text(run.stdout)
    (out / "native.log").write_text(run.stderr)
    require(run.returncode == 0, run.stderr[-3000:])
    require(sha(core) == previous["pins"][str(core)], "cached core changed")
    shapes = constructors = comparisons = 0
    for line in run.stdout.splitlines():
        case = json.loads(line)
        if not case["valid"]:
            continue
        require(len(case["w16_case"]) == 5, "native W16 constructor census")
        for native in case["w16_case"]:
            g, index, draws, points, recipe = constructor_case(case, native)
            require(len(recipe) == len(native["tables"]), "native W16 constructor table count")
            for trial, expected in enumerate(native["values"]):
                values = public_inputs(native["vector_case"], trial, len(recipe))
                value = evaluate_family(g, index, points, draws, native["member"], recipe, values, native["norm"])
                require(value == field(expected), f"native W16 polynomial mismatch: {case['profile']} member{native['member']} gate{case['gate']} wrho{case['wrho']} trial{trial}")
                comparisons += 1
            constructors += 1
        shapes += 1
    require(shapes == 384 and constructors == 1920, "W16 constructor coverage")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss + resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    require(peak < 1536 * 1024**2, "native W16 resource bound")
    files = [Path(__file__), HERE / "d78_constructor_cases278.py", HERE / "d78_block_polynomials264.py",
        HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_277.json", HERE / "SOURCE-d78-188.json", core,
        *[root / name for name in ("argument.rs", "argument_accuracy.rs", "layout.rs", "shape.rs", "pad.rs",
            "witness.rs", "accuracy_act.rs", "accuracy_layout.rs", "range16.rs")],
        *[p for p in out.iterdir() if p.is_file()],
        *[p for p in (HERE / "d78-w16-initial279-1").iterdir() if p.is_file()],
        *[p for p in (HERE / "d78-w16-initial279-2").iterdir() if p.is_file()]]
    report = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "NATIVE_W16_D_Q_KV_S_TABLE_CONSTRUCTOR_POLYNOMIAL_PARITY_PASS", "metadata_axes": shapes,
        "native_constructors": constructors, "arbitrary_field_input_comparisons": comparisons,
        "host_requests": 0, "wall_seconds": time.monotonic() - started,
        "combined_parent_child_peak_rss_upper_bound_bytes": peak, "proof_or_privacy_acceptance": False,
        "scope": "Original frozen188 dzc_w16,qzc_w16(Q/KV),szc_w16,tab_w16 constructors and closures execute with original B,lookup/helpers,pad rules/indicator/Geom support,RoPE/causal/ACT/range public-column constructors and native core field/transcript primitives. Public Shape/Layout/AccuracyPublic/attention/FF inputs are facades; gamma/RoPE/EXP/scaled ACT words are public synthetic inputs without model admission. Prerequisite points and tested draws are native; other logical draws are placeholders. No trained model provenance,complete logical define/FS,serialized generic proof,rank/privacy or project acceptance.",
        "pins": {str(p.relative_to(HERE) if p.is_relative_to(HERE) else p): sha(p) for p in files}}
    with (HERE / "D78_W16_CONSTRUCTOR_NATIVE_PARITY_279.json").open("x") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ("status", "metadata_axes", "native_constructors",
        "arbitrary_field_input_comparisons", "wall_seconds", "combined_parent_child_peak_rss_upper_bound_bytes")}))


if __name__ == "__main__":
    main()
