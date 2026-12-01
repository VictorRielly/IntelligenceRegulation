#!/usr/bin/env python3
"""Execute frozen native F constructors/closures, including compact pieces."""
import datetime
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import time

from prepare_capture_index146 import item
from probe_block_private_native245 import native_source as private_source, DRIVER as OLD_DRIVER
from probe_block_native231 import RUST as GEOMETRY_RUST
from d78_expression_cases271 import f_case, public_inputs
from d78_block_polynomials264 import evaluate_family
from d78_capture_program159 import field
from d78_public_transcript186 import require

HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def native_source(root):
    arg = (root / "argument.rs").read_text()
    accuracy = (root / "argument_accuracy.rs").read_text()
    layout = (root / "layout.rs").read_text()
    ranges = (root / "range16.rs").read_text()
    shape = (root / "shape.rs").read_text()
    act = (root / "accuracy_act.rs").read_text()
    ending = GEOMETRY_RUST.replace('"geometry\\\":{}', '"private_case\\\":{}').replace(
        "base_json(b),geometry(&sh)", "base_json(b),private_block::argument::render_case(&sh)")
    code = private_source(root)
    require(code.endswith(ending) and code.count(OLD_DRIVER) == 1, "native245 adapter boundaries")
    code = code[:-len(ending)].replace(OLD_DRIVER, "")
    code = code.replace("pub struct Shape{", "#[derive(Clone)]\npub struct Shape{", 1)
    code = code.replace("impl Shape{", "impl Shape{" + item(shape, "    pub(crate) fn q_width("), 1)
    # All range query allocation/tag arithmetic is the actual native code.
    code = code.replace("pub mod range16 {", "pub mod range16 {use crate::field::{Fp,Fp2};const TAG_U8:u64=133;const TAG_RANGE0:u64=200;const TAG_SCORE255:u64=225;" +
        "\n".join(item(ranges, "pub(crate) fn " + name + "(") for name in ("tag_value", "g_range", "g_of")), 1)
    layout_extra = "impl<'a> Layout<'a>{pub fn lookups(&self,dom:Dom)->Vec<Lk>{self.ids().accuracy().unwrap().lookups(dom,&self.sh.accuracy_precision().unwrap(),self.sh.accuracy_gate_shift,self.sh.wrho_s).unwrap()}}\n"
    code = code.replace("pub mod layout {\n", "pub mod layout {\n" + layout_extra, 1)
    extra = "use crate::field::Fp;use zkp_core::sumcheck;\n" + SUPPORT
    start = arg.index("pub(crate) type Poly")
    extra += arg[start:arg.index(";", start) + 1] + "\n"
    extra += "type GroupPoly=std::sync::Arc<dyn Fn(usize,&[Fp2])->Fp2+Send+Sync>;\n#[derive(Clone)]\n"
    extra += item(arg, "pub(super) struct LiftedGroup") + "\n" + item(arg, "pub(crate) struct SlotDef") + "\n"
    extra += item(arg, "fn compose_lifted_f(") + "\n#[derive(Default)]\n" + item(arg, "pub(crate) struct Points") + "\n"
    extra += "impl<'a> B<'a>{\n"
    body = item(arg, "impl<'a> B<'a>")
    for name in ("public", "tab", "supp", "finish"):
        extra += item(body, "    fn " + name + "(") + "\n"
    extra += "}\n"
    for marker in ("fn tile_rep(", "fn k(", "fn nonzero(", "fn limbs16(", "fn lk_tables(",
                   "fn helper_sum(", "fn helper_sum_functional("):
        # tile_rep is public(crate), so use its actual declaration marker.
        if marker == "fn tile_rep(":
            marker = "pub(crate) fn tile_rep("
        extra += item(arg, marker) + "\n"
    extra += "#[derive(Clone)]\n" + item(arg, "struct LkT") + "\n"
    extra += item(arg, "struct PadTerm") + "\n" + item(arg, "impl PadTerm") + "\n"
    start = arg.index("struct Gate")
    extra += "#[derive(Clone,Copy)]\n" + arg[start:arg.index(";", start) + 1] + "\n" + item(arg, "impl Gate") + "\n"
    extra += "mod accuracy {use super::*;use crate::private_block::accuracy_layout::{AccuracyIds,Limbs as L};\n"
    for name in ("role", "fzc_w16", "fzc_w16_compact"):
        extra += item(accuracy, "fn " + name + "(") + "\n"
    extra += "pub(super) fn define(ctx:&Ctx<'_>,pts:&Points,tr:&mut Transcript)->Result<SlotDef,String>{fzc_w16(ctx,pts,tr)}}\n"
    extra += DRIVER
    code = code.replace("pub mod argument {\n", "pub mod argument {\n" + extra, 1)
    modules = MODEL + "\npub mod accuracy_act {use super::{shape::Shape,layout::Dom,accuracy_public::{AccuracyPublic,Geometry}};use crate::field::Fp2;" + item(act, "pub(crate) fn group_column(") + "}\n"
    # The F-only pad adapter is stated explicitly in the report. Compact F
    # never calls it; the native compact constructor has no padded F cube.
    modules += PAD
    needle = "}\nmod pcs {"
    require(code.count(needle) == 1, "root module adapter boundary")
    code = code.replace(needle, modules + needle, 1)
    ending = ending.replace('"private_case\\\":{}', '"f_case\\\":{}').replace(
        "private_block::argument::render_case(&sh)", "private_block::argument::render_f_case(&sh)")
    return code + ending


SUPPORT = r'''
struct Ctx<'a>{lay:&'a Layout<'a>,accuracy:Option<&'a super::accuracy_public::AccuracyPublic>,alpha:Fp2,beta:Fp2,g_u8:Fp2,g_act:Fp2}
struct Transcript{inner:zkp_core::transcript::Transcript,draws:Vec<Fp2>,requests:Vec<usize>}
impl Transcript{fn challenge_fp2_vec(&mut self,n:usize)->Vec<Fp2>{let v=self.inner.challenge_fp2_vec(n);self.draws.extend_from_slice(&v);self.requests.push(n);v}}
'''

MODEL = r'''
pub mod accuracy_public {
 #[derive(Clone,Copy,Debug,PartialEq,Eq)]pub struct Geometry{pub width:usize,pub query_width:usize,pub kv_width:usize,pub hidden:usize}
 pub struct Folded{pub shift:u32}pub struct GroupFolds{pub product:Folded}
 pub struct AccuracyPublic{pub geometry:Geometry,pub ids:Vec<usize>,pub folds:GroupFolds}
 impl AccuracyPublic{pub fn geometry(&self)->Geometry{self.geometry}pub fn group_ids(&self)->&[usize]{&self.ids}pub fn folds(&self)->&GroupFolds{&self.folds}}
}
'''

PAD = r'''
pub mod pad {use super::{shape::Shape,layout::{Dom,Ids}};
 pub fn zero_rule_a_planes(sh:&Shape,ids:&Ids,dom:Dom)->Vec<usize>{assert_eq!(dom,Dom::F);if !sh.pads(dom)||super::b3_features::pieces(sh).is_some(){return vec![];}let r=ids.domain_range(dom).unwrap();r.collect()}
 pub fn indicator_table(sh:&Shape,dom:Dom)->Vec<i64>{assert_eq!(dom,Dom::F);(0..sh.size(dom)).map(|i|i64::from(i%sh.f_pad<sh.hidden&&i/sh.f_pad<sh.tokens)).collect()}
}
'''

DRIVER = r'''
fn fp2(v:Fp2)->[u64;2]{[v.c0.0,v.c1.0]}
fn pair_array(v:&[Fp2])->String{format!("{:?}",v.iter().map(|&x|fp2(x)).collect::<Vec<_>>())}
fn vector(case:u64,trial:u64,count:usize)->Vec<Fp2>{
 let mut state=0x9e3779b97f4a7c15u64^(case<<32)^trial;
 let mut next=||{state^=state<<13;state^=state>>7;state^=state<<17;Fp::new(state)};
 (0..count).map(|_|if trial==0{Fp2::ZERO}else if trial==1{Fp2::ONE}else{Fp2::new(next(),next())}).collect()
}
pub fn render_f_case(sh:&Shape)->String{
 let lay=Layout::metadata(sh);let lt=lg(sh.t_pad);let lf=lg(sh.f_pad);
 let mut inner=zkp_core::transcript::Transcript::new(b"public-native-F272");
 let pg=inner.challenge_fp2_vec(lt+lf);let mut pu=pg[..lt].to_vec();pu.extend(inner.challenge_fp2_vec(lf));
 let before=inner.counter();let mut tr=Transcript{inner,draws:vec![],requests:vec![]};
 let data=super::accuracy_public::AccuracyPublic{geometry:super::accuracy_public::Geometry{width:sh.width,query_width:sh.q_width(),kv_width:sh.kv_heads*sh.head_dim,hidden:sh.hidden},ids:(0..sh.hidden).map(|i|i%2).collect(),folds:super::accuracy_public::GroupFolds{product:super::accuracy_public::Folded{shift:16}}};
 let(alpha,beta,gamma)=(Fp2::new(Fp::new(7),Fp::new(11)),Fp2::new(Fp::new(13),Fp::new(15)),Fp2::new(Fp::new(17),Fp::new(19)));
 let g_act=gamma.mul(Fp2::from_i64(134));let ctx=Ctx{lay:&lay,accuracy:Some(&data),alpha,beta,g_u8:gamma.mul(Fp2::from_i64(133)),g_act};
 let pts=Points{p_g:pg.clone(),p_u:pu.clone(),..Points::default()};
 let def=accuracy::define(&ctx,&pts,&mut tr).unwrap();assert_eq!(tr.inner.counter()-before,tr.draws.len()as u64);
 let ranges:Vec<(usize,usize,usize)>=def.forest.as_ref().map(|f|f.0.iter().map(|g|(g.range.start,g.range.end,g.main)).collect()).unwrap_or_else(||vec![(0,def.tabs.len(),sh.slots()[SC_FZC].0)]);
 let mut tabs=Vec::new();let mut terminal=0;let mut claims=[0usize;4];
 for(at,tab)in def.tabs.iter().enumerate(){let local=ranges.iter().find(|(lo,hi,_)|*lo<=at&&at<*hi).unwrap().2;
  tabs.push(match tab{
   Tab::Eq{point,start}=>format!("{{\"kind\":\"eq\",\"local_main\":{local},\"point\":{},\"start\":{start}}}",pair_array(point)),
   Tab::Pub(values)=>format!("{{\"kind\":\"public\",\"local_main\":{local},\"len\":{}}}",values.len()),
   Tab::Priv(p)=>{let cm=p.cm as usize;let mut bytes=Vec::new();let part=D78CapturePart{table:at,part:0,terminal,claim:claims[cm],descriptor:p,weight:Fp2::ONE};d78_private(&mut bytes,&part,local);terminal+=1;claims[cm]+=1;String::from_utf8(bytes).unwrap()},
   _=>unreachable!(),});
 }
 let case=if sh.width==384{0}else if sh.width==3072{1}else{2};
 let values:Vec<[u64;2]>=(0..16).map(|trial|fp2((def.poly)(&vector(case,trial,def.tabs.len())))).collect();
 let forest:Vec<[usize;3]>=ranges.iter().map(|&(a,b,c)|[a,b,c]).collect();
 format!("{{\"pg\":{},\"pu\":{},\"draws\":{},\"requests\":{:?},\"alpha\":{:?},\"beta\":{:?},\"gamma\":{:?},\"g_act\":{:?},\"tables\":[{}],\"forest\":{:?},\"values\":{:?},\"vector_case\":{},\"counter_delta\":{}}}",pair_array(&pg),pair_array(&pu),pair_array(&tr.draws),tr.requests,fp2(alpha),fp2(beta),fp2(gamma),fp2(g_act),tabs.join(","),forest,values,case,tr.inner.counter()-before)
}
'''


def main():
    started = time.monotonic()
    out = HERE / "d78-block-f-native272"
    out.mkdir()
    root = HERE / "source-d78-188/hashline/src/private_block"
    source = out / "fixture.rs"
    source.write_text(native_source(root))
    artifacts = {}
    for line in (HERE / "logs/d78-build-190.log").read_text().splitlines():
        try:
            row = json.loads(line)
        except json.JSONDecodeError:
            continue
        if row.get("reason") == "compiler-artifact" and row.get("target", {}).get("name") == "zkp_core":
            artifacts["zkp_core"] = next(Path(p) for p in row["filenames"] if p.endswith(".rlib"))
    require(set(artifacts) == {"zkp_core"}, "cached native core artifact")
    core = artifacts["zkp_core"]
    core_sha = sha(core)
    build = subprocess.run(["rustc", "--edition=2021", "-O", "-C", "codegen-units=1", "-C", "lto=fat",
        "--extern", "zkp_core=" + str(core), "-L", "dependency=" + str(core.parent), str(source),
        "-o", str(out / "fixture")], capture_output=True, text=True, timeout=45)
    (out / "build.log").write_text(build.stdout + build.stderr)
    require(build.returncode == 0, build.stderr[-7000:])
    run = subprocess.run([str(out / "fixture")], capture_output=True, text=True, timeout=45)
    (out / "fixture.jsonl").write_text(run.stdout)
    (out / "native.log").write_text(run.stderr)
    require(run.returncode == 0, run.stderr[-3000:])
    require(sha(core) == core_sha, "cached native core changed")
    positive = compact = expressions = tables = 0
    for line in run.stdout.splitlines():
        case = json.loads(line)
        if not case["valid"]:
            continue
        native = case["f_case"]
        g, index, draws, points, recipe = f_case(case)
        require(len(recipe) == len(native["tables"]), "native F constructor table count")
        for trial, expected in enumerate(native["values"]):
            values = public_inputs(native["vector_case"], trial, len(recipe))
            result = evaluate_family(g, index, points, draws, 18, recipe, values,
                                     {"cn_a": 4000, "cn_m": 4000, "ceps": 1})
            require(result == field(expected), f"native F polynomial mismatch: {case['profile']} gate{case['gate']} trial{trial}")
            expressions += 1
        positive += 1
        compact += bool(g["feature_pieces"])
        tables += len(recipe)
    require(positive == 384 and compact == 128, "native F case census")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss + resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    require(peak < 1536 * 1024**2, "native F resource bound")
    files = [Path(__file__), HERE / "d78_expression_cases271.py", HERE / "d78_block_polynomials264.py",
             HERE / "D78_INDEPENDENT_INTEGRATION_REVIEW_270.json", HERE / "SOURCE-d78-188.json", core,
             *[root / name for name in ("argument.rs", "argument_accuracy.rs", "layout.rs", "shape.rs",
                                        "b3_features.rs", "accuracy_act.rs", "accuracy_layout.rs", "range16.rs")],
             *[p for p in out.iterdir() if p.is_file()],
             *[p for p in (HERE / "d78-block-f-initial272-1").iterdir() if p.is_file()]]
    report = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "NATIVE_F_CONSTRUCTOR_AND_POLYNOMIAL_PARITY_PASS", "native_constructor_cases": positive,
        "compact_cases": compact, "arbitrary_field_input_comparisons": expressions, "tables_counted": tables,
        "host_requests": 0, "wall_seconds": time.monotonic() - started,
        "combined_parent_child_peak_rss_upper_bound_bytes": peak, "proof_or_privacy_acceptance": False,
        "scope": "Exact frozen188 fzc_w16/fzc_w16_compact and compose_lifted_f closures execute with native B/private-site allocation, native FeaturePiece restricted_point/weight and lookup/helper arithmetic. Native core supplies field arithmetic and transcript challenge draws. Three public Shape/Layout axes use metadata facades; AccuracyPublic is a geometry/IDs/product16 input facade without model admission. F-only pad support/rule adapters are used only by noncompact constructor. Compact path executes no pad adapter. Other logical draws in271 are placeholders; only F constructor draw count is qualified. No serialized compact proof,full define/FS/model/rank/privacy/trained8B/project acceptance.",
        "pins": {str(p.relative_to(HERE) if p.is_relative_to(HERE) else p): sha(p) for p in files}}
    with (HERE / "D78_BLOCK_F_NATIVE_PARITY_272.json").open("x") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ("status", "native_constructor_cases", "compact_cases",
        "arbitrary_field_input_comparisons", "wall_seconds", "combined_parent_child_peak_rss_upper_bound_bytes")}))


if __name__ == "__main__":
    main()
