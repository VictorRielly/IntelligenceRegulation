"""Extract original logical constructor bodies and compose actual definitions.

The dispatcher is a fixture bridge, not native define/admission. All selected
base arms are copied verbatim. Matrix folding uses an explicit zero-column
adapter; its table lengths are checked, its model arithmetic is not qualified.
"""
from prepare_capture_index146 import item
from probe_w16_constructors279 import native_source as w16_source, DRIVER as W16_DRIVER
from d78_public_transcript186 import require


def native_source(root):
    arg, layout = [(root / name).read_text() for name in ("argument.rs", "layout.rs")]
    code = w16_source(root)
    require(code.count(W16_DRIVER) == 1, "W16 driver boundary")
    code = code.replace(W16_DRIVER, "")
    code = code.replace("pub norm_cn_a:i64,", "pub norm_ceps:i64,pub norm_cn_a:i64,", 1)
    code = code.replace("norm_cn_a:4000+b.norm_tn as i64,", "norm_ceps:1,norm_cn_a:4000+b.norm_tn as i64,", 1)
    code = code.replace("struct AttentionPublic{", "struct AttentionPublic{wq:Vec<i8>,wk:Vec<i8>,wv:Vec<i8>,wo:Vec<i8>,", 1)
    code = code.replace("struct FeedForwardPublic{", "struct FeedForwardPublic{wg_t:Vec<i8>,wu_t:Vec<i8>,wd_t:Vec<i8>,", 1)
    transcript = "impl Transcript{fn challenge_fp2(&mut self)->Fp2{let value=self.inner.challenge_fp2();self.draws.push(value);self.requests.push(1);value}}\n"
    extra = "use zkp_core::mle::{eq_table_msb,fold_rows_i8,fold_cols_i8};\n" + transcript
    extra += item(arg, "fn cat(") + "\n"
    extra += "impl<'a>B<'a>{" + item(item(arg, "impl<'a> B<'a>"), "    fn group_eq(") + "}\n"
    extra += item(arg, "pub(super) fn b2_eq_scaled(") + "\n" + item(arg, "pub(super) fn compose_zero_batch(") + "\n"
    define = item(arg, "pub(crate) fn define(")
    start, end = define.index("    let lay = ctx.lay;"), define.index("    match slot {")
    extra += "fn base_constructor(slot:usize,ctx:&Ctx<'_>,pts:&mut Points,tr:&mut Transcript)->Result<SlotDef,String>{\n"
    extra += define[start:end] + "match slot {\n"
    arms = ["SC_SS", "SC_SSM", "SC_TZC", "SC_LZC", "SC_RS", "SC_QMM | SC_KMM | SC_VMM | SC_WO",
            "SC_SCORE", "SC_PV", "SC_GMM | SC_UMM | SC_DMM", "SC_ZS", "SC_IO_IN | SC_IO_OUT"]
    for arm in arms:
        extra += item(define, "        " + arm + " => {") + "\n"
    extra += '_=>Err("fixture base member".into())}}\n'
    extra += "fn all_constructor(slot:usize,ctx:&Ctx<'_>,pts:&mut Points,tr:&mut Transcript)->Result<SlotDef,String>{match slot{14..=17|19=>accuracy::w16(slot,ctx,pts,tr),18=>accuracy::define(ctx,pts,tr),_=>base_constructor(slot,ctx,pts,tr)}}\n"
    extra += DRIVER
    code = code.replace("pub mod argument {\n", "pub mod argument {\n" + extra, 1)
    additions = "use crate::field::Fp2;\n" + item(layout, "pub(crate) fn pow256(") + "\nimpl<'a>Layout<'a>{"
    additions += item(layout, "    pub(crate) fn limb_off(") + "\n" + item(layout, "    pub(crate) fn limb_off_m(") + "}\n"
    code = code.replace("pub mod layout {\n", "pub mod layout {\n" + additions, 1)
    needle = "}\nmod pcs {"
    require(code.count(needle) == 1, "fold adapter module boundary")
    code = code.replace(needle, FOLD_ADAPTER + needle, 1)
    code = code.replace("private_block::argument::render_w16_case(&sh)", "private_block::argument::render_all_case(&sh)")
    return code.replace('"w16_case\\\":{}', '"all_case\\\":{}')


FOLD_ADAPTER = r'''
pub mod accuracy_fold {use super::{shape::Shape,accuracy_public::AccuracyPublic};use crate::field::Fp2;
 pub enum Site{Q,K,V,O,Gate,Up,Down}pub enum Axis{Rows,Columns}
 pub fn coefficients(_: &Shape,_:&AccuracyPublic,_:Site)->Result<Vec<u64>,String>{Ok(vec![])}
 pub fn fold(_:&[i8],rows:usize,cols:usize,axis:Axis,_:&[u64],_:&[Fp2])->Result<Vec<Fp2>,String>{Ok(vec![Fp2::ZERO;match axis{Axis::Rows=>cols,Axis::Columns=>rows}])}
}
'''

DRIVER = r'''
fn observed_tables(def:&SlotDef)->String{
 let mut tabs=Vec::new();for tab in &def.tabs{tabs.push(match tab{
  Tab::Eq{point,start}=>format!("{{\"kind\":\"eq\",\"point\":{},\"start\":{start}}}",pair_array(point)),
  Tab::EqScaled{point,start,scale}=>format!("{{\"kind\":\"eq_scaled\",\"point\":{},\"start\":{start},\"scale\":{:?}}}",pair_array(point),fp2(*scale)),
  Tab::Pub(values)=>format!("{{\"kind\":\"public\",\"len\":{}}}",values.len()),
  Tab::Priv(p)=>format!("{{\"kind\":{:?}}}",if p.fanout.is_some(){"private_fanout"}else{"private"}),
 });}format!("[{}]",tabs.join(","))
}
fn field_tests(def:&SlotDef,case:u64)->(Vec<[u64;2]>,Vec<[u64;2]>){
 let raw=(0..16).map(|trial|fp2((def.poly)(&vector(case,trial,def.tabs.len())))).collect();
 let encoded=(0..16).map(|trial|{let mut v=vector(case,trial,def.tabs.len());for(i,tab)in def.tabs.iter().enumerate(){if let Tab::EqScaled{scale,..}=tab{v[i]=v[i].mul(*scale);}}fp2((def.poly)(&v))}).collect();(raw,encoded)
}
pub fn render_all_case(sh:&Shape)->String{
 let lay=Layout::metadata(sh);let mut pts=Points::default();
 let data=super::accuracy_public::AccuracyPublic{geometry:super::accuracy_public::Geometry{width:sh.width,query_width:sh.q_width(),kv_width:sh.kv_heads*sh.head_dim,hidden:sh.hidden},ids:(0..sh.hidden).map(|i|i%2).collect(),folds:super::accuracy_public::GroupFolds{product:super::accuracy_public::Folded{shift:16}},groups:vec![0,1],tables:vec![vec![0;4096];2]};
 let public=AttentionPublic{gamma_a:vec![64;sh.d_pad],rope_cos:vec![127;sh.tokens*sh.head_dim/2],rope_sin:vec![7;sh.tokens*sh.head_dim/2],exp:vec![4096;256],wq:vec![],wk:vec![],wv:vec![],wo:vec![]};
 let ff=FeedForwardPublic{gamma_m:vec![63;sh.d_pad],wg_t:vec![],wu_t:vec![],wd_t:vec![]};
 let(alpha,beta,gamma)=(Fp2::new(Fp::new(7),Fp::new(11)),Fp2::new(Fp::new(13),Fp::new(15)),Fp2::new(Fp::new(17),Fp::new(19)));
 let(g_exp,g_act)=(gamma.mul(Fp2::from_i64(129)),gamma.mul(Fp2::from_i64(134)));
 let ctx=Ctx{lay:&lay,accuracy:Some(&data),public:&public,ff:&ff,alpha,beta,g_u8:gamma.mul(Fp2::from_i64(133)),g_exp,g_act};
 let mut tr=Transcript{inner:zkp_core::transcript::Transcript::new(b"public-native-all-283"),draws:vec![],requests:vec![]};
 let mut defs=Vec::new();let mut logical=Vec::new();let mut draws=Vec::new();
 let axis=if sh.width==384{0}else if sh.width==3072{1}else{2};
 for member in 0..23{
  let start=tr.draws.len();let request_start=tr.requests.len();let def=all_constructor(member,&ctx,&mut pts,&mut tr).unwrap();
  let own=tr.draws[start..].to_vec();let case=axis*100+member as u64;let(raw,_)=field_tests(&def,case);
  let hosts=def.hosted.iter().map(|&(h,c)|format!("[{h},{:?}]",fp2(c))).collect::<Vec<_>>().join(",");
  logical.push(format!("{{\"member\":{member},\"tables\":{},\"values\":{:?},\"vector_case\":{case},\"requests\":{:?},\"hosted\":[{hosts}]}}",observed_tables(&def),raw,&tr.requests[request_start..]));
  draws.push(own);defs.push(Some(def));
 }
 let groups=zero_batch_groups(sh);let mut physical=Vec::new();
 for(at,plan)in active_proof_plan(sh).iter().enumerate(){
  let group=groups.iter().find(|g|g.members==plan.members);let weights:Vec<Fp2>=group.map(|_|plan.members.iter().map(|&m|Fp2::new(Fp::new((m+2)as u64),Fp::new((m+3)as u64))).collect()).unwrap_or_default();
  let tau:Vec<Fp2>=group.map(|_|(0..plan.main).map(|j|Fp2::new(Fp::new((j+101)as u64),Fp::new((j+103)as u64))).collect()).unwrap_or_default();
  let def=if let Some(group)=group{let families=plan.members.iter().map(|&m|defs[m].take().unwrap()).collect();compose_zero_batch(group,families,&tau,&weights).unwrap()}else{defs[plan.members[0]].take().unwrap()};
  let case=axis*100+at as u64+1000;let(raw,encoded)=field_tests(&def,case);
  let hosts=def.hosted.iter().map(|&(h,c)|format!("[{h},{:?}]",fp2(c))).collect::<Vec<_>>().join(",");
  physical.push(format!("{{\"members\":{:?},\"main\":{},\"extension\":{},\"degree\":{},\"weights\":{},\"tau\":{},\"tables\":{},\"raw\":{:?},\"encoded\":{:?},\"vector_case\":{case},\"hosted\":[{hosts}]}}",plan.members,plan.main,plan.ext,plan.degree,pair_array(&weights),pair_array(&tau),observed_tables(&def),raw,encoded));
 }
 assert!(defs.iter().all(|d|d.is_none()));let draws=draws.iter().map(|v|pair_array(v)).collect::<Vec<_>>().join(",");
 format!("{{\"scaled\":{},\"logical\":[{}],\"physical\":[{}],\"draws\":[{draws}],\"counter\":{},\"state\":{:?},\"norm\":{{\"cn_a\":{},\"cn_m\":{},\"ceps\":{}}},\"alpha\":{:?},\"beta\":{:?},\"gamma\":{:?},\"g_exp\":{:?},\"g_act\":{:?}}}",b2_eq_scaled(),logical.join(","),physical.join(","),tr.inner.counter(),tr.inner.state(),sh.norm_cn_a,sh.norm_cn_m,sh.norm_ceps,fp2(alpha),fp2(beta),fp2(gamma),fp2(g_exp),fp2(g_act))
}
'''
