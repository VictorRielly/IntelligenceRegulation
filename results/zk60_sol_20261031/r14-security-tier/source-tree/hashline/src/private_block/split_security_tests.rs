//! New version's binding, minimum policy and fresh native receipt checks.
use super::*;
use crate::private_block::{
    split_endpoint, split_profile::SplitProfile, split_run,
    split_security::Tier, trained_statement, witness, BlockPublic,
};
use crate::ntt::NttTables;

pub(crate) fn public_fixture(dd: bool) -> (Shape, Vec<BlockPublic>, trained_statement::TrainedModelStatement) {
    super::split_run_tests::fixture(dd)
}
fn plan(sh: &Shape, blocks: &[BlockPublic], model: &trained_statement::TrainedModelStatement) -> split_run::Plan {
    split_run::Plan::new(sh.clone(), [153; 32], model, blocks,
        &vec![model.calibration.block_scales; blocks.len()]).unwrap()
}
struct NoRead;
impl split_run::PublicBlockSource for NoRead {
    fn count(&self) -> usize { panic!("minimum policy must precede block I/O") }
    fn block(&mut self, _: usize) -> Result<crate::private_block::run::BlockRef<'_>, String> { panic!("no I/O") }
}

#[test]
fn split_security_binds_before_endpoints_and_refuses_downgrade_before_io() {
    let (sh, blocks, model) = public_fixture(false);
    let old = plan(&sh, &blocks, &model);
    let old_digest = old.digest();
    let old_endpoint = old.endpoint(false).unwrap().digest();
    let old_st = old.bind([37; 32], [41; 32]).unwrap();
    assert!(split_run::Verifier::with_source_minimum(&old_st, Box::new(NoRead), Tier::Mvp95).is_err());
    let p = plan(&sh, &blocks, &model).with_security(Tier::Mvp95, &blocks).unwrap();
    assert_ne!(p.digest(), old_digest);
    assert_ne!(p.endpoint(false).unwrap().digest(), old_endpoint);
    let st = p.bind([37; 32], [41; 32]).unwrap();
    assert_ne!(st.binding(), old_st.binding());
    assert_ne!(split_run::position_tag(&st.transcript()), split_run::position_tag(&old_st.transcript()));
    assert!(st.require_tier(Tier::Mvp95).is_ok());
    assert!(split_run::Verifier::with_source_minimum(&st, Box::new(NoRead), Tier::Bits100).is_err());
    assert!(st.require_tier(Tier::Bits128).is_err());
    assert!(plan(&sh, &blocks, &model).with_security(Tier::Bits100, &blocks).is_err());
    assert!(plan(&sh, &blocks, &model).with_security(Tier::Mvp95, &blocks[..1]).is_err());
    assert!(plan(&sh, &blocks, &model).with_security(Tier::Mvp95, &blocks).unwrap()
        .with_security(Tier::Mvp95, &blocks).is_err());
}

struct One(Option<witness::Witness>);
impl split_run::WitnessSource for One {
    fn witness(&mut self, _: usize) -> Result<witness::Witness, String> { self.0.take().ok_or("witness consumed".into()) }
    fn boundary_pieces(&mut self, _: usize) -> Result<[Vec<Fp>; 2], String> { Err("one stage".into()) }
}
fn dense(dd: bool) -> (Shape, Vec<BlockPublic>, trained_statement::TrainedModelStatement, Vec<i16>) {
    let (sh, block, input) = super::split_dense_tests::setup(dd);
    let mut model = trained_statement::accuracy_hash_model(&sh, 1);
    model.layers[0].block_digest = block.digest();
    (sh, vec![block], model, input)
}
fn explicit_dd() -> bool {
    match std::env::var("HL_R14_DD").unwrap().as_str() { "0" => false, "1" => true, _ => panic!("DD0/1") }
}

#[test]
#[ignore = "serial native tiered dense T128 receipt; explicit DD/output"]
fn split_security_native_tiered_dense_receipt() {
    let (sh, blocks, model, input) = dense(explicit_dd());
    let p = plan(&sh, &blocks, &model).with_security(Tier::Mvp95, &blocks).unwrap();
    let witness = witness::build_for_block(&sh, &blocks[0], &input).unwrap();
    let ids = Ids::new(&sh).unwrap();
    let a = super::split_run_tests::pieces(&sh, p.stage(0).unwrap(), &witness, ids.at(A_X));
    let b = super::split_run_tests::pieces(&sh, p.stage(0).unwrap(), &witness, ids.at(A_X2));
    let ntt = NttTables::new(crate::private_block::protocol::ntt_log_at(&sh));
    let incoming = split_endpoint::prepare(&p.endpoint(false).unwrap(), [&a[0], &a[1]], &ntt).unwrap();
    let outgoing = split_endpoint::prepare(&p.endpoint(true).unwrap(), [&b[0], &b[1]], &ntt).unwrap();
    let ri = incoming.commitment().root;
    let ro = outgoing.commitment().root;
    let st = p.bind(ri, ro).unwrap();
    let mut frames = Vec::new();
    split_run::prove(&st, &blocks, &mut One(Some(witness)), [incoming, outgoing], &mut |k, frame| {
        assert_eq!(k, frames.len()); frames.push(frame); Ok(())
    }).unwrap();
    super::split_run_tests::verify(&st, &blocks, &frames).unwrap();
    // An old/unrated reconstruction cannot accept the tiered frame, even
    // using exactly the same roots and public model.
    let unrated = plan(&sh, &blocks, &model).bind(ri, ro).unwrap();
    assert!(super::split_run_tests::verify(&unrated, &blocks, &frames).is_err());
    let dir = std::path::PathBuf::from(std::env::var("HL_R14_TIER_OUTPUT").unwrap());
    assert!(!dir.exists()); std::fs::create_dir_all(&dir).unwrap();
    assert_eq!(frames.len(), 1);
    std::fs::write(dir.join("segment0.bin"), &frames[0]).unwrap();
    let hex = crate::private_block::trained_block::hex;
    std::fs::write(dir.join("statement.txt"), format!(
        "R14-tiered-public-dense-control/1\ndd={}\nmodel_identity={}\ninput_root={}\noutput_root={}\nbinding={}\nsecurity={}\n",
        u8::from(explicit_dd()), hex(&model.identity()), hex(&ri), hex(&ro), hex(&st.binding()),
        hex(&st.plan().security().unwrap().encode()))).unwrap();
    eprintln!("R14_TIER_NATIVE_RECEIPT bytes={} security={}", frames[0].len(), st.plan().security().unwrap().json());
}

#[test]
#[ignore = "fresh public-only tiered dense T128 verification; explicit DD/input/minimum"]
fn split_security_native_fresh_verify() {
    use crate::private_block::trained_block::{hex, unhex32};
    let dir = std::path::PathBuf::from(std::env::var("HL_R14_TIER_INPUT").unwrap());
    let text = std::fs::read_to_string(dir.join("statement.txt")).unwrap();
    let mut lines = text.lines();
    assert_eq!(lines.next(), Some("R14-tiered-public-dense-control/1"));
    let mut f = std::collections::BTreeMap::new();
    for line in lines { let (k, v) = line.split_once('=').unwrap(); assert!(f.insert(k, v).is_none()); }
    assert_eq!(f.keys().copied().collect::<Vec<_>>(), vec!["binding", "dd", "input_root", "model_identity", "output_root", "security"]);
    assert_eq!(f["dd"], if explicit_dd() { "1" } else { "0" });
    let (sh, blocks, model, _) = dense(explicit_dd());
    assert_eq!(f["model_identity"], hex(&model.identity()));
    let p = plan(&sh, &blocks, &model).with_security(Tier::Mvp95, &blocks).unwrap();
    assert_eq!(f["security"], hex(&p.security().unwrap().encode()));
    let st = p.bind(unhex32(f["input_root"]).unwrap(), unhex32(f["output_root"]).unwrap()).unwrap();
    assert_eq!(f["binding"], hex(&st.binding()));
    let minimum = Tier::parse(&std::env::var("HL_R14_MIN_TIER").unwrap()).unwrap();
    st.require_tier(minimum).unwrap();
    let bytes = std::fs::read(dir.join("segment0.bin")).unwrap();
    super::split_run_tests::verify(&st, &blocks, &[bytes]).unwrap();
    eprintln!("R14_TIER_FRESH_VERIFY minimum={}", minimum.bits());
}
