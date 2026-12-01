/-
D63 for profile J (`w16b6j-dev-v1`), lane J1: the ACCEPTANCE PREDICATE of J's run, composed from abstract components
in exactly the order of the Rust steps. Definitions only.

Read 2026-12-01 at head 974aab818 (paths relative to `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`; nothing
there is changed; every step with its lines is in `results/zk60_claude_lean_j1_20261201/J1_READING_RECORD.md`, §B):
* the common entry `token_io/classify_run.rs:898-945` (`verify_classify_run_with`, up to the joint dispatch);
* `token_io/classify_joint_run.rs:16-108` (`joint_run::verify`);
* `joint_boundary.rs:316-331` (`VerifierRun`), `:65-88` (`bind_root`), `:207-239` (the census);
* `protocol.rs:4445-4524` (`verify_core_joint`, `verify_core_inner`'s compact branch);
* `token_io/stage_in_c.rs:496-585`, `token_io/stage_out_c.rs:741-825` (the stages' joint verifiers);
* `wire/joint.rs:26-36`, `:99-111` and `token_io/compact_wire/joint.rs:70-123` (the decoders).

What each component is: a step of the Rust verifier that this lane does not model, as a function of the verifier's
own state (the run transcript `TS`, the decoded segment) returning `none` exactly when the Rust returns an error. What
is CONCRETE here: the order of the steps, the transcript threading, which component's output feeds which, the census
(`JGeom.lean`), the checks that no sequential claim or boundary root survives, the trailer comparisons, and the place
of the two tower verifiers (`B6bTowerIface.lean`). The block core is split at the joint changes (the compact sources'
absorbs, the census records of the slot loop, the tower); the two stages are one component each plus their census
records and leftover checks, because the joint run changes only their IO slot's routing.

Two modelling steps, stated:
* A stage's census pushes happen inside its slot loop in the Rust (`StageIo::record`); here the stage component RETURNS
  its records in slot order and the predicate pushes them right after it. A push returns no data, so the verdict is
  the same: a refused push ends verification either way, and on acceptance the census is the same list.
* The leftover-claim checks that the Rust makes inside a stage (OUT-C, `stage_out_c.rs:823`) or after the core
  (`protocol.rs:4449`) are made here on the claim lists the component returns, right after it. Again only the verdict
  matters, and it is the same.
The kill line of the J1 brief (an acceptance predicate that needs the `wide/` crate's internals) is NOT met: both towers
enter only through `B6b.TowerIface`.
-/
import ZK60Formal.B6bTowerIface
import ZK60Formal.JGeom

namespace ZK60.J

open ZK60.B6b

/-- The abstract types of J's run verifier. -/
structure Sig where
  /-- the run transcript (state, draw counter, profile key) -/
  TS : Type
  /-- a 32-byte digest -/
  Dig : Type
  [decDig : DecidableEq Dig]
  /-- one segment's bytes -/
  Bytes : Type
  /-- a decoded IN-C segment (`StageSegment`) -/
  InSeg : Type
  /-- a decoded OUT-C segment -/
  OutSeg : Type
  /-- a decoded block frame (`BlockFrame`) -/
  Frame : Type
  /-- a block's public statement (`BlockPublic`) -/
  Blk : Type
  /-- a sequential claim (`ZClaim`) -/
  SeqClaim : Type
  /-- the block's LogUp challenges `(β, γ, α)` -/
  Chal : Type
  /-- the block slot loop's accumulator (functionals, claims, order) -/
  Acc : Type
  /-- the block tower's decoded proof (`TowerProof`) -/
  TowerProof : Type
  /-- the block tower's claims (`SourceClaims`) -/
  SrcClaims : Type
  /-- J's claims after `Layout::eval_claims`, with their values -/
  WideClaims : Type
  /-- J's decoded tower proof (`JointProof`) -/
  JointProof : Type
  /-- a tower's child transcript -/
  CS : Type

attribute [instance] Sig.decDig

/-- The common entry's checks, `verify_classify_run_with` (`classify_run.rs:898-945`), before the joint dispatch. -/
structure Entry (S : Sig) where
  /-- `rulings_are_built()?` (`:900`) -/
  rulingsBuilt : Bool
  /-- `cp.tier.check()?` (`:901`) -/
  tierOk : Bool
  /-- `st.whole_run().floor_bits` (`:902`); for J, 97 by `classify_joint::account` -/
  floorBits : ℕ
  /-- `policy.min_whole_run_bits` (`:902`) -/
  minBits : ℕ
  /-- `blocks.count()` (`:905`) -/
  blockCount : ℕ
  /-- `protocol::fits_the_ntt_tables(sh)?` (`:908`; for J the cap is `2^21`, `protocol.rs:62`) -/
  fitsNtt : Bool
  /-- `st.check_tables(tables)?` (`:910`) -/
  tablesOk : Bool
  /-- `sh.accuracy_stack() == Legacy` (`:924`): the pre-header stage check is skipped -/
  legacyStack : Bool
  /-- `st.transcript()?` (`:942`) -/
  transcript : Option S.TS
  /-- `st.is_joint()` (`:944`; `classify.rs:1895-1897`) -/
  isJoint : Bool

/-- The run-level steps of `joint_run::verify` (`classify_joint_run.rs:16-108`) and `VerifierRun`. -/
structure RunSteps (S : Sig) where
  /-- `tr.state()`: the binding digest (`classify_run.rs:943`) -/
  state : S.TS → S.Dig
  /-- `position_tag(tr)` -/
  pos : S.TS → S.Dig
  /-- `blocks.block(k)?` -/
  load : ℕ → Option S.Blk
  /-- `passed[k]` is set: the pre-header pass already checked this very block (A26 `HL_A26_VERIFY_ONCE`, resident
  source only, `classify_run.rs:921-933`) -/
  passed : ℕ → Bool
  /-- `stage_block_is_the_statements(st, k, blk, true)?` (`classify_run.rs:929`, `classify_joint_run.rs:63`) -/
  stageOk : ℕ → S.Blk → Bool
  /-- `st.boundary_spec(0)?` (`classify_joint_run.rs:34`; its `scale` is `bind_root`'s) -/
  boundary0 : Bool
  /-- `st.boundary_spec(st.l())?` (`:99`) -/
  boundaryL : Bool
  /-- `decode_joint_in(sh, seg₀, in_root, binding, start)` (`:35-41`; `compact_wire/joint.rs:106-111`):
  the IN-C segment, J's root, the end tag -/
  decodeIn : S.Bytes → S.Dig → S.Dig → Option (S.InSeg × S.Dig × S.Dig)
  /-- `installed_tower()?` (`joint_boundary.rs:242-254`): the fixed geometry is constructed and its source lanes and
  fold rounds are `30` and `[5, 6, 5]` -/
  towerOk : Bool
  /-- `JointWire::new(&tower)` (`classify_joint_run.rs:85`) -/
  wireOk : Bool
  /-- `tr.fs_key().is_some()` (`joint_boundary.rs:66`) -/
  keyed : S.TS → Bool
  /-- `bind_root`'s absorbs (`joint_boundary.rs:67-86`): the statement digest of `layoutConstants`,
  `layoutDestinations`, `layoutSiteWords` with the context (the binding digest) and `scale`, then the root -/
  bindRoot : S.Dig → S.Dig → S.TS → S.TS
  /-- `st.block_layout(k)?` and `st.stage_shape(k)?` (`classify_joint_run.rs:65`, `:71`) -/
  layoutOk : ℕ → Bool
  /-- `BlockFrame::decode(raw, lay, k + 1, binding, start)` (`:66`; `wire/joint.rs:99-111`): the frame, the end tag -/
  decodeFrame : ℕ → S.Bytes → S.Dig → S.Dig → Option (S.Frame × S.Dig)
  /-- `absorb_u64("pb-run-stage", k + 1)`, `absorb("pb-run-block", block_digests[k])` (`:67-68`) -/
  absorbStage : ℕ → S.TS → S.TS
  /-- `decode_joint_out(sh, seg₂₇, wire, binding, start)` (`:86-92`; `compact_wire/joint.rs:118-123`): the OUT-C
  segment, J's proof, the end tag -/
  decodeOut : S.Bytes → S.Dig → S.Dig → Option (S.OutSeg × S.JointProof × S.Dig)
  /-- `layout()?.eval_claims(&sites)` (`joint_boundary.rs:228-238`; `wide_claim.rs:147-`), on the finished census:
  the wide claims at offsets `wideOffset`, mask coefficients `cm`, with the values -/
  evalClaims : Census → Option S.WideClaims

/-- `verify_core_joint` (`protocol.rs:4445-4450`) and `verify_core_inner`'s compact branch (`:4451-4524`), split at
the joint changes. -/
structure BlockSteps (S : Sig) where
  /-- `block_compact::revision2(sh)` (`protocol.rs:4447`) -/
  revision2 : ℕ → Bool
  /-- the checks before any absorb (`:4457-4487`): CS-8, CS-1/CS-4, the compact opening present exactly at a B6b
  profile, the legacy A/H openings empty, the depth of `M`'s paths -/
  pre : ℕ → S.Blk → S.Frame → Bool
  /-- the A root (`frame.a_root`) -/
  aRoot : S.Frame → S.Dig
  /-- the H root -/
  hRoot : S.Frame → S.Dig
  /-- `absorb_source(lay, A)` (`:4488`; `block_compact.rs:150-164`): the root, the physical lanes as `rows`, the width
  log as `log-cols`, then `b6b-source-data-rows`, `-code-log`, `-pads` -/
  absorbA : ℕ → S.Frame → S.TS → Option S.TS
  /-- `absorb("M", mask_root)` (`:4489`) -/
  absorbM : S.Frame → S.TS → S.TS
  /-- `β, γ, α` (`:4490-4492`) -/
  challenges : S.TS → S.TS × S.Chal
  /-- `absorb_source(lay, H)` (`:4496`) -/
  absorbH : ℕ → S.Frame → S.TS → Option S.TS
  /-- the slot loop `argument_with_joint` (`:4502`): its census records (slot 21's input, slot 22's output, in slot
  order, `argument.rs:2365-2366`) and its accumulator -/
  slots : ℕ → S.Blk → S.Frame → S.Chal → S.TS → Option (S.TS × List (Lane × TermClaim) × S.Acc)
  /-- `zk::mask_verify_tagged` on `M` (`:4512`) -/
  maskVerify : ℕ → S.Frame → S.Acc → S.TS → Option S.TS
  /-- `finish_claims` (`:4519`, `:342-346`): `[ac, hc ++ [logup sum claim], ic, oc]` -/
  finishClaims : ℕ → S.Acc → List S.SeqClaim × List S.SeqClaim × List S.SeqClaim × List S.SeqClaim
  /-- `wire(lay)?.decode(wire, a_root, h_root)` (`:4521-4522`) -/
  towerDecode : ℕ → S.Frame → Option S.TowerProof
  /-- `claims(lay, ac, hc)?` with `tower(lay)?` (`block_compact.rs:122-128`, `:143`): the schedules' fixed-layout
  check, the trailing LogUp identity split off and refused unless its value is zero and its parts are points-free
  (`source.rs:204-206`) -/
  sourceClaims : ℕ → List S.SeqClaim → List S.SeqClaim → Option S.SrcClaims

/-- The two stages' joint verifiers (`stage_in_c.rs:496-512`, `stage_out_c.rs:741-757`), one component each. -/
structure StageSteps (S : Sig) where
  /-- IN-C's `verify_inner` with the joint handle (`stage_in_c.rs:514-585`): its census records (slot `SIC_QZC`'s
  output, `:258`), the sequential claims it returns (`oc`) and its boundary root -/
  inC : S.InSeg → S.TS → Option (S.TS × List (Lane × TermClaim) × List S.SeqClaim × Option S.Dig)
  /-- OUT-C's `verify_inner` with the joint handle (`stage_out_c.rs:759-825`), up to its leftover check: its census
  records (slot `SOC_IO`'s input, `:449`) and the claims on its incoming endpoint (`ic`) -/
  outC : S.OutSeg → S.TS → Option (S.TS × List (Lane × TermClaim) × List S.SeqClaim)

variable {S : Sig}

/-- One block stage of the loop (`classify_joint_run.rs:59-82`) with `verify_core_joint` inlined. -/
def blockStep (R : RunSteps S) (B : BlockSteps S)
    (BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof)
    (segs : List S.Bytes) (binding : S.Dig) (st : S.TS × Census) (k : ℕ) : Option (S.TS × Census) := do
  let (tr, c) := st
  let blk ← R.load k
  if !R.passed k then guard (R.stageOk k blk)
  guard (R.layoutOk k)
  let raw ← segs[k + 1]?
  let (fr, fin) ← R.decodeFrame k raw binding (R.pos tr)
  let tr := R.absorbStage k tr
  -- verify_core_joint
  guard (B.revision2 k)
  guard (B.pre k blk fr)
  let tr ← B.absorbA k fr tr
  let tr := B.absorbM fr tr
  let (tr, ch) := B.challenges tr
  let tr ← B.absorbH k fr tr
  let (tr, recs, acc) ← B.slots k blk fr ch tr
  let c ← pushAll c (.block k) recs
  let tr ← B.maskVerify k fr acc tr
  let (ac, hc, ic, oc) := B.finishClaims k acc
  let proof ← B.towerDecode k fr
  let sc ← B.sourceClaims k ac hc
  let tr ← towerVerify BT (B.aRoot fr) (B.hRoot fr) sc proof tr
  guard (ic.isEmpty && oc.isEmpty)
  -- trailer
  guard (R.pos tr = fin)
  pure (tr, c)

/-- **J's run verifier**, `verify_classify_run_with` for J then `joint_run::verify`, step by step; `some ()` exactly
when every step accepts. `l` is the statement's block count, `segs` the offered segments. -/
def accept (E : Entry S) (R : RunSteps S) (B : BlockSteps S) (I : StageSteps S)
    (BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof)
    (JT : TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof)
    (l : ℕ) (segs : List S.Bytes) : Option Unit := do
  -- the common entry (classify_run.rs:900-945)
  guard E.rulingsBuilt
  guard E.tierOk
  guard (E.minBits ≤ E.floorBits)
  guard (E.blockCount = l ∧ segs.length = l + 2)
  guard E.fitsNtt
  guard E.tablesOk
  if !E.legacyStack then
    for k in List.range l do
      let blk ← R.load k
      guard (R.stageOk k blk)
  let tr ← E.transcript
  let binding := R.state tr
  guard E.isJoint
  -- joint_run::verify: the geometry (classify_joint_run.rs:27)
  guard (segs.length = segments ∧ l = blocks)
  guard R.boundary0
  -- segment 0: decode, then VerifierRun::begin (installed_tower, bind_root)
  let raw0 ← segs[0]?
  let (inSeg, root, end0) ← R.decodeIn raw0 binding (R.pos tr)
  guard R.towerOk
  guard (R.keyed tr)
  let tr := R.bindRoot binding root tr
  -- IN-C with the census handle, then stage_in_c.rs:510, then the trailer
  let (tr, recs, pending, bRoot) ← I.inC inSeg tr
  let c ← pushAll [] .inC recs
  guard (pending.isEmpty && bRoot.isNone)
  guard (R.pos tr = end0)
  -- the 26 blocks
  let (tr, c) ← (List.range blocks).foldlM (blockStep R B BT segs binding) (tr, c)
  -- OUT-C: the wire, the decode, the stage with the census handle and its leftover check
  guard R.towerOk
  guard R.wireOk
  let rawO ← segs[outIndex]?
  let (outSeg, proof, endO) ← R.decodeOut rawO binding (R.pos tr)
  guard R.boundaryL
  let (tr, recs, ic) ← I.outC outSeg tr
  let c ← pushAll c .outC recs
  guard ic.isEmpty
  -- run.finish: the census complete, the wide claims, J's tower
  let c ← censusFinish c
  let wc ← R.evalClaims c
  let tr ← jointVerify JT root wc proof tr
  -- the final trailer
  guard (R.pos tr = endO)

/-- **The acceptance predicate of J's run.** -/
def Accepts (E : Entry S) (R : RunSteps S) (B : BlockSteps S) (I : StageSteps S)
    (BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof)
    (JT : TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof) (l : ℕ) (segs : List S.Bytes) : Prop :=
  accept E R B I BT JT l segs = some ()

/-- The towers are the installed ones: the /2 block tower and J's tower. -/
def Installed (BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof)
    (JT : TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof) : Prop :=
  BT.geom = blockTowerV2 ∧ JT.geom = tower

end ZK60.J
