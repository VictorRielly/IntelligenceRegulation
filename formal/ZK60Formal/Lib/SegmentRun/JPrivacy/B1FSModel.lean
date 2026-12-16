/-
Route (b1), D110: Profile J v2 fixed-schedule `FSModelD` construction (`jB1FM`), exact agreement
with `jDeployedShieldProtocolS.prove` (`jB1FM_prove`), pure-`v` refusal queries (`jRefuseQ`),
and whole-run accepting visible-point determinism (`jRunFixedProg_vis_det`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageDet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1FSModel

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestShield hiding posTagKeyed_res trChallengeFp2Keyed_res trChallengeFp2VecKeyed_res
  trSqueezeVecKeyed_res trAbsorbVecsFixed_res scProveFixedProg_ptLen slotProveFixedProg_ptLen
  trAbsorbVecsFixed_ptLen zkBMaskFixedProg_ptLen openingAuditFixedProg_ptLen
open ZK60.J (blocks)
open ZK60.J.Run (labJStmt labJRoot)
open ZK60.ProtocolClassify (StgSame ClsStmt ClsHdrW abLabShape shdP_U shdP_hbij)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor Frame)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (OracleData physicalRows encodeCoeffRow)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape jZKShape_counts)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
  (JFullSaltedCoins JTreeId jTreeDepth jLeafSalt)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jDeployedShieldProtocolS)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS (FSModelD)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn
  (ptLen_of_sliceSpecJ jHdrFixedProg_ptLen jBlkChainFixedProg_ptLen_resIndepH
   jOutcFixedProg_ptLen_resIndepH blockTowerFixedProg_ptLen_resIndepH
   shieldConfigR_inc_stgSame shieldConfigR_blk_stgSame shieldConfigR_outc_stgSame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1WireDet hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerDet hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageDet hiding nonVacuitySpec nonVacuity

open private commitTableFixedProg_ptLen jBindOpsFixedProg_ptLen jIncBindProg_ptLen
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-! ## 1. Refusal Dependency Set (`jVisRefuse`, `jRefDep`), Visibility (`jVis`), and `jRefuseQ` -/

section RefusalAndVis

/-- Embed any point index strictly below `jRunPts` into `Fin jZKShape.pts`. -/
def finOfRunPt (n : ℕ) (hn : n < jRunPts) : Fin jZKShape.pts :=
  ⟨n, lt_of_lt_of_le hn jRunPts_bounds.2.1⟩

private theorem jTeRootIdx_val : jTeRootIdx = 4094 := by decide
private theorem jHdrBase_val : jHdrBase = 4095 := by decide
private theorem jSrcBase_val : jSrcBase = 4102 := by decide
private theorem jInBase_val : jInBase = 2101253 := by decide
private theorem jIncLen_ge_4 : 4 ≤ jIncLen := by
  unfold jIncLen jIncLenGen jIncAMHeadLen jIncSlotsLen; omega
private theorem jInBase_add_3_lt_run : jInBase + 3 < jRunPts := by
  have h1 := jIncLen_ge_4
  unfold jRunPts jOutBase jBlkBase; omega

private theorem jTeRootIdx_lt_run : jTeRootIdx < jRunPts := by
  have h1 := jTeRootIdx_val; have h2 := jInBase_val; have h3 := jInBase_add_3_lt_run; omega

private theorem jHdrBase_add_lt_run (k : ℕ) (hk : k < 7) : jHdrBase + k < jRunPts := by
  have h1 := jHdrBase_val; have h2 := jInBase_val; have h3 := jInBase_add_3_lt_run; omega

private theorem jInBase_add_lt_run (k : ℕ) (hk : k < 3) : jInBase + k < jRunPts := by
  have h3 := jInBase_add_3_lt_run; omega

/-- The 10 visible points on refusal: header absorbs `[4095..4101]` and the first 3 IN-C bind points `[2101253..2101255]`. -/
def jVisRefuseList : List (Fin jZKShape.pts) :=
  [ finOfRunPt (jHdrBase + 0) (jHdrBase_add_lt_run 0 (by decide)),
    finOfRunPt (jHdrBase + 1) (jHdrBase_add_lt_run 1 (by decide)),
    finOfRunPt (jHdrBase + 2) (jHdrBase_add_lt_run 2 (by decide)),
    finOfRunPt (jHdrBase + 3) (jHdrBase_add_lt_run 3 (by decide)),
    finOfRunPt (jHdrBase + 4) (jHdrBase_add_lt_run 4 (by decide)),
    finOfRunPt (jHdrBase + 5) (jHdrBase_add_lt_run 5 (by decide)),
    finOfRunPt (jHdrBase + 6) (jHdrBase_add_lt_run 6 (by decide)),
    finOfRunPt (jInBase + 0) (jInBase_add_lt_run 0 (by decide)),
    finOfRunPt (jInBase + 1) (jInBase_add_lt_run 1 (by decide)),
    finOfRunPt (jInBase + 2) (jInBase_add_lt_run 2 (by decide)) ]

/-- Finite 10-point visible set on refusal. -/
def jVisRefuse : Finset (Fin jZKShape.pts) :=
  jVisRefuseList.toFinset

/-- `Fin jZKShape.pts` index of the TE root (`4094`). -/
def jTeRootFin : Fin jZKShape.pts :=
  finOfRunPt jTeRootIdx jTeRootIdx_lt_run

/-- Minimal 11-point refusal dependency set: `{jTeRootIdx} ∪ jVisRefuse`. -/
def jRefDep : Finset (Fin jZKShape.pts) :=
  insert jTeRootFin jVisRefuse

theorem mem_jVisRefuse_iff (i : Fin jZKShape.pts) :
    i ∈ jVisRefuse ↔ (jHdrBase ≤ i.val ∧ i.val < jSrcBase) ∨ (jInBase ≤ i.val ∧ i.val < jInBase + 3) := by
  have hS : jSrcBase = jHdrBase + 7 := rfl
  rw [hS]
  unfold jVisRefuse jVisRefuseList
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, finOfRunPt]
  omega

theorem mem_jRefDep_iff (i : Fin jZKShape.pts) :
    i ∈ jRefDep ↔ i.val = jTeRootIdx ∨ (jHdrBase ≤ i.val ∧ i.val < jSrcBase) ∨ (jInBase ≤ i.val ∧ i.val < jInBase + 3) := by
  rw [jRefDep, Finset.mem_insert, Fin.ext_iff, mem_jVisRefuse_iff]
  rfl

theorem jVisRefuse_subset_jRefDep : jVisRefuse ⊆ jRefDep :=
  Finset.subset_insert _ _

theorem jRefDep_lt (i : Fin jZKShape.pts) (hi : i ∈ jRefDep) : i.val + 1 < jRunPts := by
  rw [mem_jRefDep_iff] at hi
  have h1 := jTeRootIdx_val
  have h2 := jHdrBase_val
  have h3 := jSrcBase_val
  have h4 := jInBase_val
  have h5 := jInBase_add_3_lt_run
  omega

/-- Pure-`v` visibility predicate on accepting runs: all non-leaf points plus all opened leaf positions across the 194 trees. -/
def jVisOnAccept (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts) : Prop :=
  i.val < jRunPts → ∀ (tid : JTreeId) (p : Fin (2 ^ jTreeDepth tid)),
    i.val = jTreeBase tid + p.val → p.val ∈ jOpenedCols (extend v) tid

open Classical in
/-- Pure-`v` visibility predicate of `jB1FM`: `jVisOnAccept` on accepting `v`, `jVisRefuse` on refusing `v`. -/
noncomputable def jVis {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts) : Prop :=
  if jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v then
    jVisOnAccept v i
  else
    i ∈ jVisRefuse

/-- Extract the published verdict from an output pair `(Option (ClsStmt Hdr) × Except Unit JFrames)`. -/
def outVerdict {Hdr : Type} (out : Option (ClsStmt Hdr) × Except Unit JFrames) : ℕ :=
  match out.1 with
  | some st => st.verdict
  | none => 0

/-- 3-point sub-program computing the first 3 queries of `jIncBindProg` (`posTagKeyed` + `labJStmt`), depending ONLY on `cfg`, `verdict`, and `t0`. -/
noncomputable def jRefuseBindProg {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    (verdict : ℕ) (t0 : Tr) : PProg (QB Lq) Dig Unit :=
  (posTagKeyed Lq (by omega) JTrTag.stage.key t0).andThen fun _ =>
  (trAbsorbKeyed Lq hL20 JTrTag.stage.key t0 labJStmt (by decide)
    ((shieldConfigR lrV2 (dInstStatic cfg verdict)).statementDigest t0.state).toList).andThen fun _ =>
  .ret ()

/-- Explicit query evaluator on `jVisRefuse`, depending ONLY on `H`, `cfg`, `verdict`, and `v|_{jRefDep}`. -/
noncomputable def jRefuseQ {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (verdict : ℕ) (H : QB Lq → Dig) (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts) : QB Lq :=
  let vv := extend v
  if i.val < jSrcBase then
    ((jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh (vv jTeRootIdx) verdict).ptAt H vv jHdrBase i.val).getD
      (jPadQ Lq hL20 i.val default)
  else
    let t0 : Tr := ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩
    ((jRefuseBindProg Lq hL20 R cfg verdict t0).ptAt H vv jInBase i.val).getD
      (jPadQ Lq hL20 i.val default)

private theorem ptAt_lt_base {Q D α : Type} (H : Q → D) (v : ℕ → D) :
    ∀ (p : PProg Q D α) (base j : ℕ), j < base → p.ptAt H v base j = none
  | .ret _, _, _, _ => rfl
  | .dep z k, base, j, hj => ptAt_lt_base H v (k (H z)) base j hj
  | .pt _ k, base, j, hj => by
    dsimp only [PProg.ptAt]
    rw [ite_eq_right (by omega)]
    exact ptAt_lt_base H v (k (v base)) (base + 1) j (by omega)

theorem ptAt_congr_v {Q D α : Type} (H : Q → D) {v₁ v₂ : ℕ → D} :
    ∀ (p : PProg Q D α) (base j : ℕ),
      (∀ k, base ≤ k → k < j → v₁ k = v₂ k) →
      p.ptAt H v₁ base j = p.ptAt H v₂ base j
  | .ret _, _, _, _ => rfl
  | .dep z k, base, j, hv => ptAt_congr_v H (k (H z)) base j hv
  | .pt z k, base, j, hv => by
    dsimp only [PProg.ptAt]
    split_ifs with h
    · rfl
    · by_cases hlt : base < j
      · rw [hv base le_rfl hlt]
        exact ptAt_congr_v H (k (v₂ base)) (base + 1) j (fun m hm1 hm2 => hv m (by omega) hm2)
      · rw [ptAt_lt_base H v₁ _ (base + 1) j (by omega), ptAt_lt_base H v₂ _ (base + 1) j (by omega)]

/-- `jRefuseQ` on any `i ∈ jVisRefuse` depends ONLY on `v` restricted to `jRefDep`. -/
theorem jRefuseQ_congr_refDep {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (verdict : ℕ) (H : QB Lq → Dig) (v₁ v₂ : Fin jZKShape.pts → Dig)
    (hv : ∀ j ∈ jRefDep, v₁ j = v₂ j) (i : Fin jZKShape.pts) (hi : i ∈ jVisRefuse) :
    jRefuseQ Lq hL20 R cfg hdom hsh verdict H v₁ i = jRefuseQ Lq hL20 R cfg hdom hsh verdict H v₂ i := by
  have hExt : ∀ (k : ℕ) (hk : k < jZKShape.pts), (⟨k, hk⟩ : Fin jZKShape.pts) ∈ jRefDep →
      extend v₁ k = extend v₂ k := fun k hk hmem => by
    simp only [extend, hk, ↓reduceDIte]
    exact hv ⟨k, hk⟩ hmem
  have hTe : extend v₁ jTeRootIdx = extend v₂ jTeRootIdx :=
    hExt jTeRootIdx jTeRootFin.isLt (Finset.mem_insert_self _ _)
  have hTipLt : jHdrTipIdx < jZKShape.pts := by
    have hlt : jHdrTipIdx < jRunPts := jHdrBase_add_lt_run 6 (by decide)
    exact lt_of_lt_of_le hlt jRunPts_bounds.2.1
  have hTip : extend v₁ jHdrTipIdx = extend v₂ jHdrTipIdx :=
    hExt jHdrTipIdx hTipLt ((mem_jRefDep_iff ⟨jHdrTipIdx, hTipLt⟩).mpr (Or.inr (Or.inl (by
      dsimp only; unfold jHdrTipIdx jSrcBase jHdrLen; omega))))
  rw [mem_jVisRefuse_iff] at hi
  unfold jRefuseQ
  dsimp only
  split_ifs with hlt
  · rw [hTe]
    congr 1
    refine ptAt_congr_v H _ jHdrBase i.val fun k hk1 hk2 => ?_
    have hkLt : k < jZKShape.pts := lt_trans hk2 i.isLt
    exact hExt k hkLt ((mem_jRefDep_iff ⟨k, hkLt⟩).mpr (Or.inr (Or.inl ⟨hk1, lt_trans hk2 hlt⟩)))
  · rw [hTip]
    congr 1
    refine ptAt_congr_v H _ jInBase i.val fun k hk1 hk2 => ?_
    have hkLt : k < jZKShape.pts := lt_trans hk2 i.isLt
    have hiIn : i.val < jInBase + 3 := by rcases hi with ⟨_, h⟩ | ⟨_, h⟩; exact absurd h hlt; exact h
    exact hExt k hkLt ((mem_jRefDep_iff ⟨k, hkLt⟩).mpr (Or.inr (Or.inr ⟨hk1, lt_trans hk2 hiIn⟩)))

private theorem ptAt_andThen_of_ge {Q D α β : Type} (H : Q → D) (v : ℕ → D)
    {p : PProg Q D α} {k : α → PProg Q D β} {n base j : ℕ}
    (hp : p.PtLen n) (hge : base + n ≤ j) :
    (p.andThen k).ptAt H v base j = (k (p.res H v base)).ptAt H v (base + n) j :=
  PProg.ptAt_andThen_right H v p k n base j hp hge

private theorem ptAt_andThen_of_lt {Q D α β : Type} (H : Q → D) (v : ℕ → D)
    {p : PProg Q D α} {k : α → PProg Q D β} {n base j : ℕ}
    (hp : p.PtLen n) (_hlo : base ≤ j) (hhi : j < base + n) :
    (p.andThen k).ptAt H v base j = p.ptAt H v base j :=
  PProg.ptAt_andThen_left H v p k n base j hp hhi

private theorem jHdrFixedProg_res_eq {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain : List UInt8) (w : ClsHdrW)
    (hdom : (startMsg domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + w.shape.length ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) (H : QB Lq → Dig) (v : ℕ → Dig) :
    (jHdrFixedProg Lq hL20 domain w hdom hsh inRoot verdict).res H v jHdrBase =
      ⟨v jHdrTipIdx, 0, JTrTag.stage.key⟩ := by
  unfold jHdrFixedProg
  dsimp only [PProg.res]
  rw [trAbsOpsFixedProg_res]
  have hne : jHdrTailOps w inRoot verdict ≠ [] := by simp [jHdrTailOps]
  have hlen : (jHdrTailOps w inRoot verdict).length = 7 := rfl
  have htip : jHdrBase + 7 - 1 = jHdrTipIdx := rfl
  simp only [hne, ↓reduceIte, hlen, htip]

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- On every point `i ∈ jVisRefuse`, `jRunFixedProg` emits `jRefuseQ ... (verdictOf x) H v i`
(unconditionally for every `x`, `cs`, `H`, `v`, whether accepting or refusing). -/
theorem jRunFixedProg_refuse_ptAt {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB Lq → Dig) (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts) (hi : i ∈ jVisRefuse) :
    PProg.ptsOf (jPadQ Lq hL20)
      (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) H v i =
      jRefuseQ Lq hL20 R cfg hdom hsh (verdictOf x) H v i := by
  have hi' := (mem_jVisRefuse_iff i).mp hi
  have hTeLe : 0 + jTeLen ≤ i.val := by
    have h1 : jTeLen = jHdrBase := rfl
    have h2 := jHdrBase_val; have h3 := jInBase_val
    omega
  set vv := extend v
  obtain ⟨ver, hVerDef⟩ : ∃ w, w = verdictOf x := ⟨_, rfl⟩
  obtain ⟨P0, hP0Def⟩ : ∃ P, P = dInstStatic cfg ver := ⟨_, rfl⟩
  obtain ⟨s, hsDef⟩ : ∃ s', s' = dSampleStatic R hR hWeights hIn hOut cfg dBase x cs := ⟨_, rfl⟩
  set C := shieldConfigR lrV2 P0
  have hpt : (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).ptAt H vv 0 i.val =
      if i.val < jSrcBase then
        (jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh (vv jTeRootIdx) ver).ptAt H vv jHdrBase i.val
      else
        (jRefuseBindProg Lq hL20 R cfg ver ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩).ptAt H vv jInBase i.val := by
    unfold jRunFixedProg
    dsimp only
    rw [← hVerDef, ← hP0Def, ← hsDef]
    have hb1 : 0 + jTeLen = jHdrBase := rfl
    have hb2 : jHdrBase + 7 = jSrcBase := rfl
    have hb3 : jSrcBase + jSrcLen = jInBase := rfl
    obtain ⟨treeTok, htreeTok⟩ : ∃ x : MerkleLevels 11, x = levelsOfV vv 11 0 := ⟨_, rfl⟩
    have hTokRes : treeTok = (commitTableFixedProg Lq hL20 cs (.inl .te) s.token).res H vv 0 := by
      rw [commitTableFixedProg_res Lq hL20 cs (.inl .te) s.token H vv 0]; exact htreeTok
    rw [ptAt_andThen_right_of H vv (commitTableFixedProg_ptLen Lq hL20 cs (.inl .te) s.token) hb1 (by omega) hTokRes]
    have hRoot : treeTok.getRoot = vv jTeRootIdx := by
      rw [htreeTok, levelsOfV_getRoot]; rfl
    split_ifs with hlt
    · have hlo : jHdrBase ≤ i.val := by
        rcases hi' with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exfalso; have := jSrcBase_val; have := jInBase_val; omega
      rw [ptAt_andThen_of_lt H vv
        (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver) hlo hlt]
      exact congrArg (fun r => (jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh r ver).ptAt H vv jHdrBase i.val) hRoot
    · have hiIn : jInBase ≤ i.val ∧ i.val < jInBase + 3 := by
        rcases hi' with ⟨_, h⟩ | h; exact absurd h hlt; exact h
      have hSrcLe : jSrcBase ≤ i.val := by
        have := jSrcBase_val; have := jInBase_val; omega
      rw [ptAt_andThen_right_of H vv
        (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver) hb2 hSrcLe
        (jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H vv).symm]
      obtain ⟨odSrc, hodSrc⟩ : ∃ o, o = (commitTowerTreeFixedProg Lq hL20 cs (.inr .jointSrc) shield3bOutJointGeo.src
          shield3bOutJointGeo.src.maskWords
          ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
          s.joint.sourceSalt).res H vv jSrcBase := ⟨_, rfl⟩
      rw [ptAt_andThen_right_of H vv
        (commitTowerTreeFixedProg_ptLen Lq hL20 cs (.inr .jointSrc) shield3bOutJointGeo.src
          shield3bOutJointGeo.src.maskWords _ s.joint.sourceSalt) hb3 hiIn.1 hodSrc]
      unfold jRunTailProg jRunTailProgOf
      have hInPt : (jIncFixedProg Lq hL20 cs C s treeTok true
          (mkStartState s ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩ odSrc)).PtLen jIncLen :=
        ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs C (shieldConfigR_inc_stgSame P0) s _ true _
          1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide))
      have hLtIn : i.val < jInBase + jIncLen := by
        have := jIncLen_ge_4; omega
      rw [ptAt_andThen_of_lt H vv hInPt hiIn.1 hLtIn]
      unfold jIncFixedProg jIncFixedProgGen
      rw [ptAt_andThen_of_lt H vv (jIncBindProg_ptLen Lq hL20 C _) hiIn.1 (by omega)]
      unfold jIncBindProg jBindOpsFixedProg jRefuseBindProg
      have hTr0 : (mkStartState s ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩ odSrc).transcript =
          ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩ := rfl
      have hBnd0 : (mkStartState s ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩ odSrc).binding =
          vv jHdrTipIdx := rfl
      rw [← hP0Def, hTr0, hBnd0]
      dsimp only
      rw [show shieldConfigR lrV2 P0 = C from rfl]
      have hPosLen : (posTagKeyed Lq (by omega) JTrTag.stage.key ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩).PtLen 2 :=
        posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key _
      have hAbs1 : ∀ t, (trAbsorbKeyed Lq hL20 JTrTag.stage.key t labJStmt (by decide)
          (C.statementDigest (vv jHdrTipIdx)).toList).PtLen 1 :=
        fun t => trAbsorbKeyed_ptLen Lq hL20 JTrTag.stage.key t labJStmt (by decide) _
      by_cases h2 : i.val < jInBase + 2
      · rw [ptAt_andThen_of_lt H vv hPosLen hiIn.1 h2, ptAt_andThen_of_lt H vv hPosLen hiIn.1 h2]
      · rw [ptAt_andThen_of_ge H vv hPosLen (by omega), ptAt_andThen_of_ge H vv hPosLen (by omega)]
        have hBindLen : ((trAbsorbKeyed Lq hL20 JTrTag.stage.key ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩
            labJStmt (by decide) (C.statementDigest (vv jHdrTipIdx)).toList).andThen fun t1 =>
            trAbsorbKeyed Lq hL20 JTrTag.stage.key t1 labJRoot (by decide) odSrc.root.toList).PtLen 2 :=
          jBindOpsFixedProg_ptLen Lq hL20 ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩ (C.statementDigest (vv jHdrTipIdx)) odSrc.root
        have hSrcR : (mkStartState s ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩ odSrc).owner.sourceSeal.root = odSrc.root := rfl
        rw [hSrcR]
        rw [ptAt_andThen_of_lt H vv hBindLen (by omega) (by omega)]
        rw [ptAt_andThen_of_lt H vv (hAbs1 _) (by omega) (by omega),
            ptAt_andThen_of_lt H vv (hAbs1 _) (by omega) (by omega)]
  have hSome : ∃ q, (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).ptAt H vv 0 i.val = some q := by
    have hsp := jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs
    have hiLt : i.val < jRunPts := by
      have := jRefDep_lt i (jVisRefuse_subset_jRefDep hi); omega
    obtain ⟨q, hq, _⟩ := hsp.hpt_match H vv i.val trivial (Nat.zero_le _) (by omega)
    exact ⟨q, hq⟩
  obtain ⟨q, hq⟩ := hSome
  show ((jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).ptAt H vv 0 i.val).getD _ = _
  rw [hq]
  rw [hq] at hpt
  unfold jRefuseQ
  dsimp only
  rw [← hVerDef]
  by_cases hlt : i.val < jSrcBase
  · rw [ite_eq_left hlt] at hpt ⊢; rw [← hpt]; rfl
  · rw [ite_eq_right hlt] at hpt ⊢; rw [← hpt]; rfl

end RefusalAndVis

/-! ## 2. SourceSeal Preservation and Whole-Run Accepting `ptAt` Determinism -/

section VisDet

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private theorem ptAt_none_of_slice {α : Type} {Lq : ℕ}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {depS : (QB Lq → Dig) → Set (QB Lq)} {cs : JFullSaltedCoins rJ tJ rB tB}
    {p : PProg (QB Lq) Dig α} {base len nT nL nN : ℕ}
    {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (H : QB Lq → Dig) (v : ℕ → Dig) {i : ℕ}
    (hsp : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched pre post)
    (hge : base + len ≤ i) :
    p.ptAt H v base i = none := by
  cases hq : p.ptAt H v base i with
  | none => rfl
  | some z =>
    have hlt := PProg.ptAt_some_lt H v p len base i z (ptLE_of_ptLen hsp.hptLen le_rfl) hq
    omega

/-- Opaque unpacking of an accepting (`Except.ok`) `jRunTailProgOf.res` into its 3 stage results (avoids nested `cases` motive blowup). -/
private theorem jRunTailProgOf_res_ok {Hdr : Type} {Lq : ℕ}
    (pIn : PProg (QB Lq) Dig JStageOut)
    (pBlk : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JBlkChainOut)
    (pOut : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JStageOut)
    (hdr : Hdr) (root : Dig) (ver : ℕ) (st0 : WireRun.RunState Committed)
    (H : QB Lq → Dig) (vv : ℕ → Dig)
    (hInPt : pIn.PtLen jIncLen)
    (hBlkPt : ∀ a st tg, (pBlk a st tg).PtLen (jBlkLen * blocks))
    (hOutPt : ∀ a st tg, (pOut a st tg).PtLen jOutcLen)
    {frames : JFrames}
    (hok : ((jRunTailProgOf Lq pIn pBlk pOut hdr root ver st0).res H vv jInBase).2 = .ok frames) :
    ∃ st1 fIn tag1 trIn st26 fsBlk tag26 trBlk st27 fOut tag27 trOut,
      pIn.res H vv jInBase = (some (st1, fIn, tag1), trIn) ∧
      (pBlk true st1 tag1).res H vv jBlkBase = (some (st26, fsBlk, tag26), trBlk) ∧
      (pOut true st26 tag26).res H vv jOutBase = (some (st27, fOut, tag27), trOut) ∧
      frames = fIn :: (fsBlk ++ [fOut]) := by
  have hb4 : jInBase + jIncLen = jBlkBase := rfl
  have hb5 : jBlkBase + jBlkLen * blocks = jOutBase := rfl
  unfold jRunTailProgOf at hok
  rw [PProg.res_andThen H vv _ _ jIncLen jInBase hInPt, hb4] at hok
  cases hIn : pIn.res H vv jInBase with
  | mk oIn trIn =>
    rw [hIn] at hok; dsimp only at hok
    cases oIn with
    | none =>
      rw [PProg.res_andThen H vv _ _ (jBlkLen * blocks) jBlkBase (hBlkPt false _ _), hb5,
          PProg.res_andThen H vv _ _ jOutcLen jOutBase (hOutPt false _ _)] at hok
      cases hok
    | some pIn' =>
      obtain ⟨st1, fIn, tag1⟩ := pIn'
      rw [PProg.res_andThen H vv _ _ (jBlkLen * blocks) jBlkBase (hBlkPt true st1 tag1), hb5] at hok
      cases hBlk : (pBlk true st1 tag1).res H vv jBlkBase with
      | mk oBlk trBlk =>
        rw [hBlk] at hok; dsimp only at hok
        cases oBlk with
        | none =>
          rw [PProg.res_andThen H vv _ _ jOutcLen jOutBase (hOutPt false _ _)] at hok
          cases hok
        | some pBlk' =>
          obtain ⟨st26, fsBlk, tag26⟩ := pBlk'
          rw [PProg.res_andThen H vv _ _ jOutcLen jOutBase (hOutPt true st26 tag26)] at hok
          cases hOut : (pOut true st26 tag26).res H vv jOutBase with
          | mk oOut trOut =>
            rw [hOut] at hok; dsimp only [PProg.res] at hok
            cases oOut with
            | none => cases hok
            | some pOut' =>
              obtain ⟨st27, fOut, tag27⟩ := pOut'
              exact ⟨st1, fIn, tag1, trIn, st26, fsBlk, tag26, trBlk, st27, fOut, tag27, trOut,
                rfl, hBlk, hOut, (Except.ok.inj hok).symm⟩

/-- **Whole-run accepting visible-point determinism**: on any accepting `v`, if two admissible runs
`(x₁, cs₁)` and `(x₂, cs₂)` produce the same public output `PProg.outOf`, then they produce the EXACT
same query at every point `i` satisfying `jVisOnAccept v i`! -/
theorem jRunFixedProg_vis_det {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (x₁ x₂ : JAdmInput R) (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    (H : QB Lq → Dig) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (hout : PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₁ cs₁) v =
            PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₂ cs₂) v)
    (i : Fin jZKShape.pts) (hvis : jVisOnAccept v i) :
    PProg.ptsOf (jPadQ Lq hL20) (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₁ cs₁) H v i =
      PProg.ptsOf (jPadQ Lq hL20) (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₂ cs₂) H v i := by
  obtain ⟨p₁, hp1Def⟩ : ∃ p, p = jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₁ cs₁ := ⟨_, rfl⟩
  obtain ⟨p₂, hp2Def⟩ : ∃ p, p = jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₂ cs₂ := ⟨_, rfl⟩
  rw [← hp1Def, ← hp2Def] at hout ⊢
  have hsp₁ := jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₁ cs₁
  have hsp₂ := jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₂ cs₂
  rw [← hp1Def] at hsp₁; rw [← hp2Def] at hsp₂
  by_cases hiLt : i.val < jRunPts
  · -- Extract equality of `(p₁.res H vv 0)` and `(p₂.res H vv 0)`, `verdictOf x₁ = verdictOf x₂`, and `.isOk = true`.
    set vv := extend v
    have hResEq : p₁.res H vv 0 = p₂.res H vv 0 := by
      have h1 := jRunFixedProg_resIndepH hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₁ cs₁ H (fun _ => default) vv 0
      have h2 := jRunFixedProg_resIndepH hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x₂ cs₂ H (fun _ => default) vv 0
      rw [← hp1Def] at h1; rw [← hp2Def] at h2
      rw [h1, h2]
      exact hout
    have hPost₁ : (p₁.res H vv 0).1 = some ⟨cfg.hdr, vv jTeRootIdx, verdictOf x₁⟩ := hsp₁.hpost H vv trivial
    have hPost₂ : (p₂.res H vv 0).1 = some ⟨cfg.hdr, vv jTeRootIdx, verdictOf x₂⟩ := hsp₂.hpost H vv trivial
    have hVerEq : verdictOf x₁ = verdictOf x₂ := by
      have h1 : some (⟨cfg.hdr, vv jTeRootIdx, verdictOf x₁⟩ : ClsStmt Hdr) = some ⟨cfg.hdr, vv jTeRootIdx, verdictOf x₂⟩ := by
        rw [← hPost₁, ← hPost₂, hResEq]
      exact congrArg ClsStmt.verdict (Option.some.inj h1)
    have hRecEq : (p₁.res H vv 0).2 = (p₂.res H vv 0).2 := congrArg Prod.snd hResEq
    have hOk₁ : (p₁.res H vv 0).2.isOk = true := by
      have h0 := (jAccepts_iff Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x₁ cs₁ H v).mp hacc
      rw [← hp1Def] at h0; exact h0
    -- Make `P0`, `s₁`, `s₂`, `treeTok`, `treeSrc`, `odSrc₁`, `odSrc₂` opaque to prevent `whnf` unfolding `dSampleStatic` / `levelsOfV`!
    obtain ⟨ver, hVerDef⟩ : ∃ w, w = verdictOf x₁ := ⟨_, rfl⟩
    obtain ⟨P0, hP0Def⟩ : ∃ P, P = dInstStatic cfg ver := ⟨_, rfl⟩
    obtain ⟨s₁, hs1Def⟩ : ∃ s, s = dSampleStatic R hR hWeights hIn hOut cfg dBase x₁ cs₁ := ⟨_, rfl⟩
    obtain ⟨s₂, hs2Def⟩ : ∃ s, s = dSampleStatic R hR hWeights hIn hOut cfg dBase x₂ cs₂ := ⟨_, rfl⟩
    have hVerEq' : ver = verdictOf x₂ := hVerDef.trans hVerEq
    set C := shieldConfigR lrV2 P0
    set bad := shieldBad P0
    have hs₁ : SampleShapeInv s₁ := hs1Def ▸ dSampleStatic_invariants Lq hL20 R hR hWeights hIn hOut cfg dBase x₁ cs₁
    have hs₂ : SampleShapeInv s₂ := hs2Def ▸ dSampleStatic_invariants Lq hL20 R hR hWeights hIn hOut cfg dBase x₂ cs₂
    have hSalts₁ := dSampleStatic_salts_exact Lq hL20 R hR hWeights hIn hOut cfg dBase x₁ cs₁
    have hSalts₂ := dSampleStatic_salts_exact Lq hL20 R hR hWeights hIn hOut cfg dBase x₂ cs₂
    dsimp only at hSalts₁ hSalts₂
    rw [← hs1Def] at hSalts₁; rw [← hs2Def] at hSalts₂
    -- Unpack Steps 1–3 of `p₁` and `p₂` (`te`, `jHdr`, `jointSrc`), keeping Merkle trees and `odSrc` completely opaque!
    obtain ⟨treeTok, hTokDef₁⟩ : ∃ x : MerkleLevels 11, x = (commitTableFixedProg Lq hL20 cs₁ (.inl .te) s₁.token).res H vv 0 := ⟨_, rfl⟩
    have hTokRes₁ : (commitTableFixedProg Lq hL20 cs₁ (.inl .te) s₁.token).res H vv 0 = treeTok := hTokDef₁.symm
    have hTokRes₂ : (commitTableFixedProg Lq hL20 cs₂ (.inl .te) s₂.token).res H vv 0 = treeTok := by
      rw [hTokDef₁, commitTableFixedProg_res Lq hL20 cs₁ (.inl .te) s₁.token H vv 0,
          commitTableFixedProg_res Lq hL20 cs₂ (.inl .te) s₂.token H vv 0]
    let t0 : Tr := ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩
    let srcRows₁ : ProverCommit.SourceRows :=
      ⟨(s₁.prepared.filled s₁.unusedJoint).map Fp2.fromBase, s₁.joint.sourcePads.map Fp2.fromBase, s₁.joint.sourceU⟩
    let srcRows₂ : ProverCommit.SourceRows :=
      ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩
    obtain ⟨odSrc₁, hSrcDef₁⟩ : ∃ o, o = (commitTowerTreeFixedProg Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src
        shield3bOutJointGeo.src.maskWords srcRows₁ s₁.joint.sourceSalt).res H vv jSrcBase := ⟨_, rfl⟩
    obtain ⟨odSrc₂, hSrcDef₂⟩ : ∃ o, o = (commitTowerTreeFixedProg Lq hL20 cs₂ (.inr .jointSrc) shield3bOutJointGeo.src
        shield3bOutJointGeo.src.maskWords srcRows₂ s₂.joint.sourceSalt).res H vv jSrcBase := ⟨_, rfl⟩
    have hSrcRes₁ : (commitTowerTreeFixedProg Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src
        shield3bOutJointGeo.src.maskWords srcRows₁ s₁.joint.sourceSalt).res H vv jSrcBase = odSrc₁ := hSrcDef₁.symm
    have hSrcRes₂ : (commitTowerTreeFixedProg Lq hL20 cs₂ (.inr .jointSrc) shield3bOutJointGeo.src
        shield3bOutJointGeo.src.maskWords srcRows₂ s₂.joint.sourceSalt).res H vv jSrcBase = odSrc₂ := hSrcDef₂.symm
    have hOdSrc₁ : OracleWell shield3bOutJointGeo.src odSrc₁ vv jSrcBase := by
      rw [hSrcDef₁]
      exact commitTowerTreeFixedProg_res_well Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src rfl _ _ _ H vv jSrcBase
    have hOdSrc₂ : OracleWell shield3bOutJointGeo.src odSrc₂ vv jSrcBase := by
      rw [hSrcDef₂]
      exact commitTowerTreeFixedProg_res_well Lq hL20 cs₂ (.inr .jointSrc) shield3bOutJointGeo.src rfl _ _ _ H vv jSrcBase
    have hOdRootEq : odSrc₁.root = odSrc₂.root := by
      rw [hSrcDef₁, hSrcDef₂,
          commitTowerTreeFixedProg_res Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords srcRows₁ s₁.joint.sourceSalt H vv jSrcBase,
          commitTowerTreeFixedProg_res Lq hL20 cs₂ (.inr .jointSrc) shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords srcRows₂ s₂.joint.sourceSalt H vv jSrcBase]
    have hOdRows₁ : odSrc₁.rows = (physicalRows shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords srcRows₁).map
        (fun r => encodeCoeffRow shield3bOutJointGeo.src r.1 r.2) := by
      rw [hSrcDef₁, commitTowerTreeFixedProg_res]
    have hOdRows₂ : odSrc₂.rows = (physicalRows shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords srcRows₂).map
        (fun r => encodeCoeffRow shield3bOutJointGeo.src r.1 r.2) := by
      rw [hSrcDef₂, commitTowerTreeFixedProg_res]
    have hOdSalts₁ : odSrc₁.salts = s₁.joint.sourceSalt := by
      rw [hSrcDef₁, commitTowerTreeFixedProg_res]
    have hOdSalts₂ : odSrc₂.salts = s₂.joint.sourceSalt := by
      rw [hSrcDef₂, commitTowerTreeFixedProg_res]
    let st0₁ := mkStartState s₁ t0 odSrc₁
    let st0₂ := mkStartState s₂ t0 odSrc₂
    have hSt0 : RunStateDetEq st0₁ st0₂ :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, s₁.prepared.pairCount.trans s₂.prepared.pairCount.symm,
        (fun _ hx => by cases hx), hOdRootEq⟩
    -- Express `p₁.res H vv 0` and `p₂.res H vv 0` via `jRunTailProg`.
    have hb1 : 0 + jTeLen = jHdrBase := rfl
    have hb2 : jHdrBase + 7 = jSrcBase := rfl
    have hb3 : jSrcBase + jSrcLen = jInBase := rfl
    have hP1Res : p₁.res H vv 0 = (jRunTailProg Lq hL20 cs₁ C bad s₁ cfg.hdr ver treeTok st0₁).res H vv jInBase := by
      have hSrc1 : (commitTowerTreeFixedProg Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src
          shield3bOutJointGeo.src.maskWords
          ⟨(s₁.prepared.filled s₁.unusedJoint).map Fp2.fromBase, s₁.joint.sourcePads.map Fp2.fromBase, s₁.joint.sourceU⟩
          s₁.joint.sourceSalt).res H vv jSrcBase = odSrc₁ := hSrcRes₁
      rw [hp1Def]; unfold jRunFixedProg; dsimp only
      rw [← hVerDef, ← hP0Def, ← hs1Def]
      rw [PProg.res_andThen H vv _ _ jTeLen 0 (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .te) s₁.token), hTokRes₁, hb1,
          PProg.res_andThen H vv _ _ 7 jHdrBase (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver),
          jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H vv, hb2,
          PProg.res_andThen H vv _ _ jSrcLen jSrcBase (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ (.inr .jointSrc) _ _ _ _),
          hSrc1, hb3]
    have hP2Res : p₂.res H vv 0 = (jRunTailProg Lq hL20 cs₂ C bad s₂ cfg.hdr ver treeTok st0₂).res H vv jInBase := by
      have hSrc2 : (commitTowerTreeFixedProg Lq hL20 cs₂ (.inr .jointSrc) shield3bOutJointGeo.src
          shield3bOutJointGeo.src.maskWords
          ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩
          s₂.joint.sourceSalt).res H vv jSrcBase = odSrc₂ := hSrcRes₂
      rw [hp2Def]; unfold jRunFixedProg; dsimp only
      rw [← hVerEq', ← hP0Def, ← hs2Def]
      rw [PProg.res_andThen H vv _ _ jTeLen 0 (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl .te) s₂.token), hTokRes₂, hb1,
          PProg.res_andThen H vv _ _ 7 jHdrBase (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver),
          jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H vv, hb2,
          PProg.res_andThen H vv _ _ jSrcLen jSrcBase (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ (.inr .jointSrc) _ _ _ _),
          hSrc2, hb3]
    -- Unpack the 3 stages of `jRunTailProg` for both runs and match their emitted frames!
    have hInPt₁ : (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok true st0₁).PtLen jIncLen :=
      ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs₁ C (shieldConfigR_inc_stgSame P0) s₁ treeTok true st0₁
        1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide))
    have hInPt₂ : (jIncFixedProg Lq hL20 cs₂ C s₂ treeTok true st0₂).PtLen jIncLen :=
      ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs₂ C (shieldConfigR_inc_stgSame P0) s₂ treeTok true st0₂
        1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide))
    have hBlkPt₁ : ∀ a st tg, (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ 0 blocks (by decide) a st tg).PtLen (jBlkLen * blocks) :=
      fun a st tg => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₁ C (shieldConfigR_blk_stgSame P0) bad s₁ 0 blocks (by decide) a st tg).1
    have hBlkPt₂ : ∀ a st tg, (jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ 0 blocks (by decide) a st tg).PtLen (jBlkLen * blocks) :=
      fun a st tg => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₂ C (shieldConfigR_blk_stgSame P0) bad s₂ 0 blocks (by decide) a st tg).1
    have hOutPt₁ : ∀ a st tg, (jOutcFixedProg Lq hL20 cs₁ C s₁ a st tg).PtLen jOutcLen :=
      fun a st tg => (jOutcFixedProg_ptLen_resIndepH hL20 cs₁ C (shieldConfigR_outc_stgSame P0) s₁ a st tg).1
    have hOutPt₂ : ∀ a st tg, (jOutcFixedProg Lq hL20 cs₂ C s₂ a st tg).PtLen jOutcLen :=
      fun a st tg => (jOutcFixedProg_ptLen_resIndepH hL20 cs₂ C (shieldConfigR_outc_stgSame P0) s₂ a st tg).1
    cases hFr : (p₁.res H vv 0).2 with
    | error _ => rw [hFr] at hOk₁; cases hOk₁
    | ok frames =>
      have hFr1 : ((jRunTailProg Lq hL20 cs₁ C bad s₁ cfg.hdr ver treeTok st0₁).res H vv jInBase).2 = .ok frames := by
        rw [← hP1Res]; exact hFr
      have hFr2 : ((jRunTailProg Lq hL20 cs₂ C bad s₂ cfg.hdr ver treeTok st0₂).res H vv jInBase).2 = .ok frames := by
        rw [← hP2Res, ← hRecEq]; exact hFr
      obtain ⟨st1₁, fIn₁, tag1₁, trIn₁, st26₁, fsBlk₁, tag26₁, trBlk₁, st27₁, fOut₁, tag27₁, trOut₁,
        hIn₁, hBlk₁, hOut₁, hEq1⟩ :=
        jRunTailProgOf_res_ok _ _ _ cfg.hdr treeTok.getRoot ver st0₁ H vv hInPt₁ hBlkPt₁ hOutPt₁ hFr1
      obtain ⟨st1₂, fIn₂, tag1₂, trIn₂, st26₂, fsBlk₂, tag26₂, trBlk₂, st27₂, fOut₂, tag27₂, trOut₂,
        hIn₂, hBlk₂, hOut₂, hEq2⟩ :=
        jRunTailProgOf_res_ok _ _ _ cfg.hdr treeTok.getRoot ver st0₂ H vv hInPt₂ hBlkPt₂ hOutPt₂ hFr2
      have hFramesEq : fIn₁ :: (fsBlk₁ ++ [fOut₁]) = fIn₂ :: (fsBlk₂ ++ [fOut₂]) := hEq1.symm.trans hEq2
      obtain ⟨hfInEq, hTailFrEq⟩ := List.cons.inj hFramesEq
      obtain ⟨hfsBlkEq, hfOutSing⟩ := List.append_inj' hTailFrEq rfl
      have hfOutEq : fOut₁ = fOut₂ := (List.cons.inj hfOutSing).1
      have hVis' := hvis hiLt
      -- Apply Stage `IN-C` determinism (yields `RunStateDetEq st1₁ st1₂` + opened TE provenance + `ptAt` eq).
      obtain ⟨hSt1, hTag1Eq, _, hTeOpen, hInPtEq⟩ :=
        jIncFixedProg_ptAt_det hL20 cs₁ cs₂ P0 s₁ s₂ hs₁ hs₂
          hSalts₁.2.1 hSalts₂.2.1 hSalts₁.2.2.1 hSalts₂.2.2.1
          hSalts₁.2.2.2.1 hSalts₂.2.2.2.1 hSalts₁.1 hSalts₂.1
          treeTok hSt0 H vv i.val hIn₁ hIn₂ hfInEq
          (hVis' (.inl .inA)) (hVis' (.inl (.segM ⟨0, by decide⟩))) (hVis' (.inl .inH))
      subst hTag1Eq
      -- Apply 26-Block chain determinism (yields `RunStateDetEq st26₁ st26₂` + `ptAt` eq).
      have hBlkBase0 : jBlkBase + jBlkLen * 0 = jBlkBase := by omega
      obtain ⟨hSt26, hTag26Eq, _, hBlkPtEq⟩ :=
        jBlkChainFixedProg_ptAt_det hL20 cs₁ cs₂ P0 s₁ s₂ hs₁ hs₂
          hSalts₁.2.2.2.2.1 hSalts₂.2.2.2.2.1
          hSalts₁.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.2.2.2.1
          H vv i.val hVis' blocks 0 (by decide) hSt1 tag1₁
          (by rw [hBlkBase0]; exact hBlk₁) (by rw [hBlkBase0]; exact hBlk₂) hfsBlkEq
      rw [hBlkBase0] at hBlkPtEq
      subst hTag26Eq
      -- Track `sourceSeal` invariance through `IN-C` and the 26-block chain into `OUT-C` via `B1ShapeIndep`!
      have hSt0Shape : RunStateShapeEq st0₁ st0₂ :=
        ⟨rfl, rfl, rfl, rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩,
          rfl, .nil, ⟨rfl, s₁.prepared.pairCount.trans s₂.prepared.pairCount.symm⟩,
          s₁.prepared.messageLength.trans s₂.prepared.messageLength.symm,
          s₁.prepared.pairCount.trans s₂.prepared.pairCount.symm⟩
      have hInShape := jIncFixedProg_res_shape_indep hL20 cfg ver ver cs₁ cs₂ hs₁ hs₂ treeTok treeTok true hSt0Shape H vv jInBase
      dsimp only at hInShape
      rw [← hP0Def] at hInShape
      obtain ⟨hSt1Shape, hSSIn₁, hSSIn₂⟩ :=
        hInShape.2.2.2.2 st1₁ fIn₁ tag1₁ st1₂ fIn₂ tag1₁ (congrArg Prod.fst hIn₁) (congrArg Prod.fst hIn₂)
      have hBlkShape := jBlkChainFixedProg_res_shape_indep hL20 cfg ver ver cs₁ cs₂ hs₁ hs₂ H vv blocks 0 (by decide) true hSt1Shape tag1₁ tag1₁ jBlkBase
      dsimp only at hBlkShape
      rw [← hP0Def] at hBlkShape
      obtain ⟨_, hSSBlk₁, hSSBlk₂⟩ :=
        hBlkShape.2.2.2 st26₁ fsBlk₁ tag26₁ st26₂ fsBlk₂ tag26₁ (congrArg Prod.fst hBlk₁) (congrArg Prod.fst hBlk₂)
      have hSS1 : st26₁.owner.sourceSeal = st0₁.owner.sourceSeal := hSSBlk₁.trans hSSIn₁
      have hSS2 : st26₂.owner.sourceSeal = st0₂.owner.sourceSeal := hSSBlk₂.trans hSSIn₂
      -- Apply Stage `OUT-C` determinism (yields opened `jointSrc` provenance + `ptAt` eq).
      obtain ⟨hSrcOpen, hOutPtEq⟩ :=
        jOutcFixedProg_ptAt_det hL20 cs₁ cs₂ P0 s₁ s₂ hs₁ hs₂
          hSalts₁.2.2.2.2.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          hSt26 tag26₁ H vv i.val
          (by rw [hSS1]; exact sourceWell_of_ok hs₁.jointSrcOk)
          (by rw [hSS2]; exact sourceWell_of_ok hs₂.jointSrcOk)
          (by rw [hSS1]; exact hOdSrc₁)
          (by rw [hSS2]; exact hOdSrc₂)
          (by rw [hSS1]; rfl) (by rw [hSS2]; rfl)
          (by rw [hSS1]; exact hOdRows₁) (by rw [hSS2]; exact hOdRows₂)
          (by rw [hSS1]; exact hOdSalts₁) (by rw [hSS2]; exact hOdSalts₂)
          hOut₁ hOut₂ hfOutEq hVis'
      -- Assemble full `p₁.ptAt H vv 0 i.val = p₂.ptAt H vv 0 i.val` across all 6 stages!
      have hPtEq : p₁.ptAt H vv 0 i.val = p₂.ptAt H vv 0 i.val := by
        have hb1 : 0 + jTeLen = jHdrBase := rfl
        have hb2 : jHdrBase + 7 = jSrcBase := rfl
        have hb3 : jSrcBase + jSrcLen = jInBase := rfl
        have hb4 : jInBase + jIncLen = jBlkBase := rfl
        have hb5 : jBlkBase + jBlkLen * blocks = jOutBase := rfl
        rw [hp1Def, hp2Def]
        unfold jRunFixedProg
        dsimp only
        rw [← hVerDef, ← hVerEq', ← hP0Def, ← hs1Def, ← hs2Def]
        refine ptAt_andThen_congr H vv hb1
          (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .te) s₁.token)
          (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl .te) s₂.token)
          hTokRes₁.symm hTokRes₂.symm
          (fun _ => commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ (.inl .te) s₁.token s₂.token H vv 0 i.val
            fun p hp => by
              have hmem := hVis' (.inl .te) p (by unfold jTreeBase jTeBase; exact hp)
              obtain ⟨hc, hs⟩ := hTeOpen p hmem
              exact ⟨hc, hs⟩)
          (fun _ => ?_)
        refine ptAt_andThen_congr H vv hb2
          (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver)
          (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver)
          (jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H vv).symm
          (jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H vv).symm
          (fun _ => rfl) (fun _ => ?_)
        refine ptAt_andThen_congr H vv hb3
          (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src
            shield3bOutJointGeo.src.maskWords srcRows₁ s₁.joint.sourceSalt)
          (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ (.inr .jointSrc) shield3bOutJointGeo.src
            shield3bOutJointGeo.src.maskWords srcRows₂ s₂.joint.sourceSalt)
          hSrcRes₁.symm hSrcRes₂.symm
          (fun _ => commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ (.inr .jointSrc)
            shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords
            srcRows₁ srcRows₂ s₁.joint.sourceSalt s₂.joint.sourceSalt H vv jSrcBase i.val
            fun p hp => by
              have hmem := hVis' (.inr .jointSrc) p (by unfold jTreeBase; exact hp)
              obtain ⟨hw, hs⟩ := hSrcOpen p hmem
              rw [hSS1, hSS2] at hw
              exact ⟨hw, hs⟩)
          (fun _ => ?_)
        unfold jRunTailProg jRunTailProgOf
        refine ptAt_andThen_congr H vv hb4 hInPt₁ hInPt₂ hIn₁.symm hIn₂.symm
          (fun _ => hInPtEq) (fun _ => ?_)
        dsimp only
        refine ptAt_andThen_congr H vv hb5 (hBlkPt₁ true st1₁ tag1₁) (hBlkPt₂ true st1₂ tag1₁)
          hBlk₁.symm hBlk₂.symm (fun _ => hBlkPtEq) (fun _ => ?_)
        dsimp only
        exact ptAt_andThen_congr H vv rfl (hOutPt₁ true st26₁ tag26₁) (hOutPt₂ true st26₂ tag26₁)
          hOut₁.symm hOut₂.symm (fun _ => hOutPtEq) (fun _ => ptAt_ret_congr H vv _ _ _ _)
      show (p₁.ptAt H (extend v) 0 i.val).getD _ = (p₂.ptAt H (extend v) 0 i.val).getD _
      rw [show extend v = vv from rfl, hPtEq]
  · -- `jRunPts ≤ i.val`: both `ptAt` return `none`, so both `ptsOf` return the same pad query.
    have hnone₁ : p₁.ptAt H (extend v) 0 i.val = none :=
      ptAt_none_of_slice H (extend v) hsp₁ (by omega)
    have hnone₂ : p₂.ptAt H (extend v) 0 i.val = none :=
      ptAt_none_of_slice H (extend v) hsp₂ (by omega)
    show (p₁.ptAt H (extend v) 0 i.val).getD _ = (p₂.ptAt H (extend v) 0 i.val).getD _
    rw [hnone₁, hnone₂]

end VisDet

/-! ## 3. Profile J v2 `FSModelD` (`jB1FM`) and Exact `.prove` Agreement (`jB1FM_prove`) -/

section ModelDef

open Classical

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Visible-point query function `vp` for `jB1FM`: explicit `jRefuseQ` on `jVisRefuse`, explicit `jPadQ`
for `i ≥ jRunPts`, and classical representative via `jRunFixedProg_vis_det` on accepting remaining points. -/
noncomputable def jVP {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (out : Option (ClsStmt Hdr) × Except Unit JFrames)
    (H : QB Lq → Dig) (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts) : QB Lq :=
  if i ∈ jVisRefuse then
    jRefuseQ Lq hL20 R cfg hdom hsh (outVerdict out) H v i
  else if hi : jRunPts ≤ i.val then
    jPadQ Lq hL20 i.val (v ⟨i.val - 1, by have := i.isLt; omega⟩)
  else if h : ∃ (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB),
      PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v = out then
    PProg.ptsOf (jPadQ Lq hL20)
      (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase h.choose h.choose_spec.choose) H v i
  else
    jPadQ Lq hL20 i.val default

theorem jVP_eq_refuseQ {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (out : Option (ClsStmt Hdr) × Except Unit JFrames)
    (H : QB Lq → Dig) (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts) (hi : i ∈ jVisRefuse) :
    jVP Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase rJ tJ rB tB out H v i =
      jRefuseQ Lq hL20 R cfg hdom hsh (outVerdict out) H v i := by
  unfold jVP; rw [ite_eq_left hi]

private theorem outVerdict_eq_of_fst {Hdr : Type}
    {out : Option (ClsStmt Hdr) × Except Unit JFrames} {hdr : Hdr} {root : Dig} {ver : ℕ}
    (h : out.1 = some ⟨hdr, root, ver⟩) : outVerdict out = ver := by
  unfold outVerdict; rw [h]

theorem jRunFixedProg_outVerdict {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (v : Fin jZKShape.pts → Dig) :
    outVerdict (PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v) =
      verdictOf x :=
  outVerdict_eq_of_fst
    ((jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).hpost (fun _ => default) (extend v) trivial)

theorem jB1FM_hvis {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB Lq → Dig) (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts)
    (hvis : jVis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v i) :
    PProg.ptsOf (jPadQ Lq hL20) (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) H v i =
      jVP Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase rJ tJ rB tB
        (PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v) H v i := by
  by_cases hRef : i ∈ jVisRefuse
  · rw [jVP_eq_refuseQ Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase rJ tJ rB tB _ H v i hRef,
        jRunFixedProg_outVerdict Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs v]
    exact jRunFixedProg_refuse_ptAt Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs H v i hRef
  · have hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v := by
      by_contra hna
      unfold jVis at hvis
      rw [ite_eq_right hna] at hvis
      exact hRef hvis
    have hvisAcc : jVisOnAccept v i := by
      unfold jVis at hvis
      rwa [ite_eq_left hacc] at hvis
    unfold jVP
    rw [ite_eq_right hRef]
    by_cases hge : jRunPts ≤ i.val
    · rw [dite_eq_left hge]
      have hsp := jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs
      have hnone : (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).ptAt H (extend v) 0 i.val = none :=
        ptAt_none_of_slice H (extend v) hsp (by omega)
      have hne0 : i.val ≠ 0 := by have := jRunPts_bounds.1; omega
      show ((jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).ptAt H (extend v) 0 i.val).getD _ = _
      rw [hnone, ite_eq_right hne0]
      simp only [Option.getD_none, extend, dite_eq_left (show i.val - 1 < jZKShape.pts by have := i.isLt; omega)]
    · rw [dite_eq_right hge]
      have hex : ∃ (x' : JAdmInput R) (cs' : JFullSaltedCoins rJ tJ rB tB),
          PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x' cs') v =
            PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v :=
        ⟨x, cs, rfl⟩
      rw [dite_eq_left hex]
      exact jRunFixedProg_vis_det Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0
        x hex.choose cs hex.choose_spec.choose H v hacc hex.choose_spec.choose_spec.symm i hvisAcc

/-- Opaque `FSModelD` builder from a whole-run `SliceSpecJ` (keeps `prog` opaque during `DepInD`/`PtLE` checking). -/
noncomputable def modelD_of_slice {X Out : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (prog : X → JFullSaltedCoins rJ tJ rB tB → PProg (QB Lq) Dig Out)
    (depF : (QB Lq → Dig) → Finset (QB Lq))
    (hdep_sep : ∀ H H', (∀ z ∈ (depF H : Set (QB Lq)), H z = H' z) →
      (depF H' : Set (QB Lq)) = (depF H : Set (QB Lq)))
    {nT nL nN : ℕ} {stIn : JTrTag → TrChainState 0} {stOut : JTrTag → TrChainState (0 + jRunPts)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {post : X → (QB Lq → Dig) → (ℕ → Dig) → Out → Prop}
    (hslice : ∀ x cs, SliceSpecJ Lq (fun H => (depF H : Set (QB Lq))) cs (prog x cs)
      0 jRunPts nT nL nN stIn stOut trees sched (fun _ _ => True) (post x))
    (vis : (Fin jZKShape.pts → Dig) → Fin jZKShape.pts → Prop)
    (vp : Out → (QB Lq → Dig) → (Fin jZKShape.pts → Dig) → Fin jZKShape.pts → QB Lq)
    (hvis : ∀ x cs H v i, vis v i →
      PProg.ptsOf (jPadQ Lq hL20) (prog x cs) H v i = vp (PProg.outOf (prog x cs) v) H v i) :
    FSModelD (QB Lq) Dig X (JFullSaltedCoins rJ tJ rB tB) Out :=
  modelD jZKShape.pts (jPadQ Lq hL20) prog (fun _ _ H => (depF H : Set (QB Lq)))
    (fun _ _ => hdep_sep) (fun x cs => (hslice x cs).hdepInD) vis vp hvis

/-- Opaque `.prove` agreement for `modelD_of_slice` (never unfolds `prog` during `PtLE` checking). -/
theorem modelD_of_slice_prove {X Out : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (prog : X → JFullSaltedCoins rJ tJ rB tB → PProg (QB Lq) Dig Out)
    (depF : (QB Lq → Dig) → Finset (QB Lq))
    (hdep_sep : ∀ H H', (∀ z ∈ (depF H : Set (QB Lq)), H z = H' z) →
      (depF H' : Set (QB Lq)) = (depF H : Set (QB Lq)))
    {nT nL nN : ℕ} {stIn : JTrTag → TrChainState 0} {stOut : JTrTag → TrChainState (0 + jRunPts)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {post : X → (QB Lq → Dig) → (ℕ → Dig) → Out → Prop}
    (hslice : ∀ x cs, SliceSpecJ Lq (fun H => (depF H : Set (QB Lq))) cs (prog x cs)
      0 jRunPts nT nL nN stIn stOut trees sched (fun _ _ => True) (post x))
    (vis : (Fin jZKShape.pts → Dig) → Fin jZKShape.pts → Prop)
    (vp : Out → (QB Lq → Dig) → (Fin jZKShape.pts → Dig) → Fin jZKShape.pts → QB Lq)
    (hvis : ∀ x cs H v i, vis v i →
      PProg.ptsOf (jPadQ Lq hL20) (prog x cs) H v i = vp (PProg.outOf (prog x cs) v) H v i)
    (G : QB Lq → Dig) (x : X) (cs : JFullSaltedCoins rJ tJ rB tB)
    (hres : ∀ H' v, (prog x cs).res H' v 0 = (prog x cs).res (fun _ => default) v 0) :
    (modelD_of_slice hL20 prog depF hdep_sep hslice vis vp hvis).prove G x cs = (prog x cs).run G :=
  modelD_prove jZKShape.pts (jPadQ Lq hL20) prog (fun _ _ H => (depF H : Set (QB Lq)))
    (fun _ _ => hdep_sep) (fun x cs => (hslice x cs).hdepInD) vis vp hvis G x cs
    (ptLE_of_ptLen (hslice x cs).hptLen jRunPts_bounds.2.1) hres

/-- **Profile J v2 oracle-dependent `FSModelD` (`jB1FM`)** on admissible inputs `JAdmInput R`
and full salted coins `JFullSaltedCoins rJ tJ rB tB`. -/
noncomputable def jB1FM {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    FSModelD (QB Lq) Dig (JAdmInput R) (JFullSaltedCoins rJ tJ rB tB)
      (Option (ClsStmt Hdr) × Except Unit JFrames) :=
  modelD_of_slice hL20
    (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase)
    (jDepFinset hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh)
    (jDepFinset_sep hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh)
    (jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase)
    (jVis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB)
    (jVP Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase rJ tJ rB tB)
    (jB1FM_hvis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0)

/-- **Exact `.prove` agreement**: `(jB1FM ...).prove G x cs` equals
`(jDeployedShieldProtocolS ...).prove G () x.1 cs` for every oracle `G`, admissible input `x`,
and full salted coins `cs`. -/
theorem jB1FM_prove {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hPins : JConfigPinsS R cfg)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hfit : 64 + ((cfg.hw cfg.hdr).shape.length + (cfg.hw cfg.hdr).params.length + (cfg.hw cfg.hdr).chunk.length + 84) ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (G : QB Lq → Dig) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom
        (by have : abLabShape.length ≤ 100 := (by decide); omega) dBase hx0 rJ tJ rB tB).prove G x cs =
      (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () x.1 cs := by
  have hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq := by
    have : abLabShape.length ≤ 100 := (by decide); omega
  exact (modelD_of_slice_prove hL20
    (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase)
    (jDepFinset hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh)
    (jDepFinset_sep hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh)
    (jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase)
    (jVis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB)
    (jVP Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase rJ tJ rB tB)
    (jB1FM_hvis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0)
    G x cs
    (fun H' v => jRunFixedProg_resIndepH hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs H' (fun _ => default) v 0)).trans
    (jRunFixedProg_run Lq hL20 R hR hWeights hIn hOut cfg hPins hdom hfit dBase x cs G)

end ModelDef

/-! ## 4. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

private def fxHdr0 : Fin jZKShape.pts :=
  finOfRunPt jHdrBase (jHdrBase_add_lt_run 0 (by decide))

private def fxZero : Fin jZKShape.pts :=
  finOfRunPt 0 (lt_of_lt_of_le Nat.zero_lt_one jRunPts_bounds.1)

theorem b1FSModel_fixture :
    fxHdr0 ∈ jVisRefuse ∧
    jTeRootFin ∈ jRefDep ∧
    jTeRootFin ∉ jVisRefuse ∧
    fxZero ∉ jRefDep ∧
    (∀ i ∈ jRefDep, i.val + 1 < jRunPts) := by
  refine ⟨?_, Finset.mem_insert_self _ _, ?_, ?_, jRefDep_lt⟩
  · rw [mem_jVisRefuse_iff]
    dsimp only [fxHdr0, finOfRunPt]
    exact Or.inl ⟨le_rfl, by have := jHdrBase_val; have := jSrcBase_val; omega⟩
  · rw [mem_jVisRefuse_iff]
    have h1 := jTeRootIdx_val; have h2 := jHdrBase_val; have h3 := jSrcBase_val; have h4 := jInBase_val
    dsimp only [jTeRootFin, finOfRunPt]; intro h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rw [mem_jRefDep_iff]
    have h1 := jTeRootIdx_val; have h2 := jHdrBase_val; have h3 := jSrcBase_val; have h4 := jInBase_val
    dsimp only [fxZero, finOfRunPt]; intro h; rcases h with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin jZKShape.pts
  premises i := i ∈ jVisRefuse
  honestAccepts i := i ∈ jVisRefuse ∧ i ∈ jRefDep ∧ i.val + 1 < jRunPts

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fxHdr0, b1FSModel_fixture.1, b1FSModel_fixture.1,
    jVisRefuse_subset_jRefDep b1FSModel_fixture.1,
    jRefDep_lt fxHdr0 (jVisRefuse_subset_jRefDep b1FSModel_fixture.1)⟩

theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts jTeRootFin :=
  fun h => b1FSModel_fixture.2.2.1 h.1

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1FSModel
