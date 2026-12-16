/-
Route (b1), D110, piece [D], `D2`: segment `27` (OUT-C): the input half's slot polynomials `f`, their individual
degree and vanishing cube sums (`hf`, `hstd`) and the host identity (`hsumH`), at J's own OUT-C parameters (rule
`lrV2`), at EVERY admissible input and EVERY Level-1 coin, with the host coefficients `νOut₂`, `νOut₄` read from the
answers.

`f e ω₁ t` is J's installed slot polynomial (`ConcreteSlots.slotPolynomial`) at the configuration's OUT-C slot
parameters and log, with
* the legacy OUT-C reader `outcCsL` (J's reader `jOutAssign` agrees with it on every commitment,
  `OutcSlotsJ.jOutAssign_agrees`) at the OUT-C witness of the input `e` (`outcWitness_of_adm`, whose verdict is the
  instance's) and the OUT-C randomness of `drL1 ω₁` (the draws with the Level-1 coins installed), at the `(γ, α)` the
  answers give (`OutcV.bga` of the two head draws);
* the selected lane's plane `scheduledPlane (prepare traj pr) .outC` (it holds the final trajectory state of `e`,
  `OutcSlot0J.planeIsOut_prepare` with `shdU1_blkState_last`) and the Level-1 pair at the selected lane's site;
* the slot definition `loopDf` that `define` returns on the slot's answer-read history and draws;
cast to `shdP_L2Spec 27`'s variable counts.

J's OUT-C parameters are the legacy `shdVo`'s up to the two opening-check fields (`ZkSD2OutV.outcV_bp_withV`; one-sided,
no OUT-C `bp` defeq is asked). Slots `1`-`7` are unselected (`slotPolynomial_none_eq`), so the legacy
`outc_slot{1..7}_arith` apply; slots `4`, `5`, `6` read the code-checked guard `outcAlphaBad = false`
(`outcAlpha_ne_u8K`). Slot `0` is selected: `OutcSlot0J.outc_slot0_poly_eq` (ghost boundary table at mask row `32`).

The check (record plan): the host coefficients are the draws at positions `5` of slot `2` and `llo + 2 = 14` of slot
`4`. Both the draw counts and the slot offsets of J's OUT-C parameters are the fixed schedule's `cCfg.output.bp`'s at
EVERY verdict (`StgSame`, `outDr_fixed`), so `νOut2Of u`, `νOut4Of u` are read at the fixed schedule and do not depend
on the verdict. NO FINDING.

* generic (`V : OutcV` with the legacy public data, geometry and dimensions): `vO_bp`, `legacy_poly`, `vO_slot0`,
  `vO_priv`, `vO_slot2`, `vO_slot4`, `vO_sa`;
* objects: `outChU`, `outB0`, `outBp`, `outHistU`, `outDfU`, `outWit`, `outWit_v`, `outRndL1`, `outAsgL1`, `outPlaneL1`,
  `outPolyL1`, `jOut_log`, `outAtLog`, `outV_premises`;
* hosts: **`νOut2Of`**, **`νOut4Of`**, `outDr_fixed`;
* **`outPolyL1_facts`** (every slot's degree and cube sum);
* segment: `segP_27`, `outN_eq`, `outD_eq`, **`outFL1`**, `out_kind_sa`, `out_kind_host`, `out_hosts2`, `out_hosts4`,
  **`outFL1_facts`** (`hf`, `hstd`), **`outFL1_hsumH`** (at any host coefficients with `νOut₂ = νOut2Of u`,
  `νOut₄ = νOut4Of u`);
* **`out_premises_of_jAccepts`**: the guard and `define` premises from `jAccepts .. v` at every verdict with an
  admissible input.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): slot `2`'s host list is `[(1, ν₂)]`; failure control
(`nonVacuity_discriminates`): slot `4`'s is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2OutV
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2BlkS
import ZK60Formal.Lib.SegmentRun.JHonest.OutcSlot0J

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.HonestShieldU1 (shdU1_blkState shdU1_blkState_last)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.OutcSlotsJ (outcCsL tb0 jOutcSel_ne0)
open ZK60.Lib.SegmentRun.JHonest.OutcSlot0J (PlaneIsOut ghostBnd ghostTB outc_slotShape0 outc_slotN0
  outc_slot0_poly_eq planeIsOut_prepare)
open ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ (facts_cast)
open ZK60.Lib.SegmentRun.JHonest.LoopArithJ (slotPolynomial_none_eq)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic jOutBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn (shieldConfigR_outc_stgSame)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (outcHeadCh outcSlotBase)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (DefOk loopDf loopDf_spec loopHist slotDr)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segP segP_slotN)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (withV draws_withV define_withV slotD_withV slotPolynomial_withV)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutV (outcV_bp_withV jOutV_eq outcVR_pub_nf outcVR_geo_nf outcVR_blk_nf
  outcV_pub_nf outcV_geo_nf outcV_blk_nf jOut_bp_withV)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (pairsL1 srcL1 incTraj incCfg dInst_stmt slotDr_len slotDr_canon
  admOf verdictOf_admOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (drL1 pairAt segP_slotD)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (cubeSum_castN)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkS (pairAt_canon indDeg_castN)

/-! ## 1. The slot facts, generically over an OUT-C verifier with the legacy public data -/

section Gen

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wd : Dig) (row : ℕ) {x : shieldS0.Tok → ℕ}
  (w : OutcWitness Rp x) (rnd : OutcRand) (V : OutcV)
  (hp : V.pub = (shdVo tag Rp wd row w.v).pub) (hg : V.geo = (shdVo tag Rp wd row w.v).geo)
  (hb : V.blk = (shdVo tag Rp wd row w.v).blk)

include hp hg hb in
/-- `V`'s slot parameters are the legacy ones up to the two opening-check fields. -/
theorem vO_bp : V.bp = withV (shdVo tag Rp wd row w.v).bp V.maskVerify V.pcsVerify :=
  outcV_bp_withV V _ hp hg hb

/-- Off slot `0`, J's slot polynomial at the legacy parameters on the legacy reader is the legacy `slotPolyK`. -/
theorem legacy_poly (s : ℕ) (hs : s ≠ 0) (gamma alpha : Fp2) (plane : Lane → List Fp) (pair : Fp2)
    (df : SlotDef) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (shdVo tag Rp wd row w.v).bp 14)
        (outcCsL Rp w rnd gamma alpha) (jOutcSel s) plane pair s df =
      slotPolyK (shdVo tag Rp wd row w.v).bp (fun _ => 14) (outcCsL Rp w rnd gamma alpha) s df := by
  rw [jOutcSel_ne0 s hs]
  exact slotPolynomial_none_eq _ (fun _ => 14) s _ _ plane pair df (fun _ _ _ => rfl)

include hp hg hb in
/-- **Slot `0` (selected)**: individual degree and vanishing cube sum, on a plane holding the final state `w.y25` and
a canonical pair. -/
theorem vO_slot0 (hist : Hist) (dr : List Fp2) (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog V.bp 14).define 0 hist dr = .ok df) (plane : Lane → List Fp)
    (hfit : 524288 ≤ (plane .input).length) (hPl : PlaneIsOut w.y25 (plane .input)) (pair : Fp2)
    (hpair : pair.Canon) :
    IndDegLE (slotD V.bp 0) (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog V.bp 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) (jOutcSel 0) plane pair 0 df) ∧
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog V.bp 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) (jOutcSel 0) plane pair 0 df) = 0 := by
  rw [vO_bp tag Rp wd row w V hp hg hb, define_withV] at hdef
  rw [vO_bp tag Rp wd row w V hp hg hb, slotD_withV, slotPolynomial_withV]
  have hd : outcDefIO (rcVerdict (shdP_outcPub Rp wd) w.v) (shdP_outcGeo row) dr = .ok df := hdef
  obtain ⟨df', hd'⟩ : ∃ df', outcDefIO (rcVerdict (shdP_outcPub Rp wd) w.v) (shdP_outcGeo 32) dr = .ok df' :=
    ⟨_, outcDefIO_ok _ _ dr⟩
  obtain ⟨hdeg, hz, -, -⟩ := outc_slot0_arith tag Rp wd 32 w (ghostTB w.y25 pair)
    (shdP_outcBndTable_spec w.y25 Rp.row (ghostBnd pair)) rnd hist.gamma hist.alpha dr hdrCan df' hd'
  have hfc := facts_cast _ _ (outc_slotN0 tag Rp wd row 32 w.v) _ 2 hdeg hz
  have hd2 : slotD (shdVo tag Rp wd row w.v).bp 0 = 2 := by
    unfold slotD
    rw [outc_slotShape0]
  rw [outc_slot0_poly_eq tag Rp wd row w rnd hist.gamma hist.alpha _ (fun _ _ _ => rfl) plane hfit hPl pair hpair dr
    df df' hd hd', hd2]
  exact hfc

include hp hg hb in
/-- **Slots `1`, `3` (private)**: individual degree, and the cube sum is the private sum `outcPrivSum`. -/
theorem vO_priv (hOut : Rp.out.Valid) (s : ℕ) (hs : s = 1 ∨ s = 3) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdef : (atLog V.bp 14).define s hist dr = .ok df) (plane : Lane → List Fp) (pair : Fp2) :
    IndDegLE (slotD V.bp s) (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog V.bp 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) (jOutcSel s) plane pair s df) ∧
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog V.bp 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) (jOutcSel s) plane pair s df) = outcPrivSum Rp w s := by
  rw [vO_bp tag Rp wd row w V hp hg hb, define_withV] at hdef
  rw [vO_bp tag Rp wd row w V hp hg hb, slotD_withV, slotPolynomial_withV,
    legacy_poly tag Rp wd row w rnd s (by omega)]
  rcases hs with rfl | rfl
  · obtain ⟨hdeg, hz, -, -⟩ := outc_slot1_arith tag Rp wd row w tb0 rnd hist.gamma hist.alpha df hdef
    have hD : slotD (shdVo tag Rp wd row w.v).bp 1 = 4 := by
      unfold slotD
      rw [shdP_outc_slotShape]
      rfl
    rw [hD]
    exact ⟨hdeg, hz⟩
  · obtain ⟨hdeg, hz, -, -⟩ := outc_slot3_arith tag Rp hOut wd row w tb0 rnd hist.gamma hist.alpha df hdef
    have hD : slotD (shdVo tag Rp wd row w.v).bp 3 = 2 := by
      unfold slotD
      rw [shdP_outc_slotShape]
      rfl
    rw [hD]
    exact ⟨hdeg, hz⟩

include hp hg hb in
/-- **Slot `2` (host of `1`)**: individual degree, and the cube sum is draw `5` times slot `1`'s private sum. -/
theorem vO_slot2 (hOut : Rp.out.Valid) (hist : Hist) (dr : List Fp2) (hdrLen : dr.length = V.bp.draws 2)
    (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef) (hdef : (atLog V.bp 14).define 2 hist dr = .ok df)
    (plane : Lane → List Fp) (pair : Fp2) :
    IndDegLE (slotD V.bp 2) (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog V.bp 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) (jOutcSel 2) plane pair 2 df) ∧
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog V.bp 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) (jOutcSel 2) plane pair 2 df) =
        (dr.getD 5 Fp2.zero).toK shdP_U * outcPrivSum Rp w 1 := by
  rw [vO_bp tag Rp wd row w V hp hg hb, draws_withV] at hdrLen
  rw [vO_bp tag Rp wd row w V hp hg hb, define_withV] at hdef
  rw [vO_bp tag Rp wd row w V hp hg hb, slotD_withV, slotPolynomial_withV,
    legacy_poly tag Rp wd row w rnd 2 (by norm_num)]
  have hdl : dr.length = 7 := by rw [hdrLen]; rfl
  obtain ⟨hdeg, hz, -, -⟩ := outc_slot2_arith tag Rp hOut wd row w tb0 rnd hist.gamma hist.alpha dr hdl hdrCan df hdef
  have hD : slotD (shdVo tag Rp wd row w.v).bp 2 = 3 := by
    unfold slotD
    rw [shdP_outc_slotShape]
    rfl
  rw [hD]
  exact ⟨hdeg, hz⟩

include hp hg hb in
/-- **Slot `4` (host of `3`)**: individual degree, and the cube sum is draw `14` times slot `3`'s private sum, under
the `α` guard. -/
theorem vO_slot4 (hOut : Rp.out.Valid) (hist : Hist) (halphaCan : hist.alpha.Canon)
    (halphaNe : ∀ z : ℕ, z < 256 →
      hist.alpha.toK shdP_U ≠ (z : shdP_K) + (hist.gamma.mulBase (Fp.new (UInt64.ofNat StageV.tagU8))).toK shdP_U)
    (dr : List Fp2) (hdrLen : dr.length = V.bp.draws 4) (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog V.bp 14).define 4 hist dr = .ok df) (plane : Lane → List Fp) (pair : Fp2) :
    IndDegLE (slotD V.bp 4) (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog V.bp 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) (jOutcSel 4) plane pair 4 df) ∧
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog V.bp 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) (jOutcSel 4) plane pair 4 df) =
        (dr.getD 14 Fp2.zero).toK shdP_U * outcPrivSum Rp w 3 := by
  rw [vO_bp tag Rp wd row w V hp hg hb, draws_withV] at hdrLen
  rw [vO_bp tag Rp wd row w V hp hg hb, define_withV] at hdef
  rw [vO_bp tag Rp wd row w V hp hg hb, slotD_withV, slotPolynomial_withV,
    legacy_poly tag Rp wd row w rnd 4 (by norm_num)]
  have hdl : dr.length = 15 := by
    rw [hdrLen]
    show (rcVerdict (shdP_outcPub Rp wd) w.v).llo + 2 + 1 = 15
    have h : (shdP_outcPub Rp wd).llo = 12 := (shdP_outcPub_logs Rp wd).1
    exact congrArg (· + 2 + 1) h
  obtain ⟨hdeg, hz, -, -⟩ := outc_slot4_arith tag Rp hOut wd row w tb0 rnd hist halphaCan halphaNe dr hdl hdrCan df
    hdef
  have hD : slotD (shdVo tag Rp wd row w.v).bp 4 = 4 := by
    unfold slotD
    rw [shdP_outc_slotShape]
    rfl
  rw [hD]
  exact ⟨hdeg, hz⟩

include hp hg hb in
/-- **Slots `5`, `6`, `7` (standalone)**: individual degree and vanishing cube sum, under the `α` guard. -/
theorem vO_sa (hOut : Rp.out.Valid) (hist : Hist) (halphaCan : hist.alpha.Canon)
    (halphaNe : ∀ z : ℕ, z < 256 →
      hist.alpha.toK shdP_U ≠ (z : shdP_K) + (hist.gamma.mulBase (Fp.new (UInt64.ofNat StageV.tagU8))).toK shdP_U)
    (s : ℕ) (hs : s = 5 ∨ s = 6 ∨ s = 7) (dr : List Fp2) (hdrLen : dr.length = V.bp.draws s)
    (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef) (hdef : (atLog V.bp 14).define s hist dr = .ok df)
    (plane : Lane → List Fp) (pair : Fp2) :
    IndDegLE (slotD V.bp s) (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog V.bp 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) (jOutcSel s) plane pair s df) ∧
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog V.bp 14)
        (outcCsL Rp w rnd hist.gamma hist.alpha) (jOutcSel s) plane pair s df) = 0 := by
  rw [vO_bp tag Rp wd row w V hp hg hb, draws_withV] at hdrLen
  rw [vO_bp tag Rp wd row w V hp hg hb, define_withV] at hdef
  rw [vO_bp tag Rp wd row w V hp hg hb, slotD_withV, slotPolynomial_withV,
    legacy_poly tag Rp wd row w rnd s (by omega)]
  rcases hs with rfl | rfl | rfl
  · have hdl : dr.length = 23 := by
      rw [hdrLen]
      show (rcVerdict (shdP_outcPub Rp wd) w.v).ldo + 10 + 1 = 23
      have h : (shdP_outcPub Rp wd).ldo = 12 := (shdP_outcPub_logs Rp wd).2.1
      exact congrArg (· + 10 + 1) h
    obtain ⟨hdeg, hz, -, -⟩ := outc_slot5_arith tag Rp hOut wd row w tb0 rnd hist halphaCan halphaNe dr hdl hdrCan
      df hdef
    have hD : slotD (shdVo tag Rp wd row w.v).bp 5 = 5 := by
      unfold slotD
      rw [shdP_outc_slotShape]
      rfl
    rw [hD]
    exact ⟨hdeg, hz⟩
  · have hdl : dr.length = 15 := by
      rw [hdrLen]
      show (rcVerdict (shdP_outcPub Rp wd) w.v).ltab + 2 + 1 = 15
      have h : (shdP_outcPub Rp wd).ltab = 12 := (shdP_outcPub_logs Rp wd).2.2.1
      exact congrArg (· + 2 + 1) h
    obtain ⟨hdeg, hz, -, -⟩ := outc_slot6_arith tag Rp wd row w tb0 rnd hist halphaCan halphaNe dr hdl hdrCan df
      hdef
    have hD : slotD (shdVo tag Rp wd row w.v).bp 6 = 3 := by
      unfold slotD
      rw [shdP_outc_slotShape]
      rfl
    rw [hD]
    exact ⟨hdeg, hz⟩
  · obtain ⟨hdeg, hz, -, -⟩ := outc_slot7_arith tag Rp wd row w tb0 rnd hist.gamma hist.alpha df hdef
    have hD : slotD (shdVo tag Rp wd row w.v).bp 7 = 2 := by
      unfold slotD
      rw [shdP_outc_slotShape]
      rfl
    rw [hD]
    exact ⟨hdeg, hz⟩

end Gen

/-! ## 2. The input half's objects at J's OUT-C parameters -/

section Objects

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- OUT-C's two head draws read from the answers. -/
abbrev outChU (u : ℕ → Dig) : List Fp2 := outcHeadCh (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) u jOutBase

/-- The start of OUT-C's slot loop in the answers. -/
abbrev outB0 : ℕ := outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase

/-- J's OUT-C slot parameters at the verdict `vd`. -/
noncomputable abbrev outBp (vd : ℕ) : BlockParams := (incCfg cfg vd).output.bp

/-- Slot `t`'s history read from the answers. -/
noncomputable def outHistU (vd : ℕ) (u : ℕ → Dig) (t : ℕ) : Hist :=
  loopHist (outBp cfg vd) u (OutcV.bga (outChU u)).1 (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2 [] outB0 0 t

/-- Slot `t`'s definition read from the answers. -/
noncomputable def outDfU (vd : ℕ) (u : ℕ → Dig) (t : ℕ) : SlotDef :=
  loopDf (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) u (OutcV.bga (outChU u)).1 (OutcV.bga (outChU u)).2.1
    (OutcV.bga (outChU u)).2.2 [] outB0 0 t

/-- The OUT-C witness of the input `e`. -/
noncomputable def outWit (vd : ℕ) (e : AdmissibleFor R vd) : OutcWitness R e.1 :=
  outcWitness_of_adm R hOut e.1 ⟨vd, e.2⟩

/-- The OUT-C witness's verdict is `vd`. -/
theorem outWit_v (vd : ℕ) (e : AdmissibleFor R vd) : (outWit hOut vd e).v = vd :=
  Option.some.inj ((outWit hOut vd e).hv_spec.symm.trans e.2)

/-- OUT-C's table randomness from the installed draws. -/
noncomputable def outRndL1 (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) : OutcRand :=
  (drL1 dBase l2₀ ω₁).output

/-- OUT-C's claim reader at the input, the Level-1 coins and the answers. -/
noncomputable def outAsgL1 (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (u : ℕ → Dig) : Block.Cm → Block.ZClaim → shdP_K :=
  outcCsL R (outWit hOut vd e) (outRndL1 dBase l2₀ ω₁) (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2

/-- OUT-C's selected lane planes at the input and the Level-1 pair coins. -/
noncomputable def outPlaneL1 (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) :
    Lane → List Fp :=
  ConcreteSlots.scheduledPlane (srcL1 (incTraj hR hWeights hIn vd e) ω₁) .outC

/-- **J's installed OUT-C slot polynomial** at the input, the Level-1 coins and the answers. -/
noncomputable def outPolyL1 (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (u : ℕ → Dig) (t : ℕ) :=
  ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN)
    (outAsgL1 hOut dBase l2₀ vd e ω₁ u) (jOutcSel t) (outPlaneL1 hR hWeights hIn vd e ω₁)
    (pairAt ω₁ .outC (jOutcSel t)) t (outDfU cfg vd u t)

/-- J's OUT-C slot log is `14` (one-sided, at any instance). -/
theorem jOut_log (P : ShieldInstance) : (shieldConfigR lrV2 P).output.bp.endpointLogN = 14 := by
  rw [jOut_bp_withV]
  rfl

theorem outAtLog (vd : ℕ) : atLog (outBp cfg vd) (outBp cfg vd).endpointLogN = atLog (outBp cfg vd) 14 :=
  congrArg (atLog (outBp cfg vd)) (jOut_log _)

/-- J's OUT-C verifier has the legacy public data, geometry and dimensions at the witness's verdict. -/
theorem outV_premises (vd : ℕ) (e : AdmissibleFor R vd) :
    (incCfg cfg vd).output.pub = (shdVo (dInstStatic cfg vd).stageTag R (dInstStatic cfg vd).weightsDigest
        (dInstStatic cfg vd).outRow (outWit hOut vd e).v).pub ∧
      (incCfg cfg vd).output.geo = (shdVo (dInstStatic cfg vd).stageTag R (dInstStatic cfg vd).weightsDigest
        (dInstStatic cfg vd).outRow (outWit hOut vd e).v).geo ∧
      (incCfg cfg vd).output.blk = (shdVo (dInstStatic cfg vd).stageTag R (dInstStatic cfg vd).weightsDigest
        (dInstStatic cfg vd).outRow (outWit hOut vd e).v).blk := by
  rw [outWit_v hOut vd e]
  refine ⟨?_, (congrArg OutcV.geo (jOutV_eq lrV2 (dInstStatic cfg vd))).trans
      ((outcVR_geo_nf ..).trans (outcV_geo_nf ..).symm),
    (congrArg OutcV.blk (jOutV_eq lrV2 (dInstStatic cfg vd))).trans
      ((outcVR_blk_nf ..).trans (outcV_blk_nf ..).symm)⟩
  refine (congrArg OutcV.pub (jOutV_eq lrV2 (dInstStatic cfg vd))).trans ((outcVR_pub_nf ..).trans ?_)
  rw [dInst_stmt cfg vd]
  rfl

theorem outChU_canon (u : ℕ → Dig) : ∀ a ∈ outChU u, a.Canon := by
  intro a ha
  simp only [outChU, outcHeadCh, List.mem_map] at ha
  obtain ⟨k, -, rfl⟩ := ha
  exact challengeFp2Of_canon _

end Objects

/-! ## 3. The host coefficients, read from the answers at the fixed schedule -/

section Hosts

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **`νOut₂`**: draw `5` of slot `2`'s define draws (the hosted coefficient of slot `1`), at the fixed schedule. -/
noncomputable def νOut2Of (u : ℕ → Dig) : shdP_K :=
  ((slotDr cCfg.output.bp u (outB0 + slotsFixedLen cCfg.output.bp 0 2) 2).getD 5 Fp2.zero).toK shdP_U

/-- **`νOut₄`**: draw `14` (`llo + 2`) of slot `4`'s define draws (the hosted coefficient of slot `3`), at the fixed
schedule. -/
noncomputable def νOut4Of (u : ℕ → Dig) : shdP_K :=
  ((slotDr cCfg.output.bp u (outB0 + slotsFixedLen cCfg.output.bp 0 4) 4).getD 14 Fp2.zero).toK shdP_U

/-- **The check: J's OUT-C define draws sit at the fixed schedule's positions at EVERY verdict.** -/
theorem outDr_fixed (vd : ℕ) (u : ℕ → Dig) (t : ℕ) :
    slotDr (outBp cfg vd) u (outB0 + slotsFixedLen (outBp cfg vd) 0 t) t =
      slotDr cCfg.output.bp u (outB0 + slotsFixedLen cCfg.output.bp 0 t) t := by
  have hs : StgSame (outBp cfg vd) cCfg.output.bp := shieldConfigR_outc_stgSame _
  rw [slotsFixedLen_of_stgSame hs]
  unfold slotDr
  rw [hs.1]

end Hosts

/-! ## 4. The slot facts at J -/

section Facts

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **OUT-C's slot facts at every input, Level-1 coin and slot**, from the code-checked `α` guard and `define`
success (both read off an accepted run): individual degree; cube sum `0` at the standalone slots `0`, `5`, `6`, `7`;
the private sums at `1`, `3`; the host identities at `2`, `4` with the answer-read coefficients. -/
theorem outPolyL1_facts (vd : ℕ) (u : ℕ → Dig) (hbad : outcAlphaBad (outChU u) = false)
    (hdef : ∀ j, j < 8 → DefOk (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) u (OutcV.bga (outChU u)).1
      (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2 [] outB0 0 j)
    (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : ℕ) (ht : t < 8) :
    IndDegLE (slotD (outBp cfg vd) t) (outPolyL1 hR hWeights hIn hOut cfg dBase l2₀ vd e ω₁ u t) ∧
      ((t = 0 ∨ t = 5 ∨ t = 6 ∨ t = 7) → cubeSum (outPolyL1 hR hWeights hIn hOut cfg dBase l2₀ vd e ω₁ u t) = 0) ∧
      ((t = 1 ∨ t = 3) →
        cubeSum (outPolyL1 hR hWeights hIn hOut cfg dBase l2₀ vd e ω₁ u t) = outcPrivSum R (outWit hOut vd e) t) ∧
      (t = 2 → cubeSum (outPolyL1 hR hWeights hIn hOut cfg dBase l2₀ vd e ω₁ u t) =
        νOut2Of u * outcPrivSum R (outWit hOut vd e) 1) ∧
      (t = 4 → cubeSum (outPolyL1 hR hWeights hIn hOut cfg dBase l2₀ vd e ω₁ u t) =
        νOut4Of u * outcPrivSum R (outWit hOut vd e) 3) := by
  obtain ⟨hp, hg, hb⟩ := outV_premises hOut cfg vd e
  have hd0 := loopDf_spec (hdef t ht)
  rw [Nat.zero_add] at hd0
  have hd1 : (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN).define t (outHistU cfg vd u t)
      (slotDr (outBp cfg vd) u (outB0 + slotsFixedLen (outBp cfg vd) 0 t) t) = .ok (outDfU cfg vd u t) := hd0
  rw [outAtLog cfg vd] at hd1
  have hdrLen := slotDr_len (outBp cfg vd) u (outB0 + slotsFixedLen (outBp cfg vd) 0 t) t
  have hdrCan := slotDr_canon (outBp cfg vd) u (outB0 + slotsFixedLen (outBp cfg vd) 0 t) t
  have hαc : (outHistU cfg vd u t).alpha.Canon := Fp2.canon_getD (outChU_canon u) 1
  have hαn : ∀ z : ℕ, z < 256 → (outHistU cfg vd u t).alpha.toK shdP_U ≠
      (z : shdP_K) + ((outHistU cfg vd u t).gamma.mulBase (Fp.new (UInt64.ofNat StageV.tagU8))).toK shdP_U :=
    fun z hz => outcAlpha_ne_u8K (outChU u) (outChU_canon u) hbad z hz
  unfold outPolyL1
  rw [outAtLog cfg vd]
  have hcase : t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 2 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hPl := planeIsOut_prepare (outWit hOut vd e).y25 (incTraj hR hWeights hIn vd e) (pairsL1 ω₁)
      (fun p => congrFun (shdU1_blkState_last R hR hWeights hIn hOut e.1 ⟨vd, e.2⟩) p)
    obtain ⟨h1, h2⟩ := vO_slot0 _ R _ _ (outWit hOut vd e) (outRndL1 dBase l2₀ ω₁) (incCfg cfg vd).output hp hg hb
      (outHistU cfg vd u 0) _ hdrCan _ hd1 (outPlaneL1 hR hWeights hIn vd e ω₁) hPl.2 hPl.1 _
      (pairAt_canon ω₁ .outC (jOutcSel 0))
    exact ⟨h1, fun _ => h2, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · obtain ⟨h1, h2⟩ := vO_priv _ R _ _ (outWit hOut vd e) (outRndL1 dBase l2₀ ω₁) (incCfg cfg vd).output hp hg hb hOut 1
      (Or.inl rfl) (outHistU cfg vd u 1) _ _ hd1 (outPlaneL1 hR hWeights hIn vd e ω₁) (pairAt ω₁ .outC (jOutcSel 1))
    exact ⟨h1, fun h => absurd h (by omega), fun _ => h2, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · obtain ⟨h1, h2⟩ := vO_priv _ R _ _ (outWit hOut vd e) (outRndL1 dBase l2₀ ω₁) (incCfg cfg vd).output hp hg hb hOut 3
      (Or.inr rfl) (outHistU cfg vd u 3) _ _ hd1 (outPlaneL1 hR hWeights hIn vd e ω₁) (pairAt ω₁ .outC (jOutcSel 3))
    exact ⟨h1, fun h => absurd h (by omega), fun _ => h2, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · obtain ⟨h1, h2⟩ := vO_slot2 _ R _ _ (outWit hOut vd e) (outRndL1 dBase l2₀ ω₁) (incCfg cfg vd).output hp hg hb hOut
      (outHistU cfg vd u 2) _ hdrLen hdrCan _ hd1 (outPlaneL1 hR hWeights hIn vd e ω₁) (pairAt ω₁ .outC (jOutcSel 2))
    rw [outDr_fixed cfg vd u 2] at h2
    exact ⟨h1, fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => h2, fun h => absurd h (by omega)⟩
  · obtain ⟨h1, h2⟩ := vO_slot4 _ R _ _ (outWit hOut vd e) (outRndL1 dBase l2₀ ω₁) (incCfg cfg vd).output hp hg hb hOut
      (outHistU cfg vd u 4) hαc hαn _ hdrLen hdrCan _ hd1 (outPlaneL1 hR hWeights hIn vd e ω₁)
      (pairAt ω₁ .outC (jOutcSel 4))
    rw [outDr_fixed cfg vd u 4] at h2
    exact ⟨h1, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => h2⟩
  all_goals
    obtain ⟨h1, h2⟩ := vO_sa _ R _ _ (outWit hOut vd e) (outRndL1 dBase l2₀ ω₁) (incCfg cfg vd).output hp hg hb hOut
      _ hαc hαn _ (by omega) _ hdrLen hdrCan _ hd1 (outPlaneL1 hR hWeights hIn vd e ω₁) (pairAt ω₁ .outC (jOutcSel _))
    exact ⟨h1, fun _ => h2, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

end Facts

/-! ## 5. Segment `27`'s field forms -/

theorem segP_27 : segP ⟨27, by decide⟩ = cCfg.output.bp := by
  unfold segP
  rw [ite_eq_right (by decide), ite_eq_left rfl]

/-- J's OUT-C slot variable counts are `shdP_L2Spec 27`'s. -/
theorem outN_eq (P0 : ShieldInstance) (e : ℕ) (t : Fin (shdSegNS ⟨27, by decide⟩)) :
    slotN (atLog (shieldConfigR lrV2 P0).output.bp e) t.val = (shdP_L2Spec ⟨27, by decide⟩).n t + 1 := by
  have h := segP_slotN ⟨27, by decide⟩ t
  rw [segP_27] at h
  rw [← h]
  show (slotShape (shieldConfigR lrV2 P0).output.bp t.val).1 + (slotShape (shieldConfigR lrV2 P0).output.bp t.val).2.1
    = (slotShape cCfg.output.bp t.val).1 + (slotShape cCfg.output.bp t.val).2.1
  rw [stg_slotShape (shieldConfigR_outc_stgSame P0)]

/-- J's OUT-C slot degrees are `shdP_L2Spec 27`'s. -/
theorem outD_eq (P0 : ShieldInstance) (t : Fin (shdSegNS ⟨27, by decide⟩)) :
    slotD (shieldConfigR lrV2 P0).output.bp t.val = (shdP_L2Spec ⟨27, by decide⟩).d t := by
  have h := segP_slotD ⟨27, by decide⟩ t
  rw [segP_27] at h
  rw [← h]
  show (slotShape (shieldConfigR lrV2 P0).output.bp t.val).2.2 = (slotShape cCfg.output.bp t.val).2.2
  rw [stg_slotShape (shieldConfigR_outc_stgSame P0)]

/-- A standalone slot of segment `27` is `0`, `5`, `6` or `7`. -/
theorem out_kind_sa (t : Fin (shdSegNS ⟨27, by decide⟩)) (h : shdSegKind ⟨27, by decide⟩ t = .standalone) :
    t.val = 0 ∨ t.val = 5 ∨ t.val = 6 ∨ t.val = 7 := by
  revert t h
  decide

/-- A host slot of segment `27` is `2` or `4`. -/
theorem out_kind_host (t : Fin (shdSegNS ⟨27, by decide⟩)) (h : shdSegKind ⟨27, by decide⟩ t = .host) :
    t.val = 2 ∨ t.val = 4 := by
  revert t h
  decide

/-- Segment `27`'s host lists: slot `2` hosts `1` at `νOut₂`, slot `4` hosts `3` at `νOut₄`. -/
theorem out_hosts (ν : ShdHostCoeffs shdP_K) (t : Fin (shdSegNS ⟨27, by decide⟩)) :
    (t.val = 2 → shdSegHosts ν ⟨27, by decide⟩ t = [(⟨1, by decide⟩, ν.νOut₂)]) ∧
      (t.val = 4 → shdSegHosts ν ⟨27, by decide⟩ t = [(⟨3, by decide⟩, ν.νOut₄)]) := by
  obtain ⟨tv, htv⟩ := t
  refine ⟨fun h => ?_, fun h => ?_⟩
  · dsimp only at h
    subst h
    rfl
  · dsimp only at h
    subst h
    rfl

section Seg

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **Segment `27`'s slot polynomial `f e ω₁ t`**: `outPolyL1` cast to `shdP_L2Spec 27`'s variable count. -/
noncomputable def outFL1 (vd : ℕ) (u : ℕ → Dig) (e : AdmissibleFor R vd)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : Fin (shdSegNS ⟨27, by decide⟩)) :
    (Fin ((shdP_L2Spec ⟨27, by decide⟩).n t + 1) → shdP_K) → shdP_K :=
  fun z => outPolyL1 hR hWeights hIn hOut cfg dBase l2₀ vd e ω₁ u t.val
    (fun i => z (Fin.cast (outN_eq (dInstStatic cfg vd) (outBp cfg vd).endpointLogN t) i))

theorem outFL1_cubeSum (vd : ℕ) (u : ℕ → Dig) (e : AdmissibleFor R vd)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : Fin (shdSegNS ⟨27, by decide⟩)) :
    cubeSum (outFL1 hR hWeights hIn hOut cfg dBase l2₀ vd u e ω₁ t) =
      cubeSum (outPolyL1 hR hWeights hIn hOut cfg dBase l2₀ vd e ω₁ u t.val) := by
  unfold outFL1
  exact cubeSum_castN _ _

/-- **`hf` and `hstd` of segment `27`** at every input, Level-1 coin and slot, from the code-checked guard and
`define` success. -/
theorem outFL1_facts (vd : ℕ) (u : ℕ → Dig) (hbad : outcAlphaBad (outChU u) = false)
    (hdef : ∀ j, j < 8 → DefOk (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) u (OutcV.bga (outChU u)).1
      (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2 [] outB0 0 j)
    (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (t : Fin (shdSegNS ⟨27, by decide⟩)) :
    IndDegLE ((shdP_L2Spec ⟨27, by decide⟩).d t) (outFL1 hR hWeights hIn hOut cfg dBase l2₀ vd u e ω₁ t) ∧
      (shdSegKind ⟨27, by decide⟩ t = .standalone →
        cubeSum (outFL1 hR hWeights hIn hOut cfg dBase l2₀ vd u e ω₁ t) = 0) := by
  have ht : t.val < 8 := t.isLt
  obtain ⟨h1, h2, -, -, -⟩ := outPolyL1_facts hR hWeights hIn hOut cfg dBase l2₀ vd u hbad hdef e ω₁ t.val ht
  have hD := outD_eq (dInstStatic cfg vd) t
  refine ⟨?_, fun hk => ?_⟩
  · rw [hD] at h1
    unfold outFL1
    exact indDeg_castN _ _ _ h1
  · rw [outFL1_cubeSum]
    exact h2 (out_kind_sa t hk)

/-- **`hsumH` of segment `27`** at any host coefficients whose OUT-C entries are the answer-read `νOut2Of u`,
`νOut4Of u`. -/
theorem outFL1_hsumH (vd : ℕ) (u : ℕ → Dig) (hbad : outcAlphaBad (outChU u) = false)
    (hdef : ∀ j, j < 8 → DefOk (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) u (OutcV.bga (outChU u)).1
      (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2 [] outB0 0 j)
    (hc : ShdHostCoeffs shdP_K) (h2 : hc.νOut₂ = νOut2Of u) (h4 : hc.νOut₄ = νOut4Of u)
    (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (t : Fin (shdSegNS ⟨27, by decide⟩)) (h : shdSegKind ⟨27, by decide⟩ t = .host) :
    cubeSum (outFL1 hR hWeights hIn hOut cfg dBase l2₀ vd u e ω₁ t) =
      ((shdSegHosts hc ⟨27, by decide⟩ t).map
        (fun p => p.2 * cubeSum (outFL1 hR hWeights hIn hOut cfg dBase l2₀ vd u e ω₁ p.1))).sum := by
  have hH := out_hosts hc t
  have ht : t.val < 8 := t.isLt
  obtain ⟨-, -, hz13, hz2, hz4⟩ := outPolyL1_facts hR hWeights hIn hOut cfg dBase l2₀ vd u hbad hdef e ω₁ t.val ht
  rcases out_kind_host t h with ht2 | ht4
  · obtain ⟨-, -, hz1, -, -⟩ := outPolyL1_facts hR hWeights hIn hOut cfg dBase l2₀ vd u hbad hdef e ω₁ 1
      (by norm_num)
    rw [hH.1 ht2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [outFL1_cubeSum, outFL1_cubeSum, h2, hz2 ht2]
    exact congrArg (νOut2Of u * ·) (hz1 (Or.inl rfl)).symm
  · obtain ⟨-, -, hz3, -, -⟩ := outPolyL1_facts hR hWeights hIn hOut cfg dBase l2₀ vd u hbad hdef e ω₁ 3
      (by norm_num)
    rw [hH.2 ht4]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [outFL1_cubeSum, outFL1_cubeSum, h4, hz4 ht4]
    exact congrArg (νOut4Of u * ·) (hz3 (Or.inr rfl)).symm

end Seg

/-! ## 6. From `jAccepts` -/

section Acc

open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- **The code-checked premises of `outFL1_facts` / `outFL1_hsumH` from `jAccepts .. v`** at every verdict with an
admissible input. -/
theorem out_premises_of_jAccepts (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hR : ShieldU1Run R)
    (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (vd : ℕ) (e : AdmissibleFor R vd) :
    outcAlphaBad (outChU (extend v)) = false ∧
      ∀ j, j < 8 → DefOk (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) (extend v)
        (OutcV.bga (outChU (extend v))).1 (OutcV.bga (outChU (extend v))).2.1 (OutcV.bga (outChU (extend v))).2.2 []
        outB0 0 j := by
  have hv := verdictOf_admOf e
  have hc := (ZkSD2Run.jAccepts_checks Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v hacc (admOf e)
    default).2.2.1
  have hd := (ZkSD2Def.jAccepts_defs Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v hacc (admOf e)
    default).2.2
  rw [hv] at hd
  exact ⟨hc, hd⟩

end Acc

/-! ## 7. Non-vacuity -/

/-- Premise: the slot is `2`. Honest: its host list is `[(1, ν₂)]`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 8
  premises t := t.val = 2
  honestAccepts t := outcHosts (K := ℕ) 5 7 t = [(⟨1, by norm_num⟩, 5)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨2, by decide⟩, rfl, rfl⟩

/-- **Failure control**: slot `4`'s host list is not slot `2`'s. -/
theorem nonVacuity_discriminates : outcHosts (K := ℕ) 5 7 ⟨4, by decide⟩ ≠ [(⟨1, by norm_num⟩, 5)] := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF
