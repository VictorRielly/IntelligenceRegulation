/-
Profile J v2 (D109), the reduction lane, the first rung, part 4: **the first rung's per-query bad events, generic in the
extracted tables** (the twins of `FirstJointJCov`'s `BadBind`, `BadFirst`, their densities, per-query bounds and
`WideHit` bounds, with v1's extracted tables `jointSrcV`, `jointSrcU`, `Vw2A` replaced by any table functions of the
cut log and the root, and the check `jfCheckOCA au` at a contract authenticator).

* `BadBindT`, `fBindT`, **`badBindT_prob_le`** (per query `≤ εBind K`, v1's), `firstTauMT`, `BadFirstT`, `fFirstT`,
  **`badFirstT_prob_le`** (per query `≤ εFirst K`, v1's): the tables `Vt`, `Ut` (the joint source and its U-row) and
  `Vw` (the W2 table) are parameters; the proofs read them only as values of the log prefix;
* **`wideHit_badBindT_prob_le`**, **`wideHit_badFirstT_prob_le`**: `≤ (qa + 680)·ε` at `jfCheckOCA au`, by the
  contract's squeeze count (`CenFjOCSJ.sqCount_jfCheckVA_le`) and bound (`jfCheckOCA_bounded`).

At S the tables are `CenSrcSJ.jointSrcVS`, `jointSrcUS` and `Vw2AS`; at v1 they are `jointSrcV`, `jointSrcU`, `Vw2A`.
No premise beyond the contract. The per-query constants are v1's.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the bad bind event needs a fresh query (`BadBindT` at a query already
in the log is false), failure control: it needs a collision-free log (false at a colliding one).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjBadSJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Exec.Link (merkleEncV sqDs idxOf)
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn Close)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JHonest.WideExec (projectSite projectWide projectWide_accept)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF forestOC fLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ ldecF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcNewOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcSqOC_run jcAbOC_run jcSqOC_bounded jcAbOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcRetB jcRet_run jcOB_some jcHOC jcDrawFieldOC jcDrawFieldsOC
  jcFoldRoundsOC jcChIdxOC jcAuthOC jcHOC_run jcDrawFieldOC_run jcDrawFieldsOC_run
  jcFoldRoundsOC_run jcChIdxOC_run jcAuthOC_run jcHOC_bounded jcDrawFieldOC_bounded
  jcDrawFieldsOC_bounded jcFoldRoundsOC_bounded jcChIdxOC_bounded jcAuthOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcOG_pos jcOG_neg jcDrawsOC jcDrawsOC_run jcDrawsOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOGuard jcOBind jcOGuard_pos jcOGuard_neg jcOBind_run
  jcOBind_bounded jcChIdx_length jcMapM_length)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstBatchW_eq jcBatTail jcChFp2OC)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP rowBits dotK encCo divK divK_eq prod_rowBits eqW_eqP
  dotK_generatorWeights dotK_maskTargetAdd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw (wEps wPts wSc wPairs)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (xLat xLatU wXL wXL_of_auth XEv xEv_bound genTarget_folded_tab)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (neZero_gP)
open ZK60.Lib.SegmentRun.JTowerSound.FirstW (amtF dotK_firstW termAmt_toK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (tWt1 termWt nextVal_first)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms batchCl firstBatch_termWt)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfUw)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ s2J hsJ_role hnJ hcJ hqJ hrowsJ hmwJ hu2J h64J hhJ hfitJ hn2J
  JointFirstBad W2GoodJ firstJoint_w2_recv hFirstJ_of_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv jcsDyRead)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open scoped ENNReal
open Finset

section Bad

/-- Bad bind event for `WideHit`: `¬ FirstSrcGood` yet `firstRung.Good` holds on `54` squeeze challenges. -/
def BadBindT {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ} (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K)
    (tags : Role → MTag) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) (b : List Dig) : Prop :=
  noCollB P = true ∧
    ¬ (y ∈ P.map Prod.fst) ∧
    ∃ root wc,
      traceBindAbs C P y = some (root, wc) ∧
      wc.length = 54 ∧
      ¬ FirstSrcGood (encJ U) eJ (padC (jointSiteC U wc) 54) (jointSiteV U wc)
          (Vt (cutAt absAny root (proverLog Adv P)) root) ∧
      b.length = 54 ∧
      (firstRung (encJ U) eJ sJ.rowVars (padC (jointSiteC U wc) 54)
          (fun q : Fin 54 => (challengeFp2Of (b.getD q.1 zeroDig)).toK U)
          (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
          (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)).Good
        (Vt (cutAt absAny root (proverLog Adv P)) root)
        (firstTarget (jointSiteV U wc) (fun q : Fin 54 => (challengeFp2Of (b.getD q.1 zeroDig)).toK U))

section
open Classical in
/-- Per-step `gpos` density `fBindT` for `BadBindT`. -/
noncomputable def fBindT {K : Type} [Field K] [Fintype K] [Algebra GF K] (U : K) {L : ℕ} (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K)
    (tags : Role → MTag) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) : ENNReal :=
  if (noCollB P = true ∧ ¬ (y ∈ P.map Prod.fst) ∧
    ∃ root wc, traceBindAbs C P y = some (root, wc) ∧ wc.length = 54 ∧
      ¬ FirstSrcGood (encJ U) eJ (padC (jointSiteC U wc) 54) (jointSiteV U wc)
        (Vt (cutAt absAny root (proverLog Adv P)) root))
  then εBind K else 0
end

theorem badBindT_prob_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K) (hL48 : 48 ≤ L) (tags : Role → MTag)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) :
    (PMF.uniformOfFintype (Fin (C.wdF (S_bind hL48) y) → Dig)).toOuterMeasure
        {b | BadBindT U Vt tags C Adv P y (List.ofFn b)} ≤
      fBindT U Vt tags C Adv P y := by
  classical
  by_cases hpre : (noCollB P = true ∧ ¬ (y ∈ P.map Prod.fst) ∧
      ∃ root wc, traceBindAbs C P y = some (root, wc) ∧ wc.length = 54 ∧
        ¬ FirstSrcGood (encJ U) eJ (padC (jointSiteC U wc) 54) (jointSiteV U wc)
          (Vt (cutAt absAny root (proverLog Adv P)) root))
  · simp only [fBindT, hpre, true_and, ↓reduceIte]
    rcases hpre with ⟨_, _, root, wc, htb, hwc, hnsf⟩
    have hy_sq : C.wdF (S_bind hL48) y = 54 := by
      unfold traceBindAbs at htb
      cases hld : C.ldec y with
      | none => rw [hld] at htb; cases htb
      | some p =>
        rw [hld] at htb
        rcases p with ⟨d_sq, it⟩
        simp only [bind, Option.bind] at htb
        cases hti : it.1.1 with
        | rekey _ _ _ => simp [hti] at htb
        | std k0 ti =>
          simp only [hti] at htb
          cases ti with
          | absorb _ _ => simp at htb
          | squeeze c0 =>
            cases k0 with
            | none => cases htb
            | some _ => simp [ChainEncF.wdF, S_bind, hld, hti]
    let eW : (Fin (C.wdF (S_bind hL48) y) → Dig) ≃ (Fin 54 → Sound.Dg) :=
      (Equiv.piCongrLeft' (fun _ => Dig) (finCongr hy_sq)).trans
        (Equiv.piCongrRight fun _ => FirstJointJCov.halvesEquiv)
    haveI : NeZero gP := neZero_gP
    let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
    let V_mat := Vt (cutAt absAny root (proverLog Adv P)) root
    let dat : Unit → BindData K (Fin (2 ^ sJ.codeLog)) (Fin (sJ.width + sJ.pads)) (Fin 54) sJ.rowVars :=
      fun _ => ⟨padC (jointSiteC U wc) 54, jointSiteV U wc, V_mat⟩
    have hrbr := bind_rbrWide_code (M := Unit) gP eF (encJ U) eJ (jfUw sJ.width sJ.pads sJ.maskWords)
      (LaterJ.ljSrc sJ.width sJ.pads) (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords) dat (Equiv.refl (Fin 54))
    have hround := hrbr.round () [] () (by decide) hnsf
    refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_)
      (le_trans (le_of_eq (uniform_toOuterMeasure_congr eW {b' | bindSt (encJ U) eJ
        (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
        (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords) dat 54 (chalRows gP eF (Equiv.refl (Fin 54))) dg0 ()
        [((), List.ofFn b')]})) hround)
    intro b hb
    simp only [Set.mem_setOf_eq, BadBindT] at hb
    rcases hb with ⟨_, _, root', wc', htb', _, _, _, hgood⟩
    rw [htb] at htb'
    injection htb' with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    change (firstRung (encJ U) eJ sJ.rowVars (padC (jointSiteC U wc) 54)
      (chalRows gP eF (Equiv.refl (Fin 54)) (vecOf dg0 54 (List.ofFn (eW b))))
      (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
      (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)).Good V_mat
      (firstTarget (jointSiteV U wc) (chalRows gP eF (Equiv.refl (Fin 54)) (vecOf dg0 54 (List.ofFn (eW b)))))
    have hch : chalRows gP eF (Equiv.refl (Fin 54)) (vecOf dg0 54 (List.ofFn (eW b))) =
        fun q : Fin 54 => (challengeFp2Of ((List.ofFn b).getD q.1 zeroDig)).toK U := by
      ext q
      have hq_lt : q.1 < C.wdF (S_bind hL48) y := by omega
      simp only [chalRows, Equiv.refl_apply, vecOf, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, q.isLt, hq_lt, ↓reduceDIte, Option.getD_some,
        eW, Equiv.trans_apply, Equiv.piCongrRight_apply, challengeFp2Of_toK U hbij]
      rfl
    rw [hch]
    exact hgood
  · simp only [fBindT, hpre, ↓reduceIte]
    have hempty : {b : Fin (C.wdF (S_bind hL48) y) → Dig | BadBindT U Vt tags C Adv P y (List.ofFn b)} = ∅ := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hb
      exact hpre ⟨hb.1, hb.2.1, hb.2.2.imp fun root hr => hr.imp fun wc hwc => ⟨hwc.1, hwc.2.1, hwc.2.2.1⟩⟩
    rw [hempty]
    simp

/-- Construct `(τ, m_cur)` for `firstJoint` `RungRd` from a `FirstSqData` at counter `c`. -/
noncomputable def firstTauMT {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ} (Vw : List (QB L × Dig) → Dig → (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K)
    (tags : Role → MTag) (e2J : ℕ) {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (sd : FirstSqData) (c : UInt64) :
    List (FirstMsg K × List Sound.Dg) × FirstMsg K :=
  let maskSumFp2 : Fp2 := (decFp2Exact sd.maskSumBytes).getD Fp2.zero
  let w2Y : ℕ → K := ZK60.B6b.gYlog (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) digOf?
    (xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
      (ljCol s2J.width s2J.pads hn2J) s2J.width (Vw))
    (proverLog Adv P) ((sd.w2Root.getD zeroDig).toList)
  let m0 : FirstMsg K := (maskSumFp2.toK U, (0, 0), fun _ => 0)
  let mFold (pr : Fp2 × Fp2) : FirstMsg K := (0, (pr.1.toK U, pr.2.toK U), fun _ => 0)
  let mCol : FirstMsg K := (0, (0, 0), w2Y)
  let mBat : FirstMsg K := (0, (0, 0), fun _ => 0)
  let epsEnt : FirstMsg K × List Sound.Dg := (m0, [FirstJointJCov.halvesEquiv (sd.epsDig.getD zeroDig)])
  let foldEnts : List (FirstMsg K × List Sound.Dg) :=
    (sd.foldPairs.zip sd.foldDigs).map fun (pr, d) => (mFold pr, [FirstJointJCov.halvesEquiv d])
  let colEnt : FirstMsg K × List Sound.Dg := (mCol, sd.chIdxDigs.map FirstJointJCov.halvesEquiv)
  if c = 0 then ([], m0)
  else if 1 ≤ c.toNat ∧ c.toNat ≤ 5 then
    (epsEnt :: foldEnts, mFold (sd.curFoldPair.getD (Fp2.zero, Fp2.zero)))
  else if c = 6 then (epsEnt :: foldEnts, mCol)
  else (epsEnt :: foldEnts ++ [colEnt], mBat)

/-- Bad `firstJoint` round event for `WideHit`: at one of `firstJoint`'s squeeze stages (`c = 0`, `1..5`, `6`, `75`),
`rungSt` flips from false before the squeeze to true after it. -/
def BadFirstT {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K)
    (Ut : List (QB L × Dig) → Dig → Fin (2 ^ sJ.codeLog) → K)
    (Vw : List (QB L × Dig) → Dig → (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K) (hL48 : 48 ≤ L) (tags : Role → MTag) (kJ : Dig) (e2J : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) (b : List Dig) : Prop :=
  noCollB P = true ∧
    ¬ (y ∈ P.map Prod.fst) ∧
    ∃ sd c,
      traceFirstFromSq kJ C P y = some sd ∧
      (C.ldec y).map (fun p => p.2.1.1) = some (.std (some kJ) (.squeeze c)) ∧
      (c = 0 ∨ (1 ≤ c.toNat ∧ c.toNat ≤ 5) ∨ c = 6 ∨ c = 75) ∧
      sd.ws.length = 54 ∧
      sd.wc.length = 54 ∧
      (1 ≤ c.toNat ∧ c.toNat ≤ 5 → sd.foldPairs.length = c.toNat - 1 ∧ sd.foldDigs.length = c.toNat - 1) ∧
      (c = 6 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5) ∧
      (c = 75 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5 ∧ sd.chIdxDigs.length = 69) ∧
      b.length = C.wdF (S_first hL48) y ∧
      letI : NeZero gP := neZero_gP
      let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
      let Rd := rungRdCode gP eF 20 5 275 69 (by decide) (gM_first (K := K)) (gR_first (K := K)) (gY_first (K := K))
      let θ : Fin 54 → K := fun q => (challengeFp2Of (sd.ws.getD q.1 zeroDig)).toK U
      let V_mat := Vt (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
      let u_mat := Ut (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
      let G_rung : Unit → LaterRung K (Fin (2 ^ 20)) (Fin (sJ.width + sJ.pads)) ℕ (Fin 5 → Bool) (K × K) :=
        fun _ => firstRung (encJ U) eJ 5 (padC (jointSiteC U sd.wc) 54) θ
          (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
          (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
      let dat : Unit → RungData K (Fin (2 ^ 20)) (Fin 5 → Bool) :=
        fun _ => ⟨V_mat, u_mat, firstTarget (jointSiteV U sd.wc) θ⟩
      let tm := firstTauMT U Vw tags e2J Adv P sd c
      ¬ rungSt Rd G_rung dat () tm.1 ∧
        rungSt Rd G_rung dat () (tm.1 ++ [(tm.2, b.map FirstJointJCov.halvesEquiv)])

section
open Classical in
/-- Per-step `gpos` density `fFirstT` for `BadFirstT`. -/
noncomputable def fFirstT {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K)
    (Ut : List (QB L × Dig) → Dig → Fin (2 ^ sJ.codeLog) → K)
    (Vw : List (QB L × Dig) → Dig → (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K) (tags : Role → MTag) (kJ : Dig) (e2J : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) : ENNReal :=
  if (noCollB P = true ∧ ¬ (y ∈ P.map Prod.fst) ∧
    ∃ sd c,
      traceFirstFromSq kJ C P y = some sd ∧
      (C.ldec y).map (fun p => p.2.1.1) = some (.std (some kJ) (.squeeze c)) ∧
      (c = 0 ∨ (1 ≤ c.toNat ∧ c.toNat ≤ 5) ∨ c = 6 ∨ c = 75) ∧
      sd.ws.length = 54 ∧ sd.wc.length = 54 ∧
      (1 ≤ c.toNat ∧ c.toNat ≤ 5 → sd.foldPairs.length = c.toNat - 1 ∧ sd.foldDigs.length = c.toNat - 1) ∧
      (c = 6 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5) ∧
      (c = 75 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5 ∧ sd.chIdxDigs.length = 69) ∧
      letI : NeZero gP := neZero_gP
      let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
      let Rd := rungRdCode gP eF 20 5 275 69 (by decide) (gM_first (K := K)) (gR_first (K := K)) (gY_first (K := K))
      let θ : Fin 54 → K := fun q => (challengeFp2Of (sd.ws.getD q.1 zeroDig)).toK U
      let V_mat := Vt (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
      let u_mat := Ut (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
      let G_rung : Unit → LaterRung K (Fin (2 ^ 20)) (Fin (sJ.width + sJ.pads)) ℕ (Fin 5 → Bool) (K × K) :=
        fun _ => firstRung (encJ U) eJ 5 (padC (jointSiteC U sd.wc) 54) θ
          (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
          (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
      let dat : Unit → RungData K (Fin (2 ^ 20)) (Fin 5 → Bool) :=
        fun _ => ⟨V_mat, u_mat, firstTarget (jointSiteV U sd.wc) θ⟩
      ¬ rungSt Rd G_rung dat () (firstTauMT U Vw tags e2J Adv P sd c).1)
  then εFirst K else 0
end

theorem badFirstT_prob_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K)
    (Ut : List (QB L × Dig) → Dig → Fin (2 ^ sJ.codeLog) → K)
    (Vw : List (QB L × Dig) → Dig → (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K) (hL48 : 48 ≤ L) (tags : Role → MTag) (kJ : Dig) (e2J : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) :
    (PMF.uniformOfFintype (Fin (C.wdF (S_first hL48) y) → Dig)).toOuterMeasure
        {b | BadFirstT U hbij Vt Ut Vw hL48 tags kJ e2J C Adv P y (List.ofFn b)} ≤
      fFirstT U hbij Vt Ut Vw tags kJ e2J C Adv P y := by
  classical
  by_cases hpre : (noCollB P = true ∧ ¬ (y ∈ P.map Prod.fst) ∧
      ∃ sd c,
        traceFirstFromSq kJ C P y = some sd ∧
        (C.ldec y).map (fun p => p.2.1.1) = some (.std (some kJ) (.squeeze c)) ∧
        (c = 0 ∨ (1 ≤ c.toNat ∧ c.toNat ≤ 5) ∨ c = 6 ∨ c = 75) ∧
        sd.ws.length = 54 ∧ sd.wc.length = 54 ∧
        (1 ≤ c.toNat ∧ c.toNat ≤ 5 → sd.foldPairs.length = c.toNat - 1 ∧ sd.foldDigs.length = c.toNat - 1) ∧
        (c = 6 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5) ∧
        (c = 75 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5 ∧ sd.chIdxDigs.length = 69) ∧
        letI : NeZero gP := neZero_gP
        let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
        let Rd := rungRdCode gP eF 20 5 275 69 (by decide) (gM_first (K := K)) (gR_first (K := K)) (gY_first (K := K))
        let θ : Fin 54 → K := fun q => (challengeFp2Of (sd.ws.getD q.1 zeroDig)).toK U
        let V_mat := Vt (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
        let u_mat := Ut (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
        let G_rung : Unit → LaterRung K (Fin (2 ^ 20)) (Fin (sJ.width + sJ.pads)) ℕ (Fin 5 → Bool) (K × K) :=
          fun _ => firstRung (encJ U) eJ 5 (padC (jointSiteC U sd.wc) 54) θ
            (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
            (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
        let dat : Unit → RungData K (Fin (2 ^ 20)) (Fin 5 → Bool) :=
          fun _ => ⟨V_mat, u_mat, firstTarget (jointSiteV U sd.wc) θ⟩
        ¬ rungSt Rd G_rung dat () (firstTauMT U Vw tags e2J Adv P sd c).1)
  · simp only [fFirstT, hpre, true_and, not_false_eq_true, ↓reduceIte]
    rcases hpre with ⟨_, _, sd, c, htf, hld, hcases, hws, hwc, hf15, hf6, hf75, hnot⟩
    letI : NeZero gP := neZero_gP
    let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
    let Rd := rungRdCode gP eF 20 5 275 69 (by decide) (gM_first (K := K)) (gR_first (K := K)) (gY_first (K := K))
    let θ : Fin 54 → K := fun q => (challengeFp2Of (sd.ws.getD q.1 zeroDig)).toK U
    let V_mat := Vt (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
    let u_mat := Ut (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
    let G_rung : Unit → LaterRung K (Fin (2 ^ 20)) (Fin (sJ.width + sJ.pads)) ℕ (Fin 5 → Bool) (K × K) :=
      fun _ => firstRung (encJ U) eJ 5 (padC (jointSiteC U sd.wc) 54) θ
        (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
        (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
    let dat : Unit → RungData K (Fin (2 ^ 20)) (Fin 5 → Bool) :=
      fun _ => ⟨V_mat, u_mat, firstTarget (jointSiteV U sd.wc) θ⟩
    let tm := firstTauMT U Vw tags e2J Adv P sd c
    have hcf := firstCode_facts_joint U
    have hOk : ∀ x : Unit, (G_rung x).Ok dJ (2 ^ 20) := fun _ =>
      firstRung_ok (encJ U) eJ (k := 5) (padC (jointSiteC U sd.wc) 54) θ
        (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
        (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords) hcf.1 hcf.2.1 hcf.2.2.1 (hsJ_codeLog ▸ hcf.2.2.2)
    have hrbr := rung_rbrWide_code (M := FirstMsg K) gP eF (by decide : 20 ≤ 64) 5 275 69 (by decide)
      gM_first gR_first gY_first G_rung dat hOk (fun _ => rfl) (fun _ => le_rfl) (fun _ => rfl)
    have hlen_w : tm.1.length < 5 + 3 ∧ C.wdF (S_first hL48) y = Rd.w tm.1.length := by
      cases hld_y : C.ldec y with
      | none => rw [hld_y] at hld; cases hld
      | some py =>
        rw [hld_y] at hld
        simp only [Option.map_some, Option.some.injEq] at hld
        have hwd_y : C.wdF (S_first hL48) y =
            (if c = 6 then 69 else if c = 75 then 551 else 1) := by
          simp [ChainEncF.wdF, S_first, hld_y, hld]
        rcases hcases with rfl | ⟨hc1, hc5⟩ | rfl | rfl
        · have htm1 : tm.1 = [] := by simp [tm, firstTauMT]
          rw [htm1, hwd_y]; simp [Rd, rungRdCode, RungRd.w]
        · have hne0 : c ≠ 0 := fun h => by subst h; simp at hc1
          have hl := hf15 ⟨hc1, hc5⟩
          have htm1 : tm.1.length = c.toNat := by
            simp [tm, firstTauMT, hne0, hc1, hc5, List.length_zip, hl.1, hl.2]
          rw [htm1, hwd_y]
          have hne6 : c ≠ 6 := fun h => by subst h; simp at hc5
          have hne75 : c ≠ 75 := fun h => by subst h; simp at hc5
          simp only [hne6, ↓reduceIte, hne75]
          refine ⟨by omega, ?_⟩
          have h1 : 1 ≤ c.toNat := hc1
          have h5 : c.toNat ≤ 5 := hc5
          simp [Rd, rungRdCode, RungRd.w]
          omega
        · have hl := hf6 rfl
          have htm1 : tm.1.length = 6 := by
            simp [tm, firstTauMT, List.length_zip, hl.1, hl.2]
          rw [htm1, hwd_y]
          simp [Rd, rungRdCode, RungRd.w]
        · have hl := hf75 rfl
          have htm1 : tm.1.length = 7 := by
            simp [tm, firstTauMT, List.length_zip, hl.1, hl.2.1]
          rw [htm1, hwd_y]
          simp [Rd, rungRdCode, RungRd.w]
    have hround := hrbr.round () tm.1 tm.2 hlen_w.1 hnot
    let eW : (Fin (C.wdF (S_first hL48) y) → Dig) ≃ (Fin (Rd.w tm.1.length) → Sound.Dg) :=
      (Equiv.piCongrLeft' (fun _ => Dig) (finCongr hlen_w.2)).trans
        (Equiv.piCongrRight fun _ => FirstJointJCov.halvesEquiv)
    refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_)
      (le_trans (le_of_eq (uniform_toOuterMeasure_congr eW
        {b' | rungSt Rd G_rung dat () (tm.1 ++ [(tm.2, List.ofFn b')])}))
        (le_trans hround ?_))
    · intro b hb
      simp only [Set.mem_setOf_eq, BadFirstT] at hb
      rcases hb with ⟨_, _, sd', c', htf', hld', _, _, _, _, _, _, _, hst⟩
      rw [htf] at htf'
      injection htf' with hsd_eq
      subst hsd_eq
      rw [hld] at hld'
      injection hld' with hti_eq
      injection hti_eq with _ hsq_eq
      injection hsq_eq with hc_eq
      subst hc_eq
      have hmap : (List.ofFn b).map FirstJointJCov.halvesEquiv = List.ofFn (eW b) := by
        apply List.ext_getElem
        · simpa using hlen_w.2
        · intro i _ _; simp [eW]
      change rungSt Rd G_rung dat () (tm.1 ++ [(tm.2, List.ofFn (eW b))])
      rw [← hmap]
      exact hst.2
    · unfold εFirst
      rw [show ZK60.J.sourceRung.radius = 262006 by decide]
  · simp only [fFirstT, hpre, ↓reduceIte]
    have hempty : {b : Fin (C.wdF (S_first hL48) y) → Dig |
        BadFirstT U hbij Vt Ut Vw hL48 tags kJ e2J C Adv P y (List.ofFn b)} = ∅ := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hb
      exact hpre ⟨hb.1, hb.2.1, hb.2.2.imp fun sd hsd => hsd.imp fun c hc =>
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1⟩⟩
    rw [hempty]
    simp

theorem wideHit_badBindT_prob_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K) (hL48 : 48 ≤ L) (hL106 : 106 ≤ L)
    {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none) :
    prH (fun G => WideHit (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48))
        (BadBindT U Vt tags C (Adv.bind PreOC)) G
        ((jfCheckOCA au Adv PreOC tags kJoint nttLog).runLog G).2) ≤
      ((qa + 680 : ℕ) : ENNReal) * εBind K := by
  refine wideHit_prob_le_pos (jfCheckOCA au Adv PreOC tags kJoint nttLog) (qa + qPre + 8700)
    (jfCheckOCA_bounded ac Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (C.widePtsF_injective (S_bind hL48))
    (BadBindT U Vt tags C (Adv.bind PreOC))
    (fBindT U Vt tags C (Adv.bind PreOC))
    (fun P y => badBindT_prob_le U hbij Vt hL48 tags C (Adv.bind PreOC) P y)
    (((qa + 680 : ℕ) : ENNReal) * εBind K) fun G => ?_
  have hlog : ((jfCheckOCA au Adv PreOC tags kJoint nttLog).runLog G).2 =
      (Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2 ++
        ((jfCheckVA au tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2 := by
    simp only [jfCheckOCA, OC.runLog_bind, OC.run_bind, List.append_assoc]
  rw [hlog]
  refine sum_gpos_le_of_split (fBindT U Vt tags C (Adv.bind PreOC)) (εBind K)
    (fun P y => by unfold fBindT; split_ifs <;> simp)
    (Adv.runLog G).2 ((PreOC (Adv.run G)).runLog G).2
    ((jfCheckVA au tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2
    qa (OC.runLog_length_le G Adv qa hAdv) 680
    (fun t ht => ?_) (isSqQ C) (fun P y hnsq => ?_)
    (sqCount_jfCheckVA_le ac C G hC hC_link hL106 tags kJoint nttLog _) (qa + qPre + 8700)
  · have htake : ((Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2 ++
        ((jfCheckVA au tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2).take
          ((Adv.runLog G).2.length + t) =
        (Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2.take t := by
      have hle : (Adv.runLog G).2.length + t ≤ ((Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2).length := by
        simp; omega
      rw [List.take_append_of_le_length hle, List.take_append,
        show (Adv.runLog G).2.length + t - (Adv.runLog G).2.length = t by omega,
        List.take_of_length_le (Nat.le_add_right _ _)]
    rw [htake]
    unfold fBindT
    split_ifs with hp
    · exfalso
      rcases hp with ⟨hnc, hnin, root, wc, htb, _⟩
      rw [hPre_no_trace (Adv.run G) G t ht (Adv.runLog G).2 hnc hnin] at htb
      cases htb
    · rfl
  · unfold fBindT
    split_ifs with hp
    · exfalso
      rcases hp with ⟨_, _, root, wc, htb, _⟩
      have hs := isSqQ_of_traceBindAbs_some C P y root wc htb
      rw [hs] at hnsq
      cases hnsq
    · rfl

theorem wideHit_badFirstT_prob_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K)
    (Ut : List (QB L × Dig) → Dig → Fin (2 ^ sJ.codeLog) → K)
    (Vw : List (QB L × Dig) → Dig → (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K) (hL48 : 48 ≤ L) (hL106 : 106 ≤ L)
    {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (tags : Role → MTag) (kJoint : Dig)
    (e2J nttLog : ℕ) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceFirstFromSq kJoint C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none) :
    prH (fun G => WideHit (C.wdF (S_first hL48)) (C.nxF (S_first hL48))
        (BadFirstT U hbij Vt Ut Vw hL48 tags kJoint e2J C (Adv.bind PreOC)) G
        ((jfCheckOCA au Adv PreOC tags kJoint nttLog).runLog G).2) ≤
      ((qa + 680 : ℕ) : ENNReal) * εFirst K := by
  refine wideHit_prob_le_pos (jfCheckOCA au Adv PreOC tags kJoint nttLog) (qa + qPre + 8700)
    (jfCheckOCA_bounded ac Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (C.wdF (S_first hL48)) (C.nxF (S_first hL48)) (C.widePtsF_injective (S_first hL48))
    (BadFirstT U hbij Vt Ut Vw hL48 tags kJoint e2J C (Adv.bind PreOC))
    (fFirstT U hbij Vt Ut Vw tags kJoint e2J C (Adv.bind PreOC))
    (fun P y => badFirstT_prob_le U hbij Vt Ut Vw hL48 tags kJoint e2J C (Adv.bind PreOC) P y)
    (((qa + 680 : ℕ) : ENNReal) * εFirst K) fun G => ?_
  have hlog : ((jfCheckOCA au Adv PreOC tags kJoint nttLog).runLog G).2 =
      (Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2 ++
        ((jfCheckVA au tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2 := by
    simp only [jfCheckOCA, OC.runLog_bind, OC.run_bind, List.append_assoc]
  rw [hlog]
  refine sum_gpos_le_of_split (fFirstT U hbij Vt Ut Vw tags kJoint e2J C (Adv.bind PreOC)) (εFirst K)
    (fun P y => by unfold fFirstT; split_ifs <;> simp)
    (Adv.runLog G).2 ((PreOC (Adv.run G)).runLog G).2
    ((jfCheckVA au tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2
    qa (OC.runLog_length_le G Adv qa hAdv) 680
    (fun t ht => ?_) (isSqQ C) (fun P y hnsq => ?_)
    (sqCount_jfCheckVA_le ac C G hC hC_link hL106 tags kJoint nttLog _) (qa + qPre + 8700)
  · have htake : ((Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2 ++
        ((jfCheckVA au tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2).take
          ((Adv.runLog G).2.length + t) =
        (Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2.take t := by
      have hle : (Adv.runLog G).2.length + t ≤ ((Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2).length := by
        simp; omega
      rw [List.take_append_of_le_length hle, List.take_append,
        show (Adv.runLog G).2.length + t - (Adv.runLog G).2.length = t by omega,
        List.take_of_length_le (Nat.le_add_right _ _)]
    rw [htake]
    unfold fFirstT
    split_ifs with hp
    · exfalso
      rcases hp with ⟨hnc, hnin, sd, c, htf, _⟩
      rw [hPre_no_trace (Adv.run G) G t ht (Adv.runLog G).2 hnc hnin] at htf
      cases htf
    · rfl
  · unfold fFirstT
    split_ifs with hp
    · exfalso
      rcases hp with ⟨_, _, sd, c, htf, _⟩
      have hs := isSqQ_of_traceFirstFromSq_some C kJoint P y sd htf
      rw [hs] at hnsq
      cases hnsq
    · rfl


end Bad

/-! ## Non-vacuity -/

section NonVac

/-- **The bad bind event needs a fresh query**: at a query already in the log it is false. -/
theorem badBindT_of_mem {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
    (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K) (tags : Role → MTag)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) (b : List Dig) (hy : y ∈ P.map Prod.fst) :
    ¬ BadBindT U Vt tags C Adv P y b := fun h => h.2.1 hy

/-- **Failure control**: the bad bind event needs a collision-free log. -/
theorem badBindT_of_coll {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
    (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K) (tags : Role → MTag)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) (b : List Dig) (hP : noCollB P = false) :
    ¬ BadBindT U Vt tags C Adv P y b := fun h => by
  have h1 := h.1
  rw [hP] at h1
  exact Bool.false_ne_true h1

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 × Dig
  premises x := x.1.1 = none
  honestAccepts x :=
    (∀ (Vt : List (QB 64 × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → GF)
      (C : ChainEncF Unit (ItF R_J Ks_J 64) (QB 64) Dig) (b : List Dig),
      ¬ BadBindT (1 : GF) Vt (fun _ => MTag.legacy) C (OC.ret () : OC (QB 64) Dig Unit) [x] x.1 b)
    ∧ (∀ (Vt : List (QB 64 × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → GF)
      (C : ChainEncF Unit (ItF R_J Ks_J 64) (QB 64) Dig) (y : QB 64) (b : List Dig),
      ¬ BadBindT (1 : GF) Vt (fun _ => MTag.legacy) C (OC.ret () : OC (QB 64) Dig Unit)
        [x, ((some zeroDig, x.1.2), x.2)] y b)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨((none, ⟨[], by simp⟩), zeroDig), rfl, fun Vt C b => ?_, fun Vt C y b => ?_⟩
  · exact badBindT_of_mem _ Vt _ C _ _ _ b (List.mem_singleton_self _)
  · refine badBindT_of_coll _ Vt _ C _ _ y b ?_
    rw [Bool.eq_false_iff]
    intro h
    have hn := (noCollB_iff _).mp h
    exact hn _ List.mem_cons_self _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      (fun he => by simp at he) rfl

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjBadSJ
