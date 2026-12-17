/-
Profile J (`w16b6j-dev-v1`): **the deployed theorems at the production instance on the corrected-budget adaptive run
data** (FINDING 16, option (b); the adaptive twin of the J7 lane's `TwinJTB` chain), with the far case folded in.

* `εAB εC εX q`: `q·runQ·u + runCB 3909225842·u + 3q·u + εC q + εX q` for `q < 2^100`, `1` otherwise
  (`AdaptDeployedJ.εA` at the corrected budget); **`εAB_fold`**: with the census in its evaluated form and an
  extraction term `εX q ≤ q·xQ·u + xC·u`, `εAB ≤ q·2^-100 + 2^-95` when `totQ + 4 + xQ ≤ 2^28` and
  `totCB 3909225842 + xC ≤ 2^33`.
* `JAdaptDeployedDataRBU`: `JDeployedU.JAdaptDeployedDataRU` with the run data `AdaptDataJRB.JAdaptRunDataRB` (the
  per-window budget `bud`, `Σ bud ≤ 3909225842`). No field states a soundness bound; `hExt` is the extraction
  obligation of this lane.
* **`jDeployed_runSoundX_ARBU`**: `JRunSoundX` at `jDeployedShieldProtocolU` with error `εAB εC εX`.
* **`jDeployed_knowledgeSound_ARBU_d105`**: `KnowledgeSound` at exactly `q·2^-100 + 2^-95`.
* `εX_far_units`: an extraction term made of the far case `FarTightJ.jfxEpsFarT (q + 613)` (`q + 613` is the far
  case's stage-prover budget at J, `InLenJ.jFarN_J`), a per-query part `q·a·u`, a `(q + 1)·b·u` part and a collision
  part `k·q²/|Dig|` is at most `q·(262,172 + a + b + k)·u + (160,973,608 + b)·u`.
* **`jDeployed_knowledgeSound_ARBU_far`**: `KnowledgeSound` at exactly `q·2^-100 + 2^-95` for such an `εX` when
  `a + b + k ≤ 224,748,112` and `b ≤ 1,394,197,218` (`margins_RB_far`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the margins hold at `a = b = 0`, `k = 224,748,112`, and the final bound at
`q = 2^70` is below `1`; failure fixture `margins_RB_over`: one more unit of collision weight breaks the per-query
margin.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedUX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptDataJRB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarFoldJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.JDeployedRB

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.Circuit (GF gP)
open ZK60.D76 ZK60.HonestShield
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig jDeployedShieldProtocol)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX JRunSoundX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (prH_orR_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ u28 u33)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ capLJ bLJ totQ totQ_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (runCB totCB totCB_NC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aB aI aBT aJT aSegs aAcc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj eAt aAcc_of_verify prH_le_oneA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDataJRB (JAdaptRunDataRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldXJ (sqDig_le_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ (jfxEpsFarT jfxEpsFarT_J)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedU (jDeployedShieldProtocolU jDeployedU_knowledgeSound_of_runSoundX)

/-! ## 1. The error at the corrected budget and its fold -/

/-- **The adaptive error at the corrected budget** (`AdaptDeployedJ.εA` with `runCB 3909225842` for `runC`). -/
noncomputable def εAB (εC εX : ℕ → ℝ≥0∞) (q : ℕ) : ℝ≥0∞ :=
  if q < 2 ^ 100 then
    (q : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB 3909225842 : ℕ) : ℝ≥0∞) * uJ + ((3 * q : ℕ) : ℝ≥0∞) * uJ
      + εC q + εX q
  else 1

/-- **THE FOLD AT THE CORRECTED BUDGET**: an extraction term within the margins keeps the total at
`q·2^-100 + 2^-95`. -/
theorem εAB_fold (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ ((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
      + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
    (xQ xC : ℕ) (hX : ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * (xQ : ℝ≥0∞) * uJ + (xC : ℝ≥0∞) * uJ)
    (hxQ : totQ + 4 + xQ ≤ 2 ^ 28) (hxC : totCB 3909225842 + xC ≤ 2 ^ 33) (q : ℕ) :
    εAB εC εX q ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  by_cases hq : q < 2 ^ 100
  · rw [εAB, if_pos hq]
    have hsum : (q : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB 3909225842 : ℕ) : ℝ≥0∞) * uJ
        + ((3 * q : ℕ) : ℝ≥0∞) * uJ
        + (((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
          + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
        + ((q : ℝ≥0∞) * (xQ : ℝ≥0∞) * uJ + (xC : ℝ≥0∞) * uJ)
        = (q : ℝ≥0∞) * (((totQ + 4 + xQ : ℕ) : ℝ≥0∞) * uJ) + ((totCB 3909225842 + xC : ℕ) : ℝ≥0∞) * uJ := by
      unfold totQ totCB
      push_cast
      ring
    refine (add_le_add (add_le_add le_rfl (hC q)) (hX q hq)).trans (le_of_eq_of_le hsum ?_)
    rw [← u28, ← u33]
    exact add_le_add (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr hxQ) _) _)
      (mul_le_mul_left (Nat.cast_le.mpr hxC) _)
  · rw [εAB, if_neg hq]
    have hq' : 2 ^ 100 ≤ q := Nat.le_of_not_lt hq
    have h1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := by
      calc (1 : ℝ≥0∞) = ((2 ^ 100 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
              one_pow]
        _ ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := mul_le_mul_left (Nat.cast_le.mpr hq') _
    exact h1.trans le_self_add

/-- **The far case, a per-query part, a `(q + 1)` part and a collision part, in the fold's form.** -/
theorem εX_far_units (εX : ℕ → ℝ≥0∞) (a b k : ℕ)
    (hX : ∀ q, q < 2 ^ 100 → εX q ≤ jfxEpsFarT (q + 613) + (q : ℝ≥0∞) * (a : ℝ≥0∞) * uJ
      + ((q + 1 : ℕ) : ℝ≥0∞) * (b : ℝ≥0∞) * uJ + ((k * q * q : ℕ) : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞)) :
    ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * ((262172 + a + b + k : ℕ) : ℝ≥0∞) * uJ
      + ((160973608 + b : ℕ) : ℝ≥0∞) * uJ := by
  intro q hq
  refine (hX q hq).trans ((add_le_add le_rfl (sqDig_le_units k q hq)).trans (le_of_eq ?_))
  rw [jfxEpsFarT_J]
  push_cast
  ring

/-- **The margins at the corrected budget with the far case**: `a + b + k ≤ 224,748,112`, `b ≤ 1,394,197,218`. -/
theorem margins_RB_far (a b k : ℕ) (hQ : a + b + k ≤ 224748112) (hb : b ≤ 1394197218) :
    totQ + 4 + (262172 + a + b + k) ≤ 2 ^ 28 ∧ totCB 3909225842 + (160973608 + b) ≤ 2 ^ 33 := by
  rw [totQ_eq, totCB_NC]
  constructor <;> omega

/-- **Failure fixture**: one more unit of collision weight breaks the per-query margin. -/
theorem margins_RB_over : ¬ (totQ + 4 + (262172 + 0 + 0 + 224748113) ≤ 2 ^ 28) := by
  rw [totQ_eq]
  norm_num

/-! ## 2. The per-prover data and the deployed theorems -/

section DeployedRB

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

open Classical in
/-- **The per-prover adaptive data at the production instance, at the corrected budget**: the run data
`JAdaptRunDataRB` at the prover read through `aProj s0`, the census bound, the link from `JRelD` to `Jrel`, and the
extraction bound `hExt` at `jDeployedShieldProtocolU`. -/
structure JAdaptDeployedDataRBU
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)) (q : ℕ)
    (εC εX : ℝ≥0∞) : Type 1 where
  d : JAdaptRunDataRB cfg.key cfg.domain cfg.pubAt (eAt cfg) (aProj s0 A) q
  hCenLe : d.εCen ≤ εC
  hJrel : ∀ G, aAcc cfg.pubAt (eAt cfg) (aProj s0 A) G →
    JRelD d.U cfg.key cfg.domain d.hs d.hL (aE (eAt cfg) (aProj s0 A)) (aR cfg.pubAt d.Ics (aProj s0 A))
      (aB cfg.pubAt (aProj s0 A)) (aI cfg.pubAt (aProj s0 A)) (aBT cfg.pubAt (aProj s0 A))
      (aJT cfg.pubAt (aProj s0 A)) blocks (aSegs (aProj s0 A)) d.ev d.X (jb4Base d.b4) d.InSat d.OutSat d.π d.ix G →
    Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
  hExt : prH (fun G =>
      (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
        (A.runLog G).1.1 (A.runLog G).1.2 = true
      ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
      ∧ ¬ JRelX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
          (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
          (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))
    ≤ εX

open Classical in
/-- **DEPLOYED J7 SOUNDNESS AT AN ADAPTIVELY CHOSEN STATEMENT, AT THE PRODUCTION INSTANCE, AT THE CORRECTED BUDGET.** -/
theorem jDeployed_runSoundX_ARBU
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hData : ∀ q (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)), A.Bounded q → q < 2 ^ 100 →
      JAdaptDeployedDataRBU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 A q (εC q) (εX q)) :
    JRunSoundX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) E Jrel
      (εAB εC εX) := by
  intro q A hA
  by_cases hq : q < 2 ^ 100
  · let D := hData q A hA hq
    rw [εAB, if_pos hq]
    have hrun := D.d.bound
    refine le_trans (prH_mono (B := fun G =>
        (aAcc cfg.pubAt (eAt cfg) (aProj s0 A) G
          ∧ ¬ JRelD D.d.U cfg.key cfg.domain D.d.hs D.d.hL (aE (eAt cfg) (aProj s0 A))
            (aR cfg.pubAt D.d.Ics (aProj s0 A)) (aB cfg.pubAt (aProj s0 A)) (aI cfg.pubAt (aProj s0 A))
            (aBT cfg.pubAt (aProj s0 A)) (aJT cfg.pubAt (aProj s0 A)) blocks (aSegs (aProj s0 A)) D.d.ev D.d.X
            (jb4Base D.d.b4) D.d.InSat D.d.OutSat D.d.π D.d.ix G)
        ∨ ((jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
              (A.runLog G).1.1 (A.runLog G).1.2 = true
            ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
            ∧ ¬ JRelX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
                (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
                (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))) ?_)
      (le_trans (prH_orR_le _ _) (add_le_add (hrun.trans (add_le_add le_rfl D.hCenLe)) D.hExt))
    intro G hG
    obtain ⟨hver, hbad⟩ := hG
    have hacc := aAcc_of_verify Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB s0 A G hver
    by_cases hJ : JRelD D.d.U cfg.key cfg.domain D.d.hs D.d.hL (aE (eAt cfg) (aProj s0 A))
        (aR cfg.pubAt D.d.Ics (aProj s0 A)) (aB cfg.pubAt (aProj s0 A)) (aI cfg.pubAt (aProj s0 A))
        (aBT cfg.pubAt (aProj s0 A)) (aJT cfg.pubAt (aProj s0 A)) blocks (aSegs (aProj s0 A)) D.d.ev D.d.X
        (jb4Base D.d.b4) D.d.InSat D.d.OutSat D.d.π D.d.ix G
    · exact Or.inr ⟨hver, D.hJrel G hacc hJ, hbad⟩
    · exact Or.inl ⟨hacc, hJ⟩
  · rw [εAB, if_neg hq]
    exact prH_le_oneA _

/-- **DEPLOYED J KNOWLEDGE SOUNDNESS AT THE PRODUCTION INSTANCE, CORRECTED BUDGET, AT EXACTLY D105'S ERROR.** -/
theorem jDeployed_knowledgeSound_ARBU_d105
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ ((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
      + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
    (xQ xC : ℕ) (hX : ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * (xQ : ℝ≥0∞) * uJ + (xC : ℝ≥0∞) * uJ)
    (hxQ : totQ + 4 + xQ ≤ 2 ^ 28) (hxC : totCB 3909225842 + xC ≤ 2 ^ 33)
    (hData : ∀ q (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)), A.Bounded q → q < 2 ^ 100 →
      JAdaptDeployedDataRBU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 A q (εC q) (εX q)) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) :=
  jDeployedU_knowledgeSound_of_runSoundX Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel _
    (fun q A hA => (jDeployed_runSoundX_ARBU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 εC εX
      hData q A hA).trans (εAB_fold εC εX hC xQ xC hX hxQ hxC q))

/-- **DEPLOYED J KNOWLEDGE SOUNDNESS WITH THE FAR CASE FOLDED IN**: the extraction term is the far case at the stage
prover's budget `q + 613` plus `q·a·u + (q + 1)·b·u + k·q²/|Dig|`, with `a + b + k ≤ 224,748,112` and
`b ≤ 1,394,197,218`. -/
theorem jDeployed_knowledgeSound_ARBU_far
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ ((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
      + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
    (a b k : ℕ)
    (hX : ∀ q, q < 2 ^ 100 → εX q ≤ jfxEpsFarT (q + 613) + (q : ℝ≥0∞) * (a : ℝ≥0∞) * uJ
      + ((q + 1 : ℕ) : ℝ≥0∞) * (b : ℝ≥0∞) * uJ + ((k * q * q : ℕ) : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞))
    (hQ : a + b + k ≤ 224748112) (hb : b ≤ 1394197218)
    (hData : ∀ q (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)), A.Bounded q → q < 2 ^ 100 →
      JAdaptDeployedDataRBU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 A q (εC q) (εX q)) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) :=
  jDeployed_knowledgeSound_ARBU_d105 Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 εC εX hC
    (262172 + a + b + k) (160973608 + b) (εX_far_units εX a b k hX) (margins_RB_far a b k hQ hb).1
    (margins_RB_far a b k hQ hb).2 hData

end DeployedRB

/-! ## Non-vacuity -/

/-- The margins hold at `a = b = 0` with the whole collision weight `224,748,112`, and the final bound at `q = 2^70` is
below `1`; failure fixture: one more unit of collision weight breaks the per-query margin. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k = 224748112 ∧ ¬ (totQ + 4 + (262172 + 0 + 0 + (k + 1)) ≤ 2 ^ 28)
  honestAccepts k := (totQ + 4 + (262172 + 0 + 0 + k) ≤ 2 ^ 28 ∧ totCB 3909225842 + (160973608 + 0) ≤ 2 ^ 33)
    ∧ ((ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ.fxQa : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(224748112 : ℕ), ⟨rfl, margins_RB_over⟩, margins_RB_far 0 0 224748112 (by norm_num) (by norm_num),
    ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ.fx_bound_lt_one⟩

end ZK60.Lib.SegmentRun.JPrivacy.JDeployedRB
