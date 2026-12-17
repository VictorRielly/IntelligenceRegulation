/-
Profile J (`w16b6j-dev-v1`): **the extraction term at J in its three-part form, folded into D105's error at the
production instance `JDeployedU.jDeployedShieldProtocolU`** (D77 (1): the input commitment opens at radius `768`).

The extraction bound `hExt` at the production instance has three parts (`u = 2^-128`):
* the input commitment's far case `Pr[accept ∧ ¬ CloseIn]`, a per-query term `q·a·u` (the endpoint test's rounds:
  `ProtocolClassifyEP.XTest.εA_ep` `≤ 2^-115 = 2^13·u`, `XTest.εB_ep` `≤ 2^-126`, per query);
* the extraction failure, `(q + 1)·b·u`;
* the collisions, `k·q²/|Dig|`.

* `εX_units_J`: such an `εX` is at most `q·(a + b + k)·u + b·u` for every `q < 2^100` (`FoldXJ.sqDig_le_units`).
* **`jDeployed_knowledgeSound_ARU_d105X`**: `KnowledgeSound` at `jDeployedShieldProtocolU` at EXACTLY
  `q·2^-100 + 2^-95` from `JDeployedU`'s per-prover data with `εX` in that form, when `a + b + k ≤ 225,010,284` and
  `b ≤ 1,561,462,294` (`FoldXJ`'s margins: `2^28 - (totQ + 4)` and `2^33 - totC`).
* `fxXJ_fits`: at `a = 2^13 + 1 = 8193`, `b = 1,310,720`, the collision weight may be as large as `k = 223,691,371`
  and the margins hold.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the margins hold at those numbers (so every part has positive weight) and
the final bound at `q = 2^70` is below `1`; failure fixture `fxXJ_over`: one more unit of collision weight breaks the
per-query margin.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedU
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.JDeployedUX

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
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (capLJ bLJ totQ totC totQ_eq totC_eq)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldXJ (sqDig_le_units)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedU (jDeployedShieldProtocolU JAdaptDeployedDataRU
  jDeployed_knowledgeSound_ARU_d105)

/-- **The three-part extraction term in the fold's form**: `q·a·u + (q + 1)·b·u + k·q²/|Dig| ≤ q·(a + b + k)·u + b·u`
for every `q < 2^100`. -/
theorem εX_units_J (εX : ℕ → ℝ≥0∞) (a b k : ℕ)
    (hX : ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * (a : ℝ≥0∞) * uJ + ((q + 1 : ℕ) : ℝ≥0∞) * (b : ℝ≥0∞) * uJ
      + ((k * q * q : ℕ) : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞)) :
    ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * ((a + b + k : ℕ) : ℝ≥0∞) * uJ + (b : ℝ≥0∞) * uJ := by
  intro q hq
  refine (hX q hq).trans ((add_le_add le_rfl (sqDig_le_units k q hq)).trans (le_of_eq ?_))
  push_cast
  ring

section Deployed

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **DEPLOYED J KNOWLEDGE SOUNDNESS AT THE PRODUCTION INSTANCE, WITH THE EXTRACTION TERM IN ITS THREE-PART FORM**:
`KnowledgeSound` at `jDeployedShieldProtocolU` at exactly `q·2^-100 + 2^-95` when `a + b + k ≤ 225,010,284` and
`b ≤ 1,561,462,294`. -/
theorem jDeployed_knowledgeSound_ARU_d105X
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ ((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
      + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
    (a b k : ℕ)
    (hX : ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * (a : ℝ≥0∞) * uJ + ((q + 1 : ℕ) : ℝ≥0∞) * (b : ℝ≥0∞) * uJ
      + ((k * q * q : ℕ) : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞))
    (hQ : a + b + k ≤ 225010284) (hb : b ≤ 1561462294)
    (hData : ∀ q (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)), A.Bounded q → q < 2 ^ 100 →
      JAdaptDeployedDataRU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 A q (εC q) (εX q)) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) :=
  jDeployed_knowledgeSound_ARU_d105 Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 εC εX hC
    (a + b + k) b (εX_units_J εX a b k hX) (by rw [totQ_eq]; omega) (by rw [totC_eq]; omega) hData

end Deployed

/-- **At J's numbers the margins hold**: `a = 8193`, `b = 1,310,720`, collision weight `k = 223,691,371`. -/
theorem fxXJ_fits : 8193 + 1310720 + 223691371 ≤ 225010284 ∧ 1310720 ≤ 1561462294 ∧
    totQ + 4 + (8193 + 1310720 + 223691371) ≤ 2 ^ 28 ∧ totC + 1310720 ≤ 2 ^ 33 := by
  rw [totQ_eq, totC_eq]
  norm_num

/-- **Failure fixture**: one more unit of collision weight breaks the per-query margin. -/
theorem fxXJ_over : ¬ (8193 + 1310720 + 223691372 ≤ 225010284) := by norm_num

/-! ## Non-vacuity -/

/-- The margins hold at J's numbers and the final bound at `q = 2^70` is below `1`; failure fixture: one more unit of
collision weight breaks the per-query margin. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (8193 + 1310720 + 223691372 ≤ 225010284)
  honestAccepts _ := (8193 + 1310720 + 223691371 ≤ 225010284 ∧ 1310720 ≤ 1561462294)
    ∧ ((ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ.fxQa : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxXJ_over, ⟨fxXJ_fits.1, fxXJ_fits.2.1⟩, ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ.fx_bound_lt_one⟩

end ZK60.Lib.SegmentRun.JPrivacy.JDeployedUX
