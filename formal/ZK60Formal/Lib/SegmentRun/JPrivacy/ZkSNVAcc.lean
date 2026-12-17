/-
Route (b1), piece [D]: **the good branch is inhabited at the deployed run** (honest-run non-vacuity of `jAccepts`).

* `exists_of_prHC`: a bound `1 - ε ≤ prHC E` with `ε < 1` gives an oracle and prover coins at which `E` holds;
* `svVerify_isOk`: the verdict-checked verifier (`jDeployedShieldProtocolSV`) accepts only an `.ok` receipt;
* **`exists_jAccepts_of_complete`**: at any run statement and configuration with the pins and the public sizes,
  an admissible input `x` and completeness of the SV protocol at a constant below `1` give an answer vector `v`
  with `jAccepts .. v`: the honest answers (`chainVals`) of `jB1FM` at an oracle and coins at which the honest
  receipt is accepted (`jB1FM_prove`, `jDeployedSV_prove`, `SolB1DRefusal.model_accepts_iff`);
* **`exists_jAccepts_adm`**: at `Lq = 2^20`, `R := admRunS`, `cfg := jDeployedConfigS admRunS`, the admitted input
  `admX` (`admTokS`, verdict `0`), every public draw `dBase` and every rung choice `rJ tJ rB tB`, some answer vector
  is accepted. Completeness is `SolCompClosedJ.jDeployedSV_complete_adm` at `εcTarget < 1`; no other premise.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the admitted run, the admitted input's verdict is `0`, the start
message and header fit `2^20`, `exists_jAccepts_adm` holds, the constant used is below `1` (`εcTarget < 1`) and the
sure event has probability `1` (`prHC_fixture`, so `exists_of_prHC` applies to it at `ε = 0`). Failure controls: the out-of-vocabulary input is
refused (`oobTokS_refused`, so it is no admissible input), and at `ε = 1` the probability bound holds for an empty
event (`nonVacuity_discriminates`), so `exists_of_prHC` needs `ε < 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SolCompClosedJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DRefusal

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.ZKHonest ZK60.ZKW16
open ZK60.J
open ZK60.ProtocolClassify (ClsStmt abLabShape)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP classifyModelP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jDeployedShieldProtocolS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSV jDeployedSV_prove)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_dom jDeployedConfigS_hdr)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput verdictOf hvOf)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.B1FSModel (jB1FM jB1FM_prove)

/-! ## 1. Positive probability gives a point -/

/-- **A bound `1 - ε ≤ prHC E` with `ε < 1` gives an oracle and coins at which `E` holds.** -/
theorem exists_of_prHC {Q D C : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    [Fintype C] [Nonempty C] [Inhabited C] (E : (Q → D) → C → Prop) {ε : ℝ≥0∞}
    (h : 1 - ε ≤ prHC E) (hε : ε < 1) : ∃ H c, E H c := by
  by_contra hne
  have hset : {p : (Q → D) × C | E p.1 p.2} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hp => hne ⟨p.1, p.2, hp⟩
  have h0 : prHC E = 0 := by
    unfold prHC
    rw [hset]
    exact MeasureTheory.measure_empty
  rw [h0] at h
  exact absurd (tsub_pos_of_lt hε) (not_lt.mpr h)

/-! ## 2. Completeness gives an accepted answer vector -/

section Gen

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **The SV verifier accepts only an `.ok` receipt.** -/
theorem svVerify_isOk (G : QB Lq → Dig) (W : Unit) (st : Option (ClsStmt Hdr)) (rc : Except Unit JFrames)
    (h : (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G W st rc = true) :
    rc.isOk = true := by
  cases rc with
  | ok fs => rfl
  | error e =>
    have hf : (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G W st
        (.error e) = false := by
      cases st <;> rfl
    rw [hf] at h
    exact absurd h Bool.false_ne_true

/-- **Completeness gives an accepted answer vector**: the honest answers of `jB1FM` at an oracle and coins where the
honest SV receipt is accepted. -/
theorem exists_jAccepts_of_complete (hPins : JConfigPinsS R cfg)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hfit : 64 + ((cfg.hw cfg.hdr).shape.length + (cfg.hw cfg.hdr).params.length +
      (cfg.hw cfg.hdr).chunk.length + 84) ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (x : JAdmInput R) (hx0 : Nonempty (JAdmInput R)) {εc : ℝ≥0∞} (hεc : εc < 1)
    (hc : Complete (classifyModelP R)
      (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εc) :
    ∃ v, jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v := by
  have hadm : (classifyModelP R).admissible x.1 := ⟨verdictOf x, hvOf x⟩
  obtain ⟨G, c, hE⟩ := exists_of_prHC _ (hc () x.1 hadm) hεc
  obtain ⟨hver, -⟩ := hE
  have hok := svVerify_isOk Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G () _ _ hver
  rw [jDeployedSV_prove, ← jB1FM_prove Lq hL20 R hR hWeights hIn hOut cfg hPins hdom hfit dBase hx0 G x c] at hok
  refine ⟨chainVals ((jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).pts x c G) G, ?_⟩
  rw [SolB1DRefusal.model_accepts_iff Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB x c]
  exact hok

end Gen

/-! ## 3. At the admitted deployed run -/

/-- The admitted input `admTokS` (verdict `0`) as an admissible input of `admRunS`. -/
def admX : JAdmInput admRunS := ⟨admTokS, by rw [admTokS_admissible]; rfl⟩

theorem admX_verdict : verdictOf admX = 0 :=
  Option.some.inj ((hvOf admX).symm.trans admTokS_admissible)

theorem admDom : (startMsg (jDeployedConfigS admRunS).domain).length ≤ 2 ^ 20 := by
  rw [(jDeployedConfigS_dom admRunS).2.2]
  norm_num

theorem admFit :
    64 + (((jDeployedConfigS admRunS).hw (jDeployedConfigS admRunS).hdr).shape.length +
      ((jDeployedConfigS admRunS).hw (jDeployedConfigS admRunS).hdr).params.length +
      ((jDeployedConfigS admRunS).hw (jDeployedConfigS admRunS).hdr).chunk.length + 84) ≤ 2 ^ 20 :=
  (jDeployedConfigS_hdr admRunS (Lq := 2 ^ 20) le_rfl (jDeployedConfigS admRunS).hdr).2.2.2

theorem admSh :
    48 + abLabShape.length + ((jDeployedConfigS admRunS).hw (jDeployedConfigS admRunS).hdr).shape.length
      ≤ 2 ^ 20 := by
  have h1 := admFit
  have h2 : abLabShape.length ≤ 100 := by decide
  omega

/-- **HONEST NON-VACUITY OF THE GOOD BRANCH**: at `Lq = 2^20`, `R := admRunS`, `cfg := jDeployedConfigS admRunS`
and the admitted input, for every public draw and rung choice some answer vector is accepted. -/
theorem exists_jAccepts_adm (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (hx0 : Nonempty (JAdmInput admRunS)) :
    ∃ v, jAccepts (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
      (jDeployedConfigS admRunS) admDom admSh dBase hx0 rJ tJ rB tB v :=
  exists_jAccepts_of_complete (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
    admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit admSh
    admX hx0 InstalledRefusalBound.epsCTarget_lt_one
    (SolCompClosedJ.jDeployedSV_complete_adm (2 ^ 20) le_rfl dBase rJ tJ rB tB)

/-! ## Non-vacuity -/

/-- The sure event has probability `1`, and the completeness constant is below `1`. -/
theorem prHC_fixture :
    prHC (Q := Bool) (D := Bool) (Coins := Bool) (fun _ _ => True) = 1 ∧ εcTarget < 1 := by
  refine ⟨?_, InstalledRefusalBound.epsCTarget_lt_one⟩
  unfold prHC
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro p _
  trivial

/-- Premises: the admitted run with its admitted input (verdict `0`) and the public sizes at `2^20`. Honest: every
public draw and rung choice has an accepted answer vector at that run; the sure event has probability `1` and the
completeness constant is below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS ∧ verdictOf x = 0 ∧
    (startMsg (jDeployedConfigS admRunS).domain).length ≤ 2 ^ 20 ∧
    48 + abLabShape.length + ((jDeployedConfigS admRunS).hw (jDeployedConfigS admRunS).hdr).shape.length ≤ 2 ^ 20
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain),
    ∃ v, jAccepts (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
      (jDeployedConfigS admRunS) admDom admSh dBase ⟨x⟩ rJ tJ rB tB v) ∧
    prHC (Q := Bool) (D := Bool) (Coins := Bool) (fun _ _ => True) = 1 ∧ εcTarget < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨admX, ⟨rfl, admX_verdict, admDom, admSh⟩, fun dBase rJ tJ rB tB =>
    exists_jAccepts_adm dBase rJ tJ rB tB ⟨admX⟩, prHC_fixture⟩

/-- **Failure controls**: the out-of-vocabulary input is no admissible input of `admRunS`; at `ε = 1` the probability
bound holds for the empty event, which has no point. -/
theorem nonVacuity_discriminates :
    (∀ x : JAdmInput admRunS, x.1 ≠ oobTokS) ∧
    (1 - (1 : ℝ≥0∞) ≤ prHC (Q := Bool) (D := Bool) (Coins := Bool) (fun _ _ => False) ∧
      ¬ ∃ (H : Bool → Bool) (c : Bool), (fun (_ : Bool → Bool) (_ : Bool) => False) H c) := by
  refine ⟨fun x hx => ?_, ⟨by rw [tsub_self]; exact bot_le, fun ⟨_, _, h⟩ => h⟩⟩
  have h := x.2
  rw [hx, oobTokS_refused] at h
  exact Bool.false_ne_true h

end ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc
