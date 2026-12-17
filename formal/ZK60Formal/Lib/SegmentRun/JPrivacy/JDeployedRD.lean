/-
Profile J (`w16b6j-dev-v1`): **the deployed theorems with the far case at the DEPLOYED record** (`FarDepJ`, the
IN-C replay with the oracle-reading decoder, `15,719` replay queries, first round at `2^-115`), and **the far/close split
of the extraction obligation `hExt`**.

* `εX_farD_units`: an extraction term made of the deployed far case `jfxEpsFarD (q + 15,719)`, a per-query part
  `q·a·u`, a `(q + 1)·b·u` part and a collision part `k·q²/|Dig|` is at most `q·(8,220 + a + b + k)·u +
  (129,218,400 + b)·u`;
* `margins_RB_farD`: the fold's margins hold when `a + b + k ≤ 225,002,064` and `b ≤ 1,425,952,426`;
* **`jDeployed_knowledgeSound_ARBU_farD`**: `KnowledgeSound` at `jDeployedShieldProtocolU` at exactly
  `q·2^-100 + 2^-95` for such an `εX` (constant `7,163,982,166` units with `b = 0`, about `2^-95.26`);
* **`hExt_far_split`**: `Pr[verify ∧ Jrel ∧ ¬ JRelX] ≤ jfxEpsFarD (qa + 15,719) + Pr[verify ∧ Jrel ∧ CloseInJ ∧
  ¬ JRelX]` for every `qa`-query prover (`FarDepJ.jfa_far_dep` on the part where IN-C's input is not close at the
  prover's statement and own log). The close part is the rest of `hExt`.

Named premises (none carries a conclusion; all public): `FarDepJ.jfa_far_dep`'s (`KeySep`, header fits, the IN-C
decoder's canonicity, the field, `L` and the domain facts).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the margins hold at `a = b = 0` with collision weight `225,002,064`;
failure fixture `margins_RB_farD_over`: one more unit breaks the per-query margin.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedRB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.JDeployedRD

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (prH_orR_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (capLJ bLJ totQ totQ_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (totCB totCB_NC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj eAt aAcc_of_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldXJ (sqDig_le_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StgClJ (CloseInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDecJ (jfxEpsFarD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepJ (viD pD jfa_far_dep jfxEpsFarD_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (decInJ)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedU (jDeployedShieldProtocolU)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedRB (εAB JAdaptDeployedDataRBU jDeployed_knowledgeSound_ARBU_d105)

/-! ## 1. The fold with the deployed far case -/

/-- **The deployed far case, a per-query part, a `(q + 1)` part and a collision part, in the fold's form.** -/
theorem εX_farD_units (εX : ℕ → ℝ≥0∞) (a b k : ℕ)
    (hX : ∀ q, q < 2 ^ 100 → εX q ≤ jfxEpsFarD (q + 15719) + (q : ℝ≥0∞) * (a : ℝ≥0∞) * uJ
      + ((q + 1 : ℕ) : ℝ≥0∞) * (b : ℝ≥0∞) * uJ + ((k * q * q : ℕ) : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞)) :
    ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * ((8220 + a + b + k : ℕ) : ℝ≥0∞) * uJ
      + ((129218400 + b : ℕ) : ℝ≥0∞) * uJ := by
  intro q hq
  refine (hX q hq).trans ((add_le_add le_rfl (sqDig_le_units k q hq)).trans (le_of_eq ?_))
  rw [jfxEpsFarD_J]
  push_cast
  ring

/-- **The margins with the deployed far case**: `a + b + k ≤ 225,002,064`, `b ≤ 1,425,952,426`. -/
theorem margins_RB_farD (a b k : ℕ) (hQ : a + b + k ≤ 225002064) (hb : b ≤ 1425952426) :
    totQ + 4 + (8220 + a + b + k) ≤ 2 ^ 28 ∧ totCB 3909225842 + (129218400 + b) ≤ 2 ^ 33 := by
  rw [totQ_eq, totCB_NC]
  constructor <;> omega

/-- **Failure fixture**: one more unit of collision weight breaks the per-query margin. -/
theorem margins_RB_farD_over : ¬ (totQ + 4 + (8220 + 0 + 0 + 225002065) ≤ 2 ^ 28) := by
  rw [totQ_eq]
  norm_num

/-! ## 2. The deployed theorem and the far/close split of `hExt` -/

section Deployed

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **DEPLOYED J KNOWLEDGE SOUNDNESS WITH THE DEPLOYED FAR CASE FOLDED IN**, at exactly `q·2^-100 + 2^-95`. -/
theorem jDeployed_knowledgeSound_ARBU_farD
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ ((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
      + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
    (a b k : ℕ)
    (hX : ∀ q, q < 2 ^ 100 → εX q ≤ jfxEpsFarD (q + 15719) + (q : ℝ≥0∞) * (a : ℝ≥0∞) * uJ
      + ((q + 1 : ℕ) : ℝ≥0∞) * (b : ℝ≥0∞) * uJ + ((k * q * q : ℕ) : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞))
    (hQ : a + b + k ≤ 225002064) (hb : b ≤ 1425952426)
    (hData : ∀ q (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)), A.Bounded q → q < 2 ^ 100 →
      JAdaptDeployedDataRBU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 A q (εC q) (εX q)) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) :=
  jDeployed_knowledgeSound_ARBU_d105 Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 εC εX hC
    (8220 + a + b + k) (129218400 + b) (εX_farD_units εX a b k hX) (margins_RB_farD a b k hQ hb).1
    (margins_RB_farD a b k hQ hb).2 hData

/-- **THE FAR/CLOSE SPLIT OF THE EXTRACTION OBLIGATION**: accepting with `Jrel` while `JRelX` fails is, up to the
deployed far case `jfxEpsFarD (qa + 15,719)`, accepting with `Jrel` and IN-C's input close at the prover's statement
and own log while `JRelX` fails. -/
theorem hExt_far_split {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK : Fintype.card K = gP ^ 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (h143 : 143 ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y,
      (decInJ (L := Lq) (viD cfg) (pD cfg) (cfg.pubAt s) r b x).run G = some y →
        Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (hsep : KeySep cfg.P₀.stageTag cfg.key)
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)) (qa : ℕ)
    (hA : A.Bounded qa) (hqa : qa < 2 ^ 100) :
    prH (fun G =>
        (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
        ∧ ¬ JRelX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
            (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
            (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))
      ≤ jfxEpsFarD (qa + 15719) + prH (fun G =>
        (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
        ∧ CloseInJ Hdr cfg.P₀.stageTag Lq h64 cfg.key cfg.domain hs hL ((aProj s0 A).run G).1 (A.runLog G).2
        ∧ ¬ JRelX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
            (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
            (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2)) := by
  refine le_trans (prH_mono (B := fun G =>
      (ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ.aAcc cfg.pubAt (eAt cfg) (aProj s0 A) G
        ∧ ¬ CloseInJ Hdr cfg.P₀.stageTag Lq h64 cfg.key cfg.domain hs hL ((aProj s0 A).run G).1 (A.runLog G).2)
      ∨ ((jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
        ∧ CloseInJ Hdr cfg.P₀.stageTag Lq h64 cfg.key cfg.domain hs hL ((aProj s0 A).run G).1 (A.runLog G).2
        ∧ ¬ JRelX R (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
            (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
            (E (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))) ?_)
    ((prH_orR_le _ _).trans (add_le_add
      (jfa_far_dep U hU hK hbij hL20 hL64 h64 h143 cfg hs hL hhf hcan hsep s0 A qa hA hqa) le_rfl))
  intro G hG
  obtain ⟨hv, hj, hx⟩ := hG
  by_cases hc : CloseInJ Hdr cfg.P₀.stageTag Lq h64 cfg.key cfg.domain hs hL ((aProj s0 A).run G).1 (A.runLog G).2
  · exact Or.inr ⟨hv, hj, hc, hx⟩
  · exact Or.inl ⟨aAcc_of_verify Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB s0 A G hv, hc⟩

end Deployed

/-! ## Non-vacuity -/

/-- The margins hold at `a = b = 0` with the whole collision weight `225,002,064`, and the final bound at `q = 2^70`
is below `1`; failure fixture: one more unit of collision weight breaks the per-query margin. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k = 225002064 ∧ ¬ (totQ + 4 + (8220 + 0 + 0 + (k + 1)) ≤ 2 ^ 28)
  honestAccepts k := (totQ + 4 + (8220 + 0 + 0 + k) ≤ 2 ^ 28 ∧ totCB 3909225842 + (129218400 + 0) ≤ 2 ^ 33)
    ∧ ((ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ.fxQa : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(225002064 : ℕ), ⟨rfl, margins_RB_farD_over⟩, margins_RB_farD 0 0 225002064 (by norm_num) (by norm_num),
    ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ.fx_bound_lt_one⟩

end ZK60.Lib.SegmentRun.JPrivacy.JDeployedRD
