/-
Profile J v2 (D109), the reduction lane: **the D111 soundness target `εJ_d111` and the knowledge-soundness
reduction at SUV over a per-adversary bound** (ruling on FINDING red-sc1, items 1 and 2).

* **`εJ_d111 q := q·2^-100 + 2^-95`**: D111 (soundness `≤ 2^-95`), named as the D105 seal named `εJ_d105`.
  `Statements.εsTarget` is not changed. `εJ_d111_eq95`: it is `TwinJT.εJ95`.
* **`d111_units`**: the gated units `totQ + 4 + 8,220 + sQ3 = 52,347,024 ≤ 2^28` and
  `totCB 3909225842 + 129,218,400 + sF3 = 7,461,525,368 ≤ 2^33` (`SideFitS3.fixS3_final`).
* **`d111_bound`**: the gated bound `(q·52,347,024 + 7,461,525,368)·2^-128 ≤ εJ_d111 q` for every `q`, in the exact
  form `RedD7.soundSUV7` concludes; **`d111_bound_one`**: at `qa = 1` it is `≤ εJ_d111 0` (the fixed part
  `7,513,872,392 ≤ 2^33`), which is how a `0`-query prover is charged.
* **The gap, recorded as `jDeployed_d105_vs_target_gap` records D105's**: `d111_vs_target_gap`:
  `¬ (εJ_d111 0 ≤ εsTarget 0)` and `¬ ∀ q, εJ_d111 q ≤ εsTarget q` (`2^-95 > 2^-100`); `target_le_d111`:
  `εsTarget q ≤ εJ_d111 q` (the target is the stricter); `d111_lt_d105`: `εJ_d111 q < εJ_d105 q` (D111 improves D105's
  `2^-94` floor).
* **`ksSUV_of`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSUV …) εJ_d111` from the per-adversary
  bound for every adversary `A` with a budget `1 ≤ qa < 2^100` (`q = 0` through `qa = 1` and `Bounded.mono`,
  `q ≥ 2^100` by `jRunSoundX_one`). The per-adversary bound is this reduction's input, not a premise of the final
  theorem: `RedKs.ksSUV7` supplies it from `RedD7.soundSUV7` and the lanes' items stated for every adversary.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `εJ_d111 0 < 1` and the gated bound at `q = 1` holds; failure control
(`d111_fail`): a fixed part larger than the room by one (`2^33 + 1` units) is over `εJ_d111 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinSUV
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SideFitS3
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinD111

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP classifyModelP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldU1_circuitIff)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSUV)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSUX (extSU)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX knowledgeSound_of_runSoundX jRunSoundX_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ u28 u33)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ totQ_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (totCB totCB_NC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SideFitS3 (sQ3 sF3)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJT (εJ95)
open ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness (εJ_d105)

/-! ## 1. The D111 target -/

/-- **The D111 soundness target** (D111: soundness `≤ 2^-95`): `q·2^-100 + 2^-95`. -/
noncomputable def εJ_d111 (q : ℕ) : ℝ≥0∞ :=
  (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95

/-- It is the inline profile `TwinJT.εJ95` the earlier SU theorems use. -/
theorem εJ_d111_eq95 : εJ_d111 = εJ95 := rfl

theorem εJ_d111_lt_one : εJ_d111 0 < 1 := by
  unfold εJ_d111
  rw [Nat.cast_zero, zero_mul, zero_add, inv_two_pow_eq]
  exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)

theorem one_le_εJ_d111_of_ge {q : ℕ} (hq : 2 ^ 100 ≤ q) : 1 ≤ εJ_d111 q :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJT.one_le_εJ95_of_ge hq

/-- `εJ_d111` in units of `2^-128`: `(q·2^28 + 2^33)·2^-128`. -/
theorem εJ_d111_units (q : ℕ) : εJ_d111 q = (((q * 2 ^ 28 + 2 ^ 33 : ℕ) : ℝ≥0∞)) * uJ := by
  unfold εJ_d111
  rw [← u28, ← u33]
  push_cast
  ring

/-! ## 2. The gated bound against the target -/

/-- **The gated units**: per query `52,347,024 ≤ 2^28`, fixed `7,461,525,368 ≤ 2^33`. -/
theorem d111_units :
    totQ + 4 + 8220 + sQ3 = 52347024 ∧ totCB 3909225842 + 129218400 + sF3 = 7461525368 := by
  refine ⟨?_, ?_⟩
  · rw [totQ_eq]; unfold sQ3; norm_num
  · rw [totCB_NC]; unfold sF3; norm_num

/-- **THE GATED BOUND MEETS D111**: `(q·52,347,024 + 7,461,525,368)·2^-128 ≤ εJ_d111 q`, in the exact form of
`RedD7.soundSUV7`'s conclusion. -/
theorem d111_bound (q : ℕ) :
    (((q * (totQ + 4 + 8220 + sQ3) + (totCB 3909225842 + 129218400 + sF3) : ℕ) : ℝ≥0∞)) * uJ ≤ εJ_d111 q := by
  rw [εJ_d111_units, d111_units.1, d111_units.2]
  exact mul_le_mul_left (Nat.cast_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left _ (by norm_num)) (by norm_num))) uJ

/-- The same bound with the literal constants. -/
theorem d111_bound_lit (q : ℕ) : (((q * 52347024 + 7461525368 : ℕ) : ℝ≥0∞)) * uJ ≤ εJ_d111 q := by
  have h := d111_bound q
  rw [d111_units.1, d111_units.2] at h
  exact h

/-- **A `0`-query prover is charged at `qa = 1`**: the bound at `1` is within `εJ_d111 0`
(`52,347,024 + 7,461,525,368 = 7,513,872,392 ≤ 2^33`). -/
theorem d111_bound_one :
    (((1 * (totQ + 4 + 8220 + sQ3) + (totCB 3909225842 + 129218400 + sF3) : ℕ) : ℝ≥0∞)) * uJ ≤ εJ_d111 0 := by
  rw [εJ_d111_units, d111_units.1, d111_units.2]
  exact mul_le_mul_left (Nat.cast_le.mpr (by norm_num)) uJ

/-! ## 3. The gap to `εsTarget` (recorded as D105's is) -/

/-- **The D111-vs-`εsTarget` gap**: D111's fixed part `2^-95` exceeds `εsTarget 0 = 2^-100`, so this profile does not
meet `Statements.εsTarget`; D111 is the ruling the seal is stated at. -/
theorem d111_vs_target_gap :
    ¬ (εJ_d111 0 ≤ εsTarget 0) ∧ ¬ (∀ q, εJ_d111 q ≤ εsTarget q) := by
  have h0 : ¬ (εJ_d111 0 ≤ εsTarget 0) := by
    intro hle
    have hlhs : εJ_d111 0 = (2⁻¹ : ℝ≥0∞) ^ 95 := by simp [εJ_d111]
    have hrhs : εsTarget 0 = (2⁻¹ : ℝ≥0∞) ^ 100 := by simp [εsTarget]
    rw [hlhs, hrhs, inv_two_pow_eq, inv_two_pow_eq, Nat.cast_one] at hle
    have hmul := mul_le_mul_left hle (((2 ^ 95 : ℕ) : ℝ≥0∞) * ((2 ^ 100 : ℕ) : ℝ≥0∞))
    have hL : (1 : ℝ≥0∞) / ((2 ^ 95 : ℕ) : ℝ≥0∞) * (((2 ^ 95 : ℕ) : ℝ≥0∞) * ((2 ^ 100 : ℕ) : ℝ≥0∞))
        = ((2 ^ 100 : ℕ) : ℝ≥0∞) := by
      rw [← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
    have hR : (1 : ℝ≥0∞) / ((2 ^ 100 : ℕ) : ℝ≥0∞) * (((2 ^ 95 : ℕ) : ℝ≥0∞) * ((2 ^ 100 : ℕ) : ℝ≥0∞))
        = ((2 ^ 95 : ℕ) : ℝ≥0∞) := by
      rw [mul_comm ((2 ^ 95 : ℕ) : ℝ≥0∞), ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [hL, hR] at hmul
    norm_cast at hmul
  exact ⟨h0, fun hall => h0 (hall 0)⟩

/-- `εsTarget q ≤ εJ_d111 q`: the D63 target is the stricter one. -/
theorem target_le_d111 (q : ℕ) : εsTarget q ≤ εJ_d111 q := by
  have h : εsTarget q = (((q * 2 ^ 28 + 2 ^ 28 : ℕ) : ℝ≥0∞)) * uJ := by
    unfold εsTarget
    rw [← u28]
    push_cast
    ring
  rw [h, εJ_d111_units]
  exact mul_le_mul_left (Nat.cast_le.mpr (Nat.add_le_add_left (by norm_num) _)) uJ

/-- `εJ_d111 q < εJ_d105 q`: D111's floor `2^-95` is below D105's `2^-94`. -/
theorem d111_lt_d105 (q : ℕ) : εJ_d111 q < εJ_d105 q := by
  have h0 := ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJT.εJ95_lt_d105
  unfold εJ95 εJ_d105 at h0
  rw [Nat.cast_zero, zero_mul, zero_add, zero_add] at h0
  unfold εJ_d111 εJ_d105
  have hne : (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.pow_ne_top (by norm_num))
  exact (ENNReal.add_lt_add_iff_left hne).mpr h0

/-! ## 4. Knowledge soundness at SUV from the per-adversary bound -/

section Ks

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)

open Classical in
/-- **KNOWLEDGE SOUNDNESS AT SUV AT D111 FROM THE PER-ADVERSARY BOUND**: if every adversary with a budget
`1 ≤ qa < 2^100` accepts while the strengthened relation fails at `extSU` with probability at most the gated bound,
then `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSUV …) εJ_d111`. -/
theorem ksSUV_of
    (hbad : ∀ (qa : ℕ) (A : AdvS Hdr Lq), 1 ≤ qa → qa < 2 ^ 100 → A.Bounded qa →
      prH (fun G =>
        (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ ¬ JRelX R (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) True G
            (A.runLog G).1.1 (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL (A.runLog G).2 (A.runLog G).1.1
              (A.runLog G).1.2))
      ≤ (((qa * (totQ + 4 + 8220 + sQ3) + (totCB 3909225842 + 129218400 + sF3) : ℕ) : ℝ≥0∞)) * uJ) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      εJ_d111 := by
  refine knowledgeSound_of_runSoundX R _ (shieldU1_circuitIff R hR hIn hOut hWeights)
    (FinSUV.suv_opensOut_acc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (by rw [shdU1_blks_length hR]; omega)
    (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL) (fun _ _ _ _ => True) _ ?_
  intro q A hA
  by_cases hq : q < 2 ^ 100
  · rcases Nat.eq_zero_or_pos q with h0 | hpos
    · subst h0
      exact (hbad 1 A le_rfl (by norm_num) (OC.Bounded.mono hA (Nat.zero_le 1))).trans d111_bound_one
    · exact (hbad q A hpos hq hA).trans (d111_bound q)
  · exact (jRunSoundX_one R _ (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL) (fun _ _ _ _ => True) q A hA).trans
      (one_le_εJ_d111_of_ge (not_lt.mp hq))

end Ks

/-! ## Non-vacuity -/

/-- **Failure control**: a fixed part over the room by one is over `εJ_d111 0`. -/
theorem d111_fail : ¬ ((((2 ^ 33 + 1 : ℕ) : ℝ≥0∞)) * uJ ≤ εJ_d111 0) := by
  rw [εJ_d111_units]
  intro h
  have hu : uJ ≠ 0 := by unfold uJ; exact pow_ne_zero _ (by norm_num)
  have hu' : uJ ≠ ⊤ := by unfold uJ; exact ENNReal.pow_ne_top (by norm_num)
  have h2 := Nat.cast_le.mp ((ENNReal.mul_le_mul_iff_left hu hu').mp h)
  norm_num at h2

/-- Premises: the fixed part over the room fails (failure control). Honest: the target is below `1` at `q = 0` and the
gated bound meets it at `q = 1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 1 ∧ ¬ ((((2 ^ 33 + 1 : ℕ) : ℝ≥0∞)) * uJ ≤ εJ_d111 0)
  honestAccepts q := εJ_d111 0 < 1 ∧ (((q * 52347024 + 7461525368 : ℕ) : ℝ≥0∞)) * uJ ≤ εJ_d111 q
    ∧ ¬ (εJ_d111 0 ≤ εsTarget 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), ⟨rfl, d111_fail⟩, εJ_d111_lt_one, d111_bound_lit 1, d111_vs_target_gap.1⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinD111
