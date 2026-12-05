/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S4b step 2d (profile J, `w16b6j-dev-v1`): **the slot disjunct of the
stage doom is not needed; the stage doom at a reading on any prover's transcript is bounded by the define-draw and LogUp
bounds.**

Finding (2026-12-05): IN-C's and OUT-C's covers on J (`InCSat.jcsi_hdinX_gen`, `OutC.jcso_doomAt`, and every run-level
lemma built on them: `RunRd.jcsr_inc_doom_run`, `RunEp.jcsr_inc_doom_run_cl`, `RunRd.jcsr_outc_doom_run`) conclude
`StgDoomAtV … hostOf … F …` for EVERY slot schedule `hostOf` and slot polynomial `F`: their proofs refute the relation
from the define draws and LogUp alone. So the slot polynomial can be chosen. At `jcsfF0` (slot `k`'s polynomial the
constant `C_k / 2^{n_k}`, `C_k` the slot's claimed sum read off the trace), every slot's sumcheck state holds before
its first round (`jcsf_sl_alive0`: the cube sum of the constant is the claim), so the doom's third disjunct is empty and
the doom is a doomed define draw or a doomed LogUp run (`jcsf_doom2`). This replaces the work order's step 2 (a slot
bound via `exec_sumchecks_fs_knowledge`): no slot term enters the stage bound.

* **`jcsf_doom_bound`**: for any query-bounded prover, Pr[its transcript is a reading of the stage ∧ the doom at
  `F := jcsfF0` over its log ∧ `StgDefAtV` ∧ `StgLkAtV`] ≤ the define-draw bound + the LogUp bound (`RunFS`'s two bounds,
  union bound). Premises are exactly those of `jcsf_defs_bound` and `jcsf_lk_bound`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the slot state at `jcsfF0` holds at a concrete slot (over `GF`, empty
schedule, any window) (`jcsf_sl_alive0_fix`), and the doom's LogUp disjunct (hence the doom at `jcsfF0`) is inhabited
at S3b's concrete IN-C reading (`jcsf_doom_fix`), whose bound term evaluates below `1` (`RunFS.jcsf_term_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSO
import ZK60Formal.JBlockRel
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom

open ZK60 ZK60.Exec ZK60.Sound
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_defs_bound jcsf_lk_bound)
open scoped ENNReal

/-! ## 1. The slot polynomial that keeps every slot alive -/

section Slot

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The constant slot polynomial**: slot `k`'s polynomial is `C_k / 2^{n_k}`, `C_k` its claimed sum (`stgClaim`). -/
noncomputable def jcsfF0 (U : K) (P0 : Block.BlockParams) (hostOf : ℕ → List (ℕ × ℕ)) :
    StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K :=
  fun _ k sn _ => (stgClaim hostOf k sn).toK U * ((2 : K) ^ stgN P0 k)⁻¹

/-- `2^n ≠ 0` in an extension of the base field. -/
theorem jcsf_two_pow_ne (n : ℕ) : (2 : K) ^ n ≠ 0 := by
  have : CharP K gP := charP_of_injective_algebraMap (algebraMap GF K).injective gP
  refine pow_ne_zero n (fun h => ?_)
  have h2 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K gP] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  unfold gP at this
  norm_num at this

/-- The cube sum of a constant. -/
theorem jcsf_cube_const (n : ℕ) (c : K) : cubeSum (fun _ : Fin n → K => c) = (2 : K) ^ n * c := by
  simp [cubeSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **At `jcsfF0` every stage slot's sumcheck state holds before its first round**, at every log, window and header. -/
theorem jcsf_sl_alive0 (U : K) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (absOf : QB L → Option (List UInt8)) (k : ℕ) (Lg : List (QB L × Dig)) (a : ℕ) (x : List (TItem × Dig)) :
    (slotSub U ((stgSlotV P0 m hdrLen hostOf absOf (jcsfF0 U P0 hostOf) k).at Lg) a).St x [] := by
  rw [slotSub_St]
  refine Or.inr ?_
  show ((stgSlotV P0 m hdrLen hostOf absOf (jcsfF0 U P0 hostOf) k).stmt Lg x).2.toK U
    = cubeSum ((stgSlotV P0 m hdrLen hostOf absOf (jcsfF0 U P0 hostOf) k).stmt Lg x).1
  dsimp only [stgSlotV]
  split
  · show (stgClaim hostOf k _).toK U = cubeSum (fun _ => (stgClaim hostOf k _).toK U * ((2 : K) ^ stgN P0 k)⁻¹)
    rw [jcsf_cube_const, mul_comm, mul_assoc, inv_mul_cancel₀ (jcsf_two_pow_ne (stgN P0 k)), mul_one]
  · show Fp2.zero.toK U = cubeSum (fun _ => (0 : K))
    rw [Fp2.toK_zero, jcsf_cube_const, mul_zero]

/-- **The doom at `jcsfF0` is a doomed define draw or a doomed LogUp run**, at every reading. -/
theorem jcsf_doom2 (U : K) (key : Option Dig) (domain : List UInt8) (P0 : Block.BlockParams)
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hostOf : ℕ → List (ℕ × ℕ)) (absOf : QB L → Option (List UInt8))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K)
    (dg : ℕ → ℕ) (e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (h : StgDoomAtV U key domain P0 Pof m hdrLen bgaOf hostOf absOf (jcsfF0 U P0 hostOf) Φ dg e Λ G Lg τ)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs) :
    (∃ k ∈ stgDrawing P0, ¬ (stgDefSqV P0 m hdrLen absOf Φ dg k).St Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k))) [])
    ∨ ¬ (stgLkSqV m hdrLen e absOf Λ).St Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)) [] := by
  rcases h hdr core ch rs hrd with h1 | h2 | ⟨k, q, -, h3⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd (jcsf_sl_alive0 U P0 m hdrLen hostOf absOf k Lg _ _) h3

end Slot

/-! ## 2. The stage doom at a reading on the prover's transcript -/

section Bound

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}

/-- **THE STAGE DOOM UNDER FIAT–SHAMIR, AT A READING ON THE PROVER'S TRANSCRIPT.** For any query-bounded prover `A`
whose output's operations are `ops (A.run G)`: the probability that its transcript is a reading of the stage, the stage
is doomed there over the prover's log (`StgDoomAtV` at the slot polynomial `jcsfF0`), and the per-outcome facts
`StgDefAtV` and `StgLkAtV` hold, is at most the define-draw bound plus the LogUp bound (no slot term). -/
theorem jcsf_doom_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL64 : L < 2 ^ 64) (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (emax : ℕ)
    (hR : ∀ k ∈ stgDrawing P0, (stgDefSqV P0 m hdrLen (Block.absOfC (chainEncB key domain hs L hL)) Φ dg k).Rbr)
    (he : ∀ k ∈ stgDrawing P0, dg k ≤ emax)
    (sD : ℕ) (hwinD : ∀ k ∈ stgDrawing P0, sD < stgDefPos P0 m hdrLen k) (hΦ : ∀ k h, VwLoc sD (fun v => Φ v k h))
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (hRL : (stgLkSqV m hdrLen e (Block.absOfC (chainEncB key domain hs L hL)) Λ).Rbr)
    (sL : ℕ) (hwinL : sL < hdrLen + 4) (hΛ : VwLoc sL Λ)
    {α : Type} (ops : α → List Op) (ℓ q : ℕ) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => (∀ op ∈ ops (A.run G), op.len ≤ L) ∧ (ops (A.run G)).length ≤ ℓ
      ∧ (∃ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) hdr core ch rs)
      ∧ StgDoomAtV U key domain P0 Pof m hdrLen bgaOf hostOf (Block.absOfC (chainEncB key domain hs L hL))
          (jcsfF0 U P0 hostOf) Φ dg e Λ G (A.runLog G).2
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
      ∧ StgDefAtV U key domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB key domain hs L hL)) Φ G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
      ∧ StgLkAtV U key domain Pof m hdrLen bgaOf (Block.absOfC (chainEncB key domain hs L hL)) Λ G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
      ≤ ((((q * emax + sqND (stgDefsV P0 m hdrLen (Block.absOfC (chainEncB key domain hs L hL)) Φ dg)) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)
      + ((((q * e + m * e) : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig) := by
  have h1 := jcsf_defs_bound U hU hK2 key domain hs hL hL64 P0 Pof m hdrLen bgaOf Φ dg emax hR he sD hwinD hΦ hP hgt
    hgeom ops ℓ q A hA
  have h2 := jcsf_lk_bound U hU hK2 key domain hs hL hL64 Pof m hdrLen bgaOf e Λ hRL sL hwinL hΛ ops ℓ q A hA
  refine le_trans (MeasureTheory.measure_mono ?_) ((MeasureTheory.measure_union_le _ _).trans (add_le_add h1 h2))
  intro G hG
  rw [Set.mem_ofPred_eq] at hG
  obtain ⟨hfit, hlen, ⟨hdr, core, ch, rs, hrd⟩, hdoom, hDV, hLV⟩ := hG
  rcases jcsf_doom2 U key domain P0 Pof m hdrLen bgaOf hostOf _ Φ dg e Λ G _ _ hdoom hdr core ch rs hrd with hd | hd
  · left
    exact ⟨hfit, hlen, hdr, core, ch, rs, hrd, hd, hDV⟩
  · right
    exact ⟨hfit, hlen, hdr, core, ch, rs, hrd, hd, hLV⟩

end Bound

/-! ## 3. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI jcsiFixI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_lk_doom_fix jcsf_term_lt_one)

/-- The slot state at `jcsfF0` at a concrete slot: over `GF`, empty schedule, slot `0`, empty log and header. -/
theorem jcsf_sl_alive0_fix (P0 : Block.BlockParams) :
    (slotSub (0 : GF) ((stgSlotV (L := 64) P0 0 0 (fun _ => []) (fun _ => none)
      (jcsfF0 (0 : GF) P0 (fun _ => [])) 0).at []) 0).St [] [] :=
  jcsf_sl_alive0 0 P0 0 0 _ _ 0 [] 0 []

/-- **The doom at `jcsfF0` is inhabited at a concrete IN-C reading**: at S3b's fixture (over `GF`, J's words `1`, padded
embedding zero) the LogUp state is doomed for every log and header, so the doom's LogUp disjunct holds at every reading
(`jcsf_doom2`'s second case). -/
theorem jcsf_doom_fix (key : Option Dig) (domain : List UInt8) (P0 : Block.BlockParams)
    (Pof : List Fp2 → Block.BlockParams) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (Φ : StgVw 64 → (k : ℕ) →
      List Fp2 × List (List Fp2) → (Fin (P0.draws k) → GF) → GF) (G : QB 64 → Dig) (Lg : List (QB 64 × Dig))
    (τ : List (TItem × Dig)) :
    StgDoomAtV (0 : GF) key domain P0 Pof 15 0 bgaOf (fun _ => []) (fun _ => none) (jcsfF0 (0 : GF) P0 (fun _ => []))
      Φ (fun _ => 0) (2 ^ 19)
      (jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0) G Lg τ :=
  fun _ _ _ _ _ => Or.inr (Or.inl (jcsf_lk_doom_fix 15 0 (2 ^ 19) Lg _))

/-- The component's non-vacuity (gate convention): the doom at `jcsfF0` holds at a concrete IN-C instance (its LogUp
disjunct), and the LogUp bound's leading term at the IN-C parameters evaluates below `1`; the slot state at `jcsfF0`
holds at a concrete slot. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (QB 64 → Dig) × List (QB 64 × Dig) × List (TItem × Dig)
  premises x := StgDoomAtV (0 : GF) none [] ZK60.J.Blk.oneSlotP (fun _ => ZK60.J.Blk.oneSlotP) 15 0
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (fun _ => []) (fun _ => none)
      (jcsfF0 (0 : GF) ZK60.J.Blk.oneSlotP (fun _ => [])) (fun _ _ _ _ => 0) (fun _ => 0) (2 ^ 19)
      (jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0) x.1 x.2.1
      x.2.2
  honestAccepts _ := (slotSub (0 : GF) ((stgSlotV (L := 64) ZK60.J.Blk.oneSlotP 0 0 (fun _ => []) (fun _ => none)
      (jcsfF0 (0 : GF) ZK60.J.Blk.oneSlotP (fun _ => [])) 0).at []) 0).St [] []
    ∧ ∀ (K : Type) [Field K] [Fintype K] [Algebra GF K], Module.finrank GF K = 2 →
      (((2 ^ 64 * 2 ^ 19 + 15 * 2 ^ 19 : ℕ) : ℕ) : ℝ≥0∞) / Fintype.card K < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(fun _ => zeroDig, [], []), jcsf_doom_fix _ _ _ _ _ _ _ _ _,
    ⟨jcsf_sl_alive0_fix _, fun K _ _ _ hK2 => jcsf_term_lt_one (K := K) hK2⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom
