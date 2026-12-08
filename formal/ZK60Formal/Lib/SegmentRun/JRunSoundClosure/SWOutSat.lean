/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 37: **the bundle-internal OUT-C relation at S**
(FINDING J7c-5, ruling (b)).

S's entry family (`FinASJ.sES`, `entryAt`) does not refuse a statement with verdict `≥ 2`, while every OUT-C cover needs
the verdict bound `b ≤ 1`. The bundle's `OutSat` at S is therefore weakened to
**`OutSatVS … G := (sOfA … G).verdict ≤ 1 → OutSatA … G`**; the final theorem at SUV keeps the unweakened relation
(DeployedV2V (ii): an accepted SUV run has verdict `≤ 1`, where the two agree, `outSatVS_iff`).

* **`OutSatVS`**, **`outSatVS_iff`** (at verdict `≤ 1` it is `OutSatA`), **`outSatVS_of_gt`** (at verdict `≥ 2` it
  holds), **`not_outSatVS`** (its refusal gives the verdict bound and the refused `OutSatA`: what the OUT-C cover reads).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the weakening is load-bearing exactly at the verdict: at a
verdict-`2` statement the weakened relation holds while `jcsOutRel` (which requires `b ≤ 1`) fails (failure control);
at verdict `0` the two agree (honest).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSat

open ZK60 ZK60.Exec ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA OutSatA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsOutRel)

section Def

variable {Hdr : Type} (Lq : ℕ) (R : ClassifyRunPublicP shieldS0)

/-- **The bundle's OUT-C relation at S** (ruling (b) on FINDING J7c-5): `OutSatA` whenever the prover's statement has
verdict `≤ 1`. -/
def OutSatVS {K' : Type} [Field K'] (π : K' → GF) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (X : (QB Lq → Dig) → ℕ → K') : (QB Lq → Dig) → Prop := fun G =>
  (sOfA Lq s0 A G).verdict ≤ 1 → OutSatA Lq R π s0 A X G

/-- At verdict `≤ 1` the weakened relation is `OutSatA`. -/
theorem outSatVS_iff {K' : Type} [Field K'] (π : K' → GF) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (X : (QB Lq → Dig) → ℕ → K') (G : QB Lq → Dig) (hb : (sOfA Lq s0 A G).verdict ≤ 1) :
    OutSatVS Lq R π s0 A X G ↔ OutSatA Lq R π s0 A X G :=
  ⟨fun h => h hb, fun h _ => h⟩

/-- At verdict `≥ 2` the weakened relation holds. -/
theorem outSatVS_of_gt {K' : Type} [Field K'] (π : K' → GF) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (X : (QB Lq → Dig) → ℕ → K') (G : QB Lq → Dig) (hb : 1 < (sOfA Lq s0 A G).verdict) :
    OutSatVS Lq R π s0 A X G :=
  fun h => absurd h (Nat.not_le.mpr hb)

/-- **Its refusal gives the verdict bound and the refused `OutSatA`.** -/
theorem not_outSatVS {K' : Type} [Field K'] (π : K' → GF) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (X : (QB Lq → Dig) → ℕ → K') (G : QB Lq → Dig) (h : ¬ OutSatVS Lq R π s0 A X G) :
    (sOfA Lq s0 A G).verdict ≤ 1 ∧ ¬ OutSatA Lq R π s0 A X G := by
  by_cases hb : (sOfA Lq s0 A G).verdict ≤ 1
  · exact ⟨hb, fun hs => h (fun _ => hs)⟩
  · exact absurd (fun h' => absurd h' hb) h

end Def

/-! ## Non-vacuity -/

/-- Premises (failure control): `jcsOutRel` at verdict `2` fails (its first conjunct `b ≤ 1`), for every public data,
reading and matrix. Honest: at verdict `0` the weakened implication's antecedent holds, so it is the relation itself. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises b := 2 ≤ b ∧ ∀ (L : ℕ) (Rp : ClassifyRunPublicP shieldS0) (pix : shieldS0.Pos → ℕ)
    (X : (QB L → Dig) → ℕ → GF) (G : QB L → Dig), ¬ jcsOutRel Rp id pix b X G
  honestAccepts _ := ∀ (P Q : Prop), (0 ≤ 1 → P) → (P → Q) → Q

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 : ℕ), ⟨le_rfl, fun _ _ _ _ _ h => absurd h.1 (by decide)⟩, fun _ _ hP hPQ => hPQ (hP (Nat.zero_le 1))⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSat
