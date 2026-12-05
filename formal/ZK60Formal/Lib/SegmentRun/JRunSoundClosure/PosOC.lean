/-
D102 step 7, lane J7 closure, session 17, option (A) piece 1 (Neon 2026-12-05T06:45:00Z, the record-field finding
06:42:26Z): **the run's position tag as an oracle computation.**

The installed verifier's `RunSteps.pos` is `ExecBlockVerify.posTag H` (`run::position_tag`: two `challenge_fp2`
squeezes of a clone of the transcript, as 32 bytes). It READS THE ORACLE, so the replay's premise `hpos : ∀ G,
(R G).pos = pos0` with a `G`-free `pos0` is false at the installed record. Option (A): the replay asks the tag's two
squeeze queries itself. This file gives that computation.

* `posOC t`: the two squeeze queries of `t` (each one `liftH` query, `RetainedFrontierOC.liftHashOC`), then the tag.
* `posOC_run`: `(posOC t).run G = posTag (liftH G) t` (the installed field, exactly).
* `posOC_bounded`: at most `2` queries.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 64` (the 47-byte squeeze messages are queried), the
computation at the zero transcript is bounded by `2` and NOT by `1` (`posOC_not_bounded1`): both queries are asked.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontierOC
import ZK60Formal.ExecBlockVerify
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC

open ZK60 ZK60.Exec ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (liftHashOC liftHashOC_run liftHashOC_bounded)

/-- **`run::position_tag` as an oracle computation**: the squeeze of `t` and the squeeze after it, each one `liftH`
query; the tag is the two `challenge_fp2` values' bytes. -/
def posOC {L : ℕ} (t : Tr) : OC (QB L) Dig Dig :=
  (liftHashOC (L := L) ⟨t.key, squeezeMsg t.state t.counter⟩).bind fun a =>
    (liftHashOC (L := L) ⟨t.key, squeezeMsg a (t.counter + 1)⟩).bind fun b =>
      .ret ⟨(challengeFp2Of a).toBytes ++ (challengeFp2Of b).toBytes, by simp [fp2_toBytes_length]⟩

/-- **The computation returns the installed position tag.** -/
theorem posOC_run {L : ℕ} (G : QB L → Dig) (t : Tr) : (posOC (L := L) t).run G = posTag (liftH G) t := by
  unfold posOC
  rw [OC.run_bind, liftHashOC_run, OC.run_bind, liftHashOC_run]
  rfl

/-- **At most two queries.** -/
theorem posOC_bounded {L : ℕ} (t : Tr) : (posOC (L := L) t).Bounded 2 := by
  unfold posOC
  refine (OC.Bounded.bind (t := 1) (q := 1) (liftHashOC_bounded _) (fun a => ?_)).mono le_rfl
  refine (OC.Bounded.bind (t := 1) (q := 0) (liftHashOC_bounded _) (fun b => ?_)).mono le_rfl
  exact trivial

/-- The zero transcript (state of zero bytes, counter `0`, unkeyed). -/
def tr0 : Tr := ⟨zeroDig, 0, none⟩

/-- **Both queries are asked** at `L = 64`: the computation is not bounded by `1`. -/
theorem posOC_not_bounded1 : ¬ (posOC (L := 64) tr0).Bounded 1 := by
  have h47 : ∀ d : Dig, ∀ c : UInt64, (squeezeMsg d c).length ≤ 64 := by
    intro d c
    simp [squeezeMsg, squeezeTag, le64_length]
  intro h
  unfold posOC at h
  simp only [liftHashOC, h47, ↓reduceDIte, OC.bind, OC.Bounded] at h
  exact h zeroDig

/-- The component's non-vacuity (gate convention): at `L = 64` the position tag's computation at the zero
transcript is bounded by `2` and not by `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (posOC (L := 64) tr0).Bounded 2 ∧ ¬ (posOC (L := 64) tr0).Bounded 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, posOC_bounded tr0, posOC_not_bounded1⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC
