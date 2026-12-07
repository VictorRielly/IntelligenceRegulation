/-
Facts for the Fiat–Shamir model at Profile J v2 (steps 2 and 3 of the privacy lane, session 3).

1. **Obstruction 1 is gone at v2.** At v1 a tower column was hashed by a query outside the point set (the column
   digest), so `FSModel.sep` forced every possible column into the value-independent set `dep`
   (`JDagWitnessObstructions.toyDep_forced`: `2^256` inputs). At v2 the column bytes go into the salted leaf query
   itself, a point whose input is a function of the values and coins only, so it reads no oracle input:
   `toySaltedPt_sep_empty` (the v2 toy point is separated by `dep = ∅`) next to `toyDep_forced`. For the deployed
   leaf layer the same fact is the D109 `HonestShieldProgSalted.saltedLeafLayerPProg_spec` (`DepIn ∅`). With `dep = ∅`
   the cardinality premise `2 * mDep ≤ jZKShape.pts` of `J194DagModelSpec` holds with `mDep = 0`
   (`jZKShape_dep_zero`).
2. **Squeeze ≠ absorb.** A squeeze input is `47` bytes (`squeezeInput_length`), an absorb input at least `48`
   (`absorbInput_length_ge`), so the two transcript queries never coincide under any keys (`squeezeQ_ne_absorbQ`):
   the posTag fork of `WireRun.emitBlock` meets the "always a different query" branch of
   `RelaxedChainSpec.JCausalFSSpecR` (Rust `private_block/hash_domain_tests.rs:51-53`).
3. **Block `k`'s end tag is block `k + 1`'s start tag.** A successful `emitBlockR` leaves the run state at the
   post-tower transcript `ending` it wrote `posTag H ending` from (`emitBlockR_ok_transcript`), and the next block's
   start tag is `posTag H` of that state's transcript; the two are one query, so one model point
   (`emitBlockR_end_eq_next_start`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDagWitnessObstructions

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.V2ChainFacts

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDagWitnessObstructions (toyDepPt toyDep_forced obsOneDig)
open JRunInterface (State Frame Cursor)

/-! ## 1. The salted leaf point reads no oracle input -/

/-- Toy v2 point: the salted leaf query of a column whose content is the previous value `v` (no column digest). -/
def toySaltedPt (salt v : Dig) : Fin 3 × Dig := (1, if salt = v then salt else v)

/-- **Obstruction 1 is gone (toy).** The v2 point is separated by the empty dependence set: it reads no oracle input,
while the v1 point `toyDepPt` forces every `(2, t)` into `dep` (`toyDep_forced`). -/
theorem toySaltedPt_sep_empty (salt : Dig) :
    (∀ (H H' : Fin 3 × Dig → Dig) (v : Dig), (∀ z ∈ (∅ : Set (Fin 3 × Dig)), H z = H' z) →
      (fun (_ : Fin 3 × Dig → Dig) => toySaltedPt salt v) H = (fun _ => toySaltedPt salt v) H') ∧
    ∀ dep : Set (Fin 3 × Dig),
      (∀ (H H' : Fin 3 × Dig → Dig) (v : Dig), (∀ z ∈ dep, H z = H' z) → toyDepPt H v = toyDepPt H' v) →
      ((2 : Fin 3), obsOneDig) ∈ dep :=
  ⟨fun _ _ _ _ => rfl, fun dep hsep => toyDep_forced dep hsep obsOneDig⟩

/-- With an empty dependence set the cardinality premise holds with `mDep = 0`. -/
theorem jZKShape_dep_zero : 2 * 0 ≤ ZK60.Lib.SegmentRun.JPrivacy.Schedule.jZKShape.pts := Nat.zero_le _

/-! ## 2. Squeeze and absorb inputs never coincide -/

theorem squeezeInput_length (st : Dig) (ctr : UInt64) : (squeezeMsg st ctr).length = 47 := by
  simp [squeezeMsg, squeezeTag, length_le64]

theorem absorbInput_length_ge (st : Dig) (label data : List UInt8) : 48 ≤ (absorbMsg st label data).length := by
  simp [absorbMsg, length_le64]
  omega

/-- **Squeeze ≠ absorb**, under any keys and states. -/
theorem squeezeQ_ne_absorbQ (k k' : Option Dig) (st st' : Dig) (ctr : UInt64) (label data : List UInt8) :
    (⟨k, squeezeMsg st ctr⟩ : HIn) ≠ ⟨k', absorbMsg st' label data⟩ := by
  intro h
  have hm := congrArg (fun q : HIn => q.msg.length) h
  simp only [squeezeInput_length] at hm
  have := absorbInput_length_ge st' label data
  omega

/-! ## 3. One point for block `k`'s end tag and block `k + 1`'s start tag -/

/-- A successful `emitBlockR` returns the state at the post-tower transcript whose tag it wrote as the end tag. -/
theorem emitBlockR_ok_transcript {Source : Type} (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (prove : WireRun.LocalBlock Source)
    (k : Fin blocks) (before after : WireRun.RunState Source) (frame : Frame)
    (h : emitBlockR lr H tag bdig geom rev2 prove k before = .ok (after, frame)) :
    ∃ f ps cs,
      prove k { before with transcript := jStageAbsC H bdig k.val before.transcript } =
        .ok (f, ps, cs, after.transcript) ∧
      encodeInstalledJBlockR lr H tag (geom k) (rev2 k) k f before.binding
        (posTag H before.transcript) (posTag H after.transcript) = .ok frame := by
  unfold emitBlockR at h
  split at h
  · cases h
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨f, ps, cs, tr⟩, hp, raw, he, hf⟩ := h
    cases hf
    exact ⟨f, ps, cs, hp, he⟩

/-- **End tag = next start tag.** The end tag block `k` writes and the start tag the next frame computes from the
returned state are the same `posTag` query. -/
theorem emitBlockR_end_eq_next_start {Source : Type} (lr : LeafRule) (H : HIn → Dig) (tag : MTag)
    (bdig : ℕ → Dig) (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (prove : WireRun.LocalBlock Source)
    (k : Fin blocks) (before after : WireRun.RunState Source) (frame : Frame)
    (h : emitBlockR lr H tag bdig geom rev2 prove k before = .ok (after, frame)) :
    ∃ f ps cs ending,
      prove k { before with transcript := jStageAbsC H bdig k.val before.transcript } = .ok (f, ps, cs, ending) ∧
      encodeInstalledJBlockR lr H tag (geom k) (rev2 k) k f before.binding
        (posTag H before.transcript) (posTag H ending) = .ok frame ∧
      posTag H ending = posTag H after.transcript := by
  obtain ⟨f, ps, cs, hp, he⟩ := emitBlockR_ok_transcript lr H tag bdig geom rev2 prove k before after frame h
  exact ⟨f, ps, cs, after.transcript, hp, he, rfl⟩

/-! ## 4. Non-vacuity -/

/-- The squeeze/absorb separation on concrete inputs (premise: the two messages are built; conclusion: distinct). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises st := (squeezeMsg st 0).length = 47
  honestAccepts st := (⟨none, squeezeMsg st 0⟩ : HIn) ≠ ⟨none, absorbMsg st [] []⟩

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨zeroDig, squeezeInput_length _ _, squeezeQ_ne_absorbQ _ _ _ _ _ _ _⟩

end ZK60.Lib.SegmentRun.JPrivacy.V2ChainFacts
