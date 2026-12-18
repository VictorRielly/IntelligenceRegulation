/-
Profile J v2 (D109), D113 (3): **a production-shaped run with many admissible inputs**, so that a hiding statement about
it has something to hide.

`AdmTokSJ.admRunS` has content length `0`: all `128` positions are template positions and it has exactly one admissible
input. `ProdShapeS.prodRunS` (the moderate-sexual template around `n = 55` content positions, verdict row `127`, the
production OUT-C scalars, synthetic zero weights, NOT the production weights) has `55` free positions.

* `prodTokS f`: the template's ids at the template positions and `f t` at the content positions;
* `prodTokS_inSpec` (stage IN-C passes it), `outCSpec_prod`, `prodRunS_outCSpec` (stage OUT-C at the production final
  norm `(127, 1024, 2439, 10)` on the zero row: verdict `0`), **`prodTokS_admissible`**: for EVERY `f` with values
  in `[1000, 131072)` the run's integer model accepts `prodTokS f` with verdict `0`;
* `content72` (position `72` is a content position), `prodTokS_ne` (different ids at position `72` give different
  inputs), **`prodTok_two`**: `prodTokA` (content ids `1000`) and `prodTokB` (content ids `1001`) are two different
  admissible inputs;
* **`prodTok_sameView`**: the two have the same public output and the same published leak, so the public view does not
  separate them.

No premise carries a conclusion. No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the pair `(prodTokA, prodTokB)` is admissible, different and has one public
view; failure control: the same content with the control id `999` at the content positions is refused, and the run with
`g0 = 128` is outside the OUT-C class.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ProdShapeS
import ZK60Formal.Lib.SegmentRun.JPrivacy.Leakage
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ProdWitS

open ZK60
open ZK60.RunShape (classifySpecP classifyModelP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ (admBlocksS)
open ZK60.Lib.SegmentRun.JPrivacy.Leakage (JChunkGeom jPublishedLeak jPublishedLeak_eq_of_served)
open ZK60.Lib.SegmentRun.JPrivacy.ProdShapeS (prodRunS prodRunS_inValid badG0RunS badG0RunS_outInvalid)
open private admBlocksS_runSpecP from ZK60Formal.Lib.SegmentRun.JHonest.AdmTokSJ

/-! ## 1. The inputs -/

/-- The input with the template's ids at the template positions and `f t` at the content positions. -/
def prodTokS (f : shieldS0.Tok → ℕ) : shieldS0.Tok → ℕ := fun t =>
  if prodRunS.inp.isT t = true then prodRunS.inp.kap t else f t

/-- Position `0` is a template position holding BOS. -/
theorem bos0 : prodRunS.inp.isT ⟨0, by decide⟩ = true ∧ prodRunS.inp.kap ⟨0, by decide⟩ = prodRunS.inp.bos := by
  decide

/-- **Stage IN-C passes every content of non-control vocabulary ids**, to the zero plane (the embedding is zero). -/
theorem prodTokS_inSpec (f : shieldS0.Tok → ℕ) (hf : ∀ t, 1000 ≤ f t ∧ f t < 131072) :
    ZK60.TokenRun.inSpec prodRunS.inp (prodTokS f) = some (fun _ => 0) := by
  have h1 : ∀ t, prodTokS f t < prodRunS.inp.V := fun t => by
    unfold prodTokS
    split_ifs
    · exact prodRunS_inValid.kap t
    · exact (hf t).2
  have h2 : ∀ t : shieldS0.Tok, (t : ℕ) = 0 → prodTokS f t = prodRunS.inp.bos := by
    intro t ht
    have ht0 : t = ⟨0, by decide⟩ := Fin.ext ht
    subst ht0
    unfold prodTokS
    rw [ite_eq_left bos0.1]
    exact bos0.2
  have h3 : ∀ t, prodRunS.inp.isT t = true → prodTokS f t = prodRunS.inp.kap t := by
    intro t ht
    unfold prodTokS
    rw [ite_eq_left ht]
  have h4 : ∀ t, prodRunS.inp.isT t = false → ¬ prodTokS f t < prodRunS.inp.ns := by
    intro t ht
    unfold prodTokS
    rw [ite_eq_right (by rw [ht]; decide)]
    exact Nat.not_lt.mpr (hf t).1
  unfold ZK60.TokenRun.inSpec
  rw [ite_eq_left ⟨h1, h2, h3, h4⟩]
  rfl

/-- **Stage OUT-C at the production scalars on the zero row**: `d = isqrt 2439 = 49`, every element's word is `0`, the
margin is `0` and the verdict `0`. -/
theorem outCSpec_prod : ZK60.Out.outCSpec
    (⟨fun _ => 0, 0, 127, 1024, 2439, 10, 5⟩ : ZK60.Out.OutCPublic shieldS0.d) (fun _ => 0) = some 0 := by
  have hss : ZK60.Circuit.ssOf 2439 (fun _ : Fin shieldS0.d => (0 : ℤ)) = 2439 := by
    simp [ZK60.Circuit.ssOf]
  have hsqrt : Nat.sqrt 2439 = 49 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  have hw : ZK60.Model.isqrtWitness 2439 = (49, 38, 60) := by
    unfold ZK60.Model.isqrtWitness
    show ((Nat.sqrt 2439 : ℤ), 2439 - (Nat.sqrt 2439 : ℤ) * (Nat.sqrt 2439 : ℤ),
      2 * (Nat.sqrt 2439 : ℤ) - (2439 - (Nat.sqrt 2439 : ℤ) * (Nat.sqrt 2439 : ℤ))) = (49, 38, 60)
    rw [hsqrt]
    norm_num
  have hok : ZK60.Circuit.NormOK 2439 := by
    unfold ZK60.Circuit.NormOK
    rw [hw]
    decide
  have helem : ZK60.Model.fnormElem 10 1024 127 32 49 0 = some (0, 50176, 50175) := by
    refine ZK60.Out.fnormElem_eq_some.mpr ?_
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num
  have hfn : ZK60.Out.fnormTok 2439 1024 127 10 (fun _ : Fin shieldS0.d => (0 : ℤ)) = some (49, fun _ => 0) := by
    unfold ZK60.Out.fnormTok
    rw [hss, ite_eq_left ⟨fun _ => ⟨by norm_num, by norm_num⟩, hok⟩, hw]
    have hlift : ZK60.Circuit.liftO (fun _ : Fin shieldS0.d => (ZK60.Model.fnormElem 10 1024 127 32 49 0).map Prod.fst)
        = some (fun _ => 0) :=
      ZK60.Circuit.liftO_eq_some.mpr fun _ => by rw [helem]; rfl
    rw [hlift]
    rfl
  have hm : ZK60.Out.margin (n := shieldS0.d) ⟨fun _ => 0, 0, 127, 1024, 2439, 10, 5⟩ (fun _ => 0) = 0 := by
    simp [ZK60.Out.margin]
  unfold ZK60.Out.outCSpec
  dsimp only
  rw [hfn, Option.map_some, hm]
  rfl

/-- The same at `prodRunS`, whose OUT-C data is stated at the generated constants. -/
theorem prodRunS_outCSpec : ZK60.Out.outCSpec prodRunS.out (fun _ => 0) = some 0 := outCSpec_prod

/-- **Every content of non-control vocabulary ids is admissible** at the production-shaped run, with verdict `0`. -/
theorem prodTokS_admissible (f : shieldS0.Tok → ℕ) (hf : ∀ t, 1000 ≤ f t ∧ f t < 131072) :
    classifySpecP prodRunS (prodTokS f) = some 0 := by
  unfold classifySpecP
  rw [prodTokS_inSpec f hf]
  change (ZK60.RunShape.runSpecP admBlocksS (fun _ => 0)).bind _ = some 0
  rw [admBlocksS_runSpecP]
  exact prodRunS_outCSpec

/-- Position `72`, the first after the prefix, is a content position. -/
theorem content72 : prodRunS.inp.isT ⟨72, by decide⟩ = false := by decide

/-- Contents that differ at position `72` give different inputs. -/
theorem prodTokS_ne {f g : shieldS0.Tok → ℕ} (h : f ⟨72, by decide⟩ ≠ g ⟨72, by decide⟩) :
    prodTokS f ≠ prodTokS g := by
  intro he
  have h72 := congrFun he ⟨72, by decide⟩
  unfold prodTokS at h72
  rw [ite_eq_right (by rw [content72]; decide), ite_eq_right (by rw [content72]; decide)] at h72
  exact h h72

/-! ## 2. Two different admissible inputs with one public view -/

/-- The first input: content id `1000` at each of the `55` content positions. -/
def prodTokA : shieldS0.Tok → ℕ := prodTokS fun _ => 1000

/-- The second input: content id `1001` at each of the `55` content positions. -/
def prodTokB : shieldS0.Tok → ℕ := prodTokS fun _ => 1001

theorem prodTokA_admissible : classifySpecP prodRunS prodTokA = some 0 :=
  prodTokS_admissible _ fun _ => ⟨by norm_num, by norm_num⟩

theorem prodTokB_admissible : classifySpecP prodRunS prodTokB = some 0 :=
  prodTokS_admissible _ fun _ => ⟨by norm_num, by norm_num⟩

/-- **THE PRODUCTION-SHAPED RUN HAS TWO DIFFERENT ADMISSIBLE INPUTS.** -/
theorem prodTok_two : (classifyModelP prodRunS).admissible prodTokA ∧ (classifyModelP prodRunS).admissible prodTokB
    ∧ prodTokA ≠ prodTokB :=
  ⟨⟨0, prodTokA_admissible⟩, ⟨0, prodTokB_admissible⟩, prodTokS_ne (by norm_num)⟩

/-- **The two inputs have one public view**: the same public output and the same published leak, at every chunk
geometry. A statement that a receipt shows nothing beyond the public view is about telling them apart. -/
theorem prodTok_sameView (geom : JChunkGeom) :
    (classifyModelP prodRunS).publicPart ((classifyModelP prodRunS).forward () prodTokA)
        = (classifyModelP prodRunS).publicPart ((classifyModelP prodRunS).forward () prodTokB)
      ∧ jPublishedLeak prodRunS geom prodTokA = jPublishedLeak prodRunS geom prodTokB := by
  refine ⟨?_, jPublishedLeak_eq_of_served prodRunS geom prodTok_two.1 prodTok_two.2.1⟩
  show (classifySpecP prodRunS prodTokA).getD 0 = (classifySpecP prodRunS prodTokB).getD 0
  rw [prodTokA_admissible, prodTokB_admissible]

/-! ## 3. The failure control, and non-vacuity -/

/-- **Failure control**: a content holding the control id `999` is refused (`999 < 1000`, the control-id class). -/
theorem ctlContent_refused : classifySpecP prodRunS (prodTokS fun _ => 999) = none := by
  have hnot : ¬ (∀ t, prodRunS.inp.isT t = false → ¬ prodTokS (fun _ => 999) t < prodRunS.inp.ns) := by
    intro h
    refine h ⟨72, by decide⟩ content72 ?_
    unfold prodTokS
    rw [ite_eq_right (by rw [content72]; decide)]
    show 999 < 1000
    norm_num
  unfold classifySpecP ZK60.TokenRun.inSpec
  rw [ite_eq_right fun h => hnot h.2.2.2]
  rfl

/-- Premise: the pair is `(prodTokA, prodTokB)`. Honest: both are admissible at the production-shaped run, they are
different, they have one published leak; failure controls: the control id `999` in the content is refused, and the run
with `g0 = 128` is outside the OUT-C class. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (shieldS0.Tok → ℕ) × (shieldS0.Tok → ℕ)
  premises x := x = (prodTokA, prodTokB)
  honestAccepts x := classifySpecP prodRunS x.1 = some 0 ∧ classifySpecP prodRunS x.2 = some 0 ∧ x.1 ≠ x.2
    ∧ (∀ geom, jPublishedLeak prodRunS geom x.1 = jPublishedLeak prodRunS geom x.2)
    ∧ classifySpecP prodRunS (prodTokS fun _ => 999) = none ∧ ¬ badG0RunS.out.Valid

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(prodTokA, prodTokB), rfl, prodTokA_admissible, prodTokB_admissible, prodTok_two.2.2,
    fun geom => (prodTok_sameView geom).2, ctlContent_refused, badG0RunS_outInvalid⟩

end ZK60.Lib.SegmentRun.JPrivacy.ProdWitS
