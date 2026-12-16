/-
Route (b1), D110, piece [D], `D2`: IN-C's slot arithmetic at J's OWN IN-C parameters (rule `lrV2`), for the input
half of segment `0`.

J's IN-C verifier is `(shieldConfigR lrV2 P).input = shdP_incVR lrV2 ..`, a rule-`lr` twin of the legacy
`shdP_incV ..` that overrides only the opening-check fields. The slot parameters (`bp`), the public data (`pub`) and
the geometry are the shared `incVAt ..` fields. The bridge is ONE-SIDED: each side is shown equal to the shared
`incVAt ..` normal form by its own `rfl`; no definitional check compares the two records.

* `withV B mv pv`: `B` with its two opening-check fields replaced; `draws_withV`, `define_withV`, `slotD_withV`,
  `slotN_withV`, `stgPrivVals_withV`, `slotPolyK_withV`, `slotPolynomial_withV`: none of these reads them;
  **`incV_bp_withV`**: two IN-C verifiers with the same public data, geometry and dimensions have the same slot
  parameters up to those fields (generic over the records).
* `jInV_eq`, `incVR_*_nf`, `incV_*_nf`: the one-sided normal forms; **`jIn_premises`**: J's IN-C verifier has the
  legacy `shdVi`'s public data, geometry and dimensions at the pin `embeddingFold = embFoldL`.
* Generically over an IN-C verifier `V` with those three fields (instantiated at `V := (shieldConfigR lrV2 P).input`
  by `jIn_premises`):
  - **`v_unsel_facts`**: at the unselected slots `0`, `2`, `3`, J's installed slot polynomial
    (`ConcreteSlots.slotPolynomial`) at `V`'s parameters, on the legacy claim reader `incCsL`, has the slot's
    individual degree and a vanishing cube sum, under the code-checked `α` guard and `define` success (both read off
    an accepted run: `ZkSD2Run.jAccepts_checks`, `ZkSD2Def.jAccepts_defs`);
  - **`v_slot1_facts`**: the same at the selected slot `1` (lane `.output`), at a plane holding the input embedding
    and a canonical pair, under the run's input shape and an admissible input;
  - `v_slotND`: the slot variable counts and degrees are `shdP_L2Spec 0`'s.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at an unselected slot the code selects no lane, and the opening-check
replacement keeps the degree bound; failure control (`nonVacuity_discriminates`): slot `1` is selected.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Def
import ZK60Formal.Lib.SegmentRun.JHonest.IncSelJ
import ZK60Formal.HonestShieldZKProgHelpers

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.IncSlotsJ (incCsL inc_legacy_facts)
open ZK60.Lib.SegmentRun.JHonest.IncSlot1J (ghostRnd PlaneIsEmb incDefQZC_regeo inc_slotShape1 inc_slotN1
  inc_slot1_poly_eq)
open ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ (facts_cast)
open ZK60.Lib.SegmentRun.JHonest.LoopArithJ (slotPolynomial_none_eq)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 LeafRule shdP_incVR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)

/-! ## 1. Slot parameters up to their opening-check fields -/

section WithV

/-- `B` with its two opening-check fields replaced. -/
abbrev withV (B : BlockParams)
    (mv : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (pv : (HIn → Dig) → Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr) : BlockParams :=
  { B with maskVerify := mv, pcsVerify := pv }

variable (B : BlockParams)
  (mv : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
  (pv : (HIn → Dig) → Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

theorem draws_withV : (withV B mv pv).draws = B.draws := rfl

theorem define_withV (e : ℕ) : (atLog (withV B mv pv) e).define = (atLog B e).define := rfl

theorem slotD_withV (s : ℕ) : slotD (withV B mv pv) s = slotD B s := rfl

theorem slotN_withV (s : ℕ) : slotN (withV B mv pv) s = slotN B s := rfl

theorem buildClaim_withV (e : ℕ) : Block.buildClaim (atLog (withV B mv pv) e) = Block.buildClaim (atLog B e) := rfl

theorem stgPrivVals_withV (e : ℕ) (cs : Cm → Block.ZClaim → shdP_K) (rho es : List Fp2) : ∀ tabs : List Tab,
    stgPrivVals shdP_U shdP_hbij (atLog (withV B mv pv) e) cs rho es tabs =
      stgPrivVals shdP_U shdP_hbij (atLog B e) cs rho es tabs
  | [] => rfl
  | .priv p :: ts => by
    simp only [stgPrivVals]
    rw [stgPrivVals_withV e cs rho es ts, buildClaim_withV]
  | .eq _ _ :: ts => by
    simp only [stgPrivVals]
    exact stgPrivVals_withV e cs rho es ts
  | .pub _ :: ts => by
    simp only [stgPrivVals]
    exact stgPrivVals_withV e cs rho es ts

theorem slotPolyK_withV (elog : ℕ → ℕ) (cs : Cm → Block.ZClaim → shdP_K) (s : ℕ) (df : SlotDef) :
    slotPolyK (withV B mv pv) elog cs s df = slotPolyK B elog cs s df := by
  funext x
  unfold slotPolyK
  dsimp only
  rw [stgPrivVals_withV]
  rfl

theorem slotPolynomial_withV (e : ℕ) (assign : Cm → Block.ZClaim → shdP_K) (sel : Option Lane)
    (plane : Lane → List Fp) (pair : Fp2) (s : ℕ) (df : SlotDef) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (withV B mv pv) e) assign sel plane pair s df =
      ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog B e) assign sel plane pair s df := by
  funext x
  unfold ConcreteSlots.slotPolynomial ConcreteSlots.privateWords
  dsimp only
  rw [stgPrivVals_withV]
  rfl

/-- **Two IN-C verifiers with the same public data, geometry and dimensions have the same slot parameters up to the
two opening-check fields** (generic: no concrete record is unfolded). -/
theorem incV_bp_withV (V₁ V₂ : IncV) (hp : V₁.pub = V₂.pub) (hg : V₁.geo = V₂.geo) (hb : V₁.blk = V₂.blk)
    (cx : IncCtx) : V₁.bp cx = withV (V₂.bp cx) V₁.maskVerify V₁.pcsVerify := by
  obtain ⟨p1, g1, b1, e1, m1, pc1, ep1⟩ := V₁
  obtain ⟨p2, g2, b2, e2, m2, pc2, ep2⟩ := V₂
  dsimp only at hp hg hb
  subst hp hg hb
  rfl

end WithV

/-! ## 2. One-sided normal forms of J's IN-C verifier -/

section Bridge

theorem jInV_eq (lr : LeafRule) (P : ShieldInstance) :
    (shieldConfigR lr P).input =
      shdP_incVR lr P.stageTag P.statement P.embeddingDigest P.embeddingFold P.inRow := rfl

variable (lr : LeafRule) (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig)
  (embFold : List Fp2 → List Fp2) (bInRow : ℕ)

theorem incVR_pub_nf : (shdP_incVR lr tag Rp embDigest embFold bInRow).pub = shdP_incPub Rp embDigest embFold := by
  unfold shdP_incVR LeafRuleExec.incVAtR
  dsimp only
  rfl

theorem incVR_geo_nf : (shdP_incVR lr tag Rp embDigest embFold bInRow).geo = shdP_incGeo bInRow := by
  unfold shdP_incVR LeafRuleExec.incVAtR
  dsimp only
  rfl

theorem incVR_blk_nf : (shdP_incVR lr tag Rp embDigest embFold bInRow).blk = shdP_stgDim := by
  unfold shdP_incVR LeafRuleExec.incVAtR
  dsimp only
  rfl

theorem incV_pub_nf : (shdP_incV tag Rp embDigest embFold bInRow).pub = shdP_incPub Rp embDigest embFold := rfl

theorem incV_geo_nf : (shdP_incV tag Rp embDigest embFold bInRow).geo = shdP_incGeo bInRow := rfl

theorem incV_blk_nf : (shdP_incV tag Rp embDigest embFold bInRow).blk = shdP_stgDim := rfl

variable (P : ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp)

include hEmb in
/-- **J's IN-C public data is the legacy `shdVi`'s** (at the pin `embeddingFold = embFoldL`). -/
theorem jInPub_eq :
    (shieldConfigR lrV2 P).input.pub = (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub := by
  rw [jInV_eq, incVR_pub_nf, hEmb, incV_pub_nf]

theorem jInGeo_eq :
    (shieldConfigR lrV2 P).input.geo = (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).geo := by
  rw [jInV_eq, incVR_geo_nf, incV_geo_nf]

theorem jInBlk_eq :
    (shieldConfigR lrV2 P).input.blk = (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).blk := by
  rw [jInV_eq, incVR_blk_nf, incV_blk_nf]

theorem jInLog : (shieldConfigR lrV2 P).input.geo.bLogN = 14 := by
  rw [jInV_eq, incVR_geo_nf]
  rfl

end Bridge

/-! ## 3. The slot facts, generically over an IN-C verifier with the legacy public data -/

section Facts

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (ed : Dig) (row : ℕ)
  (V : IncV) (hp : V.pub = (shdVi tag Rp ed row).pub) (hg : V.geo = (shdVi tag Rp ed row).geo)
  (hb : V.blk = (shdVi tag Rp ed row).blk)
  (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6) (rnd : IncRand) (ch : List Fp2)
  (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
  (hbad : incAlphaBad (incCtx V.pub ch) = false)

include hp hg hb in
/-- `V`'s slot parameters at `ch` are the legacy ones up to the two opening-check fields. -/
theorem vBp_eq : V.bp (incCtx V.pub ch) =
    withV ((shdVi tag Rp ed row).bp (incCtx (shdVi tag Rp ed row).pub ch)) V.maskVerify V.pcsVerify := by
  rw [hp]
  exact incV_bp_withV V _ hp hg hb _

include hp hg in
theorem vElog_eq : incElog V.pub V.geo.bLogN = incElog (shdVi tag Rp ed row).pub 14 := by
  rw [hp, hg]
  rfl

include hp hg hb hchLen hchCan hbad in
/-- **The unselected IN-C slots' arithmetic at `V`'s parameters**: individual degree and vanishing cube sum of J's
installed slot polynomial on the legacy reader. -/
theorem v_unsel_facts (s : ℕ) (hs : s = 0 ∨ s = 2 ∨ s = 3) (hist : Hist) (dr : List Fp2)
    (hdrLen : dr.length = (V.bp (incCtx V.pub ch)).draws s) (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)).define s hist dr = .ok df)
    (plane : Lane → List Fp) (pair : Fp2) :
    IndDegLE (slotD (V.bp (incCtx V.pub ch)) s)
        (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s))
          (incCsL tag Rp ed x epR rnd ch) (jIncSel s) plane pair s df) ∧
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
          (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s))
          (incCsL tag Rp ed x epR rnd ch) (jIncSel s) plane pair s df) = 0 := by
  rw [vBp_eq tag Rp ed row V hp hg hb ch, draws_withV] at hdrLen
  rw [vBp_eq tag Rp ed row V hp hg hb ch, vElog_eq tag Rp ed row V hp hg, define_withV] at hdef
  rw [vBp_eq tag Rp ed row V hp hg hb ch, vElog_eq tag Rp ed row V hp hg, slotD_withV, slotPolynomial_withV]
  rw [hp] at hbad
  have hsel : jIncSel s = none := by
    rcases hs with rfl | rfl | rfl <;> rfl
  rw [hsel, slotPolynomial_none_eq _ (incElog (shdVi tag Rp ed row).pub 14) s _ _ plane pair df (fun _ _ _ => rfl)]
  obtain ⟨h1, h2, -, -⟩ := inc_legacy_facts tag Rp ed row x epR rnd ch hchLen hchCan hbad s (by omega)
    (fun h => absurd h (by omega)) hist dr hdrLen hdrCan df hdef
  exact ⟨h1, h2⟩

include hp hg hb hchLen hchCan hbad in
/-- **The selected IN-C slot `1`'s arithmetic at `V`'s parameters**, at a plane holding the input embedding and a
canonical pair, under the run's input shape and an admissible input. -/
theorem v_slot1_facts (hP : Rp.inp.Valid) (hV : Rp.inp.V = 131072)
    (hx : (classifyModelP Rp).admissible x) (hist : Hist) (dr : List Fp2)
    (hdrLen : dr.length = (V.bp (incCtx V.pub ch)).draws 1) (hdrCan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdef : (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1)).define 1 hist dr = .ok df)
    (plane : Lane → List Fp) (hfit : 524288 ≤ (plane .output).length)
    (hPl : PlaneIsEmb Rp x (plane .output)) (pair : Fp2) (hpair : pair.Canon) :
    IndDegLE (slotD (V.bp (incCtx V.pub ch)) 1)
        (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1))
          (incCsL tag Rp ed x epR rnd ch) (jIncSel 1) plane pair 1 df) ∧
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
          (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1))
          (incCsL tag Rp ed x epR rnd ch) (jIncSel 1) plane pair 1 df) = 0 := by
  rw [vBp_eq tag Rp ed row V hp hg hb ch, draws_withV] at hdrLen
  rw [vBp_eq tag Rp ed row V hp hg hb ch, vElog_eq tag Rp ed row V hp hg, define_withV] at hdef
  rw [vBp_eq tag Rp ed row V hp hg hb ch, vElog_eq tag Rp ed row V hp hg, slotD_withV, slotPolynomial_withV]
  rw [hp] at hbad
  let I := (shdVi tag Rp ed row).pub
  let cx := incCtx I ch
  have hti : I.tiLog = 12 := (shdP_incPub_logs Rp ed (embFoldL Rp.inp)).1
  have hdl : dr.length = 17 := by
    rw [hdrLen]; show incDraws I 1 = 17; simp [incDraws, hti]
  have hd : incDefQZC I (shdP_incGeo row) cx dr = .ok df := hdef
  obtain ⟨df', hd'⟩ := incDefQZC_regeo I (shdP_incGeo row) (shdP_incGeo 32) cx dr hdl hdrCan hti df hd
  obtain ⟨hdeg, hz, -, -⟩ := inc_slot1_arith (Hdr := Unit) tag Rp hP hV ed 32 x hx epR (ghostRnd rnd pair) ch
    hchLen hchCan hbad dr hdl hdrCan df' hd'
  have hfc := facts_cast _ _ (inc_slotN1 tag Rp ed row 32 cx) _ 4 hdeg hz
  have hd4 : slotD ((shdVi tag Rp ed row).bp cx) 1 = 4 := by
    unfold slotD
    rw [inc_slotShape1 tag Rp ed row cx]
  rw [inc_slot1_poly_eq tag Rp ed row x epR rnd ch hchLen hchCan _ (fun _ _ _ => rfl) plane hfit hPl pair hpair dr
    hdl hdrCan df df' hd hd', hd4]
  exact hfc

include hp hg hb in
/-- **`V`'s IN-C slot variable counts and degree bounds are `shdP_L2Spec 0`'s.** -/
theorem v_slotND (t : Fin 4) :
    slotN (V.bp (incCtx V.pub ch)) t.val = (shdP_L2Spec ⟨0, by decide⟩).n t + 1 ∧
      slotD (V.bp (incCtx V.pub ch)) t.val = (shdP_L2Spec ⟨0, by decide⟩).d t := by
  rw [vBp_eq tag Rp ed row V hp hg hb ch, slotN_withV, slotD_withV]
  have h := inc_slotShape_eq_L2 tag Rp ed row ch t
  exact ⟨h.1, h.2.1⟩

end Facts

/-- **J's IN-C verifier meets the generic premises** (`V := (shieldConfigR lrV2 P).input`, at the pin
`embeddingFold = embFoldL`). -/
theorem jIn_premises (P : ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp) :
    (shieldConfigR lrV2 P).input.pub = (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub ∧
      (shieldConfigR lrV2 P).input.geo = (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).geo ∧
      (shieldConfigR lrV2 P).input.blk = (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).blk :=
  ⟨jInPub_eq P hEmb, jInGeo_eq P, jInBlk_eq P⟩

/-! ## 4. Non-vacuity -/

/-- Premise: `s` is an unselected IN-C slot. Honest: the code selects no lane there, and replacing the opening-check
fields keeps the slot degree bound (at the one-slot fixture). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ULift ℕ
  premises s := s.down = 0 ∨ s.down = 2 ∨ s.down = 3
  honestAccepts s := jIncSel s.down = none ∧
    slotD (withV ZkSD2Acc.nvSlotP (fun _ _ _ _ _ => .error "") (fun _ _ _ _ _ _ => .error "")) 0 =
      slotD ZkSD2Acc.nvSlotP 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0⟩, Or.inl rfl, rfl, rfl⟩

/-- **Failure control**: slot `1` is the selected slot (lane `.output`). -/
theorem nonVacuity_discriminates : jIncSel 1 ≠ none := by
  unfold jIncSel
  simp

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC
