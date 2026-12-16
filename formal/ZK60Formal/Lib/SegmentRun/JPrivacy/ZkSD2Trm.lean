/-
Route (b1), D110, piece [D], `D2`, `T` / `hterm`: **the sumcheck terminal identity for J's installed slot
polynomial** (`ConcreteSlots.slotPolynomial`), generic over the slot parameters, the claim reader, the selected lane,
the plane and the pair.

At the canonical round words `rhoFull` (`ρ t = vecK .. rhoFull`), J's slot polynomial is a function of
* the claim VALUES of the slot's private tables at the claims the slot queries, through any reader `csView` of their
  parts that agrees with the claim reader at those claims (`hcs`), and
* the selected lane's terminal WORD, the one value `selWord` writes over the selected private word;
and of nothing else that depends on the input or the Level-1 coins (`df`, `P`, `rhoFull` are read from the answers).

* `selWord` (the selected terminal word, `none` off the selected lane), `patchOpt` (write a given word at the
  selected private ordinal), **`patchSelected_eqOpt`** (J's `patchSelected` is `patchOpt` at `selWord`);
* **`slotPolyFromViewJ`** (the terminal from claim values and the selected word);
* **`slotPolynomial_at_vecK`**: `slotPolynomial .. (vecK .. rhoFull) = slotPolyFromViewJ P csView sel ow s df rhoFull`
  whenever `hcs` holds at the queried claims and `ow` is the slot's selected word;
* `selWord_none`, `patchOpt_none` (off the selected lane the selected word plays no role);
* **`slotPolynomial_at_vecK_sel`** (the selected lane): when the lane's only private table is the selected one and its
  terminal exists with a canonical value, the polynomial is `slotPolyFromViewJ P csView none none ..` at any reader
  that agrees with the claim reader OFF the lane and returns the terminal's value ON the lane (the lane's legacy
  boundary table is never read, through `PlaneTermJ.patchSelected_eq`).

This is the precedent `HonestShield.slotPolyK_at_vecK_eq_fromView` for J's polynomial (selected lane included); no
legacy / rule-`lr` record meets another in a defeq check (the lemma is generic in `P`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `patchOpt` writes the given word at a selected private ordinal of a
concrete table list; failure control (`nonVacuity_discriminates`): with no selected lane it leaves the words.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ConcreteSlots
import ZK60Formal.HonestShieldZKProgHelpers
import ZK60Formal.Lib.SegmentRun.JHonest.PlaneTermJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Trm

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.Circuit (GF)
open ZK60.HonestClassify (slotN ofK)
open ZK60.HonestShield (stgPrivValsFromView stgPrivVals_eq_fromView)
open ZK60.ProtocolClassify (stgPrivVals stgWords stgWords_toK shdP_U shdP_hbij shdP_hU shdP_K)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ConcreteSlots (patchSelected privateWords slotPolynomial)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate terminalFor)

/-! ## 1. The selected word -/

/-- The selected lane's terminal word: the selected private table's terminal value at the pair (`none` off the
selected lane, or where `terminalFor` refuses). -/
def selWord (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2) (tabs : List Tab) (rho es : List Fp2) :
    Option Fp2 :=
  match sel with
  | none => none
  | some lane =>
    match selectedPrivate lane 0 tabs with
    | none => none
    | some (_, p) => (terminalFor (plane lane) p rho es).map (fun t => t.value pair)

/-- Write a given word at the selected private ordinal. -/
def patchOpt (sel : Option Lane) (tabs : List Tab) (ow : Option Fp2) (words : List Fp2) : List Fp2 :=
  match sel with
  | none => words
  | some lane =>
    match selectedPrivate lane 0 tabs with
    | none => words
    | some (idx, _) =>
      match ow with
      | none => words
      | some w => words.set idx w

/-- **J's `patchSelected` is `patchOpt` at the selected word.** -/
theorem patchSelected_eqOpt (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2) (tabs : List Tab)
    (rho es words : List Fp2) :
    patchSelected sel plane pair tabs rho es words = patchOpt sel tabs (selWord sel plane pair tabs rho es) words := by
  cases sel with
  | none => rfl
  | some lane =>
    simp only [patchSelected, patchOpt, selWord]
    cases hp : selectedPrivate lane 0 tabs with
    | none => rfl
    | some a =>
      obtain ⟨i, p⟩ := a
      dsimp only
      rcases terminalFor (plane lane) p rho es with _ | t <;> rfl

theorem selWord_none (plane : Lane → List Fp) (pair : Fp2) (tabs : List Tab) (rho es : List Fp2) :
    selWord none plane pair tabs rho es = none := rfl

theorem patchOpt_none (tabs : List Tab) (ow : Option Fp2) (words : List Fp2) :
    patchOpt none tabs ow words = words := rfl

/-! ## 2. The terminal identity -/

/-- **The slot terminal from claim values and the selected word.** -/
noncomputable def slotPolyFromViewJ (P : BlockParams) (csView : Cm → List Block.ZPart → shdP_K)
    (sel : Option Lane) (ow : Option Fp2) (s : ℕ) (df : SlotDef) (rhoFull : List Fp2) : shdP_K :=
  let n := (slotShape P s).1
  let rho := rhoFull.take n
  let es := rhoFull.drop n
  match tabVals (oneMinusProd es) rho
      (patchOpt sel df.tabs ow (stgPrivValsFromView P csView rho es df.tabs)) df.tabs 0 with
  | .ok vals => (df.poly vals).toK shdP_U
  | .error _ => 0

/-- **The sumcheck terminal identity for J's slot polynomial**: at the canonical round words, J's slot polynomial
is `slotPolyFromViewJ` at any reader agreeing with the claim reader on the queried claims and at the slot's
selected word. -/
theorem slotPolynomial_at_vecK (P : BlockParams) (assign : Cm → Block.ZClaim → shdP_K)
    (csView : Cm → List Block.ZPart → shdP_K) (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2)
    (s : ℕ) (df : SlotDef) (rhoFull : List Fp2)
    (hlen : rhoFull.length = slotN P s) (hcan : ∀ a ∈ rhoFull, a.Canon)
    (hcs : ∀ p, Tab.priv p ∈ df.tabs →
      let n := (slotShape P s).1
      let rho := rhoFull.take n
      let es := rhoFull.drop n
      let z := buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) Fp2.zero
      assign p.cm z = csView p.cm z.parts)
    (ow : Option Fp2)
    (how : selWord sel plane pair df.tabs (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1) = ow) :
    slotPolynomial shdP_U shdP_hbij P assign sel plane pair s df (vecK shdP_U (slotN P s) rhoFull)
      = slotPolyFromViewJ P csView sel ow s df rhoFull := by
  unfold slotPolynomial slotPolyFromViewJ privateWords
  have hw : stgWords shdP_U shdP_hbij (vecK shdP_U (slotN P s) rhoFull) = rhoFull :=
    stgWords_toK shdP_U shdP_hbij shdP_hU rhoFull hcan (slotN P s) hlen
  dsimp only
  rw [hw, stgPrivVals_eq_fromView P assign csView _ _ df.tabs hcs, patchSelected_eqOpt, how]
  rfl

/-! ## 3. The selected lane -/

open ZK60.Lib.SegmentRun.JHonest.PlaneTermJ (lanePriv)

/-- **The terminal identity on the selected lane**: when the slot's only private table on the lane is the selected
one (`hf`) and its terminal exists (`hT`, canonical value `hTc`), J's slot polynomial at the canonical round words is
`slotPolyFromViewJ` with NO patch, at any reader `csView` that agrees with the claim reader off the lane (`hcs`) and
returns the selected terminal's value on the lane (`hlv`). -/
theorem slotPolynomial_at_vecK_sel (P : BlockParams) (assign : Cm → Block.ZClaim → shdP_K)
    (csView : Cm → List Block.ZPart → shdP_K) (lane : Lane) (plane : Lane → List Fp) (pair : Fp2)
    (s : ℕ) (df : SlotDef) (rhoFull : List Fp2)
    (hlen : rhoFull.length = slotN P s) (hcan : ∀ a ∈ rhoFull, a.Canon)
    (idx : ℕ) (p : Priv) (Tm : SelectedTerminal)
    (hs : selectedPrivate lane 0 df.tabs = some (idx, p))
    (hT : terminalFor (plane lane) p (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1) = some Tm)
    (hf : df.tabs.filter (lanePriv lane) = [.priv p]) (hTc : (Tm.value pair).Canon)
    (hcs : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm ≠ some lane →
      let n := (slotShape P s).1
      let rho := rhoFull.take n
      let es := rhoFull.drop n
      let z := buildClaim P q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero
      assign q.cm z = csView q.cm z.parts)
    (hlv : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm = some lane →
      let n := (slotShape P s).1
      let rho := rhoFull.take n
      let es := rhoFull.drop n
      let z := buildClaim P q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero
      csView q.cm z.parts = (Tm.value pair).toK shdP_U) :
    slotPolynomial shdP_U shdP_hbij P assign (some lane) plane pair s df (vecK shdP_U (slotN P s) rhoFull)
      = slotPolyFromViewJ P csView none none s df rhoFull := by
  let cs₂ : Cm → Block.ZClaim → shdP_K := fun cm z =>
    if Blk.ioLane cm = some lane then (Tm.value pair).toK shdP_U else assign cm z
  have hpl : Blk.ioLane p.cm = some lane := by
    have hm : Tab.priv p ∈ df.tabs.filter (lanePriv lane) := by rw [hf]; exact List.mem_cons_self
    have := (List.mem_filter.mp hm).2
    simpa [lanePriv] using this
  have hag : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm ≠ some lane → ∀ z, assign q.cm z = cs₂ q.cm z := by
    intro q _ hq z
    simp only [cs₂, if_neg hq]
  have hval : ∀ z, ZK60.HonestClassify.ofK shdP_U shdP_hbij (cs₂ p.cm z) = Tm.value pair := by
    intro z
    simp only [cs₂, if_pos hpl]
    exact Fp2.toK_injective shdP_U shdP_hU (ZK60.HonestClassify.ofK_canon shdP_U shdP_hbij _) hTc
      (ZK60.HonestClassify.toK_ofK shdP_U shdP_hbij _)
  have hcs₂ : ∀ q, Tab.priv q ∈ df.tabs →
      let n := (slotShape P s).1
      let rho := rhoFull.take n
      let es := rhoFull.drop n
      let z := buildClaim P q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero
      cs₂ q.cm z = csView q.cm z.parts := by
    intro q hq
    dsimp only
    by_cases hql : Blk.ioLane q.cm = some lane
    · simp only [cs₂, if_pos hql]
      exact (hlv q hq hql).symm
    · simp only [cs₂, if_neg hql]
      exact hcs q hq hql
  unfold slotPolynomial slotPolyFromViewJ privateWords
  have hw : stgWords shdP_U shdP_hbij (vecK shdP_U (slotN P s) rhoFull) = rhoFull :=
    stgWords_toK shdP_U shdP_hbij shdP_hU rhoFull hcan (slotN P s) hlen
  dsimp only
  rw [hw, ZK60.Lib.SegmentRun.JHonest.PlaneTermJ.patchSelected_eq P lane plane pair df.tabs _ _ assign cs₂ idx p Tm
    hs hT hf hag (hval _), stgPrivVals_eq_fromView P cs₂ csView _ _ df.tabs hcs₂]
  rfl

/-! ## Non-vacuity -/

/-- A fixture private table routed to the output lane. -/
def nvPrivT : Priv := ⟨.out, [], 0, [], 0, 0⟩

/-- A fixture table list: one private table of the output lane. -/
def nvTabsT : List Tab := [.priv nvPrivT]

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := selectedPrivate .output 0 nvTabsT = some (0, nvPrivT)
  honestAccepts _ := patchOpt (some .output) nvTabsT (some Fp2.one) [Fp2.zero] = [Fp2.one]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, rfl⟩

/-- **Failure control**: with no selected lane, `patchOpt` leaves the words. -/
theorem nonVacuity_discriminates : patchOpt none nvTabsT (some Fp2.one) [Fp2.zero] ≠ [Fp2.one] := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Trm
