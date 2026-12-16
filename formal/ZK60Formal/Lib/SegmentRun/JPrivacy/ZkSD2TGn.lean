/-
Route (b1), D110, piece [D], `D2`, `T` / `hterm`: **the per-slot terminal identity in the form the segments use**,
generic over the slot parameters, the claim reader, the base view reader and the selected lane's view value.

* `csSel sel tv base`: the slot's view reader: on the selected lane's commitment the view value `tv`, elsewhere the
  base reader `base` (with no selected lane, `base`);
* `sel_last`: a table list ending in its only selected table gives `selectedPrivate` and the lane filter;
* `terminal_exists`: a one-slice table whose claim point fits the plane, with canonical words and an extension
  challenge in range, has a terminal, and its value at a canonical pair is canonical;
* **`hterm_unsel`**: at an unselected slot, J's slot polynomial at the canonical round words is
  `slotPolyFromViewJ P (csSel none tv base) none none ..` whenever the claim reader agrees with `base` at the queried
  claims;
* **`hterm_sel`**: at a selected slot whose table list ends in its one lane table, J's slot polynomial at the
  canonical round words is `slotPolyFromViewJ P (csSel (some lane) tv base) none none ..` whenever the claim reader
  agrees with `base` off the lane and `tv` is the value of the slot's terminal (`hlaw`, the tower law's form).

Generic: no record of the deployed instance meets another in a definitional check.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `csSel` returns the view value on the selected lane of a concrete
commitment; failure control (`nonVacuity_discriminates`): off the lane it returns the base reader's value.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Trm
import ZK60Formal.Lib.SegmentRun.JHonest.SelectedRetargetJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TGn

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.Circuit (GF)
open ZK60.HonestClassify (slotN)
open ZK60.ProtocolClassify (shdP_U shdP_hbij shdP_hU shdP_K)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate terminalFor)
open ZK60.Lib.SegmentRun.JHonest.PlaneTermJ (lanePriv)
open ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ (selectedPrivate_append_last privTabCount)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Trm (slotPolyFromViewJ slotPolynomial_at_vecK slotPolynomial_at_vecK_sel
  selWord_none)

/-! ## 1. The slot's view reader -/

/-- **The slot's view reader**: the view value `tv` on the selected lane's commitment, the base reader elsewhere. -/
def csSel (sel : Option Lane) (tv : shdP_K) (base : Cm → List Block.ZPart → shdP_K) :
    Cm → List Block.ZPart → shdP_K :=
  fun cm ps =>
    match sel with
    | some ln => if Blk.ioLane cm = some ln then tv else base cm ps
    | none => base cm ps

theorem csSel_none (tv : shdP_K) (base : Cm → List Block.ZPart → shdP_K) : csSel none tv base = base := rfl

theorem csSel_on (lane : Lane) (tv : shdP_K) (base : Cm → List Block.ZPart → shdP_K) (cm : Cm)
    (ps : List Block.ZPart) (h : Blk.ioLane cm = some lane) : csSel (some lane) tv base cm ps = tv := by
  simp only [csSel, if_pos h]

theorem csSel_off (lane : Lane) (tv : shdP_K) (base : Cm → List Block.ZPart → shdP_K) (cm : Cm)
    (ps : List Block.ZPart) (h : Blk.ioLane cm ≠ some lane) : csSel (some lane) tv base cm ps = base cm ps := by
  simp only [csSel, if_neg h]

/-! ## 2. A table list ending in its only lane table -/

/-- **A last lane table is the selected one and the only lane table.** -/
theorem sel_last (lane : Lane) (l : List Tab) (p : Priv) (hp : Blk.ioLane p.cm = some lane)
    (hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some lane) :
    selectedPrivate lane 0 (l ++ [.priv p]) = some (0 + privTabCount l, p) ∧
      (l ++ [Tab.priv p]).filter (lanePriv lane) = [Tab.priv p] := by
  refine ⟨selectedPrivate_append_last lane p hp l 0 hl, ?_⟩
  have h0 : l.filter (lanePriv lane) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    cases a with
    | priv q => simp only [lanePriv, decide_eq_true_eq]; exact hl q ha
    | eq _ _ => simp only [lanePriv]; exact Bool.false_ne_true
    | pub _ => simp only [lanePriv]; exact Bool.false_ne_true
  have h1 : lanePriv lane (.priv p) = true := by simp only [lanePriv, decide_eq_true_eq]; exact hp
  rw [List.filter_append, h0, List.nil_append, List.filter_cons_of_pos h1, List.filter_nil]

/-! ## 3. Terminal existence -/

/-- **A one-slice table whose claim point fits the plane has a terminal**, with a canonical value at a canonical
pair. -/
theorem terminal_exists (plane : List Fp) (p : Priv) (rho es : List Fp2) (pair : Fp2)
    (hsl : p.slices = [(0, Fp2.one)]) (hpl : (claimPoint p rho).length = p.log) (hfit : 2 ^ p.log ≤ plane.length)
    (hpc : ∀ a ∈ claimPoint p rho, a.Canon) (hes : ∀ e ∈ es, e.Canon) (hext : p.extRound < es.length)
    (hpair : pair.Canon) :
    ∃ Tm, terminalFor plane p rho es = some Tm ∧ (Tm.value pair).Canon := by
  obtain ⟨ev, hev, hevc, -⟩ :=
    PlaneTermJ.evalPlaneTable_single shdP_U shdP_hU plane p (claimPoint p rho) hsl hpl hfit hpc
  have he : es[p.extRound]? = some es[p.extRound] := List.getElem?_eq_getElem hext
  let T : SelectedTerminal := ⟨p.slices.map (fun s => (s.1, Blk.w2 s.2)), p.log, (claimPoint p rho).map Blk.w2,
    es.take p.extRound, es[p.extRound], es.drop (p.extRound + 1), ev⟩
  have hT : terminalFor plane p rho es = some T := by
    unfold OwnedSlot.terminalFor
    simp only [he, hev, Option.bind_eq_bind]
    rfl
  exact ⟨T, hT, (PlaneTermJ.terminal_value_toK shdP_U shdP_hU plane p rho es T pair hT hes hevc hpair).2⟩

/-! ## 4. The per-slot terminal identities -/

/-- **`hterm` at an unselected slot.** -/
theorem hterm_unsel (P : BlockParams) (assign : Cm → Block.ZClaim → shdP_K) (tv : shdP_K)
    (base : Cm → List Block.ZPart → shdP_K) (plane : Lane → List Fp) (pair : Fp2) (s : ℕ) (df : SlotDef)
    (rhoFull : List Fp2) (hlen : rhoFull.length = slotN P s) (hcan : ∀ a ∈ rhoFull, a.Canon)
    (hcs : ∀ p, Tab.priv p ∈ df.tabs →
      assign p.cm (buildClaim P p (claimPoint p (rhoFull.take (slotShape P s).1))
        (oneMinusProd (rhoFull.drop (slotShape P s).1)) (maskCoef (rhoFull.drop (slotShape P s).1) p.extRound)
        Fp2.zero) =
      base p.cm (buildClaim P p (claimPoint p (rhoFull.take (slotShape P s).1))
        (oneMinusProd (rhoFull.drop (slotShape P s).1)) (maskCoef (rhoFull.drop (slotShape P s).1) p.extRound)
        Fp2.zero).parts) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij P assign none plane pair s df (vecK shdP_U (slotN P s) rhoFull)
      = slotPolyFromViewJ P (csSel none tv base) none none s df rhoFull :=
  slotPolynomial_at_vecK P assign (csSel none tv base) none plane pair s df rhoFull hlen hcan hcs none
    (selWord_none _ _ _ _ _)

/-- **`hterm` at a selected slot** whose table list ends in its one lane table `p` (one slice, claim point fitting
the lane's plane, extension challenge in range): the view reader returns `tv` on the lane, and `tv` is the value of
the slot's terminal at the pair (`hlaw`). -/
theorem hterm_sel (P : BlockParams) (assign : Cm → Block.ZClaim → shdP_K) (tv : shdP_K)
    (base : Cm → List Block.ZPart → shdP_K) (lane : Lane) (plane : Lane → List Fp) (pair : Fp2) (s : ℕ)
    (df : SlotDef) (rhoFull : List Fp2) (hlen : rhoFull.length = slotN P s) (hcan : ∀ a ∈ rhoFull, a.Canon)
    (l : List Tab) (p : Priv) (htabs : df.tabs = l ++ [.priv p]) (hp : Blk.ioLane p.cm = some lane)
    (hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some lane) (hsl : p.slices = [(0, Fp2.one)])
    (hpl : (claimPoint p (rhoFull.take (slotShape P s).1)).length = p.log)
    (hfit : 2 ^ p.log ≤ (plane lane).length)
    (hpc : ∀ a ∈ claimPoint p (rhoFull.take (slotShape P s).1), a.Canon)
    (hext : p.extRound < (rhoFull.drop (slotShape P s).1).length) (hpair : pair.Canon)
    (hcs : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm ≠ some lane →
      assign q.cm (buildClaim P q (claimPoint q (rhoFull.take (slotShape P s).1))
        (oneMinusProd (rhoFull.drop (slotShape P s).1)) (maskCoef (rhoFull.drop (slotShape P s).1) q.extRound)
        Fp2.zero) =
      base q.cm (buildClaim P q (claimPoint q (rhoFull.take (slotShape P s).1))
        (oneMinusProd (rhoFull.drop (slotShape P s).1)) (maskCoef (rhoFull.drop (slotShape P s).1) q.extRound)
        Fp2.zero).parts)
    (hlaw : ∀ (idx : ℕ) (Tm : SelectedTerminal), selectedPrivate lane 0 df.tabs = some (idx, p) →
      terminalFor (plane lane) p (rhoFull.take (slotShape P s).1) (rhoFull.drop (slotShape P s).1) = some Tm →
      tv = (Tm.value pair).toK shdP_U) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij P assign (some lane) plane pair s df
        (vecK shdP_U (slotN P s) rhoFull)
      = slotPolyFromViewJ P (csSel (some lane) tv base) none none s df rhoFull := by
  have hes : ∀ e ∈ rhoFull.drop (slotShape P s).1, e.Canon := fun e he => hcan e (List.mem_of_mem_drop he)
  obtain ⟨Tm, hT, hTc⟩ := terminal_exists (plane lane) p _ _ pair hsl hpl hfit hpc hes hext hpair
  obtain ⟨hs, hf⟩ := sel_last lane l p hp hl
  rw [← htabs] at hs hf
  have htv := hlaw _ Tm hs hT
  refine slotPolynomial_at_vecK_sel P assign (csSel (some lane) tv base) lane plane pair s df rhoFull hlen hcan
    _ p Tm hs hT hf hTc ?_ ?_
  · intro q hq hql
    dsimp only
    rw [csSel_off lane tv base _ _ hql]
    exact hcs q hq hql
  · intro q _ hql
    dsimp only
    rw [csSel_on lane tv base _ _ hql]
    exact htv

/-! ## Non-vacuity -/

/-- Premise: the base reader returns `0`. Honest: `csSel` returns the view value `1` on the output lane's
commitment. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Blk.ioLane Cm.out = some Lane.output
  honestAccepts _ := csSel (some .output) (1 : shdP_K) (fun _ _ => 0) .out [] = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, csSel_on .output 1 _ .out [] rfl⟩

/-- **Failure control**: off the lane (`A`) `csSel` returns the base reader's value `0`, not the view value. -/
theorem nonVacuity_discriminates : csSel (some .output) (1 : shdP_K) (fun _ _ => 0) .a [] ≠ 1 := by
  rw [csSel_off .output 1 _ .a [] (by simp [Blk.ioLane])]
  exact zero_ne_one

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TGn
