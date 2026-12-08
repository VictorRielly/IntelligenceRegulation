/-
Item 5 of the J8 lane record, joint part (FINDING 11 ruling (a)), generic piece: **every record a selected slot pushes
into the census is true on the filled joint source**. Stage-generic: it reads only `checkSelected`'s cuts, the record
`recordOf`, the masked terminal `terminalFor` of the site's source plane, and the consumed pair's place in the filled
source, so it serves the IN-C, block and OUT-C pushes alike, and it reads no commitment (leaf-independent).

* `getD_mapK`; **`evalPlaneTable_one`**: a one-slice table `(o, κ)` evaluates to `κ·Σ_i eq(point, i)·plane_{o+i}`
  and its guard gives the point's length and the span's fit;
* `recordOf_one`: an accepted record has one slice; its fields;
* `evJ` (the census reading of a data term: `Σ_i eq(pt, i)·X(off + i)`), `RecTrueJ` (a record is true of `X`: its value
  is `coef·evJ` at its wide offset plus `cm·(X(re) + U·X(im))` at its mask pair);
* **`rec_true`**: at canonical challenges, a canonical point and a canonical pair sitting at the site's mask pair of
  the filled source, the record built from the masked terminal of the site's source plane is true of the filled
  source's words;
* `checkSelected_record`; **`push_true`**: an accepted owned slot on the prepared source (cursor agreeing with the
  source at a site below `sites`, canonical challenges, point and consumed pair) appends exactly one record, at the
  cursor's site, and that record is true of the filled source.

Premises: only the stated canonicity, the cursor's agreement and the site bound (each proved along the honest cursor
elsewhere; the StateReady twin collects them). No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `evJ` of the constant `1` over a cube of log size `0` is `1`; failure
control: the weight `eqP` at log size `1`, point `0` and index `1` is not `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SelCheckJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.JointRecTrueJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.J.Blk (recordOf)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP)
open ZK60.Lib.SegmentRun.JHonest.PlaneTermJ (evalFold_toK terminal_value_toK terminalFor_some)
open ZK60.B6b.TowerExec (eqW)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open Finset

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

theorem getD_mapK (l : List Fp2) (j : ℕ) : (l.map (Fp2.toK U)).getD j 0 = (l.getD j Fp2.zero).toK U := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? with
  | none => simp [Fp2.toK_zero]
  | some v => simp

include hU in
/-- **A one-slice table** evaluates to `κ·Σ_i eq(point, i)·plane_{o+i}`; its guard gives the point's length and the
span's fit in the plane. -/
theorem evalPlaneTable_one (plane : List Fp) (p : Priv) (point : List Fp2) (o : ℕ) (κ : Fp2)
    (hsl : p.slices = [(o, κ)]) (hp : ∀ a ∈ point, a.Canon) (ev : Fp2)
    (h : OwnedSlot.evalPlaneTable plane p point = some ev) :
    point.length = p.log ∧ o + 2 ^ p.log ≤ plane.length ∧
      ev.toK U = κ.toK U * ∑ i ∈ range (2 ^ p.log), eqP (fun j => (point.getD j Fp2.zero).toK U) p.log i *
        algebraMap GF K (plane.getD (o + i) Fp.zero).toGF := by
  unfold OwnedSlot.evalPlaneTable at h
  rw [hsl] at h
  dsimp only at h
  by_cases hc : (point.length ≠ p.log || !([(o, κ)].all (fun s => decide (s.1 + 2 ^ p.log ≤ plane.length)))) = true
  · rw [ite_eq_left hc] at h
    cases h
  · rw [ite_eq_right hc] at h
    have hc' : point.length = p.log ∧ o + 2 ^ p.log ≤ plane.length := by
      simp only [Bool.or_eq_true, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
        List.all_cons, List.all_nil, Bool.and_true, decide_eq_false_iff_not, not_or, not_not] at hc
      exact ⟨hc.1, by simpa using hc.2⟩
    obtain ⟨hlen, hfit⟩ := hc'
    refine ⟨hlen, hfit, ?_⟩
    obtain rfl := Option.some.inj h
    rw [List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, -⟩ := evalFold_toK U hU point hp ((plane.drop o).take (2 ^ p.log)) 0 Fp2.zero Fp2.canon_zero
    rw [Fp2.toK_add U _ _ Fp2.canon_zero (Fp2.canon_mul _ _), Fp2.toK_zero, zero_add, Fp2.toK_mul U hU, h1,
      Fp2.toK_zero, zero_add, List.length_take, List.length_drop, Nat.min_eq_left (by omega), hlen]
    refine congrArg (κ.toK U * ·) (sum_congr rfl fun i hi => ?_)
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (mem_range.mp hi), List.getElem?_drop]

/-- **The census reading of a data term**: `Σ_i eq(pt, i)·X(off + i)` over a cube of log size `log`. -/
noncomputable def evJ (X : ℕ → K) (off log : ℕ) (pt : List K) : K :=
  ∑ i ∈ range (2 ^ log), eqP (fun j => pt.getD j 0) log i * X (off + i)

/-- **A census record is true of `X`** at its site: its value is `coef·evJ` at its wide offset plus `cm·(X(re) +
U·X(im))` at its mask pair. -/
def RecTrueJ (X : ℕ → K) (x : ℕ × TermClaim) : Prop :=
  (fromW2 x.2.value).toK U = (fromW2 x.2.coef).toK U *
      evJ X (wideOffset x.1 x.2) x.2.logSize ((x.2.point.map fromW2).map (Fp2.toK U)) +
    (fromW2 x.2.mask).toK U * (X (maskPair x.1).1 + U * X (maskPair x.1).2)

end K

/-- An accepted record has one slice; its fields. -/
theorem recordOf_one (p : Priv) (point : List Fp2) (cd cm v : Fp2) (tc : TermClaim)
    (h : recordOf p point cd cm v = some tc) :
    ∃ o κ, p.slices = [(o, κ)] ∧ tc.offset = o ∧ tc.logSize = p.log ∧
      tc.coef = Blk.w2 (Fp2.mul κ cd) ∧ tc.point = point.map Blk.w2 ∧ tc.mask = Blk.w2 cm ∧ tc.value = Blk.w2 v := by
  unfold recordOf record at h
  rcases hsl : p.slices with _ | ⟨⟨o, κ⟩, _ | ⟨x, rest⟩⟩
  · rw [hsl] at h
    cases h
  · rw [hsl] at h
    simp only [List.map_cons, List.map_nil] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact ⟨o, κ, rfl, rfl, rfl, mulW_w2 κ cd, rfl, rfl, rfl⟩
  · rw [hsl] at h
    simp only [List.map_cons] at h
    cases h

section Push

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- The filled source's words, in `K`. -/
noncomputable def fillX (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (n : ℕ) : K :=
  algebraMap GF K ((prep.filled fill).getD n Fp.zero).toGF

include hU in
/-- **A record built from the masked terminal of the site's source plane is true of the filled source.** -/
theorem rec_true (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (site : ℕ) (hs : site < sites)
    (pair : Fp2) (hpc : pair.Canon)
    (h0 : (prep.filled fill)[(maskPair site).1]? = some pair.c0)
    (h1 : (prep.filled fill)[(maskPair site).2]? = some pair.c1)
    (p : Priv) (rho es : List Fp2) (T : SelectedTerminal)
    (hT : OwnedSlot.terminalFor (OwnedSlot.sourcePlane prep site) p rho es = some T)
    (hes : ∀ e ∈ es, e.Canon) (hpt : ∀ x ∈ claimPoint p rho, x.Canon) (tc : TermClaim)
    (hrec : recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (T.value pair) = some tc) :
    RecTrueJ U (fillX prep fill) (site, tc) := by
  obtain ⟨o, κ, hsl, ho, hlog, hcf, hpoint, hmask, hval⟩ := recordOf_one p _ _ _ _ tc hrec
  obtain ⟨e, -, -, -, -, hev⟩ := terminalFor_some _ p rho es T hT
  obtain ⟨hlen, hfit, hevK⟩ := evalPlaneTable_one U hU _ p _ o κ hsl hpt T.eval hev
  have hevC : T.eval.Canon := SelCheckJ.evalPlaneTable_canon _ p _ _ hev
  obtain ⟨hvK, -⟩ := terminal_value_toK U hU _ p rho es T pair hT hes hevC hpc
  have hpl : (OwnedSlot.sourcePlane prep site).length = width := SelCheckJ.sourcePlane_length prep site hs
  unfold RecTrueJ
  dsimp only
  have hmw : ∀ l : List Fp2, (l.map Blk.w2).map fromW2 = l := fun l => by
    rw [List.map_map]
    exact (List.map_congr_left (fun x _ => fromW2_w2 x)).trans (List.map_id _)
  rw [hval, hcf, hpoint, hmask, fromW2_w2, fromW2_w2, fromW2_w2, hvK, hevK, Fp2.toK_mul U hU, hmw]
  have hX0 : fillX (K := K) prep fill (maskPair site).1 = algebraMap GF K pair.c0.toGF := by
    unfold fillX
    rw [List.getD_eq_getElem?_getD, h0, Option.getD_some]
  have hX1 : fillX (K := K) prep fill (maskPair site).2 = algebraMap GF K pair.c1.toGF := by
    unfold fillX
    rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]
  rw [hX0, hX1, show pair.toK U = algebraMap GF K pair.c0.toGF + U * algebraMap GF K pair.c1.toGF from rfl]
  have hsum : ∑ i ∈ range (2 ^ p.log), eqP (fun j => ((claimPoint p rho).getD j Fp2.zero).toK U) p.log i *
        algebraMap GF K ((OwnedSlot.sourcePlane prep site).getD (o + i) Fp.zero).toGF =
      evJ (fillX prep fill) (wideOffset site tc) tc.logSize ((claimPoint p rho).map (Fp2.toK U)) := by
    unfold evJ
    rw [hlog]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hfun : (fun j => ((claimPoint p rho).map (Fp2.toK U)).getD j 0) =
        fun j => ((claimPoint p rho).getD j Fp2.zero).toK U := funext fun j => getD_mapK U _ j
    rw [hfun]
    refine congrArg (_ * ·) ?_
    unfold fillX wideOffset
    rw [ho, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      OwnedSlot.sourcePlane_at_filled prep fill site (o + i) hs (by rw [hpl] at hfit; omega), Nat.add_assoc]
  rw [hsum]
  ring

end Push

/-! ## The record a selected slot pushes -/

open private orRefuse_ok from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlot

/-- `checkSelected`'s record is `recordOf` of the checked table at the slot's `ρ` and challenges, valued at the
checked terminal with the consumed pair, and it is the slot's only emitted record. -/
theorem checkSelected_record (P : BlockParams) (plane : List Fp) (pair : Fp2) (lane : Lane) (s : ℕ) (hist : Hist)
    (r : OwnedSlot.SlotRun) (c : OwnedSlot.SelectedCheck)
    (h : OwnedSlot.checkSelected P plane pair lane s hist r = .ok c) :
    OwnedSlot.terminalFor plane c.table r.2.1.rho r.2.1.es = some c.terminal ∧
      recordOf c.table (claimPoint c.table r.2.1.rho) (oneMinusProd r.2.1.es) (maskCoef r.2.1.es c.table.extRound)
        (c.terminal.value pair) = some c.record ∧ r.2.2.2.1 = [(lane, c.record)] := by
  unfold OwnedSlot.checkSelected at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨df, _, ⟨idx, p⟩, _, term, ht, h⟩ := h
  by_cases hw : r.1.terms[idx]? ≠ some (term.value pair) ∨ term.challenges ≠ r.2.1.es
  · simp [hw] at h
  · rw [ite_eq_right hw, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨rec, hrec, h⟩ := h
    by_cases hs : r.2.2.2.1 = [(lane, rec)]
    · rw [ite_eq_left hs] at h
      cases h
      exact ⟨orRefuse_ok ht, orRefuse_ok hrec, hs⟩
    · simp [hs] at h

section PushTrue

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **A selected slot's push is true of the filled source.** An accepted owned slot on the prepared source, with a
cursor that agrees with the source at a site below `sites`, canonical challenges, a canonical point and a canonical
consumed pair, appends exactly one record, at the cursor's site, and that record is true of the filled source. -/
theorem push_true (H : HIn → Dig) (P : BlockParams) (D : Fp2 → ZK60.HonestClassify.SlotData P)
    (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (stage : Stage) (lane : Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) (out : OwnedSlot.OwnedRun)
    (ha : pairs.agrees prep) (hs : pairs.next < sites)
    (h : OwnedSlot.proveFromPrepared H P D prep stage lane s hist acc tr pairs census = .ok out)
    (hes : ∀ e ∈ out.slot.2.1.es, e.Canon)
    (hpt : ∀ x ∈ claimPoint out.selected.table out.slot.2.1.rho, x.Canon)
    (hpair : ∀ x q, pairs.take stage lane = some (x, q) → x.Canon) :
    out.census = census ++ [(pairs.next, out.selected.record)] ∧
      RecTrueJ U (fillX prep fill) (pairs.next, out.selected.record) := by
  unfold OwnedSlot.proveFromPrepared OwnedSlot.proveOwnedSlot at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨⟨pair, next⟩, ht, slot, -, sel, hsel, c, hc, ho⟩ := h
  cases ho
  have ht' := orRefuse_ok ht
  obtain ⟨h0, h1⟩ := LivePairs.take_from_filled_source prep fill pairs next stage lane pair ha ht'
  obtain ⟨hsite, -, -, -, -⟩ := LivePairs.take_from_source prep pairs next stage lane pair ha ht'
  obtain ⟨hT, hrec, hem⟩ := checkSelected_record P _ pair lane s hist slot sel hsel
  have hpush := orRefuse_ok hc
  rw [hem] at hpush
  refine ⟨?_, rec_true U hU prep fill pairs.next hs pair (hpair pair next ht') h0 h1 sel.table slot.2.1.rho
    slot.2.1.es sel.terminal hT hes hpt sel.record hrec⟩
  by_cases hok : SiteClaimOk census.length pairs.next sel.record
  · simp only [pushAll, List.foldlM_cons, List.foldlM_nil, censusPush, hsite, ite_eq_left hok] at hpush
    exact (Option.some.inj hpush).symm
  · simp only [pushAll, List.foldlM_cons, List.foldlM_nil, censusPush, hsite, ite_eq_right hok] at hpush
    cases hpush

end PushTrue

/-! ## Non-vacuity -/

/-- Witness: over `GF`, `evJ` of the constant `1` over a cube of log size `0` at the empty point is `1`; failure
control: the weight `eqP` at log size `1`, point `0` and index `1` is `0`, not `1`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := evJ (K := GF) (fun _ => 1) 0 n [] = 1 ∧ eqP (fun _ => (0 : GF)) 1 1 ≠ 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, ?_, ?_⟩
  · simp [evJ, eqP]
  · simp [eqP, ZK60.B6b.bitW]

end ZK60.Lib.SegmentRun.JHonest.JointRecTrueJ
