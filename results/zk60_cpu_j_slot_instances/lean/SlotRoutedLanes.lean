import SlotRoutedInstalled
import ZK60Formal.ExecBlockFS

set_option autoImplicit false

namespace SlotVerify.Routed

open ZK60.Exec (HIn Dig Fp2 Tr)
open ZK60.Exec.Block
open ZK60.J (Lane TermClaim)
open ZK60.J.Blk (ioLane jSlotStep jSlotStep_ok routeOk routeCheck jSlotClaims selected recordOf)

private def laneAt (sel : Option Lane) : Tab → Option Lane
  | .priv table => sel.filter (fun lane => decide (ioLane table.cm = some lane))
  | _ => none

private theorem walk_lanes (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2) :
    ∀ (ts : List Tab) (index : Nat) (cl cl' : Claims4) (rs rs' : List (Lane × TermClaim)),
      jSlotClaims P sel rho es terms ts index cl rs = .ok (cl', rs') →
      rs'.map Prod.fst = rs.map Prod.fst ++ ts.filterMap (laneAt sel) := by
  intro ts
  induction ts with
  | nil =>
    intro index cl cl' rs rs' ran
    simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at ran
    rw [← ran.2]
    simp
  | cons tab tail ih =>
    intro index cl cl' rs rs' ran
    cases tab with
    | eq | pub =>
      have inherited := ih index cl cl' rs rs' ran
      simpa [List.filterMap_cons, laneAt, Option.filter] using inherited
    | priv p =>
      cases sel with
      | none =>
        simp only [jSlotClaims] at ran
        have inherited := ih _ _ _ _ _ ran
        simpa [List.filterMap_cons, laneAt, Option.filter] using inherited
      | some chosen =>
        by_cases isSelected : ioLane p.cm = some chosen
        · simp only [jSlotClaims, isSelected, ↓reduceIte] at ran
          cases record : recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
              (terms.getD index Fp2.zero) with
          | none => rw [record] at ran; cases ran
          | some term =>
            rw [record] at ran
            have inherited := ih _ _ _ _ _ ran
            simpa [List.filterMap_cons, laneAt, Option.filter, isSelected, List.append_assoc] using inherited
        · simp only [jSlotClaims, isSelected, ↓reduceIte] at ran
          have inherited := ih _ _ _ _ _ ran
          simpa [List.filterMap_cons, laneAt, Option.filter, isSelected] using inherited

private theorem filter_lanes (sel : Lane) (tabs : List Tab) :
    tabs.filterMap (laneAt (some sel)) =
      List.replicate ((tabs.filter fun
        | .priv p => decide (ioLane p.cm = some sel)
        | _ => false).length) sel := by
  induction tabs with
  | nil => rfl
  | cons tab tail ih =>
    cases tab with
    | eq | pub => simpa [List.filterMap_cons, laneAt] using ih
    | priv table =>
      by_cases routed : ioLane table.cm = some sel <;>
        simp [laneAt, Option.filter, routed, ih, List.replicate_succ]

theorem accepted_lanes (H : HIn → Dig) (P : BlockParams) (k s : Nat) (hist : Hist) (p : SlotProof)
    (acc : Acc) (t : Tr) (r : SlotRec) (after : Acc) (rs : List (Lane × TermClaim)) (ending : Tr)
    (accepted : jSlotStep H P k s hist p acc t = .ok (r, after, rs, ending)) :
    rs.map Prod.fst = (selected k s).toList := by
  obtain ⟨route, w, df, cl, hs, hd, hc, _⟩ :=
    jSlotStep_ok H P k s hist p acc t r after rs ending accepted
  obtain ⟨_, _, _, _, _, draws, _, _, _⟩ := slotStep_ok H P s hist p acc t r w ending hs
  have built : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df := by
    rw [← draws]
    exact hd
  have list := walk_lanes P (selected k s) r.rho r.es r.terms df.tabs 0 acc.claims cl [] rs hc
  cases sel : selected k s with
  | none =>
    have empty : df.tabs.filterMap (laneAt none) = [] := by
      induction df.tabs with
      | nil => rfl
      | cons tab tabs ih => cases tab <;> simpa [List.filterMap_cons, laneAt] using ih
    simpa only [sel, List.map_nil, List.nil_append, empty, Option.toList] using list
  | some lane =>
    have yes : routeOk lane df.tabs = true := by
      unfold routeCheck at route
      rw [sel, built] at route
      by_contra nope
      simp [nope] at route
    simp only [routeOk, Bool.and_eq_true] at yes
    have count : (df.tabs.filter (fun
      | .priv p => decide (ioLane p.cm = some lane)
      | _ => false)).length = 1 := of_decide_eq_true yes.1
    simpa only [List.map_nil, List.nil_append, sel, filter_lanes, count, List.replicate_succ,
      List.replicate_zero, Option.toList] using list

end SlotVerify.Routed

#print axioms SlotVerify.Routed.accepted_lanes
