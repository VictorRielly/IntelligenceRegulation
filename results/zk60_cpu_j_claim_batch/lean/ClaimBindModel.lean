import ZK60Formal.B6bFirstExec

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace ClaimBind

open ZK60.Exec
open ZK60.B6b.TowerExec

/-- The two publication loops consume consecutive draws, including H's trailing balance. -/
theorem draws_append (H : HIn → Dig) (n m : Nat) (allowZero : Bool) (initial : Tr) :
    drawFields H initial (n + m) allowZero =
      match drawFields H initial n allowZero with
      | none => none
      | some (a, t) => (drawFields H t m allowZero).map fun (h, t') => (a ++ h, t') := by
  induction n generalizing initial with
  | zero =>
    rw [Nat.zero_add, drawFields]
    change drawFields H initial m allowZero = (drawFields H initial m allowZero).map id
    simp
  | succ n ih =>
    simp only [Nat.succ_add, drawFields]
    cases first : drawField H initial allowZero with
    | none => rfl
    | some step =>
      rcases step with ⟨w, atH⟩
      dsimp only
      rw [ih atH]
      cases drawFields H atH n allowZero with
      | none => rfl
      | some remainder =>
        rcases remainder with ⟨left, mid⟩
        simp only [Option.map_some]
        generalize tailRan : drawFields H mid m allowZero = tail
        cases tail with
        | none => rfl
        | some finish => cases finish; rfl

theorem accepted_draws_length (H : HIn → Dig) (count : Nat) (allowZero : Bool)
    (start finish : Tr) (values : List Fp2)
    (ran : drawFields H start count allowZero = some (values, finish)) :
    values.length = count := by
  induction count generalizing start values with
  | zero =>
    simp [drawFields] at ran
    simp [← ran.1]
  | succ count ih =>
    rw [drawFields] at ran
    cases one : drawField H start allowZero with
    | none => simp [one] at ran
    | some step =>
      rcases step with ⟨w, next⟩
      rw [one] at ran
      cases more : drawFields H next count allowZero with
      | none => simp [more] at ran
      | some remaining =>
        rcases remaining with ⟨ws, t⟩
        simp only [more, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        simp only [List.length_cons, ih next ws more]

theorem accepted_counter (H : HIn → Dig) (count : Nat) (allowZero : Bool)
    (start finish : Tr) (values : List Fp2) (room : start.counter.toNat + count < 2 ^ 64)
    (ran : drawFields H start count allowZero = some (values, finish)) :
    finish.counter.toNat = start.counter.toNat + count := by
  induction count generalizing start values with
  | zero =>
    simp only [drawFields, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨_, rfl⟩ := ran
    rfl
  | succ remaining ih =>
    rw [drawFields] at ran
    let drawn := start.challengeFp2 H
    by_cases refused : (!allowZero && drawn.1.isZero) = true
    · have absent : drawField H start allowZero = none := by
        change (if !allowZero && drawn.1.isZero then none else some drawn) = none
        simp [refused]
      simp [absent] at ran
    · have one : drawField H start allowZero = some drawn := by
        change (if !allowZero && drawn.1.isZero then none else some drawn) = some drawn
        simp [refused]
      have stepped : drawn.2.counter.toNat = start.counter.toNat + 1 := by
        change (start.counter + 1).toNat = start.counter.toNat + 1
        rw [UInt64.toNat_add]
        change (start.counter.toNat + 1) % 2 ^ 64 = start.counter.toNat + 1
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [one] at ran
      cases more : drawFields H drawn.2 remaining allowZero with
      | none => simp [more] at ran
      | some pair =>
        rcases pair with ⟨ws, advanced⟩
        simp only [more, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ran
        obtain ⟨_, rfl⟩ := ran
        rw [ih drawn.2 ws (by rw [stepped]; omega) more, stepped]
        omega

def sourcePrefix (H : HIn → Dig) (t : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) : Tr :=
  let t := t.absorb H (ascii "b6b-source-bat-a-root") aRoot.toList
  let t := t.absorb H (ascii "b6b-source-bat-h-root") hRoot.toList
  let t := t.absorbFp2 H (ascii "b6b-source-bat-a-values") va
  t.absorbFp2 H (ascii "b6b-source-bat-h-values") vh

def sourceAnchor (H : HIn → Dig) (kOpen profile : Dig) (t : Tr) : Dig :=
  let anchor := Tr.newTagged H (ascii "b6b-source-bat-outer-anchor") kOpen
  let anchor := anchor.absorb H (ascii "b6b-outer-profile-key") profile.toList
  let anchor := anchor.absorb H (ascii "b6b-outer-state") t.state.toList
  (anchor.absorbU64 H (ascii "b6b-outer-counter") t.counter).state

theorem bind_ordered_publications (H : HIn → Dig) (kOpen : Dig) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (allowZero : Bool) :
    bindBlock H kOpen outer aRoot hRoot va vh allowZero = (do
      let profile ← outer.key
      let (a, afterA) ← drawFields H (sourcePrefix H outer aRoot hRoot va vh) va.length allowZero
      let (h, afterH) ← drawFields H afterA vh.length allowZero
      some (afterH, sourceAnchor H kOpen profile afterH, a ++ h)) := by
  change (outer.key.bind fun profile =>
      (drawFields H (sourcePrefix H outer aRoot hRoot va vh) (va.length + vh.length) allowZero).bind
        (fun (ws, t) => some (t, sourceAnchor H kOpen profile t, ws))) = _
  rw [draws_append]
  cases outer.key with
  | none => rfl
  | some key =>
    cases sa : drawFields H (sourcePrefix H outer aRoot hRoot va vh) va.length allowZero with
    | none => simp [Option.bind_eq_bind]
    | some left =>
      rcases left with ⟨a, afterA⟩
      cases sh : drawFields H afterA vh.length allowZero with
      | none => simp [Option.bind_eq_bind, sh]
      | some right => cases right; simp [Option.bind_eq_bind, sh]

end ClaimBind

#print axioms ClaimBind.draws_append
#print axioms ClaimBind.bind_ordered_publications
