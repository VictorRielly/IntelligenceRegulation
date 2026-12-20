import ZK60Formal.B6bFirstExec

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 130000

namespace TowerFold

open ZK60.Exec (HIn Dig Tr Fp2 ascii)
open ZK60.B6b.TowerExec (drawField drawStep draws blockT3 firstBatchW Shp WTerm Batch)

abbrev TargetTriple := Nat × Fp2 × Fp2

private theorem field_draw_bound (H : HIn → Dig) (start ending : Tr) (allow : Bool) (word : Fp2)
    (accepted : drawField H start allow = some (word, ending)) :
    ending.counter.toNat ≤ start.counter.toNat + 1 := by
  unfold drawField at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
  have same : (start.challengeFp2 H).2 = ending := congrArg Prod.snd (Option.some.inj accepted)
  rw [← same]
  change (start.counter + 1).toNat ≤ start.counter.toNat + 1
  rw [UInt64.toNat_add, UInt64.toNat_one]
  exact Nat.mod_le _ _

private theorem draw_step_bound (H : HIn → Dig) (allow : Bool) (generator : TargetTriple)
    (old new : Fp2 × List TargetTriple × Tr)
    (ran : drawStep H allow (some old) generator = some new) :
    new.2.2.counter.toNat ≤ old.2.2.counter.toNat + 2 := by
  obtain ⟨target, oldSamples, start⟩ := old
  cases firstRan : drawField H start allow with
  | none => simp [drawStep, firstRan] at ran
  | some first =>
    obtain ⟨a, next⟩ := first
    cases secondRan : drawField H next allow with
    | none => simp [drawStep, firstRan, secondRan] at ran
    | some second =>
      obtain ⟨u, ending⟩ := second
      have same : ((target.add (a.mul generator.2.1)).add (u.mul generator.2.2),
          oldSamples ++ [(generator.1, a, u)], ending) = new := by
        simpa only [drawStep, firstRan, secondRan, Option.some.injEq] using ran
      have firstCount := field_draw_bound H start next allow a firstRan
      have secondCount := field_draw_bound H next ending allow u secondRan
      rw [← same]
      change ending.counter.toNat ≤ start.counter.toNat + 2
      omega

theorem batch_draw_count (H : HIn → Dig) (start : Tr) (label : List UInt8) (target : Fp2)
    (generators : List TargetTriple) (allow : Bool) (sc outTarget : Fp2) (samples : List TargetTriple) (ending : Tr)
    (ran : draws H start label target generators allow = some (sc, outTarget, samples, ending)) :
    ending.counter.toNat ≤ start.counter.toNat + 1 + 2 * generators.length := by
  have fold (gens : List TargetTriple) (start : Option (Fp2 × List TargetTriple × Tr)) (out : Fp2 × List TargetTriple × Tr)
      (ran : gens.foldl (drawStep H allow) start = some out) :
      ∃ before, start = some before ∧ out.2.2.counter.toNat ≤ before.2.2.counter.toNat + 2 * gens.length := by
    induction gens generalizing start with
    | nil => exact ⟨out, ran, by simp⟩
    | cons head tail ih =>
      obtain ⟨next, did, bounded⟩ := ih (drawStep H allow start head) ran
      cases start with
      | none => simp [drawStep] at did
      | some prior =>
        have one := draw_step_bound H allow head prior next did
        exact ⟨prior, rfl, by simp only [List.length_cons]; omega⟩
  let sent := start.absorb H label (ascii "scalar,ordered-source-and-u")
  cases drew : drawField H sent allow with
  | none =>
    have denied : draws H start label target generators allow = none := by
      simpa only [draws, ← show sent = start.absorb H label (ascii "scalar,ordered-source-and-u") from rfl,
        drew]
    rw [denied] at ran
    cases ran
  | some raw =>
    obtain ⟨scalar, t⟩ := raw
    have same : draws H start label target generators allow =
        (generators.foldl (drawStep H allow) (some (target.mul scalar, [], t))).map
          (fun (y, ps, tr) => (scalar, y, ps, tr)) := by
      simpa only [draws, ← show sent = start.absorb H label (ascii "scalar,ordered-source-and-u") from rfl,
        drew]
    rw [same] at ran
    obtain ⟨out, done, equal⟩ := Option.map_eq_some_iff.mp ran
    obtain ⟨before, matched, counted⟩ := fold generators _ out done
    have first := field_draw_bound H sent t allow scalar drew
    have sameEnding : out.2.2 = ending :=
      congrArg (fun p : Fp2 × Fp2 × List TargetTriple × Tr => p.2.2.2) equal
    cases matched
    rw [sameEnding] at counted
    change t.counter.toNat ≤ start.counter.toNat + 1 at first
    change ending.counter.toNat ≤ t.counter.toNat + 2 * generators.length at counted
    omega

theorem block_bat_counter (H : HIn → Dig) (t : Tr) (target : Fp2) (old : List TargetTriple) :
    (blockT3 H t target old).counter = t.counter := by
  let step := fun (s : Tr) (g : TargetTriple) =>
    (s.absorbU64 H (ascii "b6b-w2-old-index") (UInt64.ofNat g.1)).absorbFp2 H
      (ascii "b6b-w2-old-targets") [g.2.1, g.2.2]
  have keep (s : Tr) (gens : List TargetTriple) : (gens.foldl step s).counter = s.counter := by
    induction gens generalizing s with
    | nil => rfl
    | cons g tail ih => rw [List.foldl_cons, ih]; rfl
  exact keep (t.absorbFp2 H (ascii "b6b-w2-scalar-target") [target]) old

theorem first_batch_count (H : HIn → Dig) (nttLog : Nat) (src next : Shp) (maskWords : Nat)
    (pre : Tr) (label : List UInt8) (eps target : Fp2) (point : List Fp2) (terms : List WTerm)
    (old : List TargetTriple) (allow : Bool) (out : Batch)
    (ran : firstBatchW H nttLog src maskWords next (blockT3 H pre target old) label eps target point terms old allow =
      some out) :
    out.tr.counter.toNat ≤ pre.counter.toNat + 1 + 2 * old.length := by
  simp only [firstBatchW, Option.bind_eq_bind] at ran
  obtain ⟨⟨scalar, result, samples, ending⟩, sampled, remains⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp remains
  have exactT : ending = out.tr := congrArg Batch.tr (Option.some.inj built)
  have counted := batch_draw_count H (blockT3 H pre target old) label target old allow scalar result samples ending sampled
  simpa only [block_bat_counter, exactT] using counted

#print axioms batch_draw_count
#print axioms first_batch_count

end TowerFold
