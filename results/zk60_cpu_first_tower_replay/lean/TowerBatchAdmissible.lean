import TowerBatWeights

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000

namespace TowerBatch

open ZK60.Exec (Dig HIn Tr Fp Fp2 ascii)
open ZK60.B6b.TowerExec (Shp drawField drawStep draws generatorWeights vadd powSeq evalPt)

private theorem draw_field_canonical (H : HIn → Dig) (t after : Tr) (allow : Bool) (word : Fp2)
    (accepted : drawField H t allow = some (word, after)) : word.Canon := by
  unfold drawField at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
  · have same := congrArg Prod.fst (Option.some.inj accepted)
    change (t.challengeFp2 H).1 = word at same
    rw [← same]
    exact ZK60.Exec.canon_challengeFp2Of _

/-- Each generated draw keeps its authenticated position and receives a canonical field weight. -/
theorem drawn_positions_canonical (H : HIn → Dig) (t : Tr) (label : List UInt8) (target : Fp2)
    (generators : List Draw) (allow : Bool) (domain : Nat)
    (inside : ∀ g ∈ generators, g.1 < domain)
    (sc result : Fp2) (samples : List Draw) (ending : Tr)
    (accepted : draws H t label target generators allow = some (sc, result, samples, ending)) :
    ∀ p ∈ samples, p.1 < domain ∧ p.2.1.Canon := by
  let good := fun ps : List Draw => ∀ p ∈ ps, p.1 < domain ∧ p.2.1.Canon
  have step (old : Fp2 × List Draw × Tr) (gen : Draw) (out : Fp2 × List Draw × Tr)
      (eligible : gen.1 < domain) (past : good old.2.1)
      (generated : drawStep H allow (some old) gen = some out) : good out.2.1 := by
    obtain ⟨tg, ps, tr⟩ := old
    cases a : drawField H tr allow with
    | none => simp [drawStep, a] at generated
    | some first =>
      obtain ⟨w, after⟩ := first
      cases u : drawField H after allow with
      | none => simp [drawStep, a, u] at generated
      | some second =>
        obtain ⟨m, done⟩ := second
        have all : good (ps ++ [(gen.1, w, m)]) := by
          intro p member
          rcases List.mem_append.mp member with left | right
          · exact past p left
          · have same : p = (gen.1, w, m) := List.mem_singleton.mp right
            subst p
            exact ⟨eligible, draw_field_canonical H tr after allow w a⟩
        have mapped : ((tg.add (w.mul gen.2.1)).add (m.mul gen.2.2), ps ++ [(gen.1, w, m)], done) = out := by
          simpa only [drawStep, a, u, Option.some.injEq] using generated
        exact mapped ▸ all
  have run (gens : List Draw) (old : Option (Fp2 × List Draw × Tr)) (out : Fp2 × List Draw × Tr)
      (eligible : ∀ g ∈ gens, g.1 < domain)
      (past : ∀ start, old = some start → good start.2.1)
      (generated : gens.foldl (drawStep H allow) old = some out) : good out.2.1 := by
    induction gens generalizing old with
    | nil => exact past out generated
    | cons g tail ih =>
      apply ih (drawStep H allow old g) (fun x h => eligible x (List.mem_cons_of_mem _ h)) ?_ generated
      intro start state
      cases old with
      | none => simp [drawStep] at state
      | some before => exact step before g start (eligible g List.mem_cons_self) (past before rfl) state
  cases scalar : drawField H (t.absorb H label (ascii "scalar,ordered-source-and-u")) allow with
  | none =>
    rw [draws, scalar] at accepted
    cases accepted
  | some begun =>
    obtain ⟨s, after⟩ := begun
    have prepared : draws H t label target generators allow =
        (generators.foldl (drawStep H allow) (some (target.mul s, [], after))).map
          (fun (tg, ps, tr) => (s, tg, ps, tr)) := by
      rw [draws, scalar]
    rw [prepared] at accepted
    cases folded : generators.foldl (drawStep H allow) (some (target.mul s, [], after)) with
    | none => simp [folded] at accepted
    | some data =>
      obtain ⟨combined, ps, final⟩ := data
      have checked := run generators _ _ inside (by intro beginning equal; cases equal; simp [good]) folded
      have sameResult : (s, combined, ps, final) = (sc, result, samples, ending) := by simpa [folded] using accepted
      have same := congrArg (fun x : Fp2 × Fp2 × List Draw × Tr => x.2.2.1) sameResult
      change ps = samples at same
      exact same ▸ checked

private theorem sum_canonical (x y : List Fp2) : ∀ w ∈ vadd x y, w.Canon := by
  intro w present
  obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp present
  simp only [vadd, List.getElem_zipWith]
  exact Fp2.canon_add _ _

theorem generator_weights_canonical (nttLog maskWords : Nat) (source next : Shp) (samples : List Draw)
    (weights : List Fp2) (accepted : generatorWeights nttLog source maskWords next samples = some weights) :
    ∀ w ∈ weights, w.Canon := by
  let good := fun out : List Fp2 => ∀ w ∈ out, w.Canon
  have zero (n : Nat) : good (List.replicate n Fp2.zero) := by
    intro w member
    rw [(List.mem_replicate.mp member).2]
    exact Fp2.canon_zero
  have run (k : Nat) (read : Draw → Fp × Fp2) (xs : List Draw) (initial : List Fp2) (safe : good initial) :
      good (xs.foldl (fun s p => vadd s (powSeq (read p).2 (read p).1 k)) initial) := by
    induction xs generalizing initial with
    | nil => exact safe
    | cons h tail ih => exact ih _ (sum_canonical _ _)
  unfold generatorWeights at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
    intro w present
    simp only [List.mem_append] at present
    rcases present with (((inMessage | inPad) | inMask) | inMaskPad) | inTail
    · exact run source.width (fun p => (evalPt source.codeLog p.1, p.2.1)) samples _ (zero _) w inMessage
    · exact run source.pads (fun p =>
        let z := evalPt source.codeLog p.1
        (z, p.2.1.mulBase ((z.pow (UInt64.ofNat source.width)).sub Fp.one))) samples _ (zero _) w inPad
    · exact run maskWords (fun p => (evalPt source.codeLog p.1, p.2.2)) samples _ (zero _) w inMask
    · exact run source.pads (fun p =>
        let z := evalPt source.codeLog p.1
        (z, p.2.2.mulBase ((z.pow (UInt64.ofNat source.width)).sub Fp.one))) samples _ (zero _) w inMaskPad
    · exact zero _ w inTail
  · cases accepted

#print axioms drawn_positions_canonical
#print axioms generator_weights_canonical

end TowerBatch
