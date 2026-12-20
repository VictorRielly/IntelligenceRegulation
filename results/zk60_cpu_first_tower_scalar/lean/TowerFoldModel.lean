import ZK60Formal.B6bFirstExec

set_option autoImplicit false
set_option Elab.async false

namespace TowerFold

open ZK60.Exec (Dig HIn Tr Fp2)
open ZK60.B6b.TowerExec (FirstGeo FoldP canon firstStartT firstT0 foldRounds advance shrink)

/-- Header and epsilon at the entry to the ordered rounds. -/
def firstStart (H : HIn → Dig) (G : FirstGeo) (t : Tr) (aRoot hRoot : Dig)
    (allowZero : Bool) (target maskSum : Fp2) : Option (Fp2 × Fp2 × Tr) := do
  guard (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width)
  guard (canon maskSum = true)
  let (eps, t) := (firstStartT H G t aRoot hRoot target maskSum).challengeFp2 H
  guard (canon eps = true ∧ (allowZero = true ∨ eps.isZero = false))
  pure (eps, maskSum.add (eps.mul target), t)

/-- The scalar output of the first source fold, before the opening positions are drawn. -/
def firstScalar (H : HIn → Dig) (G : FirstGeo) (key parent aRoot hRoot : Dig)
    (allowZero : Bool) (target : Fp2) (p : FoldP) : Option (Fp2 × List Fp2 × Fp2 × Tr) := do
  guard (p.rounds.length = G.k)
  let (eps, start, t) ← firstStart H G (firstT0 H key G parent) aRoot hRoot allowZero target p.maskSum
  let (point, folded, t, _) ← foldRounds H p.rounds [] start t []
  pure (eps, point, folded, t)

/-- At the scalar-only call site the coefficient projection stays empty on every round. -/
theorem scalar_coefficients_empty (H : HIn → Dig) (rounds : List (Fp2 × Fp2))
    (point : List Fp2) (target : Fp2) (t : Tr)
    (result : List Fp2 × Fp2 × Tr × List Fp2)
    (run : foldRounds H rounds point target t [] = some result) : result.2.2.2 = [] := by
  induction rounds generalizing point target t with
  | nil =>
    simp only [foldRounds, Option.some.injEq] at run
    rw [← run]
  | cons round rest ih =>
    rw [foldRounds] at run
    cases step : advance H round target t with
    | none => simp [step] at run
    | some next =>
      rcases next with ⟨x, target', t'⟩
      rw [step] at run
      exact ih (point ++ [x]) target' t' (by simpa [shrink] using run)

#print axioms scalar_coefficients_empty

end TowerFold
