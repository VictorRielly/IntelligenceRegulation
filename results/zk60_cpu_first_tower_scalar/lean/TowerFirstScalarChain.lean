import TowerFoldModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 49000
set_option maxRecDepth 128

namespace TowerFold

open ZK60.Exec (Dig HIn Tr Fp2)
open ZK60.B6b.TowerExec (FirstGeo FoldP canon firstStartT firstT0 foldRounds)

private theorem option_pure {α : Type} (a : α) : (pure a : Option α) = some a := rfl

theorem first_scalar_chain (H : HIn → Dig) (G : FirstGeo) (key parent aRoot hRoot : Dig)
    (allowZero : Bool) (target : Fp2) (p : FoldP) :
    firstScalar H G key parent aRoot hRoot allowZero target p = (do
      guard (p.rounds.length = G.k)
      guard (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width)
      guard (canon p.maskSum = true)
      let (eps, t) ← some ((firstStartT H G (firstT0 H key G parent) aRoot hRoot target p.maskSum).challengeFp2 H)
      guard (canon eps = true ∧ (allowZero = true ∨ eps.isZero = false))
      let (point, folded, t, _) ← foldRounds H p.rounds [] (p.maskSum.add (eps.mul target)) t []
      pure (eps, point, folded, t)) := by
  rw [firstScalar, firstStart]
  generalize starting : (firstStartT H G (firstT0 H key G parent) aRoot hRoot target p.maskSum).challengeFp2 H = draw
  rcases draw with ⟨eps, t⟩
  generalize room : (guard (p.rounds.length = G.k) : Option Unit) = count
  generalize shape : (guard (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width) : Option Unit) = capacity
  generalize mask : (guard (canon p.maskSum = true) : Option Unit) = maskWord
  cases count with
  | none => rfl
  | some _ =>
    cases capacity with
    | none => rfl
    | some _ =>
      cases maskWord with
      | none => rfl
      | some _ =>
        simp only [Option.bind_eq_bind, Option.bind_assoc, Option.bind_some, option_pure]

#print axioms first_scalar_chain

end TowerFold
