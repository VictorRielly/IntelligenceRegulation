import TowerFirstAfter
import TowerFirstScalarChain

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 55000
set_option maxRecDepth 128

namespace TowerFold

open ZK60.Exec (Dig HIn Tr MTag Fp2)
open ZK60.B6b.TowerExec (FirstGeo BlockSrc WTerm FirstRungP Batch Role claimBatch)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule firstBlockReplayR)

private theorem option_pure {α : Type} (a : α) : (pure a : Option α) = some a := rfl

theorem first_replay_scalar_split (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)
    (G : FirstGeo) (key : Dig) (nttLog : Nat) (allowZero : Bool) (src : BlockSrc) (parent : Dig)
    (weights : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    firstBlockReplayR lr H tags G key nttLog allowZero src parent weights aRoot hRoot p = (do
      guard (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true)
      let (target, weighted) ← claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] weights
      let s ← firstScalar H G key parent aRoot hRoot allowZero target p.fold
      replayAfterScalar lr H tags G nttLog allowZero aRoot hRoot p weighted s) := by
  rw [firstBlockReplayR]
  apply Option.bind_congr (o := guard (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true))
  intro _ _
  apply Option.bind_congr (o := claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] weights)
  rintro ⟨target, weighted⟩ _
  dsimp only
  rw [first_scalar_chain H G key parent aRoot hRoot allowZero target p.fold]
  generalize drawing :
    (ZK60.B6b.TowerExec.firstStartT H G (ZK60.B6b.TowerExec.firstT0 H key G parent)
      aRoot hRoot target p.fold.maskSum).challengeFp2 H = draw
  rcases draw with ⟨eps, t⟩
  generalize room : (guard (p.fold.rounds.length = G.k) : Option Unit) = count
  generalize shape : (guard (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width) : Option Unit) = capacity
  generalize mask : (guard (ZK60.B6b.TowerExec.canon p.fold.maskSum = true) : Option Unit) = maskWord
  cases count with
  | none => rfl
  | some _ =>
    cases capacity with
    | none => rfl
    | some _ =>
      cases maskWord with
      | none => rfl
      | some _ =>
        simp only [Option.bind_eq_bind, Option.bind_assoc, option_pure, Option.bind_some, replayAfterScalar]

#print axioms first_replay_scalar_split

end TowerFold
