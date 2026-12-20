import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open ZK60.Exec
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec

structure CheckedPrefix where
  baseColumns : Nat
  weights : List (List Fp2)
  proximityDraws : List Fp2
  indices : List Nat
  ending : Tr

/-- The existing mask verifier through its column-count check. -/
def modelPrefix (H : HIn → Dig) (S : Nat) (fs : List MaskFunctional)
    (op : MaskOpening) (t : Tr) : Except MErr CheckedPrefix :=
  let r0 := t.challengeFp2 H
  let cw := combinedWeights S fs r0.1
  if op.q.length ≠ 2 * mMsg then .error .qLen
  else if ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase (Fp.new (UInt64.ofNat mMsg)) ≠ cw.2
    then .error .sum
  else
    let r1 := (r0.2.absorbFp2 H maskQLabel op.q).challengeFp2Vec H (2 * S + 2)
    if op.prox.length ≠ 2 * mMsg then .error .proxLen
    else
      match (r1.2.absorbFp2 H maskProxLabel op.prox).challengeIndices H mQ mDom with
      | none => .error .indices
      | some (idx, t5) =>
        if op.columns.length ≠ idx.length then .error .nCols
        else .ok ⟨2 * S + 4, cw.1, r1.1, idx, t5⟩

theorem installed_after_prefix (lr : LeafRule) (H : HIn → Dig) (tag : MTag)
    (omega512 omega4096 : Fp) (root : Dig) (S : Nat)
    (fs : List MaskFunctional) (op : MaskOpening) (t : Tr) :
    maskVerifyR lr H tag omega512 omega4096 root S fs op t =
      match modelPrefix H S fs op t with
      | .error e => .error e
      | .ok p =>
        match mColsCheckR lr H tag omega512 omega4096 root S p.weights op.q op.prox
            p.proximityDraws op.columns p.indices with
        | some e => .error e
        | none => .ok p.ending := by
  unfold modelPrefix maskVerifyR
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rename_i heq
          simp only [heq]
        · rename_i idx ending heq
          simp only [heq]
          split <;> rfl

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.installed_after_prefix
