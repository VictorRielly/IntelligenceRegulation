import FixedInterface
import ZK60Formal.Lib.SegmentRun.JHonest.ReadbackBlockRJ

set_option autoImplicit false
set_option Elab.async false

namespace BlockChecks

open ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 towerStepR)
open ZK60.Lib.SegmentRun.JHonest.ReadbackBlockRJ (jBlockVerifyR)

/-- The original tail, with the installed verifier's leaf-rule tower step. -/
def blockTailR {SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig) (J : JParams SrcC FP)
    (k : Nat) (core : Core) (bytes : List UInt8) (t : Tr) :
    Option (List (ZK60.J.Lane × ZK60.J.TermClaim) × Tr) := do
  let (_, _, acc, ios, t) ← (jBlockSlots H J k core t).toOption
  guard ((acc.fs ++ acc.hostFs).length = J.P.nFunctionals)
  let t ← (J.P.maskVerify H core.maskRoot (acc.fs ++ acc.hostFs) core.maskOpen t).toOption
  let t ← towerStepR lr H J core.aRoot core.hRoot acc.claims.a (acc.claims.h ++ [J.P.logupSumClaim]) bytes t
  guard (acc.claims.inp.isEmpty = true ∧ acc.claims.out.isEmpty = true)
  pure (ios, t)

theorem block_cutR {SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig) (J : JParams SrcC FP)
    (k : Nat) (core : Core) (b6b : Option (List UInt8)) (t : Tr) :
    jBlockVerifyR lr H J k core b6b t =
      (preflight J core b6b >>= fun bytes => blockTailR lr H J k core bytes t) := by
  simp only [jBlockVerifyR, preflight, blockTailR, bind_assoc, pure_bind]

theorem block_cutR_some {SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig) (J : JParams SrcC FP)
    (k : Nat) (core : Core) (b6b : Option (List UInt8)) (t : Tr)
    (out : List (ZK60.J.Lane × ZK60.J.TermClaim) × Tr) :
    jBlockVerifyR lr H J k core b6b t = some out ↔
      ∃ bytes, b6b = some bytes ∧ entryModel J core b6b = .ok () ∧
        blockTailR lr H J k core bytes t = some out := by
  rw [block_cutR]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, preflight_some, and_assoc]

namespace Native

open Aeneas.Std Result block_fixed_checks

theorem native_block_entryR {SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig)
    (J : JParams SrcC FP) (k : Nat) (core : Core) (b6b : Option (List UInt8)) (t : Tr)
    (a h : OpeningLengths) (aRep : OpeningRep a core.aOpen) (hRep : OpeningRep h core.hOpen)
    (depth : Usize) (depthRep : depth.val = J.P.maskPath) (paths : Slice Usize)
    (pathsRep : paths.val.map UScalar.val = core.maskOpen.columns.map (fun c => c.path.length))
    (out : List (ZK60.J.Lane × ZK60.J.TermClaim) × Tr) :
    jBlockVerifyR lr H J k core b6b t = some out ↔
      entry J.revision2 J.P.preChecks.toBool b6b.isSome a h depth paths J.towerOk = ok (.Ok ()) ∧
      ∃ bytes, b6b = some bytes ∧ blockTailR lr H J k core bytes t = some out := by
  obtain ⟨r, ran, view⟩ := entry_for_core J core b6b a h aRep hRep depth depthRep paths pathsRep
  rw [block_cutR_some, ran]
  have accepted : entryModel J core b6b = .ok () ↔ r = .Ok () := by rw [← view, outcome_ok]
  simp only [accepted, Result.ok.injEq]
  constructor
  · rintro ⟨bytes, hb, hr, ht⟩; exact ⟨hr, bytes, hb, ht⟩
  · rintro ⟨hr, bytes, hb, ht⟩; exact ⟨bytes, hb, hr, ht⟩

/-- The installed target uses the same rule in both the block verifier and its tail. -/
theorem native_block_entry_installed {SrcC FP : Type} (H : HIn → Dig)
    (J : JParams SrcC FP) (k : Nat) (core : Core) (b6b : Option (List UInt8)) (t : Tr)
    (a h : OpeningLengths) (aRep : OpeningRep a core.aOpen) (hRep : OpeningRep h core.hOpen)
    (depth : Usize) (depthRep : depth.val = J.P.maskPath) (paths : Slice Usize)
    (pathsRep : paths.val.map UScalar.val = core.maskOpen.columns.map (fun c => c.path.length))
    (out : List (ZK60.J.Lane × ZK60.J.TermClaim) × Tr) :
    jBlockVerifyR lrV2 H J k core b6b t = some out ↔
      entry J.revision2 J.P.preChecks.toBool b6b.isSome a h depth paths J.towerOk = ok (.Ok ()) ∧
      ∃ bytes, b6b = some bytes ∧ blockTailR lrV2 H J k core bytes t = some out :=
  native_block_entryR lrV2 H J k core b6b t a h aRep hRep depth depthRep paths pathsRep out

end Native
end BlockChecks

#print axioms BlockChecks.block_cutR
#print axioms BlockChecks.block_cutR_some
#print axioms BlockChecks.Native.native_block_entryR
#print axioms BlockChecks.Native.native_block_entry_installed
