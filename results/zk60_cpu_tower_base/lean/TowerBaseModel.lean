import TowerBaseGenerator
import TowerAuthentication
import MaskPathNative
import OpeningIndexLoop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open D102.FieldBridge (toExecFp)
open ZK60.Exec (HIn Dig Tr Fp2 MTag ascii)
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 authenticateR verifyBaseR)

def roleOf : base_check.Role → Role
  | .A => .a
  | .H => .h
  | .Joint => .joint
  | .W2 => .w2
  | .W3 => .w3
  | .W4 => .w4
  | .BaseMask => .baseMask

def shapeOf (s : base_check.Shape) : Shp :=
  ⟨roleOf s.role, s.rows.val, s.width.val, s.pads.val, s.checks.val, s.code_log.val⟩

def batchOf (b : base_check.Batch) : Batch :=
  ⟨b.rows.val, b.width.val, b.weights.val.map toWord, toWord b.target,
    modelTr b.transcript, b.allow_zero⟩

def columnOf (c : base_check.Column) : Col :=
  ⟨c.words.val.map toExecFp, toExecDig c.salt, c.path.val.map toExecDig⟩

def openedOf (c : base_check.Opened) : BaseCol :=
  ⟨c.position.val, columnOf c.data, columnOf c.mask⟩

def proofOf (p : base_check.Proof) : BaseP :=
  ⟨toExecDig p.mask_root, toWord p.mask_target, p.message.val.map toWord,
    p.pads.val.map toWord, p.columns.val.map openedOf⟩

def observe {A B : Type} (f : A → B) : core.result.Result A base_check.Refusal → Option B
  | .Ok value => some (f value)
  | .Err _ => none

def startModel (H : HIn → Dig) (s : Shp) (b : Batch) (root maskRoot : Dig)
    (maskTarget : Fp2) : Option (Tr × Fp2) := do
  guard (s.role = .w4 ∧ s.rows = 1 ∧ b.rows = 1 ∧ b.width = s.width ∧ b.weights.length = s.width)
  guard (canon maskTarget = true)
  let t := b.tr.absorb H (ascii "b6b-base-geometry") s.bytes
  let t := t.absorb H (ascii "b6b-base-data-root") root.toList
  let t := t.absorb H (ascii "b6b-base-independent-mask-root") maskRoot.toList
  let t := t.absorbFp2 H (ascii "b6b-base-targets") [b.target, maskTarget]
  let (lam, t) ← drawField H t b.allowZero
  pure (t, lam)

def positionsModel (H : HIn → Dig) (s : Shp) (t : Tr) (message pads : List Fp2) :
    Option (List Nat × Tr) := do
  guard (message.length = s.width ∧ pads.length = s.pads)
  guard ((message ++ pads).all canon = true)
  let t := t.absorbFp2 H (ascii "b6b-base-masked-message") message
  let t := t.absorbFp2 H (ascii "b6b-base-masked-pads") pads
  t.challengeIndices H s.checks s.domain

def columnModel (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig)
    (p : BaseP) (lambda : Fp2) (position : Nat) (c : BaseCol) : Option Unit := do
  guard (position = c.pos)
  guard (authenticateR lrV2 H tags s root position c.data = true)
  guard (authenticateR lrV2 H tags (s.withRole .baseMask) p.maskRoot position c.mask = true)
  let data : Fp2 := ⟨c.data.words.getD 0 ZK60.Exec.Fp.zero, c.data.words.getD 1 ZK60.Exec.Fp.zero⟩
  let mask : Fp2 := ⟨c.mask.words.getD 0 ZK60.Exec.Fp.zero, c.mask.words.getD 1 ZK60.Exec.Fp.zero⟩
  let result ← generatorAt p.msg p.pads s.codeLog position
  guard ((data.mul lambda).add mask = result)
  pure ()

theorem verifyBaseR_split (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig)
    (b : Batch) (p : BaseP) : verifyBaseR lrV2 H tags s root b p = (do
      let (t, lambda) ← startModel H s b root p.maskRoot p.maskTarget
      let (positions, t) ← positionsModel H s t p.msg p.pads
      guard (positions.length = p.cols.length)
      guard (p.maskTarget.add (b.target.mul lambda) = dot b.weights p.msg)
      let _ ← (positions.zip p.cols).mapM (fun (q, c) => columnModel H tags s root p lambda q c)
      pure t) := by
  simp only [verifyBaseR, startModel, positionsModel, columnModel, bind_assoc, pure_bind]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.verifyBaseR_split
