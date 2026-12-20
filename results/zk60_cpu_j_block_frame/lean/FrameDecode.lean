import FrameFront
import FrameMaskTower
import FrameValidation
import ZK60Formal.JRunInst

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec (Dig)
open ZK60.Exec.Block
open ZK60.J.Blk (JFrame rdJHeader rdJBody jLimit jDecode jValidates rdMaskTower rdMaskTower_ok jCoreOf)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (retainedMaskExtent)
open D102.TranscriptBridge (toExecBytes)
open private WireFieldReader.observeResult from WireFieldReaderBridge

private def readAfterRoots (g : Geom) (expand : Dig → List UInt8 → Except String (List UInt8))
    (roots : Roots) : Rd (JFrame × Dig) :=
  Rd.bnd (rdSlots (g.slots.zip g.terms)) fun slots =>
  Rd.bnd (rdMaskTower g (retainedMaskExtent g) (expand roots.2.2) 1048576) fun mt =>
  Rd.bnd readEnd fun marker =>
    Rd.ret (⟨roots.1, roots.2.1, roots.2.2, slots, mt.1, mt.2⟩, marker)

private def readCandidate (g : Geom) (index : Nat) (revision2 : Bool) (binding start : Dig)
    (expand : Dig → List UInt8 → Except String (List UInt8)) : Rd (JFrame × Dig) :=
  Rd.bnd (readFrameFront g index revision2 binding start) (readAfterRoots g expand)

private def validateCandidate (g : Geom) (result : Except String ((JFrame × Dig) × List UInt8)) :
    Except String (JFrame × Dig) :=
  match result with
  | .error err => .error err
  | .ok (r, _) =>
    if jValidates g 1048576 r.1 then .ok r else .error "joint compact block opening shape"

private def requireEmpty {α : Type} (x : α) : Rd α := fun rest =>
  if rest = [] then .ok (x, []) else .error "trailing joint classifier block bytes"

private theorem rd_ret_left {α β : Type} (v : α) (f : α → Rd β) : Rd.bnd (Rd.ret v) f = f v := rfl

private theorem read_end_then {α : Type} (f : Dig → α) :
    Rd.bnd readEnd (fun e => Rd.ret (f e)) = Rd.bnd rdDig (fun e => requireEmpty (f e)) := by
  rw [readEnd, rd_bnd_assoc]
  congr 1
  funext marker rest
  by_cases empty : rest = [] <;> simp [Rd.bnd, Rd.ret, requireEmpty, empty]

private theorem candidate_body (g : Geom) (index : Nat) (binding start : Dig)
    (expand : Dig → List UInt8 → Except String (List UInt8)) :
    Rd.bnd (Rd.bnd (rdJHeader 28 index binding start) (fun _ => readRoots)) (readAfterRoots g expand) =
      Rd.bnd (rdJBody g 28 index binding start (retainedMaskExtent g) expand 1048576) requireEmpty := by
  simp only [readAfterRoots, readRoots, rdJBody, rd_bnd_assoc, rd_ret_left, read_end_then]

private theorem candidate_is_decoder (g : Geom) (index : Nat) (revision2 : Bool) (binding start : Dig)
    (expand : Dig → List UInt8 → Except String (List UInt8)) (bytes : List UInt8) :
    validateCandidate g (readCandidate g index revision2 binding start expand bytes) =
      jDecode g (jLimit g 26 index revision2 1048576) 28 index binding start (retainedMaskExtent g) expand
        1048576 bytes := by
  change validateCandidate g (Rd.bnd (readFrameFront g index revision2 binding start)
    (readAfterRoots g expand) bytes) = _
  unfold jDecode
  cases limit : jLimit g 26 index revision2 1048576 with
  | error reason => simp [Rd.bnd, limit, readFrameFront, validateCandidate]
  | ok limitValue =>
    by_cases tooLong : limitValue < bytes.length
    · simp [Rd.bnd, limit, readFrameFront, validateCandidate, tooLong]
    · simp only [tooLong, ↓reduceIte]
      have front : readFrameFront g index revision2 binding start bytes =
          Rd.bnd (rdJHeader 28 index binding start) (fun _ => readRoots) bytes := by
        simp [readFrameFront, limit, tooLong]
      have composed := congrArg (fun reader : Rd (JFrame × Dig) => reader bytes)
        (candidate_body g index binding start expand)
      have replace : Rd.bnd (readFrameFront g index revision2 binding start) (readAfterRoots g expand) bytes =
          Rd.bnd (rdJBody g 28 index binding start (retainedMaskExtent g) expand 1048576) requireEmpty bytes := by
        rw [← composed]
        simp only [Rd.bnd, front]
      rw [replace]
      unfold Rd.bnd
      cases run : rdJBody g 28 index binding start (retainedMaskExtent g) expand 1048576 bytes with
      | error err => rfl
      | ok value =>
        rcases value with ⟨r, rest⟩
        by_cases complete : rest = [] <;> simp [requireEmpty, validateCandidate, complete]

private theorem candidate_refuses (g : Geom) (r : Except String ((JFrame × Dig) × List UInt8))
    (refused : r.toOption = none) : (validateCandidate g r).toOption = none := by
  cases r <;> simp_all [Except.toOption, validateCandidate]

private def fullFrameView (r : JointBlockFrame × Array U8 32#usize) : JFrame × Dig :=
  (frameModel r.1, frameDigest r.2)

theorem native_decodes_frame {E : Type} (ops : MaskExpansion E) (backend : E)
    (bytes : Slice U8) (layout : FrameLayout) (g : Geom)
    (placed : FrameLayoutModels layout g) (aligned : g.slots.length = g.terms.length)
    (index : Usize) (binding start : Array U8 32#usize)
    (expand : Dig → List UInt8 → Except String (List UInt8)) (expands : MaskExpansionModels ops backend layout g expand) :
    (do let r ← decode_joint_block ops bytes layout index binding start backend
        ok (WireFieldReader.observeResult fullFrameView r).toOption) =
      ok (jDecode g (jLimit g 26 index.val layout.revision2 1048576) 28 index.val (frameDigest binding)
        (frameDigest start) (retainedMaskExtent g) expand 1048576 (toExecBytes bytes.val)).toOption := by
  rw [← candidate_is_decoder]
  unfold readCandidate
  obtain ⟨front, frontRan, frontView, frontBound⟩ := native_frame_start bytes layout g placed index binding start
  cases front with
  | Err err =>
    have noFront := bnd_refuses (f := readAfterRoots g expand) frontView.symm
    rw [candidate_refuses _ _ noFront]
    simp [decode_joint_block, frontRan, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WireFieldReader.observeResult, Except.toOption]
  | Ok f =>
    have atRoots := frontBound f rfl
    rcases f with ⟨a, h, m, pos⟩
    have frontRead : readFrameFront g index.val layout.revision2 (frameDigest binding) (frameDigest start)
        (toExecBytes bytes.val) = .ok ((frameDigest a, frameDigest h, frameDigest m), remainingBytes bytes pos.val) :=
      except_ok_of_toOption frontView.symm
    rw [Rd.bnd_of_ok frontRead]
    unfold readAfterRoots
    obtain ⟨slot, afterSlots, slotRan, slotFits, slotView⟩ :=
      native_slots_view bytes pos atRoots layout.slots placed.fits
    rw [placed.shapes] at slotView
    cases slot with
    | Err err =>
      have failSlots := bnd_refuses (β := JFrame × Dig) (f := fun slots =>
        Rd.bnd (rdMaskTower g (retainedMaskExtent g) (expand (frameDigest m)) 1048576) fun mt =>
          Rd.bnd readEnd fun marker => Rd.ret (⟨frameDigest a, frameDigest h, frameDigest m, slots, mt.1, mt.2⟩, marker))
        (show (rdSlots (g.slots.zip g.terms) (remainingBytes bytes pos.val)).toOption = none from
          congrArg Except.toOption slotView.symm)
      rw [candidate_refuses _ _ failSlots]
      simp [decode_joint_block, frontRan, slotRan, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WireFieldReader.observeResult, Except.toOption]
    | Ok slots =>
      have modelSlots : rdSlots (g.slots.zip g.terms) (remainingBytes bytes pos.val) =
          .ok (slots.val.map slotProofOf, remainingBytes bytes afterSlots.val) := slotView.symm
      rw [Rd.bnd_of_ok modelSlots]
      obtain ⟨opening, afterTower, towerRan, towerFits, towerView⟩ :=
        native_frame_mask_tower ops backend bytes afterSlots slotFits layout g placed m expand expands
      cases opening with
      | Err err =>
        have failTower := bnd_refuses (β := JFrame × Dig) (f := fun mt =>
          Rd.bnd readEnd fun marker =>
            Rd.ret (⟨frameDigest a, frameDigest h, frameDigest m, slots.val.map slotProofOf, mt.1, mt.2⟩, marker))
          towerView.symm
        rw [candidate_refuses _ _ failTower]
        simp [decode_joint_block, frontRan, slotRan, towerRan, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WireFieldReader.observeResult, Except.toOption]
      | Ok mt =>
        rcases mt with ⟨mask, tower⟩
        have modelTower : rdMaskTower g (retainedMaskExtent g) (expand (frameDigest m)) 1048576
            (remainingBytes bytes afterSlots.val) =
              .ok ((frameMask mask, toExecBytes tower.val), remainingBytes bytes afterTower.val) :=
          except_ok_of_toOption towerView.symm
        rw [Rd.bnd_of_ok modelTower]
        obtain ⟨marker, ending, endRan, _, endView⟩ := native_frame_end bytes afterTower towerFits
        cases marker with
        | Err err =>
          have failEnd := bnd_refuses (β := JFrame × Dig) (f := fun marker =>
            Rd.ret (⟨frameDigest a, frameDigest h, frameDigest m, slots.val.map slotProofOf,
              frameMask mask, toExecBytes tower.val⟩, marker))
            (show (readEnd (remainingBytes bytes afterTower.val)).toOption = none from
              congrArg Except.toOption endView.symm)
          rw [candidate_refuses _ _ failEnd]
          simp [decode_joint_block, frontRan, slotRan, towerRan, endRan, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WireFieldReader.observeResult, Except.toOption]
        | Ok marker =>
          have modelEnd : readEnd (remainingBytes bytes afterTower.val) =
              .ok (frameDigest marker, remainingBytes bytes ending.val) := endView.symm
          rw [Rd.bnd_of_ok modelEnd]
          let frame : JointBlockFrame := ⟨a, h, m, slots, mask, tower⟩
          obtain ⟨⟨maskInput, maskRead⟩, towerOk⟩ := rdMaskTower_ok modelTower
          have nativePass := native_validates_read_frame frame layout g placed modelSlots maskRead towerOk
          have modelPass := model_validates_read_frame (frameModel frame) g aligned modelSlots maskRead towerOk
          change (do let r ← decode_joint_block ops bytes layout index binding start backend
                     ok (WireFieldReader.observeResult fullFrameView r).toOption) =
            ok (validateCandidate g (Rd.ret (frameModel frame, frameDigest marker) (remainingBytes bytes ending.val))).toOption
          dsimp only [frame] at nativePass
          simp [decode_joint_block, frontRan, slotRan, towerRan, endRan, nativePass,
            core.result.Result.Insts.CoreOpsTry.branch, WireFieldReader.observeResult, fullFrameView,
            validateCandidate, Rd.ret, modelPass, Except.toOption]
          rfl

end JointFrame

#print axioms JointFrame.native_decodes_frame
