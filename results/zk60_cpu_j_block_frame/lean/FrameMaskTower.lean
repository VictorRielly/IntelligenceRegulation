import FrameRestoreRun
import FrameMaskNative
import FrameTower

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec (Dig)
open ZK60.Exec.Block
open ZK60.J.Blk (rdU32 rdRestore rdMaskTower)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (retainedMaskExtent)
open D102.TranscriptBridge (toExecBytes)
open alloc.vec (Vec)
open private WireFieldReader.observeResult from WireFieldReaderBridge

theorem rd_bnd_assoc {α β γ : Type} (a : Rd α) (b : α → Rd β) (c : β → Rd γ) :
    Rd.bnd (Rd.bnd a b) c = Rd.bnd a fun x => Rd.bnd (b x) c := by
  funext input
  unfold Rd.bnd
  cases rd : a input with
  | error _ => rfl
  | ok pair => cases pair; rfl

private def readMaskAndTower (g : Geom) (expand : List UInt8 → Except String (List UInt8)) :
    Rd (MaskOpening × List UInt8) :=
  Rd.bnd (rdRestore (2 * g.maskVec * 16) (retainedMaskExtent g) expand) fun restored =>
  match rdMask g restored with
  | .error err => Rd.fail err
  | .ok (mask, rest) =>
    Rd.bnd readTower fun tower =>
      Rd.bnd (Rd.guard (rest ≠ []) "compact opening disagrees with native geometry") fun _ =>
        Rd.ret (mask, tower)

private theorem read_mask_tower_eq (g : Geom) (expand : List UInt8 → Except String (List UInt8)) :
    readMaskAndTower g expand = rdMaskTower g (retainedMaskExtent g) expand 1048576 := by
  unfold readMaskAndTower rdMaskTower
  congr 1
  funext restored
  cases rdMask g restored with
  | error err => rfl
  | ok result =>
    rcases result with ⟨mask, rest⟩
    simp only [readTower, rd_bnd_assoc]

private theorem convert_mask_remainder :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "compact opening disagrees with native geometry") =
      ok "compact opening disagrees with native geometry" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "compact opening disagrees with native geometry")) =
      some "compact opening disagrees with native geometry" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

theorem remaining_empty_iff (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length) :
    remainingBytes bytes pos.val = [] ↔ pos.val = bytes.length := by
  rw [← List.length_eq_zero_iff, remaining_len]
  omega

def frameMaskTower (r : FrameMaskOpening × Vec U8) : MaskOpening × List UInt8 :=
  (frameMask r.1, toExecBytes r.2.val)

theorem native_frame_mask_tower {E : Type} (ops : MaskExpansion E) (backend : E)
    (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length)
    (layout : FrameLayout) (g : Geom) (placed : FrameLayoutModels layout g)
    (root : Array U8 32#usize) (expand : Dig → List UInt8 → Except String (List UInt8))
    (expands : MaskExpansionModels ops backend layout g expand) :
    ∃ r next, frame_mask_tower ops ⟨bytes, pos⟩ layout.mask_rows root backend = ok (r, ⟨bytes, next⟩) ∧
      next.val ≤ bytes.length ∧
      (readView frameMaskTower bytes r next.val).toOption =
        (rdMaskTower g (retainedMaskExtent g) (expand (frameDigest root)) 1048576
          (remainingBytes bytes pos.val)).toOption := by
  rw [← read_mask_tower_eq]
  unfold readMaskAndTower
  obtain ⟨r, afterRestore, restoreRan, restoreFits, restoreView⟩ :=
    native_restore_mask ops backend bytes pos inside layout g placed root expand expands
  cases r with
  | Err err =>
    refine ⟨.Err err, afterRestore, ?_, restoreFits, ?_⟩
    · simp [frame_mask_tower, restoreRan, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · exact (bnd_refuses restoreView.symm).symm
  | Ok restored =>
    rw [Rd.bnd_of_ok (except_ok_of_toOption restoreView.symm)]
    obtain ⟨mask, maskRead, maskRan, maskFits, maskView⟩ :=
      native_frame_mask_opening (restored.deref) 0#usize layout.mask_rows (by simp)
        g (by simpa [MASK_VEC] using placed.vectors) (by simpa [MASK_CHECKS] using placed.count)
        (by simpa [MASK_DOM] using placed.domain) (by simpa [MASK_PATH] using placed.depth) placed.maskRows
    have allRestored : remainingBytes restored.deref (0#usize).val = toExecBytes restored.val := by
      simp [remainingBytes, Vec.deref]
    rw [allRestored] at maskView
    simp only [id_eq]
    rw [← maskView]
    cases mask with
    | Err err =>
      refine ⟨.Err err, afterRestore, ?_, restoreFits, rfl⟩
      simp [frame_mask_tower, restoreRan, maskRan, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok mask =>
      change ∃ r next, _ ∧ _ ∧ _ =
        (Rd.bnd readTower
          (fun tower => Rd.bnd (Rd.guard (remainingBytes restored.deref maskRead.val ≠ []) _) fun _ =>
            Rd.ret (frameMask mask, tower)) (remainingBytes bytes afterRestore.val)).toOption
      obtain ⟨tower, next, towerRan, towerFits, towerView⟩ := native_frame_tower bytes afterRestore restoreFits
      cases tower with
      | Err err =>
        refine ⟨.Err err, next, ?_, towerFits, ?_⟩
        · simp [frame_mask_tower, restoreRan, maskRan, towerRan, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · exact (bnd_refuses towerView.symm).symm
      | Ok tower =>
        rw [Rd.bnd_of_ok (except_ok_of_toOption towerView.symm)]
        have restoredLength : restored.deref.length = restored.length := by simp [Vec.deref, Slice.length]
        by_cases consumed : maskRead.val = restored.length
        · have last : maskRead = Vec.len restored :=
            UScalar.eq_of_val_eq (by simpa only [Vec.len_val] using consumed)
          have empty := (remaining_empty_iff restored.deref maskRead maskFits).mpr (consumed.trans restoredLength.symm)
          refine ⟨.Ok (mask, tower), next, ?_, towerFits, ?_⟩
          · simp [frame_mask_tower, restoreRan, maskRan, towerRan, last, core.result.Result.Insts.CoreOpsTry.branch]
          · simp [Rd.bnd, Rd.guard, Rd.ret, empty, readView, observeAt, WireFieldReader.observeResult,
              Except.map, frameMaskTower]
        · have earlier : maskRead ≠ Vec.len restored := fun eq =>
            consumed (by simpa only [Vec.len_val] using congrArg UScalar.val eq)
          have nonempty : remainingBytes restored.deref maskRead.val ≠ [] := fun h =>
            consumed (((remaining_empty_iff restored.deref maskRead maskFits).mp h).trans restoredLength)
          refine ⟨.Err "compact opening disagrees with native geometry", next, ?_, towerFits, ?_⟩
          · have tailNotConsumed : maskRead.val ≠ restored.val.length := consumed
            simp [frame_mask_tower, restoreRan, maskRan, towerRan, tailNotConsumed, convert_mask_remainder,
              core.result.Result.Insts.CoreOpsTry.branch]
          · simp [Rd.bnd, Rd.guard, nonempty, readView, observeAt, WireFieldReader.observeResult,
              Except.map, Except.toOption]

end JointFrame

#print axioms JointFrame.native_frame_mask_tower
