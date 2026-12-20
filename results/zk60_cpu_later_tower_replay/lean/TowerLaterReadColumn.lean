import TowerOldPair
import TowerLaterReadRows
import TowerLaterPad

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn MTag Fp2)
open ZK60.B6b.TowerExec (Role Shp Opened eqW genTarget)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (authenticateR lrV2)
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord spec_success)
open CpuMerkleAuthenticate (RustDigest modelColumn)
open alloc.vec (Vec)
open private SlotIrEval.vec_read from SlotIrEvalBridge
open private TowerBatch.checked_add from TowerBatchAssemble
open private product_fits from TowerLaterPad

def openedView (opened : later_rung.Opened) : Opened :=
  ⟨opened.at.val, modelColumn opened.column.words.deref opened.column.salt opened.column.path.deref⟩

def laterColumnResult (r : core.result.Result first_column.Generator later_rung.Refusal) :
    Option (Nat × Fp2 × Fp2) :=
  match r with
  | .Err _ => none
  | .Ok g => some (TowerColumn.generatorView g)

def laterColumnModel (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (root : Dig) (point : List Fp2) (position : Nat) (opened : Opened) : Option (Nat × Fp2 × Fp2) := do
  guard (position = opened.pos)
  guard (authenticateR lrV2 H tags s root position opened.col = true)
  let (a, u) ← genTarget ((List.range s.rows).map (eqW point)) s.rows opened.col
  some (position, a, u)

/-- The verifier authenticates the later column before using its paired source and mask words. -/
theorem read_column_refines {Backend : Type} (impl : cpu_merkle_authenticate.MerkleHash Backend)
    (backend : Backend) (H : HIn → Dig) (agrees : CpuMerkleAuthenticate.HashAgrees impl backend H)
    (tags : Role → MTag) (s : Shp) (wire : old_columns.AuthShape)
    (shape : TowerColumn.ShapeAgrees tags s wire) (role : s.role = .w2 ∨ s.role = .w3)
    (point : Slice field.Fp2) (bits : point.length ≤ Usize.numBits)
    (capacity : 32 + 8 * ((wire.rows.val + 1) * 2) ≤ Usize.max)
    (root : RustDigest) (position : Usize) (opened : later_rung.Opened) :
    (do
      let result ← later_rung.read_column impl backend wire root wire.rows point position opened
      ok (laterColumnResult result)) =
    ok (laterColumnModel H tags s (toExecDig root) (point.val.map toWord) position.val (openedView opened)) := by
  by_cases matching : position = opened.at
  · subst position
    have two : (2#usize).val = 2 := by scalar_tac
    obtain ⟨dataWords, sizeRun, sizeValue⟩ := product_fits wire.rows 2#usize (by rw [two]; omega)
    have dataSize : dataWords.val = 2 * wire.rows.val := by simpa only [two, Nat.mul_comm] using sizeValue
    obtain ⟨lanes, laneRun, laneValue⟩ := TowerBatch.checked_add dataWords 2#usize (by
      rw [two, dataSize]
      omega)
    have totalSize : lanes.val = (wire.rows.val + 1) * 2 := by
      rw [two, dataSize] at laneValue
      omega
    have modelLanes : s.lanes = (wire.rows.val + 1) * 2 := by
      rcases role with r | r <;> simp only [Shp.lanes, r, shape.rows]
    obtain ⟨r, authenticating, authResult⟩ := TowerAuthentication.authenticateR_refines
      impl backend H agrees tags s wire.domain lanes wire.depth wire.leaf wire.node
      shape.domain (totalSize.trans modelLanes.symm) shape.depth shape.leaf shape.node
      (by rwa [totalSize]) root opened.at opened.column.words.deref opened.column.salt opened.column.path.deref
    have authenticated := (TowerColumn.extracted_authenticate_eq impl backend wire.domain lanes wire.depth
      (some wire.leaf) wire.node root opened.at opened.column.words.deref opened.column.salt
      opened.column.path.deref).trans authenticating
    have exactPos : (openedView opened).pos = opened.at.val := rfl
    cases r with
    | Err why =>
      have rejected : authenticateR lrV2 H tags s (toExecDig root) opened.at.val (openedView opened).col = false := by
        apply Bool.of_not_eq_true
        intro passed
        have impossible := authResult.mpr passed
        cases impossible
      simp [later_rung.read_column, sizeRun, laneRun, authenticated, lift,
        core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch,
        laterColumnModel, exactPos, rejected, laterColumnResult]
    | Ok value =>
      cases value
      have isAuth : authenticateR lrV2 H tags s (toExecDig root) opened.at.val (openedView opened).col = true :=
        authResult.mp rfl
      obtain ⟨length, _⟩ := TowerColumn.authenticated_words H tags s (toExecDig root) opened.at.val
        (openedView opened).col isAuth
      let raw := opened.column.words
      have modelWords : (openedView opened).col.words = raw.val.map toExecFp := by
        simp only [openedView, modelColumn, raw, Vec.deref, Slice.from_val]
        rfl
      have wordCount : raw.length = (wire.rows.val + 1) * 2 := by
        simpa only [modelWords, List.length_map, modelLanes] using length
      obtain ⟨folded, foldRun, foldView⟩ := read_rows_refines wire.rows point raw bits wordCount
      have cap := raw.deref.length_ineq
      have one : (1#usize).val = 1 := by scalar_tac
      obtain ⟨maskHigh, maskIndexRun, maskIndex⟩ := spec_success
        (Usize.add_spec (x := dataWords) (y := 1#usize) (by omega))
      have lo : dataWords.val < raw.length := by omega
      have hi : maskHigh.val < raw.length := by omega
      let mask : field.Fp2 := ⟨raw.val[dataWords.val], raw.val[maskHigh.val]⟩
      have readLo := SlotIrEval.vec_read raw dataWords lo
      have readHi := SlotIrEval.vec_read raw maskHigh hi
      have maskRun : field.Fp2.new raw.val[dataWords.val] raw.val[maskHigh.val] = ok mask := rfl
      have maskView : rawPair (raw.val.map toExecFp) wire.rows.val = toWord mask :=
        raw_pair_read raw wire.rows.val dataWords.val maskHigh.val lo hi dataSize (by omega)
      have rhs₀ := later_column_model (point.val.map toWord) wire.rows.val (openedView opened).col (by
        rw [modelWords, List.length_map]
        exact wordCount)
      rw [modelWords, ← foldView, maskView] at rhs₀
      have rhs : genTarget ((List.range s.rows).map (eqW (point.val.map toWord))) s.rows (openedView opened).col =
          some (toWord folded, toWord mask) := by simpa only [shape.rows] using rhs₀
      have loRead : Vec.index_usize opened.column.words dataWords = ok raw.val[dataWords.val] := by
        simpa only [Vec.index_slice_index, raw] using readLo
      have hiRead : Vec.index_usize opened.column.words maskHigh = ok raw.val[maskHigh.val] := by
        simpa only [Vec.index_slice_index, raw] using readHi
      simp [later_rung.read_column, sizeRun, laneRun, authenticated, lift,
        core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch,
        foldRun, loRead, maskIndexRun, hiRead, maskRun, laterColumnResult, TowerColumn.generatorView,
        laterColumnModel, exactPos, isAuth, rhs, raw]
  · have different : position.val ≠ (openedView opened).pos := fun same => matching (UScalar.eq_of_val_eq same)
    simp [later_rung.read_column, matching, laterColumnModel, different, laterColumnResult]

#print axioms read_column_refines

end TowerLater
