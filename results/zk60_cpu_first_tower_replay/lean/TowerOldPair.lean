import TowerAuthReuse
import TowerOldWords
import TowerColumnAuthenticated

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000

namespace TowerColumn

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn MTag Fp Fp2)
open ZK60.B6b.TowerExec (Role FirstGeo OldCol Shp eqW srcCol)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (authenticateR lrV2)
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord slice_read spec_success)
open CpuMerkleAuthenticate (modelColumn RustDigest)
open alloc.vec (Vec)

def pairView (pair : old_columns.OldPair) : OldCol :=
  ⟨pair.position.val, modelColumn pair.a.words.deref pair.a.salt pair.a.path.deref,
    modelColumn pair.h.words.deref pair.h.salt pair.h.path.deref⟩

def generatorView (g : first_column.Generator) : Nat × Fp2 × Fp2 :=
  (g.at.val, toWord g.folded_source, toWord g.mask)

def pairResult (r : core.result.Result first_column.Generator old_columns.Refusal) :
    Option (Nat × Fp2 × Fp2) :=
  match r with
  | .Ok g => some (generatorView g)
  | .Err _ => none

def readPairModel (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (point : List Fp2) (position : Nat) (p : OldCol) :
    Option (Nat × Fp2 × Fp2) := do
  guard (position = p.pos)
  guard (authenticateR lrV2 H tags G.a aRoot position p.a = true)
  guard (authenticateR lrV2 H tags G.h hRoot position p.h = true)
  let pair ← srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
    (p.a.words ++ p.h.words)
  pure (position, pair.1, pair.2)

structure ShapeAgrees (tags : Role → MTag) (shape : Shp) (wire : old_columns.AuthShape) : Prop where
  domain : wire.domain.val = shape.domain
  rows : wire.rows.val = shape.rows
  depth : wire.depth.val = shape.codeLog
  leaf : (tags shape.role).leaf = some (_root_.toExecDig wire.leaf)
  node : (tags shape.role).node = wire.node.map _root_.toExecDig

structure FirstShapesAgree (tags : Role → MTag) (G : FirstGeo) (wire : old_columns.FirstShapes) : Prop where
  aRole : G.a.role = .a
  hRole : G.h.role = .h
  sameA : ShapeAgrees tags G.a wire.a
  sameH : ShapeAgrees tags G.h wire.h
  aRoom : 32 + 8 * wire.a.rows.val ≤ Usize.max
  hRoom : 32 + 8 * (wire.h.rows.val + 2) ≤ Usize.max
  roundBits : wire.rounds.val ≤ Usize.numBits

private theorem shape_lane_counts (tags : Role → MTag) (G : FirstGeo) (wire : old_columns.FirstShapes)
    (agrees : FirstShapesAgree tags G wire) :
    G.a.lanes = wire.a.rows.val ∧ G.h.lanes = wire.h.rows.val + 2 := by
  constructor
  · rw [Shp.lanes, agrees.aRole, agrees.sameA.rows]
  · rw [Shp.lanes, agrees.hRole, agrees.sameH.rows]

private theorem fold_pair_words (wire : old_columns.FirstShapes) (point : Slice field.Fp2)
    (position : Usize) (a h : Slice U64)
    (aLength : a.length = wire.a.rows.val) (hLength : h.length = wire.h.rows.val + 2)
    (pointLength : point.len = wire.rounds) (bits : wire.rounds.val ≤ Usize.numBits)
    (room : wire.a.rows.val + wire.h.rows.val ≤ Usize.max)
    (canonA : ∀ w ∈ a.val, (toExecFp w).Canon) (canonH : ∀ w ∈ h.val, (toExecFp w).Canon) :
    ∃ g dataA hData hMask dataH low high mask,
      old_columns.a_words a = ok dataA ∧
      core.slice.Slice.split_at h wire.h.rows = ok (hData, hMask) ∧
      old_columns.a_words hData = ok dataH ∧
      Slice.index_usize hMask 0#usize = ok low ∧ Slice.index_usize hMask 1#usize = ok high ∧
      field.Fp2.new low high = ok mask ∧
      first_column.fold_authenticated position dataA.deref dataH.deref mask point wire.a.rows wire.h.rows
        wire.rounds = ok (.Ok g) ∧
      (srcCol ((List.range (wire.a.rows.val + wire.h.rows.val)).map (eqW (point.val.map toWord)))
        (wire.a.rows.val + wire.h.rows.val) (a.val.map toExecFp ++ h.val.map toExecFp)).map
        (fun pair => (position.val, pair.1, pair.2)) = some (generatorView g) := by
  have inside : wire.h.rows ≤ h.length := by omega
  obtain ⟨⟨hData, hMask⟩, split, hDataSize, hMaskSize, hDataView, hMaskView⟩ :=
    spec_success (core.slice.Slice.split_at.spec h wire.h.rows inside)
  have maskSize : hMask.length = 2 := by omega
  have first : (0#usize).val < hMask.val.length := by change 0 < hMask.length; omega
  have second : (1#usize).val < hMask.val.length := by change 1 < hMask.length; omega
  let low := hMask.val[(0#usize).val]
  let high := hMask.val[(1#usize).val]
  let mask : field.Fp2 := ⟨low, high⟩
  have maskView : hMask.val = [low, high] := by
    apply List.ext_getElem
    · exact maskSize
    · intro index left right
      have can : index < 2 := right
      have which : index = 0 ∨ index = 1 := by omega
      rcases which with rfl | rfl <;> rfl
  have hJoined : hData.val ++ [low, high] = h.val := by
    rw [← maskView, hDataView, hMaskView, List.take_append_drop]
  obtain ⟨dataA, readA, aView⟩ := a_words_refines a
  obtain ⟨dataH, readH, dataHView⟩ := a_words_refines hData
  have aNative : dataA.deref.val = a.val := by simpa only [Vec.deref, Slice.from_val] using aView
  have hNative : dataH.deref.val = hData.val := by simpa only [Vec.deref, Slice.from_val] using dataHView
  have aSize : dataA.deref.length = wire.a.rows.val := (congrArg List.length aNative).trans aLength
  have dataHSize : dataH.deref.length = wire.h.rows.val := (congrArg List.length hNative).trans hDataSize
  have aCount : dataA.deref.len = wire.a.rows := UScalar.eq_of_val_eq aSize
  have hCount : dataH.deref.len = wire.h.rows := UScalar.eq_of_val_eq dataHSize
  have canA : ∀ w ∈ dataA.deref.val, (toExecFp w).Canon := by simpa only [aNative] using canonA
  have canH : ∀ w ∈ dataH.deref.val, (toExecFp w).Canon := by
    rw [hNative, hDataView]
    exact fun w present => canonH w (List.mem_of_mem_take present)
  have enough : point.length ≤ Usize.numBits := (congrArg UScalar.val pointLength).le.trans bits
  obtain ⟨g, folded, sameIndex, _, model⟩ :=
    fold_authenticated_refines position dataA.deref dataH.deref mask point wire.a.rows wire.h.rows wire.rounds
      aCount hCount pointLength canA canH enough (by simpa only [aSize, dataHSize] using room)
  refine ⟨g, dataA, hData, hMask, dataH, low, high, mask, readA, split, readH,
    slice_read hMask 0#usize first, slice_read hMask 1#usize second, rfl, folded, ?_⟩
  have splitWords : dataA.deref.val.map toExecFp ++ dataH.deref.val.map toExecFp ++
      [(toWord mask).c0, (toWord mask).c1] = a.val.map toExecFp ++ h.val.map toExecFp := by
    rw [aNative, hNative, ← hJoined, List.map_append, List.append_assoc]
    rfl
  rw [aSize, dataHSize, splitWords] at model
  simp [model, generatorView, sameIndex]


/-- The verifier compares each sampled position before reading its two authenticated columns. -/
theorem read_pair_refines {Backend : Type} (impl : cpu_merkle_authenticate.MerkleHash Backend)
    (backend : Backend) (H : HIn → Dig) (agrees : CpuMerkleAuthenticate.HashAgrees impl backend H)
    (tags : Role → MTag) (G : FirstGeo) (wire : old_columns.FirstShapes)
    (shape : FirstShapesAgree tags G wire) (aRoot hRoot : RustDigest)
    (point : Slice field.Fp2) (pointLength : point.len = wire.rounds)
    (position : Usize) (pair : old_columns.OldPair) :
    (do
      let result ← old_columns.read_pair impl backend wire aRoot hRoot point position pair
      ok (pairResult result)) =
    ok (readPairModel H tags G (_root_.toExecDig aRoot)
      (_root_.toExecDig hRoot) (point.val.map toWord) position.val (pairView pair)) := by
  by_cases atPos : position = pair.position
  · subst position
    have samePos : (pairView pair).pos = pair.position.val := rfl
    have hFits : wire.h.rows.val + (2#usize).val ≤ Usize.max := by
      have budget := shape.hRoom
      have two : (2#usize).val = 2 := by scalar_tac
      omega
    have aDataFits : wire.a.rows.val + wire.h.rows.val ≤ Usize.max := by
      have aRoom := shape.aRoom
      have hRoom := shape.hRoom
      omega
    have next := Usize.checked_add_bv_spec wire.h.rows 2#usize
    have hAdded : ∃ sz, Usize.checked_add wire.h.rows 2#usize = some sz ∧
        sz.val = wire.h.rows.val + 2 := by
      cases probe : Usize.checked_add wire.h.rows 2#usize with
      | none => rw [probe] at next; omega
      | some sz =>
        rw [probe] at next
        exact ⟨sz, rfl, by simpa only [show (2#usize).val = 2 by scalar_tac] using next.2.1⟩
    obtain ⟨lanesH, hSize, sizeVal⟩ := hAdded
    obtain ⟨aLanes, hLanes⟩ := shape_lane_counts tags G wire shape
    obtain ⟨aResult, authA, guardA⟩ := TowerAuthentication.authenticateR_refines
      impl backend H agrees tags G.a wire.a.domain wire.a.rows wire.a.depth wire.a.leaf wire.a.node
      shape.sameA.domain aLanes.symm shape.sameA.depth shape.sameA.leaf shape.sameA.node shape.aRoom
      aRoot pair.position pair.a.words.deref pair.a.salt pair.a.path.deref
    have linkedA := (extracted_authenticate_eq impl backend wire.a.domain wire.a.rows wire.a.depth
      (some wire.a.leaf) wire.a.node aRoot pair.position pair.a.words.deref pair.a.salt pair.a.path.deref).trans authA
    cases aResult with
    | Err aError =>
      have rejected : authenticateR lrV2 H tags G.a (_root_.toExecDig aRoot)
          pair.position.val (pairView pair).a = false := by
        apply Bool.of_not_eq_true
        intro accepted
        have acceptedAuth := guardA.mpr accepted
        cases acceptedAuth
      simp [old_columns.read_pair, hSize, lift, core.option.Option.ok_or_some, linkedA, readPairModel, samePos, rejected, pairResult,
        core.result.Result.Insts.CoreOpsTry.branch]
    | Ok au =>
      cases au
      have aAccepted : authenticateR lrV2 H tags G.a (_root_.toExecDig aRoot)
          pair.position.val (pairView pair).a = true := guardA.mp rfl
      obtain ⟨hResult, authH, guardH⟩ := TowerAuthentication.authenticateR_refines
        impl backend H agrees tags G.h wire.h.domain lanesH wire.h.depth wire.h.leaf wire.h.node
        shape.sameH.domain (sizeVal.trans hLanes.symm) shape.sameH.depth shape.sameH.leaf shape.sameH.node
        (by simpa only [sizeVal] using shape.hRoom) hRoot pair.position pair.h.words.deref pair.h.salt pair.h.path.deref
      have linkedH := (extracted_authenticate_eq impl backend wire.h.domain lanesH wire.h.depth
        (some wire.h.leaf) wire.h.node hRoot pair.position pair.h.words.deref pair.h.salt pair.h.path.deref).trans authH
      cases hResult with
      | Err hError =>
        have rejected : authenticateR lrV2 H tags G.h (_root_.toExecDig hRoot)
            pair.position.val (pairView pair).h = false := by
          apply Bool.of_not_eq_true
          intro accepted
          have acceptedAuth := guardH.mpr accepted
          cases acceptedAuth
        simp [old_columns.read_pair, hSize, lift, core.option.Option.ok_or_some, linkedA, linkedH, readPairModel, samePos, aAccepted,
          rejected, pairResult, core.result.Result.Insts.CoreOpsTry.branch]
      | Ok hu =>
        cases hu
        have hAccepted : authenticateR lrV2 H tags G.h (_root_.toExecDig hRoot)
            pair.position.val (pairView pair).h = true := guardH.mp rfl
        have aWords : (pairView pair).a.words = pair.a.words.deref.val.map toExecFp := by
          rfl
        have hWords : (pairView pair).h.words = pair.h.words.deref.val.map toExecFp := by
          rfl
        obtain ⟨aLength, canonA⟩ := authenticated_words H tags G.a (_root_.toExecDig aRoot)
          pair.position.val (pairView pair).a aAccepted
        obtain ⟨hLength, canonH⟩ := authenticated_words H tags G.h (_root_.toExecDig hRoot)
          pair.position.val (pairView pair).h hAccepted
        have nativeALength : pair.a.words.deref.length = wire.a.rows.val := by
          simpa only [aWords, List.length_map, aLanes, Slice.length] using aLength
        have nativeHLength : pair.h.words.deref.length = wire.h.rows.val + 2 := by
          simpa only [hWords, List.length_map, hLanes, Slice.length] using hLength
        rw [aWords] at canonA
        rw [hWords] at canonH
        obtain ⟨g, dataA, hData, hMask, dataH, low, high, mask, readA, split, readH, lo, hi, mk, folded, modeled⟩ :=
          fold_pair_words wire point pair.position pair.a.words.deref pair.h.words.deref nativeALength nativeHLength
            pointLength shape.roundBits aDataFits
            (fun word inside => canonA _ (List.mem_map_of_mem inside))
            (fun word inside => canonH _ (List.mem_map_of_mem inside))
        simp [old_columns.read_pair, hSize, lift, core.option.Option.ok_or_some, linkedA, linkedH, readPairModel, samePos, aAccepted, hAccepted,
          core.result.Result.Insts.CoreOpsTry.branch, readA, split, readH, lo, hi, mk, folded, pairResult,
          aWords, hWords, ← shape.sameA.rows, ← shape.sameH.rows]
        simpa only [Option.map_eq_bind, Function.comp_apply, Vec.deref, Slice.from_val] using modeled.symm
  · have different : position.val ≠ (pairView pair).pos := fun same => atPos (UScalar.eq_of_val_eq same)
    simp [old_columns.read_pair, atPos, readPairModel, different, pairResult]

#print axioms fold_pair_words
#print axioms read_pair_refines

end TowerColumn
