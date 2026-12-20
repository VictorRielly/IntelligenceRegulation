import FrameRestore

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec (Dig)
open ZK60.Exec.Block
open ZK60.J.Blk (rdU32 rdU32_ok rdRestore)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (retainedMaskExtent)
open D102.TranscriptBridge (toExecBytes)
open alloc.vec (Vec)
open private JointFrame.checked_add_result from FrameRestore
open private JointFrame.checked_mul from FrameLimit
open private WireFieldReader.spec_success WireFieldReader.observeResult from WireFieldReaderBridge

theorem except_ok_of_toOption {α : Type} {result : Except String α} {value : α}
    (agrees : result.toOption = some value) : result = .ok value := by
  cases result <;> simp_all [Except.toOption]

theorem bnd_refuses {α β : Type} {read : Rd α} {f : α → Rd β} {bytes : List UInt8}
    (refuses : (read bytes).toOption = none) : (Rd.bnd read f bytes).toOption = none := by
  unfold Rd.bnd
  cases rd : read bytes <;> simp_all [Except.toOption]

private theorem clear_mask_size :
    (do let p ← (2#usize : Usize) * MASK_VEC; p * 16#usize) = ok 32768#usize := by
  simp (disch := scalar_tac) only [MASK_VEC, JointFrame.checked_mul, bind_ok]
  congr 1

private theorem convert_mask_over_limit :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "compact opening exceeds geometry") =
      ok "compact opening exceeds geometry" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "compact opening exceeds geometry")) =
      some "compact opening exceeds geometry" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

private theorem extend_restored (out : Vec U8) (bytes : Slice U8)
    (fits : out.length + bytes.length ≤ Usize.max) :
    ∃ result, Vec.extend_from_slice core.clone.CloneU8 out bytes = ok result ∧
      result.val = out.val ++ bytes.val := by
  obtain ⟨cloned, runClone, clonedVal, _⟩ := WireFieldReader.spec_success
    (List.clone_spec (clone := core.clone.CloneU8.clone) (l := bytes.val) (fun _ _ => rfl))
  let result := Vec.from (out.val ++ bytes.val) (by simpa using fits)
  refine ⟨result, ?_, by simp [result]⟩
  simp only [Vec.extend_from_slice, fits, ↓reduceDIte, runClone]
  simp [result, clonedVal]

theorem native_restore_mask {E : Type} (ops : MaskExpansion E) (backend : E)
    (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length)
    (layout : FrameLayout) (g : Geom) (placed : FrameLayoutModels layout g)
    (root : Array U8 32#usize) (expand : Dig → List UInt8 → Except String (List UInt8))
    (expands : MaskExpansionModels ops backend layout g expand) :
    ∃ r next, restore_mask ops ⟨bytes, pos⟩ layout.mask_rows root backend = ok (r, ⟨bytes, next⟩) ∧
      next.val ≤ bytes.length ∧
      (readView (fun v => toExecBytes v.val) bytes r next.val).toOption =
        (rdRestore (2 * g.maskVec * 16) (retainedMaskExtent g) (expand (frameDigest root))
          (remainingBytes bytes pos.val)).toOption := by
  obtain ⟨cap, capRun, capView⟩ := native_mask_extent layout g placed
  rw [← capView, placed.vectors]
  cases cap with
  | Err err =>
    refine ⟨.Err err, pos, ?_, inside, rfl⟩
    simp [restore_mask, capRun, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok cap =>
    have capPure : retainedMaskExtent g = .ok cap.val := capView.symm
    have full : (32768#usize).val + cap.val ≤ Usize.max := by
      have limit := placed.lengthFits
      have sizes : g.maskLen = 32768 + cap.val := by
        simp only [retainedMaskExtent, ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit,
          placed.count, placed.depth] at capPure
        split at capPure
        · cases capPure
        · split at capPure
          · cases capPure
          · split at capPure
            · cases capPure
            · injection capPure with leq
              simp only [Geom.maskLen, placed.vectors, placed.count, placed.depth, ← leq]
              simp only [Nat.add_assoc, show 12 * 32 = 32 * (12 : Nat) by decide]
      rw [sizes] at limit
      change 32768 + cap.val ≤ Usize.max
      omega
    have half : (2#usize : Usize) * MASK_VEC = ok 2048#usize := by
      simp (disch := scalar_tac) only [MASK_VEC, JointFrame.checked_mul]
      congr 1
    have clearSize : (2048#usize : Usize) * 16#usize = ok 32768#usize := by
      simpa only [half, bind_ok] using clear_mask_size
    obtain ⟨wire, sliceRun, wireVal, _⟩ := WireFieldReader.spec_success
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        (α := U8) ⟨pos⟩ bytes inside)
    have ranSlice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes ⟨pos⟩ = ok wire := sliceRun
    have wireView : remainingBytes bytes pos.val = toExecBytes wire.val := by
      rw [wireVal]
      simp [remainingBytes, toExecBytes, List.map_drop]
    change ∃ r next, _ ∧ _ ∧ _ =
      (rdRestore 32768 (.ok cap.val) (expand (frameDigest root)) (remainingBytes bytes pos.val)).toOption
    rw [wireView]
    unfold rdRestore
    dsimp only
    obtain ⟨c, tailC, clearRun, clearView⟩ := retained_slice_view wire 32768#usize
    have nClear : (32768#usize).val = 32768 := by scalar_tac
    rw [nClear] at clearView
    cases c with
    | Err err =>
      refine ⟨.Err err, pos, ?_, inside, ?_⟩
      · simp [restore_mask, capRun, half, clearSize, ranSlice, clearRun,
          core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · exact (bnd_refuses clearView.symm).symm
    | Ok clear =>
      rw [Rd.bnd_of_ok (except_ok_of_toOption clearView.symm)]
      obtain ⟨len, tailL, lenRun, lenView⟩ := native_retained_length tailC
      cases len with
      | Err err =>
        refine ⟨.Err err, pos, ?_, inside, ?_⟩
        · simp [restore_mask, capRun, half, clearSize, ranSlice, clearRun, lenRun,
            core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · exact (bnd_refuses lenView.symm).symm
      | Ok len =>
        rw [Rd.bnd_of_ok (except_ok_of_toOption lenView.symm)]
        by_cases above : cap.val < len.val
        · refine ⟨.Err "compact opening exceeds geometry", pos, ?_, inside, ?_⟩
          · simp [restore_mask, capRun, half, clearSize, ranSlice, clearRun, lenRun, above,
              core.result.Result.Insts.CoreOpsTry.branch, core.convert.IntoFrom.into, convert_mask_over_limit]
          · simp [Rd.bnd, Rd.guard, above, readView, observeAt, WireFieldReader.observeResult, Except.map, Except.toOption]
        · rw [Rd.bnd_of_ok (Rd.guard_enc _ above)]
          obtain ⟨c, tailW, compactRun, compactView⟩ := retained_slice_view tailL len
          cases c with
          | Err err =>
            refine ⟨.Err err, pos, ?_, inside, ?_⟩
            · simp [restore_mask, capRun, half, clearSize, ranSlice, clearRun, lenRun, above, compactRun,
                core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            · exact (bnd_refuses compactView.symm).symm
          | Ok compact =>
            rw [Rd.bnd_of_ok (except_ok_of_toOption compactView.symm)]
            obtain ⟨r, expandRun, expandView⟩ := expands.runs root compact
            rw [← expandView]
            cases r with
            | Err err =>
              refine ⟨.Err err, pos, ?_, inside, rfl⟩
              simp [restore_mask, capRun, half, clearSize, ranSlice, clearRun, lenRun, above, compactRun, expandRun,
                core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            | Ok records =>
              have recBound : records.length ≤ cap.val := by
                have h := expands.extent _ _ _ _ capPure expandView.symm
                simpa [toExecBytes] using h
              obtain ⟨_, capAdd, _⟩ := JointFrame.checked_add_result 32768#usize cap full
              obtain ⟨clearPrefix, clearLength⟩ := rdBytes_ok (except_ok_of_toOption clearView.symm)
              obtain ⟨field, fieldPrefix, fieldLength, _⟩ := rdU32_ok (except_ok_of_toOption lenView.symm)
              obtain ⟨compactPrefix, _⟩ := rdBytes_ok (except_ok_of_toOption compactView.symm)
              have clearLen : clear.length = 32768 := by simpa [toExecBytes] using clearLength
              have combined : remainingBytes bytes pos.val =
                  (toExecBytes clear.val ++ field ++ toExecBytes compact.val) ++ toExecBytes tailW.val := by
                rw [wireView, clearPrefix, fieldPrefix, compactPrefix]
                simp [List.append_assoc]
              let consumed := toExecBytes clear.val ++ field ++ toExecBytes compact.val
              have tailLength : (toExecBytes tailW.val).length = tailW.length := by simp [toExecBytes, Slice.length]
              have lengths : bytes.length - pos.val = consumed.length + tailW.length := by
                have h := congrArg List.length combined
                rw [remaining_len, List.length_append, tailLength] at h
                exact h
              have tailFits : tailW.length ≤ bytes.length := by omega
              obtain ⟨next, subRun, subVal⟩ := WireFieldReader.spec_success
                (Usize.sub_spec (x := bytes.len) (y := tailW.len) (by simpa only [Slice.len_val] using tailFits))
              have nextVal : next.val = bytes.length - tailW.length := by simpa only [Slice.len_val] using subVal.1
              have suffix : remainingBytes bytes next.val = toExecBytes tailW.val := by
                have dropInside : (toExecBytes bytes.val).drop pos.val = consumed ++ toExecBytes tailW.val := by
                  exact combined
                have posEq : next.val = pos.val + consumed.length := by omega
                rw [remainingBytes, posEq, ← List.drop_drop, dropInside, List.drop_left]
              obtain ⟨first, firstRun, firstVal⟩ := extend_restored (Vec.new U8) clear
                (by simp [Vec.new, clearLen]; omega)
              have firstExact : first.val = clear.val := by simpa [Vec.new] using firstVal
              have firstLength : first.length = 32768 := (congrArg List.length firstExact).trans clearLen
              obtain ⟨out, outRun, outVal⟩ := extend_restored first (Vec.deref records) (by
                have derefLen : (Vec.deref records).length = records.length := by
                  simp [Vec.deref, Slice.length]
                rw [firstLength, derefLen]
                change 32768 + cap.val ≤ Usize.max at full
                omega)
              refine ⟨.Ok out, next, ?_, by omega, ?_⟩
              · simp [restore_mask, capRun, half, clearSize, ranSlice, clearRun, lenRun, above, compactRun, expandRun,
                  capAdd, Vec.with_capacity, firstRun, outRun, subRun, lift, core.result.Result.Insts.CoreOpsTry.branch]
              · have restored : toExecBytes out.val = toExecBytes clear.val ++ toExecBytes records.val := by
                  rw [outVal, firstExact]
                  simp [toExecBytes, List.map_append, Vec.deref]
                change some (toExecBytes out.val, remainingBytes bytes next.val) =
                  some (toExecBytes clear.val ++ toExecBytes records.val, toExecBytes tailW.val)
                rw [restored, suffix]

end JointFrame

#print axioms JointFrame.native_restore_mask
