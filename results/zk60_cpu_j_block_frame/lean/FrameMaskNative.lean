import FrameColumnModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec.Block
open D102.TranscriptBridge (toExecBytes)
open private WireFieldReader.take_result WireFieldReader.proposed_fp_vec_result
  WireFieldReader.proposed_digest_vec_result WireFieldReader.convert_column_index WireFieldReader.observeResult
  WireFieldReader.modelColumn WireFieldReader.modelFp WireFieldReader.readManyLoop WireFieldReader.readManyLoop_result
  WireFieldReader.readManyBody from WireFieldReaderBridge
open alloc.vec (Vec)

abbrev NativeColumn :=
  Usize × Vec Fp × Array U8 32#usize × Vec (Array U8 32#usize)

def frameColumn (column : NativeColumn) : Column :=
  ⟨column.1.val, column.2.1.val.map WireFieldReader.modelFp, frameDigest column.2.2.1,
    column.2.2.2.val.map frameDigest⟩

private theorem digest_conversion (salt : Array U8 32#usize) :
    columnDigest salt.val = frameDigest salt := by
  unfold columnDigest
  rw [show toExecBytes salt.val = (frameDigest salt).toList from rfl, ZK60.Exec.digOf?_toList]
  rfl

private theorem raw_column_view (column : NativeColumn) : columnModel (WireFieldReader.modelColumn column) = frameColumn column := by
  rcases column with ⟨j, words, salt, path⟩
  have same : columnDigest ∘ (Array.val : Array U8 32#usize → List U8) = frameDigest :=
    funext digest_conversion
  simp only [WireFieldReader.modelColumn, columnModel, frameColumn, digest_conversion, List.map_map, same]

private theorem column_keeps_input (bytes : Slice U8) (pos rows bound path : Usize) :
    ∃ r next, Reader.proposed_column ⟨bytes, pos⟩ rows bound path = ok (r, ⟨bytes, next⟩) := by
  obtain ⟨index, next, ranIndex, _⟩ := WireFieldReader.take_result 8#usize bytes pos
  cases index with
  | Err err =>
    exact ⟨.Err err, next, by
      simp [Reader.proposed_column, ranIndex, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  | Ok indexBytes =>
    let j := core.num.U64.from_le_bytes indexBytes
    by_cases outside : bound.val ≤ (core.num.U64.from_le_bytes indexBytes).val
    · exact ⟨.Err "private block wire: column index", next, by
        simp [Reader.proposed_column, ranIndex, core.result.Result.Insts.CoreOpsTry.branch, lift, j, outside,
          WireFieldReader.convert_column_index]⟩
    · obtain ⟨words, afterWords, ranWords, _⟩ := WireFieldReader.proposed_fp_vec_result bytes next rows
      cases words with
      | Err err =>
        exact ⟨.Err err, afterWords, by
          simp [Reader.proposed_column, ranIndex, ranWords, core.result.Result.Insts.CoreOpsTry.branch, lift, j, outside,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
      | Ok values =>
        obtain ⟨salt, afterSalt, ranSalt, _⟩ := WireFieldReader.take_result 32#usize bytes afterWords
        cases salt with
        | Err err =>
          exact ⟨.Err err, afterSalt, by
            simp [Reader.proposed_column, ranIndex, ranWords, ranSalt, core.result.Result.Insts.CoreOpsTry.branch,
              lift, j, outside, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
        | Ok nonce =>
          obtain ⟨siblings, ending, ranPath, _⟩ := WireFieldReader.proposed_digest_vec_result bytes afterSalt path
          cases siblings with
          | Err err =>
            exact ⟨.Err err, ending, by
              simp [Reader.proposed_column, ranIndex, ranWords, ranSalt, ranPath,
                core.result.Result.Insts.CoreOpsTry.branch, lift, j, outside,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
          | Ok nodes =>
            exact ⟨.Ok ⟨UScalar.cast .Usize j, values, nonce, nodes⟩, ending, by
              simp [Reader.proposed_column, ranIndex, ranWords, ranSalt, ranPath,
                core.result.Result.Insts.CoreOpsTry.branch, lift, j, outside]⟩

private theorem native_raw_column (bytes : Slice U8) (pos rows bound path : Usize) :
    ∃ (r : core.result.Result NativeColumn String) (next : Usize),
      Reader.proposed_column ⟨bytes, pos⟩ rows bound path = ok (r, ⟨bytes, next⟩) ∧
      (WireFieldReader.observeResult WireFieldReader.modelColumn r, next.val) =
        WireFieldReader.columnSpec bytes pos.val rows.val bound.val path.val := by
  obtain ⟨r, next, run⟩ := column_keeps_input bytes pos rows bound path
  have law := WireFieldReader.read_proposed_column_refines bytes pos rows bound path
  simp (config := { zeta := true, iota := true }) [read_proposed_column, run] at law
  exact ⟨r, next, run, law⟩

theorem native_column_view (bytes : Slice U8) (pos rows bound path : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.proposed_column ⟨bytes, pos⟩ rows bound path = ok (r, ⟨bytes, next⟩) ∧
      next.val ≤ bytes.length ∧
      readView frameColumn bytes r next.val =
        rdColumn rows.val bound.val path.val (remainingBytes bytes pos.val) := by
  obtain ⟨r, next, run, modeled⟩ := native_raw_column bytes pos rows bound path
  have fits := column_spec_bounded bytes pos.val rows.val bound.val path.val inside
  rw [← modeled] at fits
  have law := congrArg (observeAt columnModel bytes) modeled
  rw [column_spec_current bytes pos.val rows.val bound.val path.val inside] at law
  refine ⟨r, next, run, fits, ?_⟩
  cases r with
  | Err _ => exact law
  | Ok value => simpa [readView, observeAt, WireFieldReader.observeResult, raw_column_view, Except.map] using law

private def maskColumnSpec (rows : Usize) (bytes : Slice U8) (pos : Nat) :
    Except String Column × Nat :=
  let raw := WireFieldReader.columnSpec bytes pos rows.val (MASK_DOM.val) (MASK_PATH.val)
  (raw.1.map columnModel, raw.2)

private theorem mask_column_spec_bound (rows : Usize) (bytes : Slice U8) (pos : Nat)
    (inside : pos ≤ bytes.length) : (maskColumnSpec rows bytes pos).2 ≤ bytes.length :=
  column_spec_bounded bytes pos rows.val MASK_DOM.val MASK_PATH.val inside

private theorem mask_column_spec_model (rows : Usize) (bytes : Slice U8) (pos : Nat)
    (inside : pos ≤ bytes.length) :
    observeAt id bytes (maskColumnSpec rows bytes pos) =
      rdColumn rows.val MASK_DOM.val MASK_PATH.val (remainingBytes bytes pos) := by
  rw [← column_spec_current bytes pos rows.val MASK_DOM.val MASK_PATH.val inside]
  unfold maskColumnSpec
  cases WireFieldReader.columnSpec bytes pos rows.val MASK_DOM.val MASK_PATH.val with
  | mk result next =>
    cases result <;> rfl

private theorem mask_columns_loop_eq (reader : Reader) (rows : Usize) (out : Vec NativeColumn) (index : Usize) :
    Reader.frame_mask_columns_loop reader rows out index =
      WireFieldReader.readManyLoop (fun r => Reader.proposed_column r rows MASK_DOM MASK_PATH)
        MASK_CHECKS reader out index := by
  unfold Reader.frame_mask_columns_loop WireFieldReader.readManyLoop
  congr 1
  funext state
  rcases state with ⟨reader, columns, index⟩
  unfold Reader.frame_mask_columns_loop.body WireFieldReader.readManyBody
  by_cases active : index < MASK_CHECKS
  · simp only [active, ↓reduceIte]
    congr 1
    funext step
    rcases step with ⟨result, after⟩
    cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch]
  · simp [active]

theorem native_mask_columns (bytes : Slice U8) (pos rows : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.frame_mask_columns ⟨bytes, pos⟩ rows = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      readView (fun columns => columns.val.map frameColumn) bytes r next.val =
        rdMany (rdColumn rows.val MASK_DOM.val MASK_PATH.val) MASK_CHECKS.val (remainingBytes bytes pos.val) := by
  let empty := Vec.with_capacity NativeColumn MASK_CHECKS
  have read (b : Slice U8) (p : Usize) : ∃ r next,
      Reader.proposed_column ⟨b, p⟩ rows MASK_DOM MASK_PATH = ok (r, ⟨b, next⟩) ∧
      (WireFieldReader.observeResult frameColumn r, next.val) = maskColumnSpec rows b p.val := by
    obtain ⟨r, next, ran, model⟩ := native_raw_column b p rows MASK_DOM MASK_PATH
    refine ⟨r, next, ran, ?_⟩
    unfold maskColumnSpec
    rw [← model]
    cases r <;> simp [WireFieldReader.observeResult, Except.map, raw_column_view]
  obtain ⟨r, next, ran, modeled⟩ := WireFieldReader.readManyLoop_result
    (fun r => Reader.proposed_column r rows MASK_DOM MASK_PATH) (maskColumnSpec rows) frameColumn
    read bytes MASK_CHECKS MASK_CHECKS.val pos 0#usize empty (by simp) rfl
  have actual : Reader.frame_mask_columns ⟨bytes, pos⟩ rows = ok (r, ⟨bytes, next⟩) := by
    simpa only [Reader.frame_mask_columns, mask_columns_loop_eq, empty] using ran
  have fit := many_step_bounded (maskColumnSpec rows) (mask_column_spec_bound rows)
    bytes MASK_CHECKS.val pos.val inside []
  have emptyList : empty.val = [] := rfl
  simp only [emptyList, List.map_nil] at modeled
  rw [← modeled] at fit
  have law := congrArg (observeAt id bytes) modeled
  rw [read_many_current (maskColumnSpec rows) (rdColumn rows.val MASK_DOM.val MASK_PATH.val)
    (mask_column_spec_bound rows) (mask_column_spec_model rows) bytes MASK_CHECKS.val pos.val inside []] at law
  let code := rdMany (rdColumn rows.val MASK_DOM.val MASK_PATH.val) MASK_CHECKS.val (remainingBytes bytes pos.val)
  have total : code.map (fun x => ([] ++ x.1, x.2)) = code := by
    cases code with
    | error _ => rfl
    | ok x => cases x; rfl
  rw [total] at law
  refine ⟨r, next, actual, fit, ?_⟩
  cases r <;> exact law

def frameMask (opening : FrameMaskOpening) : MaskOpening :=
  ⟨modelPairs opening.q, modelPairs opening.prox, opening.columns.val.map frameColumn⟩

theorem native_frame_mask_opening (bytes : Slice U8) (pos rows : Usize) (inside : pos.val ≤ bytes.length)
    (g : Geom) (vector : g.maskVec = MASK_VEC.val) (count : g.maskChecks = MASK_CHECKS.val)
    (dom : g.maskDom = MASK_DOM.val) (path : g.maskPath = MASK_PATH.val) (height : rows.val = g.mRows) :
    ∃ r next, Reader.frame_mask_opening ⟨bytes, pos⟩ rows = ok (r, ⟨bytes, next⟩) ∧
      next.val ≤ bytes.length ∧ readView frameMask bytes r next.val = rdMask g (remainingBytes bytes pos.val) := by
  obtain ⟨q, nextQ, runQ, fitQ, viewQ⟩ := native_pairs_view bytes pos MASK_VEC inside
  simp only [rdMask, vector, count, dom, path, ← height]
  cases q with
  | Err message =>
    refine ⟨.Err message, nextQ, ?_, fitQ, ?_⟩
    · simp [Reader.frame_mask_opening, runQ, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rw [Rd.bnd, ← viewQ]
      rfl
  | Ok q =>
    obtain ⟨p, nextP, runP, fitP, viewP⟩ := native_pairs_view bytes nextQ MASK_VEC fitQ
    have first : rdMany rdFp2 MASK_VEC.val (remainingBytes bytes pos.val) =
        .ok (modelPairs q, remainingBytes bytes nextQ.val) := viewQ.symm
    cases p with
    | Err message =>
      refine ⟨.Err message, nextP, ?_, fitP, ?_⟩
      · simp [Reader.frame_mask_opening, runQ, runP, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · rw [Rd.bnd_of_ok first, Rd.bnd, ← viewP]
        rfl
    | Ok p =>
      obtain ⟨columns, next, ran, fits, modeled⟩ := native_mask_columns bytes nextP rows fitP
      have second : rdMany rdFp2 MASK_VEC.val (remainingBytes bytes nextQ.val) =
          .ok (modelPairs p, remainingBytes bytes nextP.val) := viewP.symm
      cases columns with
      | Err message =>
        refine ⟨.Err message, next, ?_, fits, ?_⟩
        · simp [Reader.frame_mask_opening, runQ, runP, ran, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · rw [Rd.bnd_of_ok first, Rd.bnd_of_ok second, Rd.bnd, ← modeled]
          rfl
      | Ok columns =>
        refine ⟨.Ok ⟨q, p, columns⟩, next, ?_, fits, ?_⟩
        · simp [Reader.frame_mask_opening, runQ, runP, ran, core.result.Result.Insts.CoreOpsTry.branch]
        · have third : rdMany (rdColumn rows.val MASK_DOM.val MASK_PATH.val) MASK_CHECKS.val
              (remainingBytes bytes nextP.val) = .ok (columns.val.map frameColumn, remainingBytes bytes next.val) :=
            modeled.symm
          rw [Rd.bnd_of_ok first, Rd.bnd_of_ok second, Rd.bnd_of_ok third]
          rfl

end JointFrame

#print axioms JointFrame.native_column_view
#print axioms JointFrame.native_mask_columns
#print axioms JointFrame.native_frame_mask_opening
