import SlotAccClaims
import SlotAccWeights

set_option autoImplicit false

namespace SlotVerify.Accumulate

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (BlockParams Priv ZPart buildClaim rowLog)
open SlotIrEval (toWord fromWord toWord_fromWord values next_index indexed_loop mul_run)

private def dataPart (logSize : Nat) (point : List Fp2) (cd : Fp2) (entry : Nat × Fp2) : ZPart :=
  ⟨entry.1, logSize, entry.2.mul cd, point⟩

theorem data_parts_refines (slices : Vec (Std.Usize × field.Fp2)) (logSize : Std.Usize)
    (point : Slice field.Fp2) (cd : field.Fp2) :
    ∃ out, accumulator.build_claim_loop slices logSize point cd (alloc.vec.Vec.new accumulator.Part) 0#usize =
      ok out ∧ out.length = slices.length ∧
      out.val.map modelPart = slices.val.map (fun (offset, coef) =>
        dataPart logSize.val (values point) (toWord cd) (offset.val, toWord coef)) := by
  let slots := slices.val
  let body := fun s : Vec accumulator.Part × Std.Usize => accumulator.build_claim_loop.body slices logSize point cd s.1 s.2
  let step := fun (past : List ZPart) (entry : Std.Usize × field.Fp2) =>
    past ++ [dataPart logSize.val (values point) (toWord cd) (entry.1.val, toWord entry.2)]
  let inv := fun i (out : Vec accumulator.Part) expected => out.length = i ∧ out.val.map modelPart = expected
  have fits : slots.length ≤ Usize.max := by
    simpa only [slots, alloc.vec.Vec.deref, Slice.from_val] using slices.deref.length_ineq
  have atEnd : ∀ out i, i.val = slots.length → body (out, i) = ok (done out) := by
    intro out i hi
    have stop : ¬i < slices.len := Nat.not_lt_of_ge hi.ge
    simp only [body, accumulator.build_claim_loop.body, stop, ↓reduceIte]
  have advance : ∀ out i expected (hi : i.val < slots.length), inv i.val out expected →
      ∃ out' j, body (out, i) = ok (cont (out', j)) ∧ j.val = i.val + 1 ∧
        inv j.val out' (step expected slots[i.val]) := by
    intro out i expected hi h
    let entry := slots[i.val]
    obtain ⟨copy, pointRun, pointContent⟩ := copy_tail_refines point 0#usize (by simp)
    let coef := fromWord ((toWord entry.2).mul (toWord cd))
    let part : accumulator.Part := ⟨entry.1, logSize, coef, copy⟩
    obtain ⟨out', partRun, partContent⟩ := push out part (by rw [h.1]; exact hi.trans_le fits)
    obtain ⟨j, indexRun, jval⟩ := next_index i slots.length hi fits
    refine ⟨out', j, ?_, jval, ?_⟩
    · have active : i < slices.len := hi
      simp only [body, accumulator.build_claim_loop.body, active, ↓reduceIte, vec_read slices i hi, bind_ok]
      have exactBody : (do
        let coefficient ← entry.2.mul cd
        let pointCopy ← accumulator.copy_tail point 0#usize
        let append ← alloc.vec.Vec.push out ⟨entry.1, logSize, coefficient, pointCopy⟩
        let cursor ← i + 1#usize
        ok (cont (append, cursor) : ControlFlow (Vec accumulator.Part × Std.Usize) (Vec accumulator.Part))) =
        ok (cont (out', j)) := by
        simp only [mul_run, pointRun, bind_ok]
        change (do let append ← alloc.vec.Vec.push out part; let cursor ← i + 1#usize; ok (cont (append, cursor))) = _
        simp only [partRun, indexRun, bind_tc_ok]
      exact exactBody
    · constructor
      · simp only [alloc.vec.Vec.length, partContent, List.length_append, List.length_singleton, jval]
        exact congrArg (· + 1) h.1
      · have mapped : modelPart part = dataPart logSize.val (values point) (toWord cd) (entry.1.val, toWord entry.2) := by
          simp [modelPart, dataPart, part, coef, pointContent, values]
        simp only [partContent, List.map_append, List.map_singleton, mapped, h.2, step]
        rfl
  obtain ⟨out, run, size, contents⟩ := indexed_loop slots step body inv atEnd advance slots.length
    (alloc.vec.Vec.new accumulator.Part) 0#usize [] (by simp) (by exact ⟨rfl, rfl⟩)
  refine ⟨out, run, size, ?_⟩
  have fold (xs : List (Std.Usize × field.Fp2)) (past : List ZPart) :
    xs.foldl step past = past ++ xs.map (fun e =>
      dataPart logSize.val (values point) (toWord cd) (e.1.val, toWord e.2)) := by
    induction xs generalizing past with
    | nil => simp
    | cons e rest ih => simp [step, ih, List.append_assoc]
  rw [contents]
  change slots.foldl step [] = _
  rw [fold, List.nil_append]

private def reservedColumn (table : accumulator.PrivateTable) (logWidth : Std.Usize) : Nat :=
  if table.log_size.val < logWidth.val then
    (table.slices.val.headD (0#usize, field.Fp2.ZERO)).1.val % 2 ^ logWidth.val
  else 0

structure PartBounds (table : accumulator.PrivateTable) (logWidth : Std.Usize) : Prop where
  shift : logWidth.val < UScalarTy.Usize.numBits
  present : table.log_size.val < logWidth.val → 0 < table.slices.length
  partCount : table.slices.length + 2 ≤ Usize.max
  offset : (table.mask_row.val + 1) * 2 ^ logWidth.val + reservedColumn table logWidth ≤ Usize.max

private theorem column_refines (table : accumulator.PrivateTable) (logWidth width : Std.Usize)
    (bounds : PartBounds table logWidth) (widthValue : width.val = 2 ^ logWidth.val) :
    ∃ column,
      (if table.log_size < logWidth then
        (do
          let (offset, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize × field.Fp2))
            table.slices 0#usize
          offset % width)
       else ok 0#usize) = ok column ∧ column.val = reservedColumn table logWidth := by
  by_cases low : table.log_size < logWidth
  · have nonempty : (0#usize).val < table.slices.length := bounds.present low
    have nz : width.val ≠ 0 := by rw [widthValue]; exact (Nat.two_pow_pos _).ne'
    let first := table.slices.val[0]
    obtain ⟨column, run, result⟩ := spec_success (Usize.rem_spec first.1 nz)
    refine ⟨column, ?_, ?_⟩
    · rw [ite_eq_left low]
      simp only [vec_read table.slices 0#usize nonempty, bind_ok]
      exact run
    · have lowValue : table.log_size.val < logWidth.val := low
      rw [result, reservedColumn, ite_eq_left lowValue, ← widthValue]
      have head : table.slices.val.headD (0#usize, field.Fp2.ZERO) = first := by
        cases h : table.slices.val with
        | nil => simp [alloc.vec.Vec.length, h] at nonempty
        | cons value rest => simp [first, h]
      rw [head]
  · refine ⟨0#usize, ?_, ?_⟩
    · rw [ite_eq_right low]
    · have highValue : ¬table.log_size.val < logWidth.val := low
      rw [reservedColumn, ite_eq_right highValue]
      rfl

theorem build_claim_refines (P : BlockParams) (table : accumulator.PrivateTable) (logWidth : Std.Usize)
    (point : Slice field.Fp2) (cd cm value : field.Fp2) (bounds : PartBounds table logWidth)
    (rowLogExact : logWidth.val = rowLog P (modelPrivate table).cm)
    (pointSize : point.length = table.log_size.val) :
    ∃ claim, accumulator.build_claim table logWidth point cd cm value = ok claim ∧
      modelClaim claim = buildClaim P (modelPrivate table) (values point) (toWord cd) (toWord cm) (toWord value) := by
  obtain ⟨width, widthRun, widthValue⟩ := shift_one (1#usize) rfl logWidth bounds.shift
  obtain ⟨column, columnRun, columnValue⟩ := column_refines table logWidth width bounds widthValue
  let logMask := if table.log_size < logWidth then table.log_size else logWidth
  have maskRun : (if table.log_size < logWidth then ok table.log_size else ok logWidth) = ok logMask := by
    unfold logMask
    split <;> rfl
  have maskValue : logMask.val = min table.log_size.val logWidth.val := by
    dsimp only [logMask]
    split
    · exact (Nat.min_eq_left (Nat.le_of_lt (by assumption))).symm
    · exact (Nat.min_eq_right (Nat.le_of_not_gt (by assumption))).symm
  have maskFits : logMask.val ≤ table.log_size.val := by rw [maskValue]; exact Nat.min_le_left _ _
  obtain ⟨start, startRun, startValue⟩ := spec_success (Usize.sub_spec (x := table.log_size) (y := logMask) maskFits)
  obtain ⟨tail, tailRun, tailValue⟩ := copy_tail_refines point start (by rw [startValue.1, pointSize]; exact Nat.sub_le _ _)
  obtain ⟨parts, dataRun, dataLength, dataValue⟩ := data_parts_refines table.slices table.log_size point cd
  have high : (table.mask_row.val + 1) * width.val + column.val ≤ Usize.max := by
    rw [widthValue, columnValue]
    exact bounds.offset
  have low : table.mask_row.val * width.val + column.val ≤ Usize.max := by
    have le := Nat.mul_le_mul_right width.val (Nat.le_add_right table.mask_row.val 1)
    omega
  have widthPositive : 0 < width.val := by rw [widthValue]; exact Nat.two_pow_pos _
  have rowFit : table.mask_row.val + (1#usize).val ≤ Usize.max := by
    change table.mask_row.val + 1 ≤ Usize.max
    calc
      table.mask_row.val + 1 ≤ (table.mask_row.val + 1) * width.val := Nat.le_mul_of_pos_right _ widthPositive
      _ ≤ Usize.max := by omega
  obtain ⟨base₀, baseRun₀, baseVal₀⟩ := spec_success (Usize.mul_spec (x := table.mask_row) (y := width) (by omega))
  obtain ⟨offset₀, offsetRun₀, offsetVal₀⟩ := spec_success (Usize.add_spec (x := base₀) (y := column) (by omega))
  obtain ⟨row₁, rowRun, rowVal₁⟩ := spec_success (Usize.add_spec rowFit)
  have rowExact : row₁.val = table.mask_row.val + 1 := rowVal₁
  obtain ⟨base₁, baseRun₁, baseVal₁⟩ := spec_success (Usize.mul_spec (x := row₁) (y := width) (by rw [rowExact]; omega))
  obtain ⟨offset₁, offsetRun₁, offsetVal₁⟩ := spec_success (Usize.add_spec (x := base₁) (y := column) (by
    rw [baseVal₁, rowExact]
    exact high))
  let real := fromWord ((toWord cm).mul Fp2.one)
  let imag := fromWord ((toWord cm).mul ZK60.Exec.Block.fp2U)
  let realPart : accumulator.Part := ⟨offset₀, logMask, real, tail⟩
  let imagPart : accumulator.Part := ⟨offset₁, logMask, imag, tail⟩
  have capacity := bounds.partCount
  obtain ⟨p₁, push₀, p₁Val⟩ := push parts realPart (by omega)
  have p₁Length : p₁.length = parts.length + 1 := by simp [alloc.vec.Vec.length, p₁Val]
  obtain ⟨out, push₁, outValue⟩ := push p₁ imagPart (by omega)
  refine ⟨⟨out, value⟩, ?_, ?_⟩
  · simp only [realPart, real] at push₀
    simp only [imagPart, imag] at push₁
    simp only [accumulator.build_claim, widthRun, bind_ok, maskRun, columnRun, startRun, dataRun,
      baseRun₀, offsetRun₀, mul_run, word_one, tailRun, push₀, rowRun, baseRun₁, offsetRun₁, word_u, push₁]
  · have col : reservedColumn table logWidth =
      (if table.log_size.val < logWidth.val then
        ((modelPrivate table).slices.headD (0, Fp2.zero)).1 % 2 ^ logWidth.val else 0) := by
      cases hs : table.slices.val <;> simp [reservedColumn, modelPrivate, hs]
    let p := modelPrivate table
    let render := fun (row : Nat) =>
      let width := 2 ^ row
      let log := min p.log row
      let column := if p.log < row then (p.slices.headD (0, Fp2.zero)).1 % width else 0
      let tail := (values point).drop (p.log - log)
      (⟨p.slices.map (dataPart p.log (values point) (toWord cd)) ++
        [⟨p.maskRow * width + column, log, (toWord cm).mul Fp2.one, tail⟩,
         ⟨(p.maskRow + 1) * width + column, log, (toWord cm).mul ZK60.Exec.Block.fp2U, tail⟩],
        toWord value⟩ : ZK60.Exec.Block.ZClaim)
    calc
      _ = render logWidth.val := by
        simp only [modelClaim, outValue, p₁Val, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append, modelPart, realPart, imagPart, real, imag, tailValue, ← List.map_drop,
          toWord_fromWord, startValue.1, maskValue, dataValue, offsetVal₀, offsetVal₁, baseVal₀, baseVal₁,
          rowExact, widthValue, columnValue, col, render, p, modelPrivate, dataPart, List.map_map]
        rfl
      _ = render (rowLog P p.cm) := congrArg render rowLogExact
      _ = _ := rfl

end SlotVerify.Accumulate
