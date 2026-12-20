import MaskColumnModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result slot_ir_eval
open CpuMerkleAuthenticate (RustDigest)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (toWord fromWord toWord_fromWord)
open ZK60.Exec (HIn Dig MTag Fp Fp2 MErr OCol mEnc mProdAcc mProxAcc cosetPt verifyPath saltedColLeaf)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (mColsCheckR lrV2 colLeafR)

theorem check_one_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : SlotVerify.HashAgrees step hash H) (tag : MTag)
    (leafKey nodeKey : Option RustDigest)
    (leaf : tag.leaf = leafKey.map toExecDig) (node : tag.node = nodeKey.map toExecDig)
    (powers : Slice field.Fp) (omega512 : Fp)
    (prepared : powers.val.map toExecFp = ZK60.Exec.powList omega512 512)
    (omega4096 : field.Fp) (root : RustDigest)
    (weights : Slice (alloc.vec.Vec field.Fp2)) (enough : 23 ≤ weights.val.length)
    (q prox scalars : Slice field.Fp2) (current : NativeColumn) (wanted : Usize) :
    ∃ out, mask_columns.check_one step hash leafKey nodeKey powers omega4096 root
        weights q prox scalars current wanted = ok out ∧
      out.map errorOf = oneOutcome H tag omega512 (toExecFp omega4096) (toExecDig root)
        (MaskDirect.weightRows weights) (q.val.map toWord) (prox.val.map toWord)
        (scalars.val.map toWord) (columnOf current) wanted.val := by
  rcases current with ⟨j, col, salt, path⟩
  by_cases indexEq : j = wanted
  · have indexVal : j.val = wanted.val := congrArg UScalar.val indexEq
    by_cases colEq : alloc.vec.Vec.len col = 50#usize
    · have colSize : col.val.length = 50 := (vec_count_eq col 50#usize).mp colEq
      by_cases pathEq : alloc.vec.Vec.len path = 12#usize
      · have pathSize : path.val.length = 12 := (vec_count_eq path 12#usize).mp pathEq
        have colDeref : col.deref.val.length = 50 := by rw [MaskDirect.deref_values, colSize]
        have payloadFits : 32 + 8 * col.deref.length ≤ Usize.max := by
          change 32 + 8 * col.deref.val.length ≤ Usize.max
          rw [colDeref]
          scalar_tac
        have pathRun := path_rejected_refines step hash H agrees tag leafKey nodeKey leaf node
          root j col.deref salt path.deref payloadFits
        simp only [MaskDirect.deref_values] at pathRun
        let pathGood := verifyPath H tag (toExecDig root) j.val
          (saltedColLeaf H tag (toExecDig salt) (col.val.map toExecFp)) (path.val.map toExecDig)
        have leafView : colLeafR lrV2 H tag (col.val.map toExecFp) (toExecDig salt) =
            saltedColLeaf H tag (toExecDig salt) (col.val.map toExecFp) := rfl
        by_cases pathFailed : pathGood = false
        · refine ⟨some (.Merkle j), ?_, ?_⟩
          · simp only [mask_columns.check_one, uncurry_apply_pair, bne_iff_ne,
              if_neg (not_not_intro indexEq), if_neg (not_not_intro colEq),
              if_neg (not_not_intro pathEq), pathRun, bind_ok]
            change (if !pathGood then _ else _) = _
            simp only [pathFailed, Bool.not_false, ↓reduceIte]
          · simp only [oneOutcome, columnOf, mColsCheckR, List.length_map,
              if_neg (not_not_intro indexVal), colSize, pathSize,
              show 2 * 23 + 4 = 50 from rfl, ne_eq, not_true_eq_false, ↓reduceIte, leafView]
            change (some (.Merkle j)).map errorOf = (if pathGood = false then _ else _)
            rw [if_pos pathFailed]
            rfl
        · have pathPassed : pathGood = true := Bool.eq_true_of_not_eq_false pathFailed
          obtain ⟨wv, qv, pv, encRun, encView⟩ := MaskDirect.m_enc_refines powers weights q prox
            (ofExecFp (cosetPt (toExecFp omega4096) j.val)) omega512 prepared
          simp only [toExecFp_ofExecFp] at encView
          have weightSize : wv.val.length = weights.val.length := by
            have lengths := congrArg (fun v : List Fp2 × Fp2 × Fp2 => v.1.length) encView
            simpa only [List.length_map, mEnc, MaskDirect.weightRows] using lengths
          have wvEnough : 23 ≤ wv.deref.val.length := by
            rw [MaskDirect.deref_values, weightSize]
            exact enough
          have prodRun := product_acc23_refines col.deref wv.deref colDeref wvEnough
          have proxRun := proximity_acc23_refines col.deref scalars colDeref
          simp only [MaskDirect.deref_values] at prodRun proxRun
          let prodValue := mProdAcc 23 (col.val.map toExecFp) (wv.val.map toWord)
          let proxValue := mProxAcc 23 (col.val.map toExecFp) (scalars.val.map toWord)
          let result : Option mask_columns.Refusal :=
            if prodValue ≠ toWord qv then some (.Product j)
            else if proxValue ≠ toWord pv then some (.Proximity j) else none
          refine ⟨result, ?_, ?_⟩
          · simp only [mask_columns.check_one, uncurry_apply_pair, bne_iff_ne,
              if_neg (not_not_intro indexEq), if_neg (not_not_intro colEq),
              if_neg (not_not_intro pathEq), pathRun, bind_ok]
            change (if !pathGood then _ else _) = _
            simp only [pathPassed, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              point_refines, bind_ok, encRun, uncurry_apply_pair, prodRun, proxRun, fp2_ne, toWord_fromWord,
              decide_eq_true_eq]
            change (if prodValue ≠ toWord qv then ok (some (.Product j))
              else if proxValue ≠ toWord pv then ok (some (.Proximity j)) else ok none) = ok result
            simp only [result]
            split_ifs <;> rfl
          · have wView := congrArg Prod.fst encView
            have qView := congrArg (fun v : List Fp2 × Fp2 × Fp2 => v.2.1) encView
            have pView := congrArg (fun v : List Fp2 × Fp2 × Fp2 => v.2.2) encView
            simp only [oneOutcome, columnOf, mColsCheckR, List.length_map,
              if_neg (not_not_intro indexVal), colSize, pathSize,
              show 2 * 23 + 4 = 50 from rfl, ne_eq, not_true_eq_false, ↓reduceIte, leafView]
            change result.map errorOf =
              if pathGood = false then _ else _
            rw [if_neg pathFailed]
            simp only [← wView, ← qView, ← pView]
            change result.map errorOf = (if prodValue ≠ toWord qv then some (.product j.val)
              else if proxValue ≠ toWord pv then some (.prox j.val) else none)
            simp only [result]
            split_ifs <;> rfl
      · have pathSize : path.val.length ≠ 12 := by
          intro eq
          exact pathEq ((vec_count_eq path 12#usize).mpr eq)
        refine ⟨some (.PathLength j), ?_, ?_⟩
        · simp only [mask_columns.check_one, uncurry_apply_pair, bne_iff_ne,
            if_neg (not_not_intro indexEq), if_neg (not_not_intro colEq), if_pos pathEq]
        · simp [oneOutcome, columnOf, mColsCheckR, errorOf, indexVal, colSize, pathSize]
    · have colSize : col.val.length ≠ 50 := by
        intro eq
        exact colEq ((vec_count_eq col 50#usize).mpr eq)
      refine ⟨some (.Length j), ?_, ?_⟩
      · simp only [mask_columns.check_one, uncurry_apply_pair, bne_iff_ne,
          if_neg (not_not_intro indexEq), if_pos colEq]
      · simp [oneOutcome, columnOf, mColsCheckR, errorOf, indexVal, colSize]
  · have indexVal : j.val ≠ wanted.val := by simpa only [scalar_eq_iff] using indexEq
    refine ⟨some (.Index j), ?_, ?_⟩
    · simp only [mask_columns.check_one, uncurry_apply_pair, bne_iff_ne, if_pos indexEq]
    · simp [oneOutcome, columnOf, mColsCheckR, errorOf, indexVal]

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.check_one_refines
