import SlotVerifyPrefix
import SlotVerifySumcheck
import SlotVerifyTerminals
import SlotVerifyDegenerate
import SlotStepBounds

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig Tr Fp2 scVerify scLoop_ok_iff scChal_length canon_challengeFp2Of)
open ZK60.Exec.Slot (SlotErr SlotOutW slotVerifyW slotC slotT1 slotT3 pbScalar pbTerm claimedW privCount
  valsGo selW degenerate gValW isZero_false)
open SlotIrEval (fromWord toWord toWord_fromWord values WellFormed eval_refines mul_run)
open D102.TranscriptBridge (toExecBytes)

/-- The scheduled verifier owns these bounds before the proof is run. -/
structure StepGeometry (t : Transcript) (d : Slot) (prior : Slice field.Fp2) : Prop where
  rounds : RoundBounds d.degree
  roundTotal : d.main_rounds.val + d.extension_rounds.val ≤ Usize.max
  counters : t.counter.val + 1 + (d.main_rounds.val + d.extension_rounds.val) ≤ U64.max
  terminals : 32 + 8 + 7 + 8 + 16 * privCount (modelSlot d).tabs ≤ Usize.max
  tableGeometry : ∀ tab ∈ d.tables.val, tableFits d.main_rounds.val (modelTable tab)
  hosted : ∀ entry ∈ d.hosted.val, entry.1.val < prior.length
  graph : WellFormed d.ir d.tables.length

private def scalarTag : Slice Std.U8 :=
  (Array.make 9#usize [112#u8, 98#u8, 45#u8, 115#u8, 99#u8, 97#u8, 108#u8, 97#u8, 114#u8]).to_slice

private def termTag : Slice Std.U8 :=
  (Array.make 7#usize [112#u8, 98#u8, 45#u8, 116#u8, 101#u8, 114#u8, 109#u8]).to_slice

private theorem scalarTag_exact : toExecBytes scalarTag.val = pbScalar := by decide
private theorem termTag_exact : toExecBytes termTag.val = pbTerm := by decide

private theorem scalar_absorb {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (scalar : field.Fp2) :
    slot_ir_eval.Transcript.absorb_fp2 step t hash scalarTag (Array.make 1#usize [scalar]).to_slice =
      ok (nativeTr ((modelTr t).absorbFp2 H pbScalar [toWord scalar])) := by
  have labelSize : scalarTag.length = 9 := Array.length_to_slice _
  have scalarSize : (Array.make 1#usize [scalar]).to_slice.length = 1 := Array.length_to_slice _
  have cap : 73 ≤ Usize.max := by scalar_tac
  rw [absorb_fp2_refines step hash H agrees t scalarTag _ (by omega)]
  simp only [scalarTag_exact, Array.val_to_slice, Array.make_val, List.map_singleton]

private theorem terminal_absorb {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (terms : Slice field.Fp2)
    (cap : 32 + 8 + 7 + 8 + 16 * terms.length ≤ Usize.max) :
    slot_ir_eval.Transcript.absorb_fp2 step t hash termTag terms =
      ok (nativeTr ((modelTr t).absorbFp2 H pbTerm (values terms))) := by
  have tagLen : termTag.length = 7 := Array.length_to_slice _
  rw [absorb_fp2_refines step hash H agrees t termTag terms (by omega), termTag_exact]

private theorem wordCanon (H : HIn → Dig) (t : Tr) : ((t.challengeFp2 H).1).Canon :=
  canon_challengeFp2Of _

unseal Result in
private theorem itree_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    Data.Coinductive.ITree.bind (ok x) f = f x := bind_ok x f

private theorem squeezeCounter (H : HIn → Dig) (t : Tr) (room : t.counter.toNat < U64.max) :
    (nativeTr ((t.challengeFp2 H).2)).counter.val = t.counter.toNat + 1 := by
  rw [U64.max_eq] at room
  simp only [Tr.challengeFp2, Tr.squeeze, nativeTr, UScalar.val, UInt64.toNat_toBitVec, UInt64.toNat_add]
  change (t.counter.toNat + 1) % 2 ^ 64 = t.counter.toNat + 1
  exact Nat.mod_eq_of_lt (by omega)

/-- The extracted serial verifier returns the same slot result and exact transcript
    as the word model, from `pb-slot` through `pb-term` or the first refusal. -/
theorem verify_refines {Backend : Type} (step : StepHash Backend) (hash : Backend) (H : HIn → Dig)
    (agrees : HashAgrees step hash H) (t : Transcript) (d : Slot) (prior : Slice field.Fp2) (p : Proof)
    (geometry : StepGeometry t d prior) :
    ∃ result, slot_ir_eval.verify step hash t d prior p = ok result ∧
      (modelResult result.1, modelTr result.2) = slotVerifyW H (modelSlot d) (values prior) (modelProof p) (modelTr t) := by
  let dW := modelSlot d
  let pW := modelProof p
  let before := modelTr t
  let t1 := slotT1 H dW before
  let cRun := slotC H dW before
  let c := fromWord cRun.1
  have hCounter := geometry.counters
  have firstCounter : t1.counter.toNat = t.counter.val := by
    simp only [t1, slotT1, ZK60.Exec.Tr.absorbU64, ZK60.Exec.Tr.absorb, before, modelTr, UInt64.toNat_ofBitVec]
    rfl
  have afterSlot := absorb_slot_refines step hash H agrees t d
  simp only [slotLabel] at afterSlot
  have firstRoom : (nativeTr t1).counter.val < U64.max := by
    have h : (nativeTr t1).counter.val = t1.counter.toNat := by
      simp only [nativeTr, UScalar.val, UInt64.toNat_toBitVec]
    omega
  have afterC : slot_ir_eval.Transcript.challenge_fp2 step (nativeTr t1) hash =
      ok (c, nativeTr cRun.2) := by
    simpa only [modelTr_nativeTr, c, cRun, t1, slotC] using challenge_refines step hash H agrees (nativeTr t1) firstRoom
  have cm : toWord c = cRun.1 := toWord_fromWord _
  have nativeZero : field.Fp2.is_zero c = ok cRun.1.isZero := by rw [is_zero_run, cm]
  have firstCanonical : (toWord c).Canon := by rw [cm]; exact wordCanon H t1
  have firstPhase : (modelResult (.Err .ZeroC), modelTr (nativeTr cRun.2)) = (.error .cZero, cRun.2) := by
    simp [modelResult, modelSlotRefusal]
  change (∃ result, slot_ir_eval.verify step hash t d prior p = ok result ∧
    (modelResult result.1, modelTr result.2) = slotVerifyW H dW (values prior) pW before)
  unfold slot_ir_eval.verify
  simp only [lift, bind_ok, afterSlot]
  have squeezeEq : slot_ir_eval.Transcript.challenge_fp2 step (nativeTr (slotT1 H (modelSlot d) (modelTr t))) hash =
      ok (c, nativeTr cRun.2) := afterC
  simp only [squeezeEq, bind_ok]
  conv =>
    enter [1, result, 1, 1]
    whnf
    rw [nativeZero, itree_bind_ok]
  by_cases zero : cRun.1.isZero = true
  · refine ⟨(.Err .ZeroC, nativeTr cRun.2), ?_, ?_⟩
    · simp only [zero, ↓reduceIte]
    · rw [firstPhase]
      rw [slotVerifyW, ite_eq_left zero]
  · have nz : cRun.1.isZero = false := Bool.eq_false_of_not_eq_true zero
    have hNonzero : toWord c ≠ Fp2.zero := by rw [cm]; exact isZero_false nz
    rw [ite_eq_right zero]
    obtain ⟨privateCount, countRun, privateCountVal⟩ := private_count_refines d.tables.deref
    have countValue : privateCount.val = privCount dW.tabs := by
      simpa only [dW, modelSlot, alloc.vec.Vec.deref, Slice.from_val] using privateCountVal
    by_cases rightCount : pW.terms.length = privCount dW.tabs
    · have countEq : p.terminals.len = privateCount := by
        apply D102.FieldBridge.uscalar_eq_of_bv
        apply BitVec.eq_of_toNat_eq
        change p.terminals.len.val = privateCount.val
        rw [countValue, ← rightCount]
        simp [pW, modelProof, alloc.vec.Vec.len]
      have enough : privCount (d.tables.deref.val.map modelTable) ≤ p.terminals.deref.length := by
        simpa only [pW, dW, modelSlot, modelProof, List.length_map, alloc.vec.Vec.deref, Slice.from_val,
          Slice.length, alloc.vec.Vec.length] using rightCount.ge
      have cap : 32 + 8 + 7 + 8 + 16 * p.terminals.deref.length ≤ Usize.max := by
        have h := geometry.terminals
        have ht : p.terminals.deref.length = pW.terms.length := by simp [pW, modelProof, alloc.vec.Vec.deref, Slice.length]
        rwa [ht, rightCount]
      let t3 := slotT3 H dW pW before
      let claimed := claimedW pW.scalar dW.hosted (values prior)
      have scalarRun : slot_ir_eval.Transcript.absorb_fp2 step (nativeTr cRun.2) hash scalarTag
          (Array.make 1#usize [p.scalar]).to_slice = ok (nativeTr t3) := by
        simpa only [modelTr_nativeTr, cRun, slotT3, t3, pW, modelProof] using
          scalar_absorb step hash H agrees (nativeTr cRun.2) p.scalar
      simp only [scalarTag] at scalarRun
      have claimRun : slot_ir_eval.claimed_sum p.scalar d.hosted.deref prior = ok (fromWord claimed) := by
        simpa only [claimed, dW, pW, modelSlot, modelProof, alloc.vec.Vec.deref, Slice.from_val] using
          claimed_sum_refines p.scalar d.hosted.deref prior (by
            simpa only [alloc.vec.Vec.deref, Slice.from_val] using geometry.hosted)
      obtain ⟨roundTotal, totalRun, totalVal⟩ := spec_success (Usize.add_spec geometry.roundTotal)
      have counter3 : (nativeTr t3).counter.val = t.counter.val + 1 := by
        change (nativeTr cRun.2).counter.val = _
        rw [show cRun = t1.challengeFp2 H from rfl, squeezeCounter H t1 (by omega), firstCounter]
      have nextRoom : (nativeTr t3).counter.val + roundTotal.val ≤ U64.max := by omega
      obtain ⟨⟨sumResult, t4⟩, runSum, sumModel⟩ := sumcheck_refines step hash H agrees d.degree roundTotal
        geometry.rounds (nativeTr t3) (fromWord claimed) p.rounds.deref nextRoom
      have sumEq : modelScResult (sumResult, t4) =
          scVerify H claimed dW.degree (dW.n + dW.ext) pW.rounds (slotT3 H dW pW before) := by
        simpa only [toWord_fromWord, modelTr_nativeTr, totalVal, modelRounds, modelSlot, modelProof,
          dW, pW, t3, alloc.vec.Vec.deref, Slice.from_val] using sumModel
      simp only [countRun, bind_ok, countEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        scalarRun, claimRun, totalRun, runSum]
      cases sumResult with
      | Err refusal =>
        refine ⟨(.Err (.Sumcheck refusal), t4), rfl, ?_⟩
        rw [slotVerifyW, ite_eq_right zero, ite_eq_right (not_not_intro rightCount)]
        rw [← sumEq]
        rfl
      | Ok pair =>
        obtain ⟨fin, rho⟩ := pair
        have accepted : (scVerify H claimed dW.degree (dW.n + dW.ext) pW.rounds (slotT3 H dW pW before)).1 =
            .ok (toWord fin, rho.val.map toWord) := (congrArg Prod.fst sumEq).symm
        have rhoSize := ZK60.Exec.SlotStep.scVerify_challenge_count H dW.degree (dW.n + dW.ext)
          geometry.rounds.positive claimed pW.rounds (slotT3 H dW pW before) (toWord fin) (rho.val.map toWord) accepted
        have points : d.main_rounds.val ≤ rho.deref.length := by
          simp only [List.length_map, dW, modelSlot] at rhoSize
          simp only [alloc.vec.Vec.deref, Slice.from_val, Slice.length]
          omega
        obtain ⟨v, runVals, valsEq⟩ := terminal_values_refines d.tables.deref p.terminals.deref rho.deref
          d.main_rounds points (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using geometry.tableGeometry) enough
        have valsEq' : valsGo (selW ((rho.val.map toWord).drop dW.n)) ((rho.val.map toWord).take dW.n)
            pW.terms 0 dW.tabs = some (v.val.map toWord) := by
          simpa only [values, pW, modelProof, dW, modelSlot, alloc.vec.Vec.deref, Slice.from_val] using valsEq
        have tableShape : ∀ table ∈ dW.tabs, tableFits dW.n table := by
          change ∀ table ∈ d.tables.val.map modelTable, tableFits d.main_rounds.val table
          intro table mem
          obtain ⟨raw, hr, rfl⟩ := List.mem_map.mp mem
          exact geometry.tableGeometry raw hr
        obtain ⟨modelVals, gotVals, modelLen⟩ := ZK60.Exec.SlotStep.slotTerminalValues H dW (values prior) pW before
          (toWord fin) (rho.val.map toWord) geometry.rounds.positive
          tableShape rightCount accepted
        have lengths : v.deref.length = d.tables.length := by
          have same := Option.some.inj (valsEq'.symm.trans gotVals)
          have sameLength := congrArg List.length same
          simp only [List.length_map] at sameLength
          simpa only [alloc.vec.Vec.deref, Slice.from_val, Slice.length, alloc.vec.Vec.length,
            dW, modelSlot, List.length_map] using sameLength.trans modelLen
        have goodGraph : WellFormed d.ir v.deref.length := by rw [lengths]; exact geometry.graph
        obtain ⟨polynomial, runPoly, polyEq⟩ := eval_refines d.ir v.deref goodGraph
        let g := fromWord (gValW (toWord fin) (toWord polynomial) (toWord c))
        have extRefines := degenerate_refines rho.deref d.main_rounds points
        let rejected := degenerate ((rho.val.map toWord).drop dW.n)
        have extRun : slot_ir_eval.degenerate rho.deref d.main_rounds = ok rejected := by
          simpa only [rejected, values, dW, modelSlot, alloc.vec.Vec.deref, Slice.from_val] using extRefines
        conv =>
          enter [1, result, 1, 1]
          whnf
          simp only [runVals, runPoly, itree_bind_ok, bind_ok, sub_run, inv_run c firstCanonical hNonzero, mul_run,
            toWord_fromWord, extRun]
        by_cases rejectedCase : rejected = true
        · refine ⟨(.Err .DegenerateExtension, t4), ?_, ?_⟩
          · rw [ite_eq_left rejectedCase]
          · rw [slotVerifyW, ite_eq_right zero, ite_eq_right (not_not_intro rightCount), ← sumEq]
            simp only [modelScResult, valsEq']
            rw [ite_eq_left rejectedCase]
            rfl
        · let out := nativeTr ((modelTr t4).absorbFp2 H pbTerm (values p.terminals.deref))
          have terminalRun := terminal_absorb step hash H agrees t4 p.terminals.deref cap
          simp only [termTag] at terminalRun
          let verified : Verified := ⟨c, fromWord claimed, fin, rho, v, polynomial, g⟩
          refine ⟨(.Ok verified, out), ?_, ?_⟩
          · rw [ite_eq_right rejectedCase]
            simp only [terminalRun, bind_ok, out, verified, g, gValW]
          · rw [slotVerifyW, ite_eq_right zero, ite_eq_right (not_not_intro rightCount), ← sumEq]
            simp only [modelScResult, valsEq']
            rw [ite_eq_right rejectedCase]
            simp only [modelResult, modelOut, verified, out, modelTr_nativeTr, toWord_fromWord, cm, g]
            rw [polyEq]
            simp only [dW, pW, modelSlot, modelProof, values, alloc.vec.Vec.deref, Slice.from_val]
            rfl
    · have wrong : p.terminals.len ≠ privateCount := by
        intro eq
        apply rightCount
        rw [← countValue, ← eq]
        simp [pW, modelProof, alloc.vec.Vec.len]
      refine ⟨(.Err .TerminalCount, nativeTr cRun.2), ?_, ?_⟩
      · simp only [countRun, bind_ok, bne_iff_ne.mpr wrong, ↓reduceIte]
      · rw [slotVerifyW, ite_eq_right zero, ite_eq_left rightCount]
        simp only [modelResult, modelSlotRefusal, modelTr_nativeTr]
        rfl

end SlotVerify

#print axioms SlotVerify.verify_refines
