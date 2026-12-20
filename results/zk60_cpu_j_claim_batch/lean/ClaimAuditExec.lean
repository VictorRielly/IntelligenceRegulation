import ClaimCollect
import SlotVerifyField

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace ClaimBind

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open SlotIrEval (toWord)
open alloc.vec (Vec)

def layoutMatches (a b : batch_claims.ClaimLayout) : Bool :=
  decide (a.width_log = b.width_log) && decide (a.message_words = b.message_words) &&
    decide (a.eval_sites = b.eval_sites) && decide (a.rows = b.rows) && decide (a.capacity_words = b.capacity_words)

theorem layout_matches_eq (a b : batch_claims.ClaimLayout) : layoutMatches a b = true ↔ a = b := by
  cases a
  cases b
  simp [layoutMatches, and_assoc]

theorem native_layout_check (a b : batch_claims.ClaimLayout) :
    core.cmp.PartialEq.ne.trait_default batch_claims.ClaimLayout.Insts.CoreCmpPartialEqClaimLayout a b =
      ok (!layoutMatches a b) := by
  by_cases width : a.width_log = b.width_log <;>
    by_cases message : a.message_words = b.message_words <;>
    by_cases sites : a.eval_sites = b.eval_sites <;>
    by_cases rows : a.rows = b.rows <;>
    simp [layoutMatches, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      batch_claims.ClaimLayout.Insts.CoreCmpPartialEqClaimLayout.eq, width, message, sites, rows, bind_tc_ok]

private theorem wordZero : toWord field.Fp2.ZERO = Fp2.zero := by
  rw [field.Fp2.ZERO, field.Fp.ZERO]
  rfl

abbrev AuditResult := core.result.Result Unit batch_claims.ClaimRefusal

def auditSuffix (layout : batch_claims.ClaimLayout) (hasBalance : Bool) :
    Nat → List Nat → List batch_claims.SourceClaim → AuditResult
  | _, _, [] => .Ok ()
  | i, seen, claim :: tail =>
    if !layoutMatches claim.layout layout then .Err .Geometry else
    match claim.kind with
    | .UnmaskedEval => .Err .ClaimSchedule
    | .Site site =>
      if i < layout.eval_sites.val ∧ site.val < layout.eval_sites.val ∧ site.val ∉ seen then
        auditSuffix layout hasBalance (i + 1) (site.val :: seen) tail
      else .Err .ClaimSchedule
    | .Sum =>
      if hasBalance = true ∧ i = layout.eval_sites.val ∧ toWord claim.value = Fp2.zero then
        auditSuffix layout hasBalance (i + 1) seen tail
      else .Err .ClaimSchedule

def auditSpecification (layout : batch_claims.ClaimLayout) (hasBalance : Bool)
    (claims : List batch_claims.SourceClaim) : AuditResult :=
  if claims.length = layout.eval_sites.val + (if hasBalance then 1 else 0) then
    auditSuffix layout hasBalance 0 [] claims
  else .Err .ClaimSchedule

def auditPass (r : AuditResult) : Bool :=
  match r with
  | .Ok _ => true
  | .Err _ => false

theorem audit_pass_of_ok (r : AuditResult) : auditPass r = true ↔ r = .Ok () := by
  cases r with
  | Ok v => cases v; simp [auditPass]
  | Err err => simp [auditPass]

private theorem auditor_length_check (claims : Slice batch_claims.SourceClaim) (count : Usize) (balance : Bool) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize)
      (some claims.len) (Usize.checked_add count (core.convert.num.FromUsizeBool.from balance)) =
      ok (decide (claims.length ≠ count.val + (if balance then 1 else 0))) := by
  let addend := core.convert.num.FromUsizeBool.from balance
  have actual : addend.val = (if balance then 1 else 0) := by cases balance <;> rfl
  rw [← actual]
  have spec := Usize.checked_add_bv_spec count addend
  cases sum : Usize.checked_add count addend with
  | none =>
    rw [sum] at spec
    change Usize.max < count.val + addend.val at spec
    have overflow : claims.length ≠ count.val + addend.val := by
      have fit : claims.length ≤ Usize.max := claims.length_ineq
      omega
    simp [addend, overflow, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some result =>
    rw [sum] at spec
    have equal : claims.len = result ↔ claims.length = count.val + addend.val := by
      constructor
      · intro h
        simpa only [Slice.len_val, spec.2.1] using congrArg UScalar.val h
      · intro h
        apply UScalar.eq_of_val_eq
        simpa only [Slice.len_val, spec.2.1] using h
    change _ = _
    simp [addend, equal, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]

theorem native_audit_exact (layout : batch_claims.ClaimLayout) (claims : Slice batch_claims.SourceClaim)
    (hasBalance : Bool) :
    batch_claims.audit_claims layout claims hasBalance = ok (auditSpecification layout hasBalance claims.val) := by
  let flagsCorrect (flags : Vec Bool) (seen : List Nat) :=
    ∀ s < layout.eval_sites.val, flags.val[s]? = some (decide (s ∈ seen))
  have run (left : Nat) : ∀ (i : Usize) (flags : Vec Bool) (seen : List Nat),
      i.val + left = claims.length → flags.length = layout.eval_sites.val → flagsCorrect flags seen →
      batch_claims.audit_claims_loop layout.width_log layout.message_words layout.eval_sites
        layout.rows layout.capacity_words claims hasBalance flags i =
        ok (auditSuffix layout hasBalance i.val seen (claims.val.drop i.val)) := by
    induction left with
    | zero =>
      intro i flags seen done _ _
      have last : i.val = claims.val.length := done
      have stop : ¬i < claims.len := by change ¬i.val < claims.val.length; omega
      unfold batch_claims.audit_claims_loop
      rw [loop]
      simp [batch_claims.audit_claims_loop.body, stop, last, auditSuffix]
    | succ left ih =>
      intro i flags seen remaining flagLen inv
      have live : i.val < claims.length := by omega
      have active : i < claims.len := live
      obtain ⟨claim, read, place⟩ := SlotVerify.spec_success (Slice.index_usize_spec claims i live)
      have tail := List.drop_eq_getElem_cons live
      rw [← place] at tail
      have auditCheck := native_layout_check claim.layout layout
      cases matched : layoutMatches claim.layout layout with
      | false =>
        have step : batch_claims.audit_claims_loop.body layout.width_log layout.message_words layout.eval_sites
            layout.rows layout.capacity_words claims hasBalance flags i = ok (done (.Err .Geometry)) := by
          simp [batch_claims.audit_claims_loop.body, active, read, auditCheck, matched]
        unfold batch_claims.audit_claims_loop
        rw [loop]
        simp only [step, bind_ok, tail, auditSuffix, matched, Bool.not_false, ↓reduceIte]
      | true =>
        obtain ⟨j, plusOne, jVal⟩ := SlotIrEval.next_index i claims.length live claims.length_ineq
        cases kind : claim.kind with
        | UnmaskedEval =>
          have step : batch_claims.audit_claims_loop.body layout.width_log layout.message_words layout.eval_sites
              layout.rows layout.capacity_words claims hasBalance flags i = ok (done (.Err .ClaimSchedule)) := by
            simp [batch_claims.audit_claims_loop.body, active, read, auditCheck, matched, kind]
          unfold batch_claims.audit_claims_loop
          rw [loop]
          simp only [step, bind_ok, tail, auditSuffix, matched, Bool.not_true, kind, Bool.false_eq_true, ↓reduceIte]
        | Site s =>
          by_cases ordinal : i.val < layout.eval_sites.val ∧ s.val < layout.eval_sites.val
          · have inside : s.val < flags.length := by simpa only [flagLen] using ordinal.2
            obtain ⟨flag, check, flagAt⟩ := SlotVerify.spec_success (Vec.index_usize_spec flags s inside)
            have visit : flag = decide (s.val ∈ seen) := by
              have h := (List.getElem?_eq_getElem inside).symm.trans (inv s.val ordinal.2)
              exact flagAt.trans (Option.some.inj h)
            by_cases used : s.val ∈ seen
            · have step : batch_claims.audit_claims_loop.body layout.width_log layout.message_words layout.eval_sites
                  layout.rows layout.capacity_words claims hasBalance flags i = ok (done (.Err .ClaimSchedule)) := by
                simp [batch_claims.audit_claims_loop.body, active, read, auditCheck, matched, kind, ordinal.1,
                  ordinal.2, check, visit, used]
              unfold batch_claims.audit_claims_loop
              rw [loop]
              simp [step, bind_ok, tail, auditSuffix, matched, kind, used]
            · obtain ⟨cell, updateRun, updateSpec⟩ :=
                SlotVerify.spec_success (Vec.index_mut_usize_spec flags s inside)
              let marked := cell.2 true
              have markedValue : marked.val = flags.val.set s.val true := by
                change (cell.2 true).val = _
                rw [updateSpec.2, Vec.set_val_eq]
              have markedLen : marked.length = layout.eval_sites.val := by
                change marked.val.length = _
                rw [markedValue, List.length_set]
                exact flagLen
              have nextInv : flagsCorrect marked (s.val :: seen) := by
                intro x below
                by_cases atSite : x = s.val
                · subst x
                  rw [markedValue, List.getElem?_set_self inside]
                  simp
                · rw [markedValue, List.getElem?_set_ne (Ne.symm atSite), inv x below]
                  simp [atSite]
              have rest := ih j marked (s.val :: seen) (by omega) markedLen nextInv
              have step : batch_claims.audit_claims_loop.body layout.width_log layout.message_words layout.eval_sites
                  layout.rows layout.capacity_words claims hasBalance flags i = ok (cont (marked, j)) := by
                simp [batch_claims.audit_claims_loop.body, active, read, auditCheck, matched, kind, ordinal.1,
                  ordinal.2, check, visit, used, updateRun, plusOne, marked]
                cases cell
                rfl
              unfold batch_claims.audit_claims_loop
              rw [loop]
              simp only [step, bind_ok]
              rw [tail]
              simp only [auditSuffix, matched, Bool.not_true, Bool.false_eq_true, ↓reduceIte, kind, ordinal.1,
                ordinal.2, used, not_false_eq_true, and_self]
              simpa only [batch_claims.audit_claims_loop, jVal] using rest
          · have step : batch_claims.audit_claims_loop.body layout.width_log layout.message_words layout.eval_sites
                layout.rows layout.capacity_words claims hasBalance flags i = ok (done (.Err .ClaimSchedule)) := by
              by_cases before : i.val < layout.eval_sites.val
              · have bad : ¬s.val < layout.eval_sites.val := fun h => ordinal ⟨before, h⟩
                simp [batch_claims.audit_claims_loop.body, active, read, auditCheck, matched, kind, before, bad]
              · simp [batch_claims.audit_claims_loop.body, active, read, auditCheck, matched, kind, before]
            unfold batch_claims.audit_claims_loop
            rw [loop]
            simp only [step, bind_ok, tail]
            have rejected : ¬ (i.val < layout.eval_sites.val ∧ s.val < layout.eval_sites.val ∧ s.val ∉ seen) :=
              fun x => ordinal ⟨x.1, x.2.1⟩
            simp only [auditSuffix, matched, Bool.not_true, Bool.false_eq_true, ↓reduceIte, kind, ite_eq_right rejected]
        | Sum =>
          by_cases balance : hasBalance = true ∧ i.val = layout.eval_sites.val ∧ toWord claim.value = Fp2.zero
          · have sameIndex : i = layout.eval_sites := UScalar.eq_of_val_eq balance.2.1
            have zero : field.Fp2.Insts.CoreCmpPartialEqFp2.eq claim.value field.Fp2.ZERO = ok true := by
              rw [SlotVerify.eq_run, wordZero]
              rw [decide_eq_true balance.2.2]
            have step : batch_claims.audit_claims_loop.body layout.width_log layout.message_words layout.eval_sites
                layout.rows layout.capacity_words claims hasBalance flags i = ok (cont (flags, j)) := by
              simp only [batch_claims.audit_claims_loop.body, active, ↓reduceIte, read, bind_ok, auditCheck,
                matched, Bool.not_true, Bool.false_eq_true, kind, balance.1, ite_eq_left sameIndex, zero, plusOne]
            have rest := ih j flags seen (by omega) flagLen inv
            unfold batch_claims.audit_claims_loop
            rw [loop]
            simp only [step, bind_ok, tail]
            simp only [auditSuffix, matched, Bool.not_true, Bool.false_eq_true, ↓reduceIte, kind, ite_eq_left balance]
            simpa only [batch_claims.audit_claims_loop, jVal] using rest
          · have step : batch_claims.audit_claims_loop.body layout.width_log layout.message_words layout.eval_sites
                layout.rows layout.capacity_words claims hasBalance flags i = ok (done (.Err .ClaimSchedule)) := by
              by_cases allowed : hasBalance = true
              · by_cases sameIndex : i = layout.eval_sites
                · have exactIndex : i.val = layout.eval_sites.val := congrArg UScalar.val sameIndex
                  have wrong : toWord claim.value ≠ Fp2.zero := fun h => balance ⟨allowed, exactIndex, h⟩
                  have zero : field.Fp2.Insts.CoreCmpPartialEqFp2.eq claim.value field.Fp2.ZERO = ok false := by
                    rw [SlotVerify.eq_run, wordZero]
                    simp [wrong]
                  simp only [batch_claims.audit_claims_loop.body, active, ↓reduceIte, read, bind_ok, auditCheck,
                    matched, Bool.not_true, Bool.false_eq_true, kind, allowed, ite_eq_left sameIndex, zero]
                · simp only [batch_claims.audit_claims_loop.body, active, ↓reduceIte, read, bind_ok, auditCheck,
                    matched, Bool.not_true, Bool.false_eq_true, kind, allowed, ite_eq_right sameIndex]
              · simp only [batch_claims.audit_claims_loop.body, active, ↓reduceIte, read, bind_ok, auditCheck,
                  matched, Bool.not_true, Bool.false_eq_true, kind, allowed]
            unfold batch_claims.audit_claims_loop
            rw [loop]
            simp only [step, bind_ok, tail, auditSuffix, matched, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, kind, ite_eq_right balance]
  have checked := auditor_length_check claims layout.eval_sites hasBalance
  unfold batch_claims.audit_claims auditSpecification
  simp only [lift, bind_ok, checked]
  by_cases count : claims.val.length = layout.eval_sites.val + (if hasBalance then 1 else 0)
  · have count' : claims.length = layout.eval_sites.val + (if hasBalance then 1 else 0) := count
    obtain ⟨flags, allocated, values, flagLen⟩ := SlotVerify.spec_success
      (alloc.vec.from_elem_global_spec core.clone.CloneBool false layout.eval_sites rfl)
    have startsClear : flagsCorrect flags [] := by
      intro s fit
      rw [values]
      simp [fit]
    have executed := run claims.length 0#usize flags [] (by simp) flagLen startsClear
    simpa [count, count', allocated, bind_ok] using executed
  · simp [count]

theorem audit_success_layout {layout : batch_claims.ClaimLayout} {hasBalance : Bool}
    {claims : List batch_claims.SourceClaim} (accepts : auditSpecification layout hasBalance claims = .Ok ()) :
    ∀ claim ∈ claims, claim.layout = layout := by
  have go (claims : List batch_claims.SourceClaim) (i : Nat) (seen : List Nat)
      (ok : auditSuffix layout hasBalance i seen claims = .Ok ()) :
      ∀ claim ∈ claims, claim.layout = layout := by
    induction claims generalizing i seen with
    | nil => simp
    | cons claim tail ih =>
      cases layoutPin : layoutMatches claim.layout layout with
      | false => simp [auditSuffix, layoutPin] at ok
      | true =>
        have exact := (layout_matches_eq claim.layout layout).mp layoutPin
        have tailOk : ∃ seen', auditSuffix layout hasBalance (i + 1) seen' tail = .Ok () := by
          cases role : claim.kind with
          | UnmaskedEval => simp [auditSuffix, layoutPin, role] at ok
          | Site s =>
            by_cases slot : i < layout.eval_sites.val ∧ s.val < layout.eval_sites.val ∧ s.val ∉ seen
            · exact ⟨s.val :: seen, by simpa [auditSuffix, layoutPin, role, slot] using ok⟩
            · simp [auditSuffix, layoutPin, role, slot] at ok
          | Sum =>
            by_cases balance : hasBalance = true ∧ i = layout.eval_sites.val ∧ toWord claim.value = Fp2.zero
            · exact ⟨seen, by simpa [auditSuffix, layoutPin, role, balance] using ok⟩
            · simp [auditSuffix, layoutPin, role, balance] at ok
        obtain ⟨seen', next⟩ := tailOk
        intro c hc
        rcases List.mem_cons.mp hc with rfl | member
        · exact exact
        · exact ih (i + 1) seen' next c member
  by_cases length : claims.length = layout.eval_sites.val + (if hasBalance then 1 else 0)
  · exact go claims 0 [] (by simpa only [auditSpecification, length, ↓reduceIte] using accepts)
  · simp [auditSpecification, length] at accepts

end ClaimBind

#print axioms ClaimBind.native_audit_exact
#print axioms ClaimBind.audit_success_layout
