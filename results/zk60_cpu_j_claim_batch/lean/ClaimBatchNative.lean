import ClaimBatchPath
import WeightedClaims

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6144

namespace ClaimBind

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (BlockSrc WTerm claimBatch claimTerms WTerm.ok guard_some_iff)
open SlotIrEval (toWord)
open alloc.vec (Vec)

theorem weighted_point_sizes (claim : batch_claims.SourceClaim)
    (lengths : ∀ t ∈ claim.terms.val, ∀ pts, t.point = some pts → pts.length = t.log.val)
    (base : Nat) (weight : Fp2) :
    (claimTerms base weight (evaluateClaim claim).1).all WTerm.ok = true := by
  unfold claimTerms
  rw [List.all_eq_true]
  intro t member
  obtain ⟨model, modelMem, rfl⟩ := List.mem_map.mp member
  obtain ⟨raw, rawMem, rfl⟩ := List.mem_map.mp modelMem
  cases chosen : raw.point with
  | none => simp [sourceTerm, WTerm.ok, chosen]
  | some pts => simpa [sourceTerm, WTerm.ok, chosen] using lengths raw rawMem pts chosen

private theorem native_audited_batch (a h : Slice batch_claims.SourceClaim) (aDraws hDraws : Slice field.Fp2)
    (allowZero : Bool) (placed : InstalledClaimInputs a h)
    (aDrawCount : a.length = aDraws.length) (hDrawCount : h.length = hDraws.length)
    (aAudit : auditSpecification shieldALayout false a.val = .Ok ())
    (hAudit : auditSpecification shieldHLayout true h.val = .Ok ()) :
    ∃ r, batch_claims.from_weighted shieldALayout shieldHLayout a h aDraws hDraws allowZero = ok r ∧
      (∀ final, r = .Ok final → batchShape final = (128#usize, 1048576#usize, 7#usize, allowZero)) ∧
      batchObservation r =
        (claimBatch 7 1048576 allowZero [(0, a.val.map evaluateClaim), (36, h.val.map evaluateClaim)]
          (aDraws.val.map toWord ++ hDraws.val.map toWord)).map
          (fun (target, terms) => (target, terms.map weightedTermValue)) := by
  let aPub := publications 0 (a.val.map evaluateClaim) (aDraws.val.map toWord)
  let hPub := publications 36 (h.val.map evaluateClaim) (hDraws.val.map toWord)
  have bothArity : ((aPub ++ hPub).flatMap weightedTerms).all WTerm.ok = true := by
    rw [List.all_eq_true]
    intro term inTerms
    obtain ⟨p, source, member⟩ := List.mem_flatMap.mp inTerms
    have fromClaim : ∃ raw ∈ a.val ++ h.val, p.1.2 = evaluateClaim raw := by
      rcases List.mem_append.mp source with fromA | fromH
      · obtain ⟨_, sourceClaim, congr⟩ := List.mem_map.mp (List.of_mem_zip fromA).1
        obtain ⟨raw, inA, found⟩ := List.mem_map.mp sourceClaim
        exact ⟨raw, List.mem_append_left _ inA, (congrArg Prod.snd congr).symm.trans found.symm⟩
      · obtain ⟨_, sourceClaim, congr⟩ := List.mem_map.mp (List.of_mem_zip fromH).1
        obtain ⟨raw, inH, found⟩ := List.mem_map.mp sourceClaim
        exact ⟨raw, List.mem_append_right _ inH, (congrArg Prod.snd congr).symm.trans found.symm⟩
    obtain ⟨claim, attached, value⟩ := fromClaim
    have good := weighted_point_sizes claim (placed.pointSize claim attached) p.1.1 p.2
    rw [List.all_eq_true] at good
    apply good term
    simpa only [weightedTerms, value] using member
  rw [claim_batch_publications 7 1048576 36 allowZero _ _ _ _
    (by simpa only [List.length_map] using aDrawCount) (by simpa only [List.length_map] using hDrawCount)]
  have nativeAuditA : batch_claims.audit_claims shieldALayout a false = ok (.Ok ()) := by
    rw [native_audit_exact, aAudit]
  have nativeAuditH : batch_claims.audit_claims shieldHLayout h true = ok (.Ok ()) := by
    rw [native_audit_exact, hAudit]
  rw [installed_batch_path a h aDraws hDraws allowZero placed nativeAuditA nativeAuditH]
  have aRoom : (emptyBatch allowZero).terms.length + (a.val.map (fun c => c.terms.length)).sum ≤ Usize.max := by
    have room := placed.bufferFits
    change 0 + (a.val.map (fun c => c.terms.length)).sum ≤ Usize.max
    omega
  obtain ⟨aResult, mid, nativeA, aShape, aLen, firstView⟩ :=
    native_weighted_claims shieldALayout 0#usize a aDraws (emptyBatch allowZero) aDrawCount
      (fun c hc => ⟨audit_success_layout aAudit c hc, placed.aFits c hc⟩) aRoom
  have firstView' : observedBatch aResult mid = groupValue (emptyBatch allowZero) aPub := firstView
  have pad : 1 + 2 * (7 : Nat) ≤ 1048576 := by decide
  have initialZero : toWord (emptyBatch allowZero).target = Fp2.zero := by
    change toWord field.Fp2.ZERO = Fp2.zero
    decide +kernel
  cases aResult with
  | Err why =>
    have invalid : aPub.all (publicationValid allowZero) = false := by
      cases flag : aPub.all (publicationValid allowZero)
      · rfl
      · simp [observedBatch, groupValue, emptyBatch, flag] at firstView'
    refine ⟨.Err why, ?_, by simp, ?_⟩
    · simp [nativeA, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · change none = (do
        guard (1 + 2 * 7 ≤ 1048576)
        guard ((aPub ++ hPub).all (publicationValid allowZero))
        guard (((aPub ++ hPub).flatMap weightedTerms).all WTerm.ok)
        some (((aPub ++ hPub).foldl addWeightedValue Fp2.zero), (aPub ++ hPub).flatMap weightedTerms)).map _
      simp [invalid, pad, List.all_append, Option.bind_eq_bind]
  | Ok success =>
    cases success
    have firstLen := aLen rfl
    have midAllowed : mid.allow_zero = allowZero := congrArg (fun p => p.2.2.2) aShape
    have hRoom : mid.terms.length + (h.val.map (fun c => c.terms.length)).sum ≤ Usize.max := by
      rw [firstLen]
      change 0 + (a.val.map (fun c => c.terms.length)).sum +
        (h.val.map (fun c => c.terms.length)).sum ≤ Usize.max
      simpa only [Nat.zero_add] using placed.bufferFits
    obtain ⟨hResult, ending, nativeH, hShape, _, finalView⟩ :=
      native_weighted_claims shieldHLayout shieldALayout.rows h hDraws mid hDrawCount
        (fun c hc => ⟨audit_success_layout hAudit c hc, placed.hFits c hc⟩) hRoom
    have finalView' : observedBatch hResult ending = groupValue mid hPub := finalView
    have passed : aPub.all (publicationValid allowZero) = true := by
      cases flag : aPub.all (publicationValid allowZero)
      · simp [observedBatch, groupValue, emptyBatch, flag] at firstView'
      · rfl
    have midTarget : toWord mid.target = aPub.foldl addWeightedValue Fp2.zero := by
      simpa [observedBatch, groupValue, emptyBatch, initialZero, passed] using congrArg (Option.map Prod.fst) firstView'
    have midTerms : mid.terms.val.map nativeTermValue = aPub.flatMap publicationTerms := by
      simpa [observedBatch, groupValue, emptyBatch, passed] using congrArg (Option.map Prod.snd) firstView'
    cases hResult with
    | Err why =>
      have invalid : hPub.all (publicationValid allowZero) = false := by
        cases flag : hPub.all (publicationValid allowZero)
        · rfl
        · simp [observedBatch, groupValue, midAllowed, flag] at finalView'
      refine ⟨.Err why, ?_, by simp, ?_⟩
      · simp [nativeA, nativeH, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · change none = (do
          guard (1 + 2 * 7 ≤ 1048576)
          guard ((aPub ++ hPub).all (publicationValid allowZero))
          guard (((aPub ++ hPub).flatMap weightedTerms).all WTerm.ok)
          some (((aPub ++ hPub).foldl addWeightedValue Fp2.zero), (aPub ++ hPub).flatMap weightedTerms)).map _
        simp [invalid, pad, List.all_append, Option.bind_eq_bind]
    | Ok success =>
      cases success
      have allowed : hPub.all (publicationValid allowZero) = true := by
        cases flag : hPub.all (publicationValid allowZero)
        · simp [observedBatch, groupValue, midAllowed, flag] at finalView'
        · rfl
      refine ⟨.Ok ending, ?_, fun final eq => ?_, ?_⟩
      · simp [nativeA, nativeH, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · cases eq
        exact hShape.trans aShape
      · change observedBatch (.Ok ()) ending = (do
          guard (1 + 2 * 7 ≤ 1048576)
          guard ((aPub ++ hPub).all (publicationValid allowZero))
          guard (((aPub ++ hPub).flatMap weightedTerms).all WTerm.ok)
          some (((aPub ++ hPub).foldl addWeightedValue Fp2.zero), (aPub ++ hPub).flatMap weightedTerms)).map _
        simp only [bothArity, List.all_append, allowed, passed, Bool.and_self, pad, guard,
          ite_true, Option.bind_eq_bind]
        change observedBatch (.Ok ()) ending = some ((aPub ++ hPub).foldl addWeightedValue Fp2.zero,
          ((aPub ++ hPub).flatMap weightedTerms).map weightedTermValue)
        rw [List.map_flatMap]
        change observedBatch (.Ok ()) ending = some ((aPub ++ hPub).foldl addWeightedValue Fp2.zero,
          (aPub ++ hPub).flatMap publicationTerms)
        simpa only [groupValue, midAllowed, allowed, ite_eq_left, midTarget, midTerms,
          List.foldl_append, List.flatMap_append] using finalView'

theorem native_installed_batch (a h : Slice batch_claims.SourceClaim) (aDraws hDraws : Slice field.Fp2)
    (allowZero : Bool) (placed : InstalledClaimInputs a h)
    (aDrawCount : a.length = aDraws.length) (hDrawCount : h.length = hDraws.length) :
    ∃ r, batch_claims.from_weighted shieldALayout shieldHLayout a h aDraws hDraws allowZero = ok r ∧
      (∀ final, r = .Ok final → batchShape final = (128#usize, 1048576#usize, 7#usize, allowZero)) ∧
      batchObservation r = modelBatch a h allowZero (aDraws.val.map toWord ++ hDraws.val.map toWord) := by
  obtain ⟨aExists, hExists⟩ := no_empty_batch a h placed
  have aRaw := native_audit_exact shieldALayout a false
  have hRaw := native_audit_exact shieldHLayout h true
  cases aAudit : auditSpecification shieldALayout false a.val with
  | Err reason =>
    rw [aAudit] at aRaw
    refine ⟨.Err reason, ?_, by simp, ?_⟩
    · simp [batch_claims.from_weighted, aExists, hExists, aRaw, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [batchObservation, modelBatch, preparedSource, auditPass, aAudit, guard, Option.bind_eq_bind]
  | Ok v =>
    cases v
    rw [aAudit] at aRaw
    cases hAudit : auditSpecification shieldHLayout true h.val with
    | Err reason =>
      rw [hAudit] at hRaw
      refine ⟨.Err reason, ?_, by simp, ?_⟩
      · simp [batch_claims.from_weighted, aExists, hExists, aRaw, hRaw,
          core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · simp [batchObservation, modelBatch, preparedSource, auditPass, aAudit, hAudit, guard, Option.bind_eq_bind]
    | Ok v =>
      cases v
      obtain ⟨r, ran, shape, view⟩ := native_audited_batch a h aDraws hDraws allowZero placed
        aDrawCount hDrawCount aAudit hAudit
      refine ⟨r, ran, shape, ?_⟩
      simpa [modelBatch, preparedSource, auditPass, aAudit, hAudit, guard, aExists, hExists,
        Option.bind_eq_bind] using view
end ClaimBind

#print axioms ClaimBind.native_installed_batch
