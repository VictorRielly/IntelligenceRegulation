import SourceSymbolicPartBounds
import SourceBatInputs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimsRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkBalJ

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Fp2 Tr MTag)
open ZK60.Exec.Block
open ZK60.J (Lane TermClaim)
open ZK60.J.Blk (jSlotsLoop jSlotsLoop_sim splitLast balanceOk)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.J.Run (jPk jPk_hdefA jPk_hdefH jNoLeg_define)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (jPkR lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar (jPkR_cov2 jPkR_defineV1)
open ZK60.Lib.SegmentRun.JHonest.ClaimsRJ (jPkR_logupJ)
open ZK60.Lib.SegmentRun.JHonest.BlkBalJ (splitLast_snoc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open SlotVerify.Accumulate (modelClaim)

section Installed

variable (tag : MTag) (ioIn ioOut : Nat) (opening : (HIn → Dig) → Cm → List ZClaim → Tr → Except String Unit)
  (publicData : ClassifyRunPublicP shieldS0) (block : Nat)

theorem installed_definition_part_bound : DefinedPartBound 4 (jPkR lrV2 tag ioIn ioOut opening publicData block) := by
  obtain ⟨layer, weights, parameters, _⟩ := jPkR_cov2 lrV2 tag ioIn ioOut opening publicData lrV2 block
  intro slot history draws definition ran
  rw [parameters, jNoLeg_define] at ran
  exact w16_defined_part_bound tag lrV2 ioIn ioOut opening layer weights slot history draws definition ran

private theorem installed_balance_part_count :
    (jPkR lrV2 tag ioIn ioOut opening publicData block).logupSumClaim.parts.length = 88 := by
  rw [jPkR_logupJ]
  decide +kernel

/-- The model slot census supplies the installed source preparation's raw-size reserve. -/
theorem installed_source_budget_from_slots (H : HIn → Dig) (b g a : Fp2) (t : Tr)
    (proofs : List SlotProof) (count : proofs.length = 23)
    (out : List SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (accepted : jSlotsLoop H (jPkR lrV2 tag ioIn ioOut opening publicData block) block b g a [] 0
      proofs {} [] t = .ok out)
    (rawA rawH : List accumulator.Claim)
    (aView : rawA.map modelClaim = out.2.1.claims.a)
    (hView : rawH.map modelClaim =
      out.2.1.claims.h ++ [(jPkR lrV2 tag ioIn ioOut opening publicData block).logupSumClaim])
    (arch : System.Platform.numBits = 64) :
    ∀ leading balance, splitLast rawH = some (leading, balance) →
      preparedTermBudget rawA leading balance ≤ Usize.max := by
  let P := jPkR lrV2 tag ioIn ioOut opening publicData block
  let P1 := jPk tag ioIn ioOut opening publicData block
  have definitions : P.define = P1.define := jPkR_defineV1 lrV2 tag ioIn ioOut opening publicData block
  have limits := slot_loop_parts_bounded H P block b g a 4
    (installed_definition_part_bound tag ioIn ioOut opening publicData block)
    proofs [] 0 {} [] t out accepted (⟨by simp, by simp⟩ : ClaimPartBound 4 ({} : Acc).claims)
  obtain ⟨records, finalAcc, boundary, ending⟩ := out
  obtain ⟨shadow, loopRun, _, sameA, sameH⟩ :=
    jSlotsLoop_sim H P block b g a proofs [] 0 {} {} [] t records finalAcc boundary ending accepted rfl rfl rfl
  have tableCountA : ∀ slot hist dr definition, P.define slot hist dr = .ok definition →
      cmCount .a definition.tabs = ZK60.Exec.Link.aCntW16Shield.getD slot 0 := by
    intro slot hist dr definition computed
    rw [definitions] at computed
    exact jPk_hdefA tag ioIn ioOut opening publicData block slot hist dr definition computed
  have tableCountH : ∀ slot hist dr definition, P.define slot hist dr = .ok definition →
      cmCount .h definition.tabs = ZK60.Exec.Link.hCntW16Shield.getD slot 0 := by
    intro slot hist dr definition computed
    rw [definitions] at computed
    exact jPk_hdefH tag ioIn ioOut opening publicData block slot hist dr definition computed
  have countedA := slotsLoop_claims H P b g a .a (fun s => ZK60.Exec.Link.aCntW16Shield.getD s 0)
    tableCountA proofs [] 0 {} t records shadow ending loopRun
  have countedH := slotsLoop_claims H P b g a .h (fun s => ZK60.Exec.Link.hCntW16Shield.getD s 0)
    tableCountH proofs [] 0 {} t records shadow ending loopRun
  rw [count] at countedA countedH
  have aLength : finalAcc.claims.a.length = 111 := by
    rw [sameA]
    exact countedA
  have hLength : finalAcc.claims.h.length = 44 := by
    rw [sameH]
    exact countedH
  intro leading balance split
  have mappedSplit : splitLast (rawH.map modelClaim) = some (leading.map modelClaim, modelClaim balance) := by
    cases last : rawH.getLast? with
    | none => simp [splitLast, last] at split
    | some found =>
      have parts : rawH.dropLast = leading ∧ found = balance := by simpa [splitLast, last] using split
      simp only [splitLast, List.getLast?_map, last, Option.map_some, ← List.map_dropLast, parts.1, parts.2]
  rw [hView, splitLast_snoc, Option.some.injEq, Prod.mk.injEq] at mappedSplit
  have leftRight : leading.map modelClaim = finalAcc.claims.h ∧
      modelClaim balance = P.logupSumClaim :=
    ⟨mappedSplit.1.symm, mappedSplit.2.symm⟩
  have rawCountA : rawA.length = 111 := by simpa using (congrArg List.length aView).trans aLength
  have rawCountH : leading.length = 44 := by simpa using (congrArg List.length leftRight.1).trans hLength
  apply prepared_budget_of_parts_64 rawA leading balance arch (by omega) (by omega)
  · intro claim member
    have inModel : modelClaim claim ∈ rawA.map modelClaim := List.mem_map.mpr ⟨claim, member, rfl⟩
    rw [aView] at inModel
    have safe := limits.1 (modelClaim claim) inModel
    simpa [modelClaim] using safe
  · intro claim member
    have inModel : modelClaim claim ∈ leading.map modelClaim := List.mem_map.mpr ⟨claim, member, rfl⟩
    rw [leftRight.1] at inModel
    have safe := limits.2 (modelClaim claim) inModel
    simpa [modelClaim] using safe
  · have size := (congrArg (fun claim : ZClaim => claim.parts.length) leftRight.2).trans
      (installed_balance_part_count tag ioIn ioOut opening publicData block)
    have actual : balance.parts.val.length = 88 := by simpa [modelClaim] using size
    exact Nat.le_of_eq actual

/-- The installed slot loop supplies the source theorem's reserve on the 64-bit verifier. -/
theorem native_source_from_installed_slots (H : HIn → Dig) (b g a : Fp2) (t : Tr)
    (proofs : List SlotProof) (count : proofs.length = 23)
    (out : List SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (accepted : jSlotsLoop H (jPkR lrV2 tag ioIn ioOut opening publicData block) block b g a [] 0
      proofs {} [] t = .ok out)
    (rawA rawH : Slice accumulator.Claim)
    (aView : rawA.val.map modelClaim = out.2.1.claims.a)
    (hView : rawH.val.map modelClaim =
      out.2.1.claims.h ++ [(jPkR lrV2 tag ioIn ioOut opening publicData block).logupSumClaim])
    (arch : System.Platform.numBits = 64) :
    (do let result ← source_prepare.prepare_installed rawA rawH
        ok (observeInstalledSource result)) =
      ok (do
        let balance := (jPkR lrV2 tag ioIn ioOut opening publicData block).logupSumClaim
        guard (balanceOk balance)
        mapShieldClaims out.2.1.claims.a out.2.1.claims.h balance) := by
  have budget := installed_source_budget_from_slots tag ioIn ioOut opening publicData block H b g a t
    proofs count out accepted rawA.val rawH.val aView hView arch
  rw [native_installed_source_refines rawA rawH budget, installedTowerSource, aView, hView]
  simp [splitLast_snoc, Option.bind_eq_bind]

end Installed

end ClaimSource

#print axioms ClaimSource.installed_source_budget_from_slots

#print axioms ClaimSource.native_source_from_installed_slots
