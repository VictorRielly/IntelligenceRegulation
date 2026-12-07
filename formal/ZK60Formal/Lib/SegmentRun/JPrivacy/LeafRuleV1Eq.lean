/-
At the v1 leaf rule `lrV1`, every leaf-generic twin (`LeafRuleExec`, `LeafRuleProver`, `LeafRuleRun`) is the
original definition it restates.

Each twin `fooR` gets a lemma `fooR_eqV1 : fooR lrV1 = foo`, stated on the partial application over the rule only, so
that the closed left-hand side rewrites under binders. The lemmas are proved bottom-up, in dependency order: unfold
the twin, rewrite exactly the sub-twins that occur by their own `_eqV1` lemmas, and close by `rfl`, which then only
unfolds non-recursive definitions (the rule's field, matcher constants, structure updates `{ foo with field := twin }`).
The three self-recursive twins (`colsCheckR`, `mColsCheckR`, `writeGroupsR`) are proved by induction on their list
argument with equation lemmas; no step compares two different recursive functions by `rfl`.

The refusal-cover structure `LocalReadyR lr Θ P c` is a twin of `WireRun.LocalReady Θ P c` (its `cover` mentions
`planStepR lr P c`), so the run-level statements take the original readiness data and convert it
(`localReadyV1`, along an equation of plans). The two top-level equalities:
* `verifyReceiptHR_eqV1 : verifyReceiptHR lrV1 = WireVerifyH.verifyReceiptH` (and `verifyReceiptR_eqV1`);
* `receiptFromAdmissibleR_eqV1`: the v1 release from converted readiness data is `ShieldSample.receiptFromAdmissible`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ZK60.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq

open ZK60 ZK60.Exec
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun hiding nonVacuitySpec nonVacuity

/-! ## 1. The leaf, the column checks and the opening verifiers -/

/-- At v1 the leaf is the two-query leaf. -/
theorem colLeafR_eqV1 :
    colLeafR lrV1 = fun H tag col salt => saltLeaf H tag (colDigest H tag col) salt := rfl

theorem verifyColumnR_eqV1 : verifyColumnR lrV1 = verifyColumn := by
  delta verifyColumnR; rw [colLeafR_eqV1]; all_goals rfl

/-- The recursive PCS column check, by induction on the opened columns. -/
theorem colsCheckR_eqV1 : colsCheckR lrV1 = colsCheck := by
  funext H tag root rows rhos evAt cs
  induction cs with
  | nil =>
    funext ws
    have h1 : colsCheckR lrV1 H tag root rows rhos evAt [] ws = none := by cases ws <;> rfl
    have h2 : colsCheck H tag root rows rhos evAt [] ws = none := by cases ws <;> rfl
    rw [h1, h2]
  | cons c cs ih =>
    funext ws
    obtain ⟨j, col, salt, path⟩ := c
    cases ws with
    | nil =>
      have h1 : colsCheckR lrV1 H tag root rows rhos evAt ((j, col, salt, path) :: cs) [] = none := rfl
      have h2 : colsCheck H tag root rows rhos evAt ((j, col, salt, path) :: cs) [] = none := rfl
      rw [h1, h2]
    | cons wj ws =>
      rw [colsCheckR.eq_1, colsCheck.eq_1, ih, colLeafR_eqV1]
      all_goals rfl

theorem pcsVerifyR_eqV1 : pcsVerifyR lrV1 = pcsVerify := by
  delta pcsVerifyR; rw [colsCheckR_eqV1]; all_goals rfl

theorem w16r2OpenCheckR_eqV1 : w16r2OpenCheckR lrV1 = w16r2OpenCheck := by
  delta w16r2OpenCheckR; rw [pcsVerifyR_eqV1]; all_goals rfl

/-- The recursive mask column check, by induction on the opened columns. -/
theorem mColsCheckR_eqV1 : mColsCheckR lrV1 = mColsCheck := by
  funext H tag ω512 ω4096 root S ws q prox rs cs
  induction cs with
  | nil =>
    funext wjs
    have h1 : mColsCheckR lrV1 H tag ω512 ω4096 root S ws q prox rs [] wjs = none := by cases wjs <;> rfl
    have h2 : mColsCheck H tag ω512 ω4096 root S ws q prox rs [] wjs = none := by cases wjs <;> rfl
    rw [h1, h2]
  | cons c cs ih =>
    funext wjs
    obtain ⟨j, col, salt, path⟩ := c
    cases wjs with
    | nil =>
      have h1 : mColsCheckR lrV1 H tag ω512 ω4096 root S ws q prox rs ((j, col, salt, path) :: cs) [] = none := rfl
      have h2 : mColsCheck H tag ω512 ω4096 root S ws q prox rs ((j, col, salt, path) :: cs) [] = none := rfl
      rw [h1, h2]
    | cons wj wjs =>
      rw [mColsCheckR.eq_1, mColsCheck.eq_1, ih, colLeafR_eqV1]
      all_goals rfl

theorem maskVerifyR_eqV1 : maskVerifyR lrV1 = maskVerify := by
  delta maskVerifyR; rw [mColsCheckR_eqV1]; all_goals rfl

theorem w16r2MCheckR_eqV1 : w16r2MCheckR lrV1 = w16r2MCheck := by
  delta w16r2MCheckR; rw [maskVerifyR_eqV1]; all_goals rfl

theorem maskFieldR_eqV1 : maskFieldR lrV1 = maskField := by
  delta maskFieldR; rw [w16r2MCheckR_eqV1]; all_goals rfl

theorem pcsFieldR_eqV1 : pcsFieldR lrV1 = pcsField := by
  delta pcsFieldR; rw [w16r2OpenCheckR_eqV1]; all_goals rfl

theorem pcsAtR_eqV1 : pcsAtR lrV1 = StageV.pcsAt := by
  delta pcsAtR; rw [pcsVerifyR_eqV1]; all_goals rfl

/-! ## 2. Stage and block verifier parameters -/

theorem incVAtR_eqV1 : incVAtR lrV1 = StageV.incVAt := by
  delta incVAtR; rw [maskFieldR_eqV1, pcsAtR_eqV1]; all_goals rfl

theorem outcVAtR_eqV1 : outcVAtR lrV1 = StageV.outcVAt := by
  delta outcVAtR; rw [maskFieldR_eqV1, pcsAtR_eqV1]; all_goals rfl

theorem shdP_incVR_eqV1 : shdP_incVR lrV1 = ZK60.ProtocolClassify.shdP_incV := by
  delta shdP_incVR; rw [incVAtR_eqV1]; all_goals rfl

theorem shdP_outcVR_eqV1 : shdP_outcVR lrV1 = ZK60.ProtocolClassify.shdP_outcV := by
  delta shdP_outcVR; rw [outcVAtR_eqV1]; all_goals rfl

theorem covParamsW16R_eqV1 : covParamsW16R lrV1 = ZK60.Exec.Block.Join.W16U1.Cover.covParamsW16 := by
  delta covParamsW16R; rw [maskFieldR_eqV1, pcsFieldR_eqV1]; all_goals rfl

theorem shdU1_Pk0R_eqV1 : shdU1_Pk0R lrV1 = ZK60.ProtocolClassify.shdU1_Pk0 := by
  delta shdU1_Pk0R ZK60.ProtocolClassify.shdU1_Pk0; rw [covParamsW16R_eqV1]; all_goals rfl

theorem jPkR_eqV1 : jPkR lrV1 = ZK60.J.Run.jPk := by
  delta jPkR; rw [shdU1_Pk0R_eqV1]; all_goals rfl

/-! ## 3. The B6b tower verifiers and the block tower step -/

section Tower

open ZK60.B6b.TowerExec

theorem authenticateR_eqV1 : authenticateR lrV1 = authenticate := by
  delta authenticateR; rw [verifyColumnR_eqV1]; all_goals rfl

theorem laterColsR_eqV1 : laterColsR lrV1 = laterCols := by
  delta laterColsR; rw [authenticateR_eqV1]; all_goals rfl

theorem replayR_eqV1 : replayR lrV1 = ZK60.B6b.TowerExec.replay := by
  delta replayR; rw [laterColsR_eqV1]; all_goals rfl

theorem verifyBaseR_eqV1 : verifyBaseR lrV1 = verifyBase := by
  delta verifyBaseR; rw [authenticateR_eqV1]; all_goals rfl

theorem laterChainR_eqV1 : laterChainR lrV1 = laterChain := by
  delta laterChainR; rw [replayR_eqV1, verifyBaseR_eqV1]; all_goals rfl

theorem towerVerifyR_eqV1 : @towerVerifyR lrV1 = @ZK60.B6b.TowerExec.towerVerify := by
  delta towerVerifyR; rw [laterChainR_eqV1]; all_goals rfl

theorem jointVerifyR_eqV1 : jointVerifyR lrV1 = ZK60.B6b.TowerExec.jointVerify := by
  delta jointVerifyR; rw [laterChainR_eqV1]; all_goals rfl

theorem srcColsR_eqV1 : srcColsR lrV1 = srcCols := by
  delta srcColsR; rw [authenticateR_eqV1]; all_goals rfl

theorem firstJointR_eqV1 : firstJointR lrV1 = firstJoint := by
  delta firstJointR; rw [srcColsR_eqV1]; all_goals rfl

theorem jointVerifyXR_eqV1 : jointVerifyXR lrV1 = jointVerifyX := by
  delta jointVerifyXR; rw [jointVerifyR_eqV1, firstJointR_eqV1]; all_goals rfl

theorem oldColsR_eqV1 : oldColsR lrV1 = oldCols := by
  delta oldColsR; rw [authenticateR_eqV1]; all_goals rfl

theorem firstBlockReplayR_eqV1 : firstBlockReplayR lrV1 = firstBlockReplay := by
  delta firstBlockReplayR; rw [oldColsR_eqV1]; all_goals rfl

theorem firstBlockR_eqV1 : firstBlockR lrV1 = firstBlock := by
  delta firstBlockR; rw [firstBlockReplayR_eqV1]; all_goals rfl

theorem towerStepR_eqV1 : @towerStepR lrV1 = @ZK60.J.Blk.towerStep := by
  delta towerStepR; rw [towerVerifyR_eqV1]; all_goals rfl

theorem jBlockTowerR_eqV1 : @jBlockTowerR lrV1 = @ZK60.J.Run.jBlockTower := by
  delta jBlockTowerR; rw [laterChainR_eqV1]; all_goals rfl

end Tower

/-! ## 4. Honest openings and their backends -/

section HonestOpen

open ZK60.HonestOpen

theorem leafAtR_eqV1 : leafAtR lrV1 = leafAt := by
  delta leafAtR; rw [colLeafR_eqV1]; all_goals rfl

theorem rootOfR_eqV1 : rootOfR lrV1 = rootOf := by
  delta rootOfR; rw [leafAtR_eqV1]; all_goals rfl

theorem pathOfR_eqV1 : pathOfR lrV1 = ZK60.HonestOpen.pathOf := by
  delta pathOfR; rw [leafAtR_eqV1]; all_goals rfl

theorem pcsProveR_eqV1 : pcsProveR lrV1 = pcsProve := by
  delta pcsProveR; rw [pathOfR_eqV1]; all_goals rfl

theorem bOpenR_eqV1 : bOpenR lrV1 = bOpen := by
  delta bOpenR; rw [pcsProveR_eqV1]; all_goals rfl

theorem maskProveR_eqV1 : @maskProveR lrV1 = @maskProve := by
  delta maskProveR; rw [pathOfR_eqV1]; all_goals rfl

theorem bMaskR_eqV1 : @bMaskR lrV1 = @bMask := by
  delta bMaskR; rw [maskProveR_eqV1]; all_goals rfl

end HonestOpen

section Backends

open ZK60.Lib.SegmentRun.JHonest

theorem pcsFromR_eqV1 : pcsFromR lrV1 = OpeningBackends.pcsFrom := by
  delta pcsFromR; rw [rootOfR_eqV1, bOpenR_eqV1]; all_goals rfl

theorem maskRootOfR_eqV1 : maskRootOfR lrV1 = OpeningBackends.maskRootOf := by
  delta maskRootOfR; rw [rootOfR_eqV1]; all_goals rfl

theorem maskFromR_eqV1 : @maskFromR lrV1 = @OpeningBackends.maskFrom := by
  delta maskFromR; rw [maskRootOfR_eqV1, bMaskR_eqV1]; all_goals rfl

theorem endpointFromR_eqV1 : @endpointFromR lrV1 = @OpeningBackends.endpointFrom := by
  delta endpointFromR; rw [rootOfR_eqV1, maskRootOfR_eqV1, maskFromR_eqV1, pcsFromR_eqV1]; all_goals rfl

theorem tokenFromR_eqV1 : tokenFromR lrV1 = OpeningBackends.tokenFrom := by
  delta tokenFromR; rw [pcsFromR_eqV1]; all_goals rfl

end Backends

/-! ## 5. The retained-frontier reader and writer -/

section Frontier

open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open private payloadLeaf readInitialLevel nativeRoot from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem payloadLeafR_eqV1 : payloadLeafR lrV1 = payloadLeaf := by
  delta payloadLeafR; rfl

theorem readInitialLevelR_eqV1 : readInitialLevelR lrV1 = readInitialLevel := by
  delta readInitialLevelR; rw [payloadLeafR_eqV1]; all_goals rfl

theorem expandR_eqV1 : expandR lrV1 = JHonest.RetainedFrontier.expand := by
  delta expandR; rw [readInitialLevelR_eqV1]; all_goals rfl

theorem expandOutR_eqV1 : expandOutR lrV1 = JHonest.RetainedFrontier.expandOut := by
  delta expandOutR; rw [expandR_eqV1]; all_goals rfl

theorem nativeRootR_eqV1 : nativeRootR lrV1 = nativeRoot := by
  delta nativeRootR; rw [payloadLeafR_eqV1]; all_goals rfl

theorem packR_eqV1 : packR lrV1 = JHonest.RetainedFrontier.pack := by
  delta packR; rw [expandR_eqV1]; all_goals rfl

theorem packOutR_eqV1 : packOutR lrV1 = JHonest.RetainedFrontier.packOut := by
  delta packOutR; rw [nativeRootR_eqV1, packR_eqV1]; all_goals rfl

end Frontier

/-! ## 6. The tower commit and provers -/

section Commit

open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open private afterSwitch from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

theorem commitRowsWithR_eqV1 : commitRowsWithR lrV1 = ProverCommit.commitRowsWith := by
  delta commitRowsWithR; rw [colLeafR_eqV1]; all_goals rfl

theorem commitRowsR_eqV1 : commitRowsR lrV1 = ProverCommit.commitRows := by
  delta commitRowsR; rw [commitRowsWithR_eqV1]; all_goals rfl

theorem commitSourceR_eqV1 : commitSourceR lrV1 = commitSource := by
  delta commitSourceR; rw [commitRowsR_eqV1]; all_goals rfl

theorem commitJointSourceR_eqV1 : commitJointSourceR lrV1 = commitJointSource := by
  delta commitJointSourceR; rw [commitSourceR_eqV1]; all_goals rfl

theorem afterSwitchR_eqV1 : afterSwitchR lrV1 = afterSwitch := by
  delta afterSwitchR; rw [commitSourceR_eqV1]; all_goals rfl

theorem proveLaterR_eqV1 : proveLaterR lrV1 = proveLater := by
  delta proveLaterR; rw [afterSwitchR_eqV1, replayR_eqV1]; all_goals rfl

theorem proveBaseLineR_eqV1 : proveBaseLineR lrV1 = proveBaseLine := by
  delta proveBaseLineR; rw [commitSourceR_eqV1, verifyBaseR_eqV1]; all_goals rfl

theorem proveSuffixR_eqV1 : proveSuffixR lrV1 = proveSuffix := by
  delta proveSuffixR; rw [proveLaterR_eqV1, proveBaseLineR_eqV1]; all_goals rfl

theorem produceJointTowerR_eqV1 : produceJointTowerR lrV1 = produceJointTower := by
  delta produceJointTowerR
  rw [afterSwitchR_eqV1, firstJointR_eqV1, proveSuffixR_eqV1, jointVerifyXR_eqV1]; all_goals rfl

theorem firstEncodeR_eqV1 : firstEncodeR lrV1 = BlockFirstWire.encode := by
  delta firstEncodeR; rw [packR_eqV1]; all_goals rfl

theorem firstDecodeR_eqV1 : firstDecodeR lrV1 = BlockFirstWire.decode := by
  delta firstDecodeR; rw [expandR_eqV1]; all_goals rfl

theorem commitAR_eqV1 : commitAR lrV1 = ProverBlockTower.commitA := by
  delta commitAR; rw [commitSourceR_eqV1]; all_goals rfl

theorem commitHR_eqV1 : commitHR lrV1 = ProverBlockTower.commitH := by
  delta commitHR; rw [commitRowsWithR_eqV1]; all_goals rfl

theorem produceBlockTowerR_eqV1 : produceBlockTowerR lrV1 = ProverBlockTower.produceBlockTower := by
  delta produceBlockTowerR
  rw [commitSourceR_eqV1, firstBlockReplayR_eqV1, proveSuffixR_eqV1, firstEncodeR_eqV1, firstBlockR_eqV1,
    firstDecodeR_eqV1, towerVerifyR_eqV1]
  all_goals rfl

theorem blockVerifierR_eqV1 : blockVerifierR lrV1 = TowerBackend.blockVerifier := by
  delta blockVerifierR; rw [firstBlockR_eqV1, firstDecodeR_eqV1]; all_goals rfl

theorem jointCommitR_eqV1 : jointCommitR lrV1 = TowerBackend.jointCommit := by
  delta jointCommitR; rw [commitJointSourceR_eqV1]; all_goals rfl

theorem jointOpenR_eqV1 : jointOpenR lrV1 = TowerBackend.jointOpen := by
  delta jointOpenR; rw [produceJointTowerR_eqV1]; all_goals rfl

theorem blockOpenersR_eqV1 : blockOpenersR lrV1 = TowerBackend.blockOpeners := by
  delta blockOpenersR; rw [produceBlockTowerR_eqV1]; all_goals rfl

end Commit

/-! ## 7. Frame writers and readers -/

section Wire

open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InWire
open private groupPack writeGroups from ZK60Formal.Lib.SegmentRun.JHonest.InWire

theorem groupReadR_eqV1 : groupReadR lrV1 = InWire.groupRead := by
  delta groupReadR; rw [expandR_eqV1]; all_goals rfl

theorem decodeInstalledJInR_eqV1 : decodeInstalledJInR lrV1 = InWire.decodeInstalledJIn := by
  delta decodeInstalledJInR; rw [groupReadR_eqV1]; all_goals rfl

theorem decodeInstalledJInBytesR_eqV1 : decodeInstalledJInBytesR lrV1 = InWire.decodeInstalledJInBytes := by
  delta decodeInstalledJInBytesR; rw [decodeInstalledJInR_eqV1]; all_goals rfl

theorem groupPackR_eqV1 : groupPackR lrV1 = groupPack := by
  delta groupPackR; rw [colLeafR_eqV1, packR_eqV1]; all_goals rfl

/-- The recursive group writer, by induction on the group list. -/
theorem writeGroupsR_eqV1 : writeGroupsR lrV1 = writeGroups := by
  funext H tag g is
  induction is with
  | nil =>
    funext raw
    rw [writeGroupsR.eq_1, writeGroups.eq_1]
  | cons i rest ih =>
    funext raw
    rw [writeGroupsR.eq_2, writeGroups.eq_2, ih, groupPackR_eqV1]
    all_goals rfl

theorem encodeInstalledJInR_eqV1 : encodeInstalledJInR lrV1 = InWire.encodeInstalledJIn := by
  delta encodeInstalledJInR; rw [writeGroupsR_eqV1]; all_goals rfl

end Wire

section BlockWireEq

open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockWire
open private packMask from ZK60Formal.Lib.SegmentRun.JHonest.BlockWire

theorem packMaskR_eqV1 : packMaskR lrV1 = packMask := by
  delta packMaskR; rw [packR_eqV1]; all_goals rfl

theorem encodeInstalledJBlockR_eqV1 : encodeInstalledJBlockR lrV1 = BlockWire.encodeInstalledJBlock := by
  delta encodeInstalledJBlockR; rw [packMaskR_eqV1]; all_goals rfl

theorem decodeInstalledJBlockR_eqV1 : decodeInstalledJBlockR lrV1 = BlockWire.decodeInstalledJBlock := by
  delta decodeInstalledJBlockR; rw [expandR_eqV1]; all_goals rfl

end BlockWireEq

section Bookends

open ZK60.Lib.SegmentRun.JHonest

theorem writeJOutFrameR_eqV1 : @writeJOutFrameR lrV1 = @Bookends.writeJOutFrame := by
  delta writeJOutFrameR; rw [packOutR_eqV1]; all_goals rfl

theorem emitJInR_eqV1 : @emitJInR lrV1 = @Bookends.emitJIn := by
  delta emitJInR; rw [encodeInstalledJInR_eqV1]; all_goals rfl

theorem emitJOutR_eqV1 : @emitJOutR lrV1 = @Bookends.emitJOut := by
  delta emitJOutR; rw [writeJOutFrameR_eqV1]; all_goals rfl

theorem emitBlockR_eqV1 : @emitBlockR lrV1 = @WireRun.emitBlock := by
  delta emitBlockR; rw [encodeInstalledJBlockR_eqV1]; all_goals rfl

/-- At v1 the wire step is `WireRun.Plan.step`. -/
theorem planStepR_eqV1 : @planStepR lrV1 = @WireRun.Plan.step := by
  delta planStepR; rw [emitJInR_eqV1, emitBlockR_eqV1, emitJOutR_eqV1]; all_goals rfl

end Bookends

/-! ## 8. Readiness data and the run -/

section Run

open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireRun (Plan LocalReady RunState)

theorem planStepR_apply_eqV1 {Ω Source Wide : Type} (P : Plan Ω Source Wide)
    (c : ZK60.Lib.SegmentRun.JRunInterface.Cursor) :
    planStepR lrV1 P c = P.step c := by
  rw [planStepR_eqV1]

/-- **The converter**: original readiness data of a plan `P` is readiness data of the v1 twin at any plan equal to
`P` (the same `ready` and `events`; the cover is transported along `planStepR_eqV1`). -/
def localReadyV1 {Ω Source Wide Θ : Type} {P' P : Plan Ω Source Wide}
    {c : ZK60.Lib.SegmentRun.JRunInterface.Cursor} (h : P' = P) (L : LocalReady Θ P c) : LocalReadyR lrV1 Θ P' c where
  ready := L.ready
  events := L.events
  cover ω s hr he := L.cover ω s hr (by subst h; rwa [planStepR_apply_eqV1] at he)

theorem tracedSegment_mk_eqV1 {Ω St Frame Θ : Type} {f g : Ω → St → Except Unit (St × Frame)} (hfg : f = g)
    (r : Ω → St → Prop) (e : List (RefusalEvent Ω Θ))
    (p : ∀ ω s, r ω s → f ω s = .error () → ∃ x ∈ e, x.fires ω)
    (q : ∀ ω s, r ω s → g ω s = .error () → ∃ x ∈ e, x.fires ω) :
    (⟨f, r, e, p⟩ : TracedSegment Ω St Frame Θ) = ⟨g, r, e, q⟩ := by
  subst hfg; rfl

theorem partR_eqV1 {Ω Source Wide Θ : Type} {P' P : Plan Ω Source Wide} (h : P' = P)
    (c : ZK60.Lib.SegmentRun.JRunInterface.Cursor) (L : LocalReady Θ P c) :
    partR lrV1 P' c (localReadyV1 h L) = WireRun.part P c L := by
  subst h
  exact tracedSegment_mk_eqV1 (planStepR_apply_eqV1 _ c) _ _ _ _

theorem driveR_eqV1 {Ω Source Wide Θ : Type} {P' P : Plan Ω Source Wide} (h : P' = P)
    (L : ∀ c, LocalReady Θ P c) : driveR lrV1 P' (fun c => localReadyV1 h (L c)) = WireRun.drive P L := by
  have e : (fun c => partR lrV1 P' c (localReadyV1 h (L c))) = fun c => WireRun.part P c (L c) :=
    funext fun c => partR_eqV1 h c (L c)
  funext ω start
  exact congrArg (fun F => runTrace ω (ScheduledTrace.scheduledParts F) start) e

end Run

/-! ## 9. The owned block prover, the producer and the native wiring -/

section Producer

open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireRun (Plan LocalReady)
open ZK60.B6b.TowerExec (Role SiteJ)

theorem ownedBlockProveR_eqV1 : @ownedBlockProveR lrV1 = @OwnedBlock.prove := by
  delta ownedBlockProveR; rw [towerStepR_eqV1]; all_goals rfl

theorem attachVerifiedR_eqV1 : @attachVerifiedR lrV1 = @InstalledProducer.attachVerified := by
  delta attachVerifiedR; rw [jointVerifyXR_eqV1]; all_goals rfl

theorem makePlanR_eqV1 : @makePlanR lrV1 = @InstalledProducer.makePlan := by
  delta makePlanR; rw [ownedBlockProveR_eqV1, attachVerifiedR_eqV1]; all_goals rfl

/-- The v1 producer from converted readiness data is the original producer's trace. -/
theorem produceTraceR_eqV1 {Ω Source SrcC FP Θ : Type} (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : Role → MTag) (stmtD : Dig → Dig) (bdig : ℕ → Dig)
    (tokenRoot key : Dig) (nttLog : ℕ) {P : Plan Ω Source (List SiteJ)}
    (h : makePlanR lrV1 A H maskTag tags stmtD bdig tokenRoot key nttLog = P) (L : ∀ c, LocalReady Θ P c)
    (ω : Ω) (binding : Dig) (t : Tr) (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) :
    produceTraceR lrV1 A H maskTag tags stmtD bdig tokenRoot key nttLog (fun c => localReadyV1 h (L c)) ω binding t p
        filler = (InstalledProducer.start A ω binding t p filler).map (WireRun.drive P L ω) := by
  unfold produceTraceR
  rw [driveR_eqV1]

end Producer

section Native

open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring
open ZK60.Lib.SegmentRun.JHonest.WireRun (LocalReady)
open private commitA commitH from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

theorem shieldConfigR_eqV1 : shieldConfigR lrV1 = shieldConfig := by
  delta shieldConfigR; rw [shdP_incVR_eqV1, shdP_outcVR_eqV1, jPkR_eqV1]; all_goals rfl

theorem nwCommitAR_eqV1 : nwCommitAR lrV1 = commitA := by
  delta nwCommitAR; rw [commitAR_eqV1]; all_goals rfl

theorem nwCommitHR_eqV1 : nwCommitHR lrV1 = commitH := by
  delta nwCommitHR; rw [commitHR_eqV1]; all_goals rfl

theorem algorithmsR_eqV1 : @algorithmsR lrV1 = @algorithms := by
  delta algorithmsR
  rw [endpointFromR_eqV1, blockVerifierR_eqV1, nwCommitAR_eqV1, nwCommitHR_eqV1, maskRootOfR_eqV1, tokenFromR_eqV1,
    blockOpenersR_eqV1, maskFromR_eqV1, jointCommitR_eqV1, jointOpenR_eqV1]
  all_goals rfl

theorem planR_eqV1 : @planR lrV1 = @plan := by
  delta planR; rw [makePlanR_eqV1, algorithmsR_eqV1]; all_goals rfl

/-- At v1 the deployed plan is `NativeWiring.shieldPlan`. -/
theorem shieldPlanR_eqV1 (P : ShieldInstance) : shieldPlanR lrV1 P = shieldPlan P := by
  unfold shieldPlanR; rw [planR_eqV1, shieldConfigR_eqV1]; all_goals rfl

/-- The v1 deployed trace from converted readiness data is `NativeWiring.shieldTrace`. -/
theorem shieldTraceR_eqV1 {Θ : Type} (P : ShieldInstance) (L : ∀ c, LocalReady Θ (shieldPlan P) c) :
    shieldTraceR lrV1 P (fun c => localReadyV1 (shieldPlanR_eqV1 P) (L c)) = shieldTrace P L := by
  funext s start
  refine (produceTraceR_eqV1 _ _ _ _ _ _ _ _ _ (shieldPlanR_eqV1 P) L _ _ _ _ _).trans ?_
  rw [algorithmsR_eqV1, shieldConfigR_eqV1]
  all_goals rfl

end Native

/-! ## 10. The receipt verifier and the release -/

section Verify

open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.WireRun (LocalReady)
open private runSteps wireBlockTower wireJointTower from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

theorem jointTowerR_eqV1 : jointTowerR lrV1 = WireVerify.jointTower := by
  delta jointTowerR; rw [firstJointR_eqV1, laterChainR_eqV1]; all_goals rfl

theorem shieldPublicR_eqV1 : @shieldPublicR lrV1 = @shieldPublic := by
  delta shieldPublicR; rw [shieldConfigR_eqV1, blockVerifierR_eqV1, jPkR_eqV1]; all_goals rfl

theorem runStepsR_eqV1 : @runStepsR lrV1 = @runSteps := by
  delta runStepsR; rw [decodeInstalledJInBytesR_eqV1, decodeInstalledJBlockR_eqV1, expandOutR_eqV1]; all_goals rfl

theorem wireBlockTowerR_eqV1 : @wireBlockTowerR lrV1 = @wireBlockTower := by
  delta wireBlockTowerR; rw [firstBlockR_eqV1, firstDecodeR_eqV1, jBlockTowerR_eqV1]; all_goals rfl

theorem wireJointTowerR_eqV1 : @wireJointTowerR lrV1 = @wireJointTower := by
  delta wireJointTowerR; rw [jointTowerR_eqV1]; all_goals rfl

/-- **At v1 the receipt verifier is `WireVerify.verifyReceipt`.** -/
theorem verifyReceiptR_eqV1 : @verifyReceiptR lrV1 = @verifyReceipt := by
  delta verifyReceiptR; rw [runStepsR_eqV1, wireBlockTowerR_eqV1, wireJointTowerR_eqV1]; all_goals rfl

theorem verifiedPublicViewR_eqV1 : @verifiedPublicViewR lrV1 = @verifiedPublicView := by
  delta verifiedPublicViewR; rw [verifyReceiptR_eqV1]; all_goals rfl

/-- **At v1 the deployed receipt verifier with the oracle-computed entry is `WireVerifyH.verifyReceiptH`.** -/
theorem verifyReceiptHR_eqV1 :
    @verifyReceiptHR lrV1 = @ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH.verifyReceiptH := by
  delta verifyReceiptHR; rw [verifyReceiptR_eqV1]; all_goals rfl

/-- The v1 release of a sample from converted readiness data is `WireVerify.shieldReceipt`. -/
theorem shieldReceiptR_eqV1 {PB Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (L : ∀ c, LocalReady Θ (NativeWiring.shieldPlan P) c) :
    shieldReceiptR lrV1 P R (fun c => localReadyV1 (shieldPlanR_eqV1 P) (L c)) = shieldReceipt P R L := by
  funext s
  unfold shieldReceiptR
  rw [shieldTraceR_eqV1, verifiedPublicViewR_eqV1, shieldPublicR_eqV1]
  all_goals rfl

end Verify

section Release

open ZK60.Lib.SegmentRun.JHonest
open ZK60.RunShape (classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest.ShieldSample (Draws)

/-- **At v1 the deployed release is `ShieldSample.receiptFromAdmissible`**: for every original readiness data `L` of
`NativeWiring.shieldPlan P`, the v1 twin run from the converted data releases exactly what the original releases. -/
theorem receiptFromAdmissibleR_eqV1 {B Θ : Type} (P : NativeWiring.ShieldInstance) (R : WireVerify.PublicRunData B)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws) :
    receiptFromAdmissibleR lrV1 P R (fun c => localReadyV1 (shieldPlanR_eqV1 P) (L c)) hR hWeights hIn hOut tok hv d =
      ShieldSample.receiptFromAdmissible P R L hR hWeights hIn hOut tok hv d := by
  unfold receiptFromAdmissibleR ShieldSample.receiptFromAdmissible
  rw [shieldReceiptR_eqV1]

end Release

/-! ## 11. Non-vacuity -/

/-- **Fixture.** On a one-column opening (the recursive case of the column check), the v1 twin check returns what the
original check returns. -/
theorem colsCheckR_fixture :
    colsCheckR lrV1 toyH MTag.legacy (toyDig 0) 1 [] (fun _ => []) [(0, [Fp.zero], toyDig 1, [])] [0] =
      colsCheck toyH MTag.legacy (toyDig 0) 1 [] (fun _ => []) [(0, [Fp.zero], toyDig 1, [])] [0] := by
  rw [colsCheckR_eqV1]

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises s := s = toyDig 1
  honestAccepts s :=
    colsCheckR lrV1 toyH MTag.legacy (toyDig 0) 1 [] (fun _ => []) [(0, [Fp.zero], s, [])] [0] =
      colsCheck toyH MTag.legacy (toyDig 0) 1 [] (fun _ => []) [(0, [Fp.zero], s, [])] [0] ∧
    colLeafR lrV1 toyH MTag.legacy [Fp.zero] s ≠ colLeafR lrV2 toyH MTag.legacy [Fp.zero] s

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨toyDig 1, rfl, colsCheckR_fixture, leafRule_fixture.1⟩

end ZK60.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq
