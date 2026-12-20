import SlotEndpointReceipt
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRunC

set_option autoImplicit false

namespace SlotVerify.Endpoint.Release

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J
open ZK60.J.Blk (selected jBlockSlots jBga jHdr)
open ZK60.J.Run (jIncFrame jIncSel jIncSlots jOutcSel jOutcSlots)
open ZK60.HonestClassify (SlotData)
open ZK60.ProtocolClassify (shdP_U shdP_hbij)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ConcreteSlots (slotData scheduledPlane)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (start WitnessAlgorithms)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor advance proveLoop)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule jPkR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (makePlanR LocalReadyR driveR shieldConfigR verifiedPublicViewR shieldPublicR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC
  (makePlanRC ownedBlockProveRC planRC produceTraceRC shieldBad shieldPlanRC shieldReceiptRC shieldTraceRC traceRC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jPkR_cov)
open SlotVerify.Endpoint.Installed
  (installedAlgorithms installed_in_prover_width installed_out_prover_width installed_block_prover_width)
open SlotVerify.Endpoint.Stages (widthInc widthOutc inc_slots_width outc_slots_width)
open SlotVerify.Endpoint.Receipt (widthBlock width_blockSlots widthInstance receipt_width out_layout_width in_layout_width)
open private readBlock readTable from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring
open private widthInc_bp widthOutc_bp from SlotEndpointStages

noncomputable def widthAlgorithms (lr : LeafRule) (P : ShieldInstance) (width : Nat) :=
  let old := installedAlgorithms lr P
  { old with
    input := widthInc old.input width
    output := widthOutc old.output width
    middle := fun k => widthBlock (old.middle k) width
    inSlot := fun sample head ix =>
      let V := old.input
      let bp := V.bp (incCtx V.pub head)
      let assign := fun (_ : Hist) (c : Cm) (z : Block.ZClaim) => match (generalizing := false) c with
        | Cm.a => readTable shdP_U V.pub.lt sample.input.a z
        | .h => readTable shdP_U V.pub.lt (sample.input.h head) z
        | .inp => readTable shdP_U V.pub.epLogN sample.token z
        | .out => 0
      slotData shdP_U shdP_hbij (atLog bp (incElog V.pub width ix)) assign jIncSel
        (scheduledPlane sample.prepared .inC) sample.input.m
    outSlot := fun sample _ =>
      let V := old.output
      let assign := fun (hist : Hist) (c : Cm) (z : Block.ZClaim) => match (generalizing := false) c with
        | Cm.a => readTable shdP_U V.pub.lt sample.output.a z
        | .h => readTable shdP_U V.pub.lt (sample.output.h [hist.gamma, hist.alpha]) z
        | _ => 0
      slotData shdP_U shdP_hbij (atLog V.bp width) assign jOutcSel
        (scheduledPlane sample.prepared .outC) sample.output.m
    blockSlot := fun sample k _ =>
      slotData shdP_U shdP_hbij (atLog (old.middle k).P width) (readBlock shdP_U (sample.middle k))
        (selected k.val) (scheduledPlane sample.prepared (.block k.val)) (sample.middle k).mask }

private theorem proveLoop_base_width (H : HIn → Dig) (P : BlockParams) (w : Nat)
    (elog : Nat → Nat) (sel : Nat → Option Lane) (D : (s : Nat) → Fp2 → SlotData (atLog P (elog s)))
    (source : PreparedPairSource) (stage : Stage) (b g a : Fp2) (count s : Nat) (state : SlotCursor) :
    proveLoop H (atLog P w) elog sel D source stage b g a count s state =
      proveLoop H P elog sel D source stage b g a count s state := by
  induction count generalizing s state with
  | zero => rfl
  | succ count ih =>
    have step : advance H (atLog P w) elog sel D source stage b g a s state =
        advance H P elog sel D source stage b g a s state := rfl
    simp only [proveLoop, step, ih]

set_option maxHeartbeats 65000 in
private theorem width_ownIn (lr : LeafRule) (P : ShieldInstance) (w : Nat) (sample : NativeSample)
    (source : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr) :
    let A := widthAlgorithms lr P w
    let old := installedAlgorithms lr P
    OwnedSchedule.ownedIncSlots P.H A.input (A.inRoots sample) (A.inSlot sample)
        source pairs census t =
      OwnedSchedule.ownedIncSlots P.H old.input (old.inRoots sample) (old.inSlot sample)
        source pairs census t := by
  let old := installedAlgorithms lr P
  let head := jIncSlotHead P.H old.input (old.inRoots sample) t
  let state := OwnedSchedule.slotStart head pairs census
  have eq := installed_in_prover_width lr P sample w head.draws source old.input.lay.ns 0 state
  dsimp only at eq ⊢
  unfold OwnedSchedule.ownedIncSlots
  have sameHead : jIncSlotHead P.H (widthAlgorithms lr P w).input ((widthAlgorithms lr P w).inRoots sample) t =
      head := rfl
  rw [sameHead]
  let bp := old.input.bp (incCtx old.input.pub head.draws)
  change (if incAlphaBad (incCtx old.input.pub head.draws) then Except.error () else
      proveLoop P.H (atLog bp w) (incElog old.input.pub w)
        jIncSel ((widthAlgorithms lr P w).inSlot sample head.draws) source .inC
        Fp2.zero Fp2.zero Fp2.zero old.input.lay.ns 0 state) =
    (if incAlphaBad (incCtx old.input.pub head.draws) then Except.error () else
      proveLoop P.H bp (incElog old.input.pub old.input.geo.bLogN)
        jIncSel (old.inSlot sample head.draws) source .inC
        Fp2.zero Fp2.zero Fp2.zero old.input.lay.ns 0 state)
  by_cases refused : incAlphaBad (incCtx old.input.pub head.draws) = true
  · simp only [refused, ↓reduceIte]
  · rw [ite_eq_right refused, ite_eq_right refused]
    have base := proveLoop_base_width P.H bp w (incElog old.input.pub w) jIncSel
      ((widthAlgorithms lr P w).inSlot sample head.draws) source .inC Fp2.zero Fp2.zero Fp2.zero
      old.input.lay.ns 0 state
    simp only [widthAlgorithms, old] at base ⊢
    exact base.trans eq

set_option maxHeartbeats 65000 in
private theorem width_ownOut (lr : LeafRule) (P : ShieldInstance) (w : Nat) (sample : NativeSample)
    (source : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr) :
    let A := widthAlgorithms lr P w
    let old := installedAlgorithms lr P
    OwnedSchedule.ownedOutcSlots P.H A.output (A.outRoots sample) (A.outSlot sample)
        source pairs census t =
      OwnedSchedule.ownedOutcSlots P.H old.output (old.outRoots sample) (old.outSlot sample)
        source pairs census t := by
  let old := installedAlgorithms lr P
  let head := jOutcSlotHead P.H old.output (old.outRoots sample) t
  let state := OwnedSchedule.slotStart head pairs census
  let bga := OutcV.bga head.draws
  have eq := installed_out_prover_width lr P sample w source bga.2.1 bga.2.2 old.output.lay.ns 0 state
  dsimp only at eq ⊢
  unfold OwnedSchedule.ownedOutcSlots
  have sameHead : jOutcSlotHead P.H (widthAlgorithms lr P w).output ((widthAlgorithms lr P w).outRoots sample) t =
      head := rfl
  rw [sameHead]
  change (if outcAlphaBad head.draws then Except.error () else
      proveLoop P.H (atLog old.output.bp w) (fun _ => w) jOutcSel ((widthAlgorithms lr P w).outSlot sample)
        source .outC Fp2.zero bga.2.1 bga.2.2 old.output.lay.ns 0 state) =
    (if outcAlphaBad head.draws then Except.error () else
      proveLoop P.H old.output.bp (fun _ => old.output.bp.endpointLogN) jOutcSel (old.outSlot sample)
        source .outC Fp2.zero bga.2.1 bga.2.2 old.output.lay.ns 0 state)
  by_cases refused : outcAlphaBad head.draws = true
  · simp only [refused, ↓reduceIte]
  · rw [ite_eq_right refused, ite_eq_right refused]
    have base := proveLoop_base_width P.H old.output.bp w (fun _ => w) jOutcSel
      ((widthAlgorithms lr P w).outSlot sample) source .outC Fp2.zero bga.2.1 bga.2.2
      old.output.lay.ns 0 state
    simp only [widthAlgorithms, old] at base ⊢
    exact base.trans eq

theorem in_producer_width (lr : LeafRule) (P : ShieldInstance) (w : Nat) (sample : NativeSample) :
    let A := widthAlgorithms lr P w
    let old := installedAlgorithms lr P
    OwnedEndpoints.inc (Source := ProverTower.Committed) P.H A.input (A.inRoots sample) (A.inOpen sample)
      (A.inSlot sample) P.tokenRoot (A.tokenOpen sample) =
    OwnedEndpoints.inc P.H old.input (old.inRoots sample) (old.inOpen sample)
      (old.inSlot sample) P.tokenRoot (old.tokenOpen sample) := by
  dsimp only
  funext before
  unfold OwnedEndpoints.inc
  rw [width_ownIn lr P w sample before.owner.sourceSeal.prepared before.owner.pairs before.joint.census before.transcript]
  simp only [widthAlgorithms, inc_slots_width]
  rfl

theorem out_producer_width (lr : LeafRule) (P : ShieldInstance) (w : Nat) (sample : NativeSample) :
    let A := widthAlgorithms lr P w
    let old := installedAlgorithms lr P
    OwnedEndpoints.outc (Source := ProverTower.Committed) P.H A.output (A.outRoots sample) (A.outOpen sample)
      (A.outSlot sample) =
    OwnedEndpoints.outc P.H old.output (old.outRoots sample) (old.outOpen sample) (old.outSlot sample) := by
  dsimp only
  funext before
  unfold OwnedEndpoints.outc
  rw [width_ownOut lr P w sample before.owner.sourceSeal.prepared before.owner.pairs before.joint.census before.transcript]
  simp only [widthAlgorithms, outc_slots_width]
  rfl

private theorem routedBlock (lr : LeafRule) (P : ShieldInstance) (k : Fin blocks) :
    routesEveryDefinition ((installedAlgorithms lr P).middle k).P k.val := by
  have same : ((installedAlgorithms lr P).middle k).P =
      jPkR lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val := rfl
  obtain ⟨lay, pub, hp⟩ := jPkR_cov lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val
  apply routed_program _ k lay.cnA lay.cnM P.ioIn P.ioOut
  rw [same, hp]
  rfl

private theorem width_ownBlockLoop (lr : LeafRule) (P : ShieldInstance) (w : Nat) (sample : NativeSample)
    (k : Fin blocks) (source : PreparedPairSource) (b g a : Fp2) (count s : Nat) (state : SlotCursor) :
    let A := widthAlgorithms lr P w
    let old := installedAlgorithms lr P
    proveLoop P.H (A.middle k).P (fun _ => (A.middle k).P.endpointLogN) (selected k.val) (A.blockSlot sample k)
        source (.block k.val) b g a count s state =
      proveLoop P.H (old.middle k).P (fun _ => (old.middle k).P.endpointLogN) (selected k.val) (old.blockSlot sample k)
        source (.block k.val) b g a count s state := by
  have eq := installed_block_prover_width lr P sample k w source b g a count s state
  dsimp only at eq ⊢
  let bp := ((installedAlgorithms lr P).middle k).P
  change proveLoop P.H (atLog bp w) (fun _ => w) (selected k.val) ((widthAlgorithms lr P w).blockSlot sample k)
      source (.block k.val) b g a count s state = _
  have sameBase := proveLoop_base_width P.H bp w (fun _ => w) (selected k.val)
    ((widthAlgorithms lr P w).blockSlot sample k) source (.block k.val) b g a count s state
  exact sameBase.trans eq

theorem block_producer_width (lr : LeafRule) (P : ShieldInstance) (w : Nat) (sample : NativeSample) :
    let A := widthAlgorithms lr P w
    let old := installedAlgorithms lr P
    ownedBlockProveRC (Source := ProverTower.Committed) lr P.H (shieldBad P) A.middle (A.blockRoots sample)
        (A.blockOpen sample) (A.blockSlot sample) =
      ownedBlockProveRC lr P.H (shieldBad P) old.middle (old.blockRoots sample) (old.blockOpen sample)
        (old.blockSlot sample) := by
  dsimp only
  funext k before
  unfold ownedBlockProveRC
  have loops := width_ownBlockLoop lr P w sample k
  dsimp only at loops ⊢
  simp only [widthAlgorithms] at loops ⊢
  simp only [loops, width_blockSlots P.H ((installedAlgorithms lr P).middle k) w k.val (routedBlock lr P k)]
  rfl

noncomputable def widthPlan (lr : LeafRule) (P : ShieldInstance) (w : Nat) :=
  makePlanRC lr (widthAlgorithms lr P w) P.H P.stageTag P.towerTags P.statementDigest P.blockDigest
    P.tokenRoot P.jointKey (shieldConfigR lr P).nttLog (shieldBad P)

theorem widthPlan_eq (lr : LeafRule) (P : ShieldInstance) (w : Nat) :
    widthPlan lr P w = shieldPlanRC lr P := by
  change (makePlanRC lr (widthAlgorithms lr P w) P.H P.stageTag P.towerTags P.statementDigest P.blockDigest
      P.tokenRoot P.jointKey (shieldConfigR lr P).nttLog (shieldBad P)) =
    makePlanRC lr (installedAlgorithms lr P) P.H P.stageTag P.towerTags P.statementDigest P.blockDigest
      P.tokenRoot P.jointKey (shieldConfigR lr P).nttLog (shieldBad P)
  unfold makePlanRC makePlanR
  simp only [in_producer_width, out_producer_width, block_producer_width]
  rfl

private def widthReady {Ω Source Wide Θ : Type} (lr : LeafRule) {old new : WireRun.Plan Ω Source Wide}
    (h : new = old) (ready : ∀ c, LocalReadyR lr Θ old c) : ∀ c, LocalReadyR lr Θ new c :=
  h.symm ▸ ready

private theorem same_drive {Ω Source Wide Θ : Type} (lr : LeafRule) {old new : WireRun.Plan Ω Source Wide}
    (h : new = old) (ready : ∀ c, LocalReadyR lr Θ old c) (sample : Ω) :
    driveR lr new (widthReady lr h ready) sample = driveR lr old ready sample := by
  cases h
  rfl

private theorem produceTrace_congr {Ω Source SrcC FP Θ : Type} (lr : LeafRule)
    (A B : WitnessAlgorithms Ω Source SrcC FP) (H : HIn → Dig) (tag : MTag)
    (tags : ZK60.B6b.TowerExec.Role → MTag) (stmtD : Dig → Dig) (bdig : Nat → Dig)
    (token key : Dig) (nttLog : Nat) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (plan : makePlanRC lr A H tag tags stmtD bdig token key nttLog bad =
      makePlanRC lr B H tag tags stmtD bdig token key nttLog bad)
    (ready : ∀ c, LocalReadyR lr Θ (makePlanRC lr B H tag tags stmtD bdig token key nttLog bad) c)
    (sample : Ω) (binding : Dig) (t : Tr) (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp)
    (seed : start A sample binding t p filler = start B sample binding t p filler) :
    produceTraceRC lr A H tag tags stmtD bdig token key nttLog bad (widthReady lr plan ready) sample binding t p filler =
      produceTraceRC lr B H tag tags stmtD bdig token key nttLog bad ready sample binding t p filler := by
  unfold produceTraceRC
  exact congrArg₂ (fun a f => a.map f) seed (same_drive lr plan ready sample)

noncomputable def widthTrace {Θ : Type} (lr : LeafRule) (P : ShieldInstance) (w : Nat)
    (ready : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) (sample : NativeSample) (t : Tr) :=
  produceTraceRC lr (widthAlgorithms lr P w) P.H P.stageTag P.towerTags P.statementDigest P.blockDigest
    P.tokenRoot P.jointKey (shieldConfigR lr P).nttLog (shieldBad P)
    (widthReady lr (widthPlan_eq lr P w) ready) sample t.state t sample.prepared sample.unusedJoint

theorem widthTrace_eq {Θ : Type} (lr : LeafRule) (P : ShieldInstance) (w : Nat)
    (ready : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) (sample : NativeSample) (t : Tr) :
    widthTrace lr P w ready sample t = shieldTraceRC lr P ready sample t := by
  have seed :
      start (widthAlgorithms lr P w) sample t.state t sample.prepared sample.unusedJoint =
        start (installedAlgorithms lr P) sample t.state t sample.prepared sample.unusedJoint := rfl
  have same := produceTrace_congr lr (widthAlgorithms lr P w) (installedAlgorithms lr P) P.H P.stageTag P.towerTags
    P.statementDigest P.blockDigest P.tokenRoot P.jointKey (shieldConfigR lr P).nttLog (shieldBad P)
    (widthPlan_eq lr P w) ready sample t.state t sample.prepared sample.unusedJoint seed
  unfold widthTrace
  refine same.trans ?_
  rfl

open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicRunData)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (verifyReceiptR)

noncomputable def widthShieldReceiptRC {PB Θ : Type} (lr : LeafRule) (P : ShieldInstance)
    (R : PublicRunData PB) (w : Nat) (ready : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) (sample : NativeSample) :
    Except Unit (List (List UInt8)) :=
  match R.entry.transcript with
  | none => .error ()
  | some t =>
    match widthTrace lr P w ready sample t with
    | none => .error ()
    | some tr => verifiedPublicViewR lr P.H (widthInstance (shieldPublicR lr P R) w) tr

theorem shieldReceiptRC_width {PB Θ : Type} (lr : LeafRule) (P : ShieldInstance)
    (R : PublicRunData PB) (w : Nat) (ready : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) (sample : NativeSample) :
    widthShieldReceiptRC lr P R w ready sample = shieldReceiptRC lr P R ready sample := by
  have verifier : verifyReceiptR lr P.H (widthInstance (shieldPublicR lr P R) w) =
      verifyReceiptR lr P.H (shieldPublicR lr P R) := by
    funext frames
    exact receipt_width lr P.H (shieldPublicR lr P R) w (fun k hk => routedBlock lr P ⟨k, hk⟩) frames
  simp only [widthShieldReceiptRC, shieldReceiptRC, widthTrace_eq, verifiedPublicViewR, verifier]
  rfl

end SlotVerify.Endpoint.Release

#print axioms SlotVerify.Endpoint.Release.in_producer_width
#print axioms SlotVerify.Endpoint.Release.out_producer_width
#print axioms SlotVerify.Endpoint.Release.block_producer_width
#print axioms SlotVerify.Endpoint.Release.widthPlan_eq
#print axioms SlotVerify.Endpoint.Release.shieldReceiptRC_width
