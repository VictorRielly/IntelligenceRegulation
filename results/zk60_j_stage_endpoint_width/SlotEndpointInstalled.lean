import SlotEndpointProver
import SlotEndpointProjection
import ZK60Formal.RunCoverDefine
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBInst

set_option autoImplicit false

namespace SlotVerify.Endpoint.Installed

open ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.Exec.StageV (IncCtx IncV OutcV atLog incCtx incElog)
open ZK60.J.Blk (ioLane selected)
open ZK60.J.Run (jIncSel jOutcSel)
open ZK60.Circuit (GF)
open ZK60.HonestOpen (MTable)
open ZK60.ProtocolClassify (rcCnt rcIncCnt rcOutcCnt rc_incDefine rc_outcDefine)
open ZK60.Lib.SegmentRun.JHonest (PreparedPairSource)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule jPkR)
open ZK60.ProtocolClassify (shdP_U shdP_hbij)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jPkR_cov)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor proveLoop)
open ZK60.Lib.SegmentRun.JHonest.ConcreteSlots (scheduledPlane slotData)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR shieldConfigR)
open SlotVerify.Endpoint.Prover (IgnoresBoundary OnlyRouted PermitsWidthChange concrete_proveLoop_width)
open private readBlock readTable from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

private theorem noPrivateOfZero (cm : Cm) :
    ∀ (tabs : List Tab), cmCount cm tabs = 0 → ∀ p : Priv, .priv p ∈ tabs → p.cm ≠ cm
  | [], _, _, hp => by cases hp
  | t :: ts, count, p, hp => by
    rcases List.mem_cons.mp hp with first | rest
    · subst t
      intro same
      simp [cmCount, same] at count
    · apply noPrivateOfZero cm ts _ p rest
      cases t with
      | eq | pub => exact count
      | priv q =>
        simp only [cmCount] at count
        omega

private theorem incNoTokenOutsideZero (V : IncV) (cx : IncCtx) (s : Nat) (hist : Hist) (dr : List Fp2)
    (df : SlotDef) (ok : (V.bp cx).define s hist dr = .ok df) (nonzero : s ≠ 0) :
    ∀ p : Priv, .priv p ∈ df.tabs → p.cm ≠ .inp := by
  have count := congrArg (fun c : Nat × Nat × Nat × Nat => c.2.2.1)
    (rc_incDefine V.pub V.geo cx s hist dr df ok)
  apply noPrivateOfZero .inp df.tabs
  change cmCount .inp df.tabs = (rcIncCnt s).2.2.1 at count
  rw [count]
  match s with
  | 0 => exact False.elim (nonzero rfl)
  | 1 | 2 | 3 | _ + 4 => rfl

theorem incRouted (V : IncV) (cx : IncCtx) (s : Nat) (hist : Hist) (dr : List Fp2)
    (df : SlotDef) (ok : (V.bp cx).define s hist dr = .ok df) (nonzero : s ≠ 0) :
    OnlyRouted (jIncSel s) df.tabs := by
  intro p hp lane hl
  cases cm : p.cm with
  | a | h => simp [ioLane, cm] at hl
  | inp => exact False.elim (incNoTokenOutsideZero V cx s hist dr df ok nonzero p hp cm)
  | out =>
    have s1 : s = 1 := by
      by_contra notOne
      have count := congrArg (fun c : Nat × Nat × Nat × Nat => c.2.2.2)
        (rc_incDefine V.pub V.geo cx s hist dr df ok)
      change cmCount .out df.tabs = (rcIncCnt s).2.2.2 at count
      have zero : (rcIncCnt s).2.2.2 = 0 := by
        match s with
        | 1 => exact False.elim (notOne rfl)
        | 0 | 2 | 3 | _ + 4 => rfl
      exact noPrivateOfZero .out df.tabs (count.trans zero) p hp cm
    simp [jIncSel, s1, ioLane, cm] at hl ⊢
    exact hl

theorem outcRouted (V : OutcV) (s : Nat) (hist : Hist) (dr : List Fp2)
    (df : SlotDef) (ok : V.bp.define s hist dr = .ok df) :
    OnlyRouted (jOutcSel s) df.tabs := by
  have counts := rc_outcDefine V.pub V.geo s hist dr df ok
  intro p hp lane hl
  cases cm : p.cm with
  | a | h => simp [ioLane, cm] at hl
  | inp =>
    have s0 : s = 0 := by
      by_contra nonzero
      have count := congrArg (fun c : Nat × Nat × Nat × Nat => c.2.2.1) counts
      change cmCount .inp df.tabs = (rcOutcCnt s).2.2.1 at count
      have zero : (rcOutcCnt s).2.2.1 = 0 := by
        match s with
        | 0 => exact False.elim (nonzero rfl)
        | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
      exact noPrivateOfZero .inp df.tabs (count.trans zero) p hp cm
    simp [jOutcSel, s0, ioLane, cm] at hl ⊢
    exact hl
  | out =>
    have count := congrArg (fun c : Nat × Nat × Nat × Nat => c.2.2.2) counts
    change cmCount .out df.tabs = (rcOutcCnt s).2.2.2 at count
    have zero : (rcOutcCnt s).2.2.2 = 0 := by
      match s with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
    exact False.elim (noPrivateOfZero .out df.tabs (count.trans zero) p hp cm)

/-- The callback record used by the corrected receipt plan in the seal. -/
noncomputable def installedAlgorithms (lr : LeafRule) (P : ShieldInstance) :=
  algorithmsR lr (shieldConfigR lr P) shdP_U shdP_hbij

set_option maxHeartbeats 25000 in
theorem installed_in_prover_width (lr : LeafRule) (P : ShieldInstance) (sample : NativeSample)
    (width : Nat) (head : List Fp2) (source : PreparedPairSource) (count s : Nat) (state : SlotCursor) :
    let A := installedAlgorithms lr P
    let V := A.input
    let bp := V.bp (incCtx V.pub head)
    let assign := fun (_ : Hist) c z => match c with
      | Cm.a => readTable shdP_U V.pub.lt sample.input.a z
      | .h => readTable shdP_U V.pub.lt (sample.input.h head) z
      | .inp => readTable shdP_U V.pub.epLogN sample.token z
      | .out => 0
    proveLoop P.H bp (incElog V.pub width) jIncSel
        (fun ix => slotData shdP_U shdP_hbij (atLog bp (incElog V.pub width ix)) assign jIncSel
          (scheduledPlane sample.prepared .inC) sample.input.m)
        source .inC Fp2.zero Fp2.zero Fp2.zero count s state =
      proveLoop P.H bp (incElog V.pub V.geo.bLogN) jIncSel (A.inSlot sample head)
        source .inC Fp2.zero Fp2.zero Fp2.zero count s state := by
  dsimp only
  apply concrete_proveLoop_width
  intro ix
  by_cases token : ix = 0
  · exact Or.inl (by simp [incElog, token])
  · right
    intro hist dr df ok
    exact ⟨incRouted _ _ ix hist dr df ok token, by
      intro p hp io left right
      rcases io with cm | cm
      · exact False.elim (incNoTokenOutsideZero _ _ ix hist dr df ok token p hp cm)
      · simp only [cm]⟩

set_option maxHeartbeats 25000 in
theorem installed_out_prover_width (lr : LeafRule) (P : ShieldInstance) (sample : NativeSample)
    (width : Nat) (source : PreparedPairSource) (gamma alpha : Fp2) (count s : Nat) (state : SlotCursor) :
    let A := installedAlgorithms lr P
    let V := A.output
    let assign := fun (hist : Hist) c z => match c with
      | Cm.a => readTable shdP_U V.pub.lt sample.output.a z
      | .h => readTable shdP_U V.pub.lt (sample.output.h [hist.gamma, hist.alpha]) z
      | _ => 0
    proveLoop P.H V.bp (fun _ => width) jOutcSel
        (fun _ => slotData shdP_U shdP_hbij (atLog V.bp width) assign jOutcSel
          (scheduledPlane sample.prepared .outC) sample.output.m)
        source .outC Fp2.zero gamma alpha count s state =
      proveLoop P.H V.bp (fun _ => V.bp.endpointLogN) jOutcSel (A.outSlot sample)
        source .outC Fp2.zero gamma alpha count s state := by
  dsimp only
  apply concrete_proveLoop_width
  intro ix
  right
  intro hist draws df ok
  exact ⟨outcRouted _ ix hist draws df ok, by
    intro p _ io left right
    rcases io with cm | cm <;> simp only [cm]⟩

set_option maxHeartbeats 35000 in
theorem installed_block_prover_width (lr : LeafRule) (P : ShieldInstance) (sample : NativeSample)
    (k : Fin blocks) (width : Nat) (source : PreparedPairSource) (beta gamma alpha : Fp2)
    (count s : Nat) (state : SlotCursor) :
    let A := installedAlgorithms lr P
    let bp := (A.middle k).P
    proveLoop P.H bp (fun _ => width) (selected k.val)
        (fun _ => slotData shdP_U shdP_hbij (atLog bp width) (readBlock shdP_U (sample.middle k))
          (selected k.val) (scheduledPlane sample.prepared (.block k.val)) (sample.middle k).mask)
        source (.block k.val) beta gamma alpha count s state =
      proveLoop P.H bp (fun _ => bp.endpointLogN) (selected k.val) (A.blockSlot sample k)
        source (.block k.val) beta gamma alpha count s state := by
  let bp := ((installedAlgorithms lr P).middle k).P
  have same : bp = jPkR lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val := rfl
  obtain ⟨lay, pub, eq⟩ := jPkR_cov lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val
  have routed : routesEveryDefinition bp k.val := by
    apply routed_program bp k lay.cnA lay.cnM P.ioIn P.ioOut
    rw [same, eq]
    rfl
  dsimp only
  apply concrete_proveLoop_width
  intro ix
  right
  intro hist draws df ok
  refine ⟨fun p hp lane hl => routed ix hist draws df ok (.priv p) hp lane hl, ?_⟩
  intro p _ io left right
  rcases io with cm | cm <;> simp [readBlock, ZK60.Lib.SegmentRun.JHonest.NativeWiring.readBlockFp, cm]

end SlotVerify.Endpoint.Installed

#print axioms SlotVerify.Endpoint.Installed.incRouted
#print axioms SlotVerify.Endpoint.Installed.outcRouted
#print axioms SlotVerify.Endpoint.Installed.installed_in_prover_width
#print axioms SlotVerify.Endpoint.Installed.installed_out_prover_width
#print axioms SlotVerify.Endpoint.Installed.installed_block_prover_width
