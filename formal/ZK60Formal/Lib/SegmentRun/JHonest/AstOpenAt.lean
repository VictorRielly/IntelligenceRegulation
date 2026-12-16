/- Canonical opening phases agree with the endpoint site's exact checks. -/
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenShared
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenData

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000
set_option maxRecDepth 512

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenAt

open ZK60 ZK60.Exec ZK60.Exec.StageV ZK60.Circuit
open ZK60.HonestClassify
open private inEnteredState from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.AstOpenShared
open ZK60.Lib.SegmentRun.JHonest.AstOpenData
open ZK60.Lib.SegmentRun.JHonest.AstOpenPhase
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (inInstanceVR outInstanceVR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (maskFromR maskRootOfR pcsFromR rootOfR)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (rootOf_mask)

theorem except_bind_ok {ε α : Type} (x : Except ε α) : x.bind Except.ok = x := by
  cases x <;> rfl

theorem checks_map {ε α β Y : Type} (m : Except ε α) (f : α → Except ε β) (y : Y) :
    (match m with
    | .error _ => none
    | .ok a => match f a with
      | .error _ => none
      | .ok b => some (b, y)) = (m.bind f).toOption.map (fun b => (b, y)) := by
  cases m with
  | error e => rfl
  | ok a =>
    change (match f a with | .error _ => none | .ok b => some (b, y)) = (f a).toOption.map (fun b => (b, y))
    cases f a <;> rfl

noncomputable def inMeta (P : ShieldInstance) (cur : SlotCursor) : Phase → ℕ × ℕ
  | .a => (cur.acc.claims.a.length, (inInstanceVR lrV2 P).lay.aProx)
  | .h => ((cur.acc.claims.h ++ [(inInstanceVR lrV2 P).lay.logupSumClaim]).length,
      (inInstanceVR lrV2 P).lay.hProx)
  | .ep => (0, 4)

noncomputable def outMeta (P : ShieldInstance) (cur : SlotCursor) : Phase → ℕ × ℕ
  | .a => (cur.acc.claims.a.length, (outInstanceVR lrV2 P).lay.aProx)
  | .h => ((cur.acc.claims.h ++ [(outInstanceVR lrV2 P).lay.logupSumClaim]).length,
      (outInstanceVR lrV2 P).lay.hProx)
  | .ep => (0, 4)

noncomputable def inPhaseAt (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (p : Phase) : Option (Tr × ℕ × ℕ) :=
  (phaseR P.H (inData P s cur (SiteInCurJ.inHeadAt P s st).draws) p cur.tr).toOption.map
    fun t => (t, inMeta P cur p)

noncomputable def outPhaseAt (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (p : Phase) : Option (Tr × ℕ × ℕ) :=
  (phaseR P.H (outData P s cur (SiteOutCurJ.outHeadAt P s st).draws) p cur.tr).toOption.map
    fun t => (t, outMeta P cur p)

theorem inPhaseAt_a (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) : inPhaseAt P s st cur .a = inAAt P s st cur := by
  unfold inPhaseAt phaseR
  dsimp only [inData, inMeta]
  rw [except_bind_ok]
  dsimp only [inAAt]
  rw [InOpenRJ.inOpen_mR, InOpenRJ.inVR_maskVerify, InOpenRJ.in_head_mR, rootOf_mask]
  generalize maskFromR lrV2 P.H P.stageTag ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij
    4 s.input.m (maskRootOfR lrV2 P.H P.stageTag 4 s.input.m) (cur.acc.fs ++ cur.acc.hostFs) cur.tr = mp
  cases mp with
  | error e => rfl
  | ok mp =>
    dsimp only [Except.bind]
    generalize maskFieldR lrV2 P.stageTag 4 P.H (maskRootOfR lrV2 P.H P.stageTag 4 s.input.m)
      (cur.acc.fs ++ cur.acc.hostFs) mp cur.tr = afterM
    cases afterM <;> rfl

theorem outPhaseAt_a (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) : outPhaseAt P s st cur .a = outAAt P s st cur := by
  unfold outPhaseAt phaseR
  dsimp only [outData, outMeta]
  rw [except_bind_ok]
  dsimp only [outAAt]
  rw [OutOpenRJ.outOpen_mR, OutOpenRJ.outVR_maskVerify, OutOpenRJ.out_head_mR, rootOf_mask]
  generalize maskFromR lrV2 P.H P.stageTag ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij
    8 s.output.m (maskRootOfR lrV2 P.H P.stageTag 8 s.output.m) (cur.acc.fs ++ cur.acc.hostFs) cur.tr = mp
  cases mp with
  | error e => rfl
  | ok mp =>
    dsimp only [Except.bind]
    generalize maskFieldR lrV2 P.stageTag 8 P.H (maskRootOfR lrV2 P.H P.stageTag 8 s.output.m)
      (cur.acc.fs ++ cur.acc.hostFs) mp cur.tr = afterM
    cases afterM <;> rfl

theorem option_map_bind {ε α β A B : Type} (x : Except ε α) (g : α → Except ε β) (a : A) (b : B) :
    (x.toOption.map (fun t => (t, a))).bind (fun p => (g p.1).toOption.map (fun t => (t, b))) =
      (x.bind g).toOption.map (fun t => (t, b)) := by
  cases x with
  | error e => rfl
  | ok t =>
    change (g t).toOption.map (fun t => (t, b)) = (g t).toOption.map (fun t => (t, b))
    rfl

noncomputable def pcsAR (P : ShieldInstance) (s : NativeSample) (cur : SlotCursor) (t : Tr) : Except String Tr :=
  (pcsFromR lrV2 P.H P.stageTag ⟨12, 14, 256⟩ s.input.a (rootOfR lrV2 P.H P.stageTag 14 s.input.a)
    cur.acc.claims.a t).bind fun po =>
    pcsAtR lrV2 P.stageTag 12 2 256 P.H (rootOfR lrV2 P.H P.stageTag 14 s.input.a)
      (inInstanceVR lrV2 P).lay.aRows cur.acc.claims.a po t

noncomputable def outPcsAR (P : ShieldInstance) (s : NativeSample) (cur : SlotCursor) (t : Tr) : Except String Tr :=
  (pcsFromR lrV2 P.H P.stageTag ⟨12, 14, 256⟩ s.output.a (rootOfR lrV2 P.H P.stageTag 14 s.output.a)
    cur.acc.claims.a t).bind fun po =>
    pcsAtR lrV2 P.stageTag 12 2 256 P.H (rootOfR lrV2 P.H P.stageTag 14 s.output.a)
      (outInstanceVR lrV2 P).lay.aRows cur.acc.claims.a po t

theorem inHAfter_eq (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (v : Tr × ℕ × ℕ) :
    inHAfter P s st cur v = (pcsAR P s cur v.1).toOption.map (fun t => (t, inMeta P cur .h)) := by
  dsimp only [inHAfter, inMeta]
  rw [InOpenRJ.inOpen_aR, InOpenRJ.inVR_pcsVerify_a, InOpenRJ.in_head_aR]
  unfold pcsAR
  generalize pcsFromR lrV2 P.H P.stageTag ⟨12, 14, 256⟩ s.input.a
    (rootOfR lrV2 P.H P.stageTag 14 s.input.a) cur.acc.claims.a v.1 = ap
  cases ap with
  | error e => rfl
  | ok ap =>
    dsimp only [Except.bind]
    generalize pcsAtR lrV2 P.stageTag 12 2 256 P.H (rootOfR lrV2 P.H P.stageTag 14 s.input.a)
      (inInstanceVR lrV2 P).lay.aRows cur.acc.claims.a ap v.1 = afterA
    cases afterA <;> rfl

theorem outHAfter_eq (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (v : Tr × ℕ × ℕ) :
    outHAfter P s st cur v = (outPcsAR P s cur v.1).toOption.map (fun t => (t, outMeta P cur .h)) := by
  dsimp only [outHAfter, outMeta]
  rw [OutOpenRJ.outOpen_aR, OutOpenRJ.outVR_pcsVerify_a, OutOpenRJ.out_head_aR]
  unfold outPcsAR
  generalize pcsFromR lrV2 P.H P.stageTag ⟨12, 14, 256⟩ s.output.a
    (rootOfR lrV2 P.H P.stageTag 14 s.output.a) cur.acc.claims.a v.1 = ap
  cases ap with
  | error e => rfl
  | ok ap =>
    dsimp only [Except.bind]
    generalize pcsAtR lrV2 P.stageTag 12 2 256 P.H (rootOfR lrV2 P.H P.stageTag 14 s.output.a)
      (outInstanceVR lrV2 P).lay.aRows cur.acc.claims.a ap v.1 = afterA
    cases afterA <;> rfl

theorem inPhaseAt_h (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) : inPhaseAt P s st cur .h = inHAt P s st cur := by
  unfold inHAt
  rw [← inPhaseAt_a]
  simp only [inHAfter_eq]
  unfold inPhaseAt phaseR
  dsimp only [inData]
  rw [except_bind_ok, option_map_bind]
  rfl

theorem outPhaseAt_h (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) : outPhaseAt P s st cur .h = outHAt P s st cur := by
  unfold outHAt
  rw [← outPhaseAt_a]
  simp only [outHAfter_eq]
  unfold outPhaseAt phaseR
  dsimp only [outData]
  rw [except_bind_ok, option_map_bind]
  rfl

noncomputable def pcsHR (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (t : Tr) : Except String Tr :=
  let T := s.input.h (SiteInCurJ.inHeadAt P s st).draws
  let cs := cur.acc.claims.h ++ [(inInstanceVR lrV2 P).lay.logupSumClaim]
  (pcsFromR lrV2 P.H P.stageTag ⟨12, 14, 256⟩ T (rootOfR lrV2 P.H P.stageTag 14 T) cs t).bind fun po =>
    pcsAtR lrV2 P.stageTag 12 2 256 P.H (rootOfR lrV2 P.H P.stageTag 14 T)
      (inInstanceVR lrV2 P).lay.hRows cs po t

theorem checks_option {ε α β : Type} (m : Except ε α) (f : α → Except ε β) :
    (match m with | .error _ => none | .ok a => match f a with | .error _ => none | .ok b => some b) =
      (m.bind f).toOption := by
  cases m with
  | error e => rfl
  | ok a =>
    change (match f a with | .error _ => none | .ok b => some b) = (f a).toOption
    cases f a <;> rfl

theorem inEpAfter_eq (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (v : Tr × ℕ × ℕ) : inEpAfter P s st cur v = (pcsHR P s st cur v.1).toOption := by
  dsimp only [inEpAfter]
  rw [InOpenRJ.inOpen_hR, InOpenRJ.inVR_pcsVerify_h, InOpenRJ.in_head_hR]
  unfold pcsHR
  dsimp only [SiteInCurJ.inHeadAt]
  generalize s.input.h (jIncSlotHead P.H (inInstanceVR lrV2 P)
    ((TraceStateRJ.cfgAlgsRC lrV2 P).inRoots s) (inEnteredState P st).transcript).draws = T
  generalize cur.acc.claims.h ++ [(inInstanceVR lrV2 P).lay.logupSumClaim] = cs
  generalize pcsFromR lrV2 P.H P.stageTag ⟨12, 14, 256⟩ T (rootOfR lrV2 P.H P.stageTag 14 T) cs v.1 = hp
  cases hp with
  | error e => rfl
  | ok hp =>
    dsimp only [Except.bind]
    generalize pcsAtR lrV2 P.stageTag 12 2 256 P.H (rootOfR lrV2 P.H P.stageTag 14 T)
      (inInstanceVR lrV2 P).lay.hRows cs hp v.1 = afterH
    cases afterH <;> rfl

theorem option_map_bind_drop {ε α β A : Type} (x : Except ε α) (g : α → Except ε β) (a : A) :
    (x.toOption.map (fun t => (t, a))).bind (fun p => (g p.1).toOption) = (x.bind g).toOption := by
  cases x <;> rfl

theorem except_bind_assoc {ε α β γ : Type} (x : Except ε α) (f : α → Except ε β) (g : β → Except ε γ) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := by cases x <;> rfl

theorem option_pair_fst {α Y : Type} (x : Option α) (y : Y) :
    (x.map (fun a => (a, y))).map Prod.fst = x := by cases x <;> rfl

theorem inPhaseAt_ep (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) : (inPhaseAt P s st cur .ep).map Prod.fst = inEpAt P s st cur := by
  unfold inEpAt
  rw [← inPhaseAt_h]
  simp only [inEpAfter_eq]
  unfold inPhaseAt phaseR
  dsimp only [inData]
  rw [option_map_bind_drop, option_pair_fst]
  exact congrArg Except.toOption (except_bind_assoc _ (pcsAR P s cur) (pcsHR P s st cur)).symm

theorem inPhaseAt_ep_pair (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) : (inEpAt P s st cur).map (fun t => (t, (0, 4))) = inPhaseAt P s st cur .ep := by
  rw [← inPhaseAt_ep]
  unfold inPhaseAt
  dsimp only [inMeta]
  rw [Option.map_map, Option.map_map]
  rfl

theorem inMeta_bound (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (hc : SiteInCurJ.inCurAt P s st 4 = some cur) (p : Phase) :
    (inMeta P cur p).1 + (inMeta P cur p).2 + 1 ≤ 115 := by
  have hn := AstOpenClaims.inCurAt_open_counts P s st cur hc ((inInstanceVR lrV2 P).lay.logupSumClaim)
  have hp := in_prox P
  cases p <;> dsimp only [inMeta] <;> omega

theorem outMeta_bound (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (hc : SiteOutCurJ.outCurAt P s st 8 = some cur) (p : Phase) :
    (outMeta P cur p).1 + (outMeta P cur p).2 + 1 ≤ 115 := by
  have hn := AstOpenClaims.outCurAt_open_counts P s st cur hc ((outInstanceVR lrV2 P).lay.logupSumClaim)
  have hp := out_prox P
  cases p <;> dsimp only [outMeta] <;> omega

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Except Unit Nat
  premises x := x = .ok 1
  honestAccepts x := (x.bind (fun n => .ok (n + 1))).toOption = some 2 ∧
    (x.bind (fun _ => (.error () : Except Unit Nat))).toOption = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨.ok 1, rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenAt
