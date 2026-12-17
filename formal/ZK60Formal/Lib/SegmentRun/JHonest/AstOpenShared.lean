/-
Opening extractors with one shared canonical state and cursor read.
All preceding opening checks are retained.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteInCurJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteOutCurJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenShared

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.SiteInCurJ (inCurAt inHeadAt inSlotCurR_eq)
open ZK60.Lib.SegmentRun.JHonest.SiteOutCurJ (outCurAt outHeadAt outSlotCurR_eq)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open private inEnteredState from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

/-- Read the shared state and cursor once. -/
def sharedStateCursor {S C R : Type} (o : Option S) (cursor : S → Option C) (f : S → C → Option R) : Option R :=
  o.bind fun st => (cursor st).bind (f st)

/-- Repeated reads of an identical pure option do not add a branch. -/
theorem repeat_state {S C R : Type} (o : Option S) (cursor : S → Option C) (f : S → C → Option R) :
    (o.bind fun st => (o.bind cursor).bind (f st)) = sharedStateCursor o cursor f := by
  cases o <;> rfl

/-- Fuse a phase with a preceding phase that reads the same state and cursor. -/
theorem repeat_phase {S C A R : Type} (o : Option S) (cursor : S → Option C)
    (before : S → C → Option A) (after : S → C → A → Option R) :
    (o.bind fun st => (o.bind cursor).bind fun cur =>
      (sharedStateCursor o cursor before).bind (after st cur)) =
    sharedStateCursor o cursor (fun st cur => (before st cur).bind (after st cur)) := by
  unfold sharedStateCursor
  cases o with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases cursor st <;> rfl

noncomputable def inAAt (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (r1 : SlotCursor) : Option (Tr × ℕ × ℕ) := do
  let vi := inInstanceVR lrV2 P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgsRC lrV2 P).inRoots s) entered.transcript
  let ops := (cfgAlgsRC lrV2 P).inOpen s
  let fs := r1.acc.fs ++ r1.acc.hostFs
  match ops.m head.m fs r1.tr with
  | .error _ => none
  | .ok mProof =>
    match vi.maskVerify P.H head.m fs mProof r1.tr with
    | .error _ => none
    | .ok afterM => some (afterM, r1.acc.claims.a.length, vi.lay.aProx)


noncomputable def inHAfter (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (r1 : SlotCursor) (previous : Tr × ℕ × ℕ) : Option (Tr × ℕ × ℕ) := do
  let vi := inInstanceVR lrV2 P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgsRC lrV2 P).inRoots s) entered.transcript
  let afterM := previous.1
  let ops := (cfgAlgsRC lrV2 P).inOpen s
  match ops.a head.a r1.acc.claims.a afterM with
  | .error _ => none
  | .ok aProof =>
    match vi.pcsVerify P.H .a head.a r1.acc.claims.a aProof afterM with
    | .error _ => none
    | .ok afterA => some (afterA, (r1.acc.claims.h ++ [vi.lay.logupSumClaim]).length, vi.lay.hProx)


noncomputable def inEpAfter (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (r1 : SlotCursor) (previous : Tr × ℕ × ℕ) : Option Tr := do
  let vi := inInstanceVR lrV2 P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgsRC lrV2 P).inRoots s) entered.transcript
  let afterA := previous.1
  let ops := (cfgAlgsRC lrV2 P).inOpen s
  let hs := r1.acc.claims.h ++ [vi.lay.logupSumClaim]
  match ops.h head.draws head.h hs afterA with
  | .error _ => none
  | .ok hProof =>
    match vi.pcsVerify P.H .h head.h hs hProof afterA with
    | .error _ => none
    | .ok afterH => some afterH


noncomputable def inHAt (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (cur : SlotCursor) : Option (Tr × ℕ × ℕ) :=
  (inAAt P s st cur).bind (inHAfter P s st cur)

theorem inCheckA_shared (P : ShieldInstance) (s : NativeSample) (t0 : Tr) :
    InSitesRJ.inCheckATrR lrV2 P s t0 =
      sharedStateCursor (traceStateAtRC lrV2 P s t0 .inC)
        (fun st => inCurAt P s st 4) (inAAt P s) := by
  change ((traceStateAtRC lrV2 P s t0 .inC).bind fun st =>
    (InSitesRJ.inSlotCurR lrV2 P s t0 4).bind fun cur => inAAt P s st cur) = _
  rw [inSlotCurR_eq]
  exact repeat_state _ _ _

theorem inCheckH_shared (P : ShieldInstance) (s : NativeSample) (t0 : Tr) :
    InSitesRJ.inCheckHTrR lrV2 P s t0 =
      sharedStateCursor (traceStateAtRC lrV2 P s t0 .inC)
        (fun st => inCurAt P s st 4) (inHAt P s) := by
  change ((traceStateAtRC lrV2 P s t0 .inC).bind fun st =>
    (InSitesRJ.inSlotCurR lrV2 P s t0 4).bind fun cur => (InSitesRJ.inCheckATrR lrV2 P s t0).bind (inHAfter P s st cur)) = _
  rw [inSlotCurR_eq, inCheckA_shared]
  exact repeat_phase _ _ _ _

noncomputable def inEpAt (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (cur : SlotCursor) : Option Tr :=
  (inHAt P s st cur).bind (inEpAfter P s st cur)

theorem inCheckEp_shared (P : ShieldInstance) (s : NativeSample) (t0 : Tr) :
    InSitesRJ.inCheckEpTrR lrV2 P s t0 =
      sharedStateCursor (traceStateAtRC lrV2 P s t0 .inC)
        (fun st => inCurAt P s st 4) (inEpAt P s) := by
  change ((traceStateAtRC lrV2 P s t0 .inC).bind fun st =>
    (InSitesRJ.inSlotCurR lrV2 P s t0 4).bind fun cur => (InSitesRJ.inCheckHTrR lrV2 P s t0).bind (inEpAfter P s st cur)) = _
  rw [inSlotCurR_eq, inCheckH_shared]
  exact repeat_phase _ _ _ _

noncomputable def outAAt (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (r1 : SlotCursor) : Option (Tr × ℕ × ℕ) := do
  let vo := outInstanceVR lrV2 P
  let head := jOutcSlotHead P.H vo ((cfgAlgsRC lrV2 P).outRoots s) st.transcript
  let ops := (cfgAlgsRC lrV2 P).outOpen s
  let fs := r1.acc.fs ++ r1.acc.hostFs
  match ops.m head.m fs r1.tr with
  | .error _ => none
  | .ok mProof =>
    match vo.maskVerify P.H head.m fs mProof r1.tr with
    | .error _ => none
    | .ok afterM => some (afterM, r1.acc.claims.a.length, vo.lay.aProx)


noncomputable def outHAfter (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (r1 : SlotCursor) (previous : Tr × ℕ × ℕ) : Option (Tr × ℕ × ℕ) := do
  let vo := outInstanceVR lrV2 P
  let head := jOutcSlotHead P.H vo ((cfgAlgsRC lrV2 P).outRoots s) st.transcript
  let afterM := previous.1
  let ops := (cfgAlgsRC lrV2 P).outOpen s
  match ops.a head.a r1.acc.claims.a afterM with
  | .error _ => none
  | .ok aProof =>
    match vo.pcsVerify P.H .a head.a r1.acc.claims.a aProof afterM with
    | .error _ => none
    | .ok afterA => some (afterA, (r1.acc.claims.h ++ [vo.lay.logupSumClaim]).length, vo.lay.hProx)


noncomputable def outHAt (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (cur : SlotCursor) : Option (Tr × ℕ × ℕ) :=
  (outAAt P s st cur).bind (outHAfter P s st cur)

theorem outCheckA_shared (P : ShieldInstance) (s : NativeSample) (t0 : Tr) :
    OutSitesRJ.outCheckATrR lrV2 P s t0 =
      sharedStateCursor (traceStateAtRC lrV2 P s t0 .outC)
        (fun st => outCurAt P s st 8) (outAAt P s) := by
  change ((traceStateAtRC lrV2 P s t0 .outC).bind fun st =>
    (OutSitesRJ.outSlotCurR lrV2 P s t0 8).bind fun cur => outAAt P s st cur) = _
  rw [outSlotCurR_eq]
  exact repeat_state _ _ _

theorem outCheckH_shared (P : ShieldInstance) (s : NativeSample) (t0 : Tr) :
    OutSitesRJ.outCheckHTrR lrV2 P s t0 =
      sharedStateCursor (traceStateAtRC lrV2 P s t0 .outC)
        (fun st => outCurAt P s st 8) (outHAt P s) := by
  change ((traceStateAtRC lrV2 P s t0 .outC).bind fun st =>
    (OutSitesRJ.outSlotCurR lrV2 P s t0 8).bind fun cur => (OutSitesRJ.outCheckATrR lrV2 P s t0).bind (outHAfter P s st cur)) = _
  rw [outSlotCurR_eq, outCheckA_shared]
  exact repeat_phase _ _ _ _

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Option Nat
  premises st := st = some 1
  honestAccepts st := sharedStateCursor st (fun n => some (n + 1)) (fun n c => some (n + c)) = some 3 ∧
    sharedStateCursor st (fun _ => (none : Option Nat)) (fun n c => some (n + c)) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨some 1, rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenShared
