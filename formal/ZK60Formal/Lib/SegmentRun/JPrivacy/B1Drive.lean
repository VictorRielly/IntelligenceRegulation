/-
Route (b1), D110: tagged twins of the driver (`QLDrive`), deployed driver (`QLAttach`), start (`QLTrace.startOC`) and
trace (`QLTrace.traceOC`), threading `prevPos` across the 28 scheduled steps and exporting `TraceI` for the receipt
verifier's re-run.

* `TraceI` (`offSrc`, `inE`, `blkE`, `outE`);
* `schedStepT`, `fgt_schedStepT`, `honest_schedStepT`;
* `runTraceT`, `fgt_runTraceT`, `honest_runTraceT`;
* `planStepT`, `fgt_planStepT`, `driveT`, `fgt_driveT`;
* `attachT`, `fgt_attachT`;
* `emitInJT`, `emitBlkJT`, `emitOutJT`, `driveJT`, `fgt_driveJT`;
* `startT`, `fgt_startT`, `honest_startT`;
* `traceT`, `fgt_traceT`.

Fixture: `runTraceT` on the empty step list ends at `(.done s, info)` with zero fresh queries; failure control: a
scheduled step at cursor `.inC` refuses a state at cursor `.outC` with zero fresh queries.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Emit
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTrace

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Drive

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (SiteJ)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner FinalOut)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (jointCommitOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incShape tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLDrive (schedStepOC runTraceOC planStepOC driveOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAttach (attachOC emitInJ emitBlkJ emitOutJ driveJOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTrace (startOC traceOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1Joint (JInfo produceJointTowerT fgt_produceJointTowerT)
open ZK60.Lib.SegmentRun.JPrivacy.B1InCStage (InCI incStageT fgt_incStageT)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlkStage (BlkI blockStageT fgt_blockStageT)
open ZK60.Lib.SegmentRun.JPrivacy.B1OutCStage (OutCI outcStageT fgt_outcStageT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Emit (InEmitI BlkEmitI OutEmitI emitJInT fgt_emitJInT emitBlockT fgt_emitBlockT
  emitJOutT fgt_emitJOutT)

/-! ## 1. Trace position info and generic trace twin -/

/-- Position info accumulated across a full 28-step run for the receipt verifier's re-run. -/
structure TraceI where
  offSrc : ℕ
  inE : InEmitI
  blkE : ℕ → BlkEmitI
  outE : OutEmitI

instance : Inhabited TraceI := ⟨⟨0, default, fun _ => default, default⟩⟩

section Trace

variable {L : ℕ} {Owner : Type}

/-- **The scheduled step twin** (`QLDrive.schedStepOC`). -/
def schedStepT (cur : Cursor)
    (stepT : State Owner → TraceI → ℕ → ℕ →
      TOC (QB L) Dig (Except Unit ((State Owner × Frame) × TraceI × ℕ)))
    (st : State Owner) (info : TraceI) (prevPos c : ℕ) :
    TOC (QB L) Dig (Except Unit ((State Owner × Frame) × TraceI × ℕ)) :=
  if st.cursor = cur then
    bindC (stepT st info prevPos c) c fun r _ =>
      ret (r.map fun p => (({ p.1.1 with cursor := cur.next }, p.1.2), p.2))
  else ret (.error ())

theorem fgt_schedStepT (cur : Cursor)
    (stepT : State Owner → TraceI → ℕ → ℕ →
      TOC (QB L) Dig (Except Unit ((State Owner × Frame) × TraceI × ℕ)))
    (stepOC : State Owner → OC (QB L) Dig (Except Unit (State Owner × Frame)))
    (hs : ∀ st info prevPos c, fgt (Except.map Prod.fst) (stepT st info prevPos c) = stepOC st)
    (st : State Owner) (info : TraceI) (prevPos c : ℕ) :
    fgt (Except.map Prod.fst) (schedStepT cur stepT st info prevPos c) = schedStepOC cur stepOC st := by
  unfold schedStepT schedStepOC
  split_ifs
  · rw [← hs st info prevPos c]
    unfold fgt
    rw [toOC_bindC_eq (G := fun r => .ret (r.map fun p => (({ p.1.1 with cursor := cur.next }, p.1.2), p.2))) _ c _
      (fun _ _ => rfl), b1_oc_bind_assoc, b1_oc_bind_assoc]
    congr 1; funext r
    cases r with
    | error e => rfl
    | ok p => rfl
  · rfl

theorem honest_schedStepT (G : QB L → Dig) (cur : Cursor)
    (stepT : State Owner → TraceI → ℕ → ℕ →
      TOC (QB L) Dig (Except Unit ((State Owner × Frame) × TraceI × ℕ)))
    (st : State Owner) (info : TraceI) (prevPos c : ℕ) (log : List (QB L))
    (hs : st.cursor = cur → Honest G (stepT st info prevPos c) log) :
    Honest G (schedStepT cur stepT st info prevPos c) log := by
  unfold schedStepT
  split_ifs with h
  · rw [honest_bindC]
    exact ⟨hs h, trivial⟩
  · trivial

/-- **The trace twin** (`QLDrive.runTraceOC`), threading `TraceI`, `prevPos`, and the fresh log counter `c`. -/
def runTraceT :
    List (State Owner → TraceI → ℕ → ℕ → TOC (QB L) Dig (Except Unit ((State Owner × Frame) × TraceI × ℕ))) →
    State Owner → TraceI → ℕ → ℕ → TOC (QB L) Dig (Trace (State Owner) Frame × TraceI)
  | [], s, info, _, _ => ret (.done s, info)
  | a :: as, s, info, prevPos, c =>
      bindC (a s info prevPos c) c fun r c1 =>
      match r with
      | .error _ => ret (.refused s, info)
      | .ok ((t, f), info', prevPos') =>
          bindC (runTraceT as t info' prevPos' c1) c1 fun tr _ =>
          ret (.next s f tr.1, tr.2)

/-- **`runTraceT` forgets to `runTraceOC`** cleanly via `fgt_bindC_eq`. -/
theorem fgt_runTraceT :
    ∀ (stepsT : List (State Owner → TraceI → ℕ → ℕ →
        TOC (QB L) Dig (Except Unit ((State Owner × Frame) × TraceI × ℕ))))
      (stepsOC : List (State Owner → OC (QB L) Dig (Except Unit (State Owner × Frame)))),
      List.Forall₂ (fun aT aOC => ∀ st info prevPos c, fgt (Except.map Prod.fst) (aT st info prevPos c) = aOC st)
        stepsT stepsOC →
      ∀ (s : State Owner) (info : TraceI) (prevPos c : ℕ),
        fgt Prod.fst (runTraceT stepsT s info prevPos c) = runTraceOC stepsOC s
  | [], [], _, _, _, _, _ => rfl
  | aT :: asT, aOC :: asOC, .cons ha has, s, info, prevPos, c => by
      rw [runTraceT, runTraceOC]
      rw [fgt_bindC_eq (G := fun r => match r with
          | .error _ => .ret (.refused s)
          | .ok ((t, f), _, _) => (runTraceOC asOC t).bind fun tr => .ret (.next s f tr)) _ c _
        (fun r c1 => by
          cases r with
          | error e => rfl
          | ok p =>
              obtain ⟨⟨t, f⟩, info', prevPos'⟩ := p
              dsimp only
              rw [fgt_bindC_eq (G := fun tr => .ret (.next s f tr.1)) _ c1 _ (fun _ _ => rfl)]
              have ih := fgt_runTraceT asT asOC has t info' prevPos' c1
              unfold fgt at ih
              rw [← ih, b1_oc_bind_assoc]
              rfl)]
      rw [← ha s info prevPos c]
      unfold fgt
      rw [b1_oc_bind_assoc]
      congr 1; funext r
      cases r with
      | error e => rfl
      | ok p => rfl

/-- **Generic honesty of `runTraceT`** from step-wise honesty along any reachable state invariant `Inv`. -/
theorem honest_runTraceT (G : QB L → Dig) (Inv : State Owner → TraceI → ℕ → List (QB L) → Prop) :
    ∀ (stepsT : List (State Owner → TraceI → ℕ → ℕ →
        TOC (QB L) Dig (Except Unit ((State Owner × Frame) × TraceI × ℕ)))),
      (∀ a ∈ stepsT, ∀ st info prevPos c log, log.length = c → Inv st info prevPos log →
        Honest G (a st info prevPos c) log ∧
        ∀ st' f info' prevPos', (a st info prevPos c).run G = .ok ((st', f), info', prevPos') →
          Inv st' info' prevPos' (log ++ rlog G (a st info prevPos c))) →
      ∀ (s : State Owner) (info : TraceI) (prevPos c : ℕ) (log : List (QB L)),
        log.length = c → Inv s info prevPos log → Honest G (runTraceT stepsT s info prevPos c) log
  | [], _, _, _, _, _, _, _, _ => trivial
  | a :: as, hsteps, s, info, prevPos, c, log, hc, hinv => by
      rw [runTraceT, honest_bindC]
      obtain ⟨haH, haInv⟩ := hsteps a (by simp) s info prevPos c log hc hinv
      refine ⟨haH, ?_⟩
      rcases hr : (a s info prevPos c).run G with e | ⟨⟨t, f⟩, info', prevPos'⟩
      · trivial
      · dsimp only
        rw [honest_bindC]
        refine ⟨honest_runTraceT G Inv as (fun b hb => hsteps b (by simp [hb])) t info' prevPos'
          (c + (rlog G (a s info prevPos c)).length) (log ++ rlog G (a s info prevPos c))
          (by rw [List.length_append, hc]) (haInv t f info' prevPos' hr), trivial⟩

end Trace

/-! ## 3. Plan step and deployed driver twin -/

section Drive

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {Ω Source Wide : Type}

/-- **Plan step twin** (`QLDrive.planStepOC`), updating `TraceI` and `prevPos`. -/
def planStepT
    (emitIn : Ω → State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((State (Owner Source) × Frame) × InEmitI)))
    (emitBlk : Ω → Fin blocks → WireRun.RunState Source → ℕ → ℕ →
      TOC (QB L) Dig (Except String ((WireRun.RunState Source × Frame) × BlkEmitI)))
    (emitOut : Ω → WireRun.RunState Source → ℕ → ℕ →
      TOC (QB L) Dig (Except String (FinalOut Source Wide × OutEmitI)))
    (cur : Cursor) (ω : Ω) (s : WireRun.RunState Source) (info : TraceI) (prevPos c : ℕ) :
    TOC (QB L) Dig (Except Unit ((WireRun.RunState Source × Frame) × TraceI × ℕ)) :=
  match cur with
  | .inC =>
      bindC (emitIn ω s c) c fun r _ =>
        ret ((r.map fun x => (x.1, { info with inE := x.2 }, x.2.cPosEnd)).mapError fun _ => ())
  | .block k =>
      bindC (emitBlk ω k s prevPos c) c fun r _ =>
        ret ((r.map fun x => (x.1, { info with blkE := fun j => if j = k.val then x.2 else info.blkE j },
          x.2.cPosEnd)).mapError fun _ => ())
  | .outC =>
      bindC (emitOut ω s prevPos c) c fun r _ =>
        ret ((r.map fun x => ((x.1.state, x.1.frame), { info with outE := x.2 }, x.2.cPosEnd)).mapError fun _ => ())
  | .done => ret (.error ())

theorem fgt_planStepT
    (emitInT : Ω → State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((State (Owner Source) × Frame) × InEmitI)))
    (emitInOC : Ω → State (Owner Source) → OC (QB L) Dig (Except String (State (Owner Source) × Frame)))
    (hIn : ∀ ω s c, fgt (Except.map Prod.fst) (emitInT ω s c) = emitInOC ω s)
    (emitBlkT : Ω → Fin blocks → WireRun.RunState Source → ℕ → ℕ →
      TOC (QB L) Dig (Except String ((WireRun.RunState Source × Frame) × BlkEmitI)))
    (emitBlkOC : Ω → Fin blocks → WireRun.RunState Source → OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)))
    (hBlk : ∀ ω k s prevPos c, fgt (Except.map Prod.fst) (emitBlkT ω k s prevPos c) = emitBlkOC ω k s)
    (emitOutT : Ω → WireRun.RunState Source → ℕ → ℕ →
      TOC (QB L) Dig (Except String (FinalOut Source Wide × OutEmitI)))
    (emitOutOC : Ω → WireRun.RunState Source → OC (QB L) Dig (Except String (FinalOut Source Wide)))
    (hOut : ∀ ω s prevPos c, fgt (Except.map Prod.fst) (emitOutT ω s prevPos c) = emitOutOC ω s)
    (cur : Cursor) (ω : Ω) (s : WireRun.RunState Source) (info : TraceI) (prevPos c : ℕ) :
    fgt (Except.map Prod.fst) (planStepT emitInT emitBlkT emitOutT cur ω s info prevPos c) =
      planStepOC emitInOC emitBlkOC emitOutOC cur ω s := by
  unfold planStepT planStepOC
  cases cur with
  | inC =>
      rw [← hIn ω s c]; unfold fgt
      rw [toOC_bindC_eq (G := fun r => .ret ((r.map fun x => (x.1, { info with inE := x.2 }, x.2.cPosEnd)).mapError
        fun _ => ())) _ c _ (fun _ _ => rfl), b1_oc_bind_assoc, b1_oc_bind_assoc]
      congr 1; funext r; cases r <;> rfl
  | block k =>
      dsimp only
      rw [← hBlk ω k s prevPos c]; unfold fgt
      rw [toOC_bindC_eq (G := fun r => .ret ((r.map fun x => (x.1,
        { info with blkE := fun j => if j = k.val then x.2 else info.blkE j }, x.2.cPosEnd)).mapError fun _ => ()))
        _ c _ (fun _ _ => rfl), b1_oc_bind_assoc, b1_oc_bind_assoc]
      congr 1; funext r; cases r <;> rfl
  | outC =>
      rw [← hOut ω s prevPos c]; unfold fgt
      rw [toOC_bindC_eq (G := fun r => .ret ((r.map fun x => ((x.1.state, x.1.frame),
        { info with outE := x.2 }, x.2.cPosEnd)).mapError fun _ => ())) _ c _ (fun _ _ => rfl),
        b1_oc_bind_assoc, b1_oc_bind_assoc]
      congr 1; funext r; cases r <;> rfl
  | done => rfl

/-- **The driver twin** (`QLDrive.driveOC`). -/
def driveT
    (emitIn : Ω → State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((State (Owner Source) × Frame) × InEmitI)))
    (emitBlk : Ω → Fin blocks → WireRun.RunState Source → ℕ → ℕ →
      TOC (QB L) Dig (Except String ((WireRun.RunState Source × Frame) × BlkEmitI)))
    (emitOut : Ω → WireRun.RunState Source → ℕ → ℕ →
      TOC (QB L) Dig (Except String (FinalOut Source Wide × OutEmitI)))
    (ω : Ω) (start : WireRun.RunState Source) (info : TraceI) (prevPos c : ℕ) :
    TOC (QB L) Dig (Trace (WireRun.RunState Source) Frame × TraceI) :=
  runTraceT (orderedCursors.map fun cur => schedStepT cur (planStepT emitIn emitBlk emitOut cur ω))
    start info prevPos c

theorem fgt_driveT
    (emitInT : Ω → State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((State (Owner Source) × Frame) × InEmitI)))
    (emitInOC : Ω → State (Owner Source) → OC (QB L) Dig (Except String (State (Owner Source) × Frame)))
    (hIn : ∀ ω s c, fgt (Except.map Prod.fst) (emitInT ω s c) = emitInOC ω s)
    (emitBlkT : Ω → Fin blocks → WireRun.RunState Source → ℕ → ℕ →
      TOC (QB L) Dig (Except String ((WireRun.RunState Source × Frame) × BlkEmitI)))
    (emitBlkOC : Ω → Fin blocks → WireRun.RunState Source → OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)))
    (hBlk : ∀ ω k s prevPos c, fgt (Except.map Prod.fst) (emitBlkT ω k s prevPos c) = emitBlkOC ω k s)
    (emitOutT : Ω → WireRun.RunState Source → ℕ → ℕ →
      TOC (QB L) Dig (Except String (FinalOut Source Wide × OutEmitI)))
    (emitOutOC : Ω → WireRun.RunState Source → OC (QB L) Dig (Except String (FinalOut Source Wide)))
    (hOut : ∀ ω s prevPos c, fgt (Except.map Prod.fst) (emitOutT ω s prevPos c) = emitOutOC ω s)
    (ω : Ω) (start : WireRun.RunState Source) (info : TraceI) (prevPos c : ℕ) :
    fgt Prod.fst (driveT emitInT emitBlkT emitOutT ω start info prevPos c) =
      driveOC emitInOC emitBlkOC emitOutOC ω start := by
  unfold driveT driveOC
  refine fgt_runTraceT _ _ ?_ start info prevPos c
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun cur _ st info' prevPos' c' => ?_
  exact fgt_schedStepT cur _ _
    (fun s i p m => fgt_planStepT emitInT emitInOC hIn emitBlkT emitBlkOC hBlk emitOutT emitOutOC hOut cur ω s i p m)
    st info' prevPos' c'

/-- **The attachment twin** (`QLAttach.attachOC`). -/
def attachT (C : NativeConfig) (s : NativeSample) (offSrc cL : ℕ) (src : Committed) (w : List SiteJ) (t : Tr) (c : ℕ) :
    TOC (QB L) Dig (Option ((List UInt8 × Tr) × JInfo)) :=
  produceJointTowerT lo C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w t s.joint.switch
    offSrc cL c

theorem fgt_attachT (C : NativeConfig) (s : NativeSample) (offSrc cL : ℕ) (src : Committed) (w : List SiteJ) (t : Tr)
    (c : ℕ) : fgt (Option.map Prod.fst) (attachT lo C s offSrc cL src w t c) = attachOC lo C s src w t :=
  fgt_produceJointTowerT lo C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w t s.joint.switch
    offSrc cL c

/-- Deployed IN-C emitter twin. -/
noncomputable def emitInJT (C : NativeConfig) (lvTok : List (Array Dig)) (lr' q elr eq cL offTok : ℕ)
    (s : NativeSample) (st : State (Owner Committed)) (c : ℕ) :
    TOC (QB L) Dig (Except String ((State (Owner Committed) × Frame) × InEmitI)) :=
  emitJInT lo C.statementDigest C.stageTag (InWire.jInStageGeom C.input) (incShape C).depth (tokShape C).depth
    offTok lvTok cL (fun st' c' => incStageT lo U hbij C s lvTok lr' q elr eq st' cL offTok c') st c

/-- Deployed block emitter twin. -/
noncomputable def emitBlkJT (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (cL : ℕ)
    (s : NativeSample) (k : Fin blocks) (st : WireRun.RunState Committed) (prevPos c : ℕ) :
    TOC (QB L) Dig (Except String ((WireRun.RunState Committed × Frame) × BlkEmitI)) :=
  emitBlockT lo C.stageTag C.blockDigest (fun k => (C.middle k).geom) (fun _ => true) cL
    (fun k' st' c' => blockStageT lo U hbij C bad s k' st' cL c') k st prevPos c

/-- Deployed OUT-C emitter twin. -/
noncomputable def emitOutJT (C : NativeConfig) (lrO qO offSrc cL : ℕ) (s : NativeSample)
    (st : WireRun.RunState Committed) (prevPos c : ℕ) :
    TOC (QB L) Dig (Except String (FinalOut Committed (List SiteJ) × OutEmitI)) :=
  emitJOutT lo C.stageTag (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk)
    OutWire.shield3bOutJointGeo (outShape C).depth cL WideExec.projectWide (attachT lo C s offSrc cL)
    (fun st' c' => outcStageT lo U hbij C s lrO qO st' cL c') st prevPos c

/-- **The deployed driver twin** (`QLAttach.driveJOC`). -/
noncomputable def driveJT (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (lr' q elr eq lrO qO offSrc cL offTok : ℕ) (s : NativeSample) (start : WireRun.RunState Committed)
    (info : TraceI) (prevPos c : ℕ) : TOC (QB L) Dig (Trace (WireRun.RunState Committed) Frame × TraceI) :=
  driveT (fun ω => emitInJT lo U hbij C lvTok lr' q elr eq cL offTok ω)
    (emitBlkJT lo U hbij C bad cL) (emitOutJT lo U hbij C lrO qO offSrc cL) s start info prevPos c

theorem fgt_driveJT (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (lr' q elr eq lrO qO offSrc cL offTok : ℕ) (s : NativeSample) (start : WireRun.RunState Committed)
    (info : TraceI) (prevPos c : ℕ) :
    fgt Prod.fst (driveJT lo U hbij C bad lvTok lr' q elr eq lrO qO offSrc cL offTok s start info prevPos c) =
      driveJOC lo U hbij C bad lvTok lr' q elr eq lrO qO s start := by
  unfold driveJT driveJOC
  refine fgt_driveT _ _ (fun ω st c' => ?_) _ _ (fun ω k st p c' => ?_) _ _ (fun ω st p c' => ?_) s start info prevPos c
  · exact fgt_emitJInT lo _ _ _ _ _ _ _ _ _ _ (fun st'' c'' => fgt_incStageT lo U hbij C ω lvTok lr' q elr eq st'' cL
      offTok c'') st c'
  · exact fgt_emitBlockT lo _ _ _ _ _ _ _ (fun k' st'' c'' => fgt_blockStageT lo U hbij C bad ω k' st'' cL c'') k st p c'
  · exact fgt_emitJOutT lo _ _ _ _ _ _ _ _ (fun src w t c'' => fgt_attachT lo C ω offSrc cL src w t c'') _ _
      (fun st'' c'' => fgt_outcStageT lo U hbij C ω lrO qO st'' cL c'') st p c'

/-- **The start twin** (`QLTrace.startOC`), recording `offSrc = c`. -/
def startT (C : NativeConfig) (s : NativeSample) (binding : Dig) (t : Tr) (p : PreparedPairSource)
    (filler : Fin pairFillerCount → Fp) (c : ℕ) :
    TOC (QB L) Dig (Option (WireRun.RunState Committed × ℕ)) :=
  bindC (ofOC (jointCommitOC lo C.towerTags C.jointKey C.nttLog s.joint (p.filled filler))) c fun r _ =>
    ret (r.map fun src => (Bookends.freshJState binding t ⟨src, src.oracle.root, p, filler⟩, c))

theorem fgt_startT (C : NativeConfig) (s : NativeSample) (binding : Dig) (t : Tr) (p : PreparedPairSource)
    (filler : Fin pairFillerCount → Fp) (c : ℕ) :
    fgt (Option.map Prod.fst) (startT lo C s binding t p filler c) = startOC lo C s binding t p filler := by
  unfold startT startOC fgt
  rw [toOC_bindC_eq (G := fun r => .ret (r.map fun src =>
    (Bookends.freshJState binding t ⟨src, src.oracle.root, p, filler⟩, c))) _ c _ (fun _ _ => rfl),
    toOC_ofOC, b1_oc_bind_assoc]
  congr 1; funext r; cases r <;> rfl

theorem honest_startT (G : QB L → Dig) (C : NativeConfig) (s : NativeSample) (binding : Dig) (t : Tr)
    (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) (c : ℕ) (log : List (QB L)) :
    Honest G (startT lo C s binding t p filler c) log := by
  unfold startT
  rw [honest_bindC]
  exact ⟨honest_ofOC G _ _, trivial⟩

/-- **The trace twin** (`QLTrace.traceOC`), returning `(tr, traceI)` on success. -/
noncomputable def traceT (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (lr' q elr eq lrO qO cL offTok : ℕ) (s : NativeSample) (statementStart : Tr) (c : ℕ) :
    TOC (QB L) Dig (Option (Trace (WireRun.RunState Committed) Frame × TraceI)) :=
  bindC (startT lo C s statementStart.state statementStart s.prepared s.unusedJoint c) c fun o c1 =>
    match o with
    | none => ret none
    | some (st, offSrc) =>
        bindC (driveJT lo U hbij C bad lvTok lr' q elr eq lrO qO offSrc cL offTok s st
          ⟨offSrc, default, fun _ => default, default⟩ 0 c1) c1 fun tr _ =>
        ret (some tr)

theorem fgt_traceT (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (lr' q elr eq lrO qO cL offTok : ℕ) (s : NativeSample) (statementStart : Tr) (c : ℕ) :
    fgt (Option.map Prod.fst) (traceT lo U hbij C bad lvTok lr' q elr eq lrO qO cL offTok s statementStart c) =
      traceOC lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart := by
  unfold traceT traceOC
  rw [fgt_bindC_eq (G := fun o => match o with
      | none => .ret none
      | some (st, _) => (driveJOC lo U hbij C bad lvTok lr' q elr eq lrO qO s st).bind fun tr => .ret (some tr))
    _ c _ (fun o c1 => by
      cases o with
      | none => rfl
      | some p =>
          obtain ⟨st, offSrc⟩ := p
          dsimp only
          rw [fgt_bindC_eq (G := fun tr => .ret (some tr.1)) _ c1 _ (fun _ _ => rfl)]
          have hd := fgt_driveJT lo U hbij C bad lvTok lr' q elr eq lrO qO offSrc cL offTok s st
            ⟨offSrc, default, fun _ => default, default⟩ 0 c1
          unfold fgt at hd
          rw [← hd, b1_oc_bind_assoc]
          rfl)]
  rw [← fgt_startT lo C s statementStart.state statementStart s.prepared s.unusedJoint c]
  unfold fgt
  rw [b1_oc_bind_assoc]
  congr 1; funext o
  cases o <;> rfl

end Drive

/-! ## 4. Non-vacuity: empty trace twin + wrong-cursor refusal control -/

section NonVac

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Cursor
  premises cur := cur = .outC
  honestAccepts cur :=
    (∀ (G : QB 64 → Dig) (s : State Unit) (info : TraceI) (prevPos c : ℕ),
      (runTraceT (L := 64) [] s info prevPos c).run G = (.done s, info) ∧
      rlog G (runTraceT (L := 64) [] s info prevPos c) = []) ∧
    ∀ (G : QB 64 → Dig)
      (stepT : State Unit → TraceI → ℕ → ℕ → TOC (QB 64) Dig (Except Unit ((State Unit × Frame) × TraceI × ℕ)))
      (st : State Unit) (info : TraceI) (prevPos c : ℕ),
      st.cursor = cur →
      (schedStepT .inC stepT st info prevPos c).run G = .error () ∧
      rlog G (schedStepT .inC stepT st info prevPos c) = []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨.outC, rfl, fun G s info prevPos c => ⟨rfl, rfl⟩, fun G stepT st info prevPos c hcur => ?_⟩
  have hne : st.cursor ≠ .inC := by rw [hcur]; decide
  unfold schedStepT
  simp only [hne, ↓reduceIte]
  exact ⟨rfl, rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Drive
