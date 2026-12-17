/-
The shared query-log model of the honest prover, part 25: the OUT-C stage.

`outcStageOC` is `OwnedEndpoints.outc` at the native witness algorithms (`LeafRuleRun.algorithmsR`) by queries, with
run EQUAL to it under `liftH` on every input (`outcStageOC_run`). The order and sharing are IN-C's (part 23):

* the `A` and `M` tables' trees, each committed ONCE;
* the frame (`pb-run-stage L+1`, `pb-run-block`), `absorb_root(A)`, `absorb(M)` (`outcHeadOps`), the two draws `γ, α`;
* **the `α` refusal (`outcAlphaBad`) is tested here, before any `H` work**;
* the `H` table's tree at the draws, committed ONCE; `absorb_root(H)`;
* the owned slot loop, then the verifier's slot loop on the SAME draws and transcript (`jOutcSlotHead_eq`,
  `jOutcSlots_head`, over abstract roots);
* the opening phase on the stored `M`, `A`, `H` trees (`QLOpenAH.openMAHOC`, the OUT-C variant).

Run premises (`hM`, `hP`): the stage's mask and `A`/`H` checks are the rule's (at the deployed configuration through
`LeafRuleExec.outcVAtR`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the OUT-C head's operations are the frame's two absorbs, the `A` root's
three and the `M` absorb (`ncOutcOps_len`), and the alpha test refuses a draw pair whose `α` is a table entry
(`ncOutcAlpha_bad`: at `γ = 0`, `α` = the entry at `z = 0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLInC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLOutC

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab ofMO)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints (Opened openM_A_H readSlots)
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart ownedOutcSlots)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTree_root)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (proveLoopOC proveLoopOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcStSlotsLoopOC jcStSlotsLoopOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenAH (openMAHOC openMAHOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (bind_congrE' ite_congr' rootOf_mask)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (rootAbsOps runOps_rootAbsOps)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR maskRootOfR maskFromR pcsFromR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC jcChVecOC_run)

/-! ## 1. The OUT-C head, over abstract roots -/

section Head

variable (H : HIn → Dig) (V : OutcV)

/-- The OUT-C frame as operations: `absorb_u64("pb-run-stage", L+1)`, `absorb("pb-run-block", w_digest)`. -/
def outcFrameOps : List Op :=
  [.absorb ZK60.ProtocolClassify.labRunStage (le64 (UInt64.ofNat V.stageIndex)),
    .absorb ZK60.ProtocolClassify.labRunBlock V.pub.wDigest.toList]

/-- The OUT-C head's absorbs: the frame, `absorb_root(A)`, `absorb(M)`. -/
def outcHeadOps (ar mr : Dig) : List Op :=
  outcFrameOps V ++ (rootAbsOps labA ar V.bp.aRows V.bp.logCols ++ [.absorb labM mr.toList])

theorem outcHeadOps_run (t : Tr) (ar mr : Dig) :
    runOps H t (outcHeadOps V ar mr)
      = (absorbRoot H (V.frame H t) labA ar V.bp.aRows V.bp.logCols).absorb H labM mr.toList := by
  rw [outcHeadOps, runOps_append, runOps_append, runOps_rootAbsOps]
  simp only [outcFrameOps, runOps, OutcV.frame, Tr.absorbU64]

/-- The OUT-C head's draws `[γ, α]` and transcript at the `A` and `M` roots. -/
def outP (a m : Dig) (t : Tr) : List Fp2 × Tr := (runOps H t (outcHeadOps V a m)).challengeFp2Vec H 2

/-- **The OUT-C head**: the draws read only the `A` and `M` roots; the slots' transcript absorbs the `H` root at them. -/
theorem jOutcSlotHead_eq (roots : EndpointSlotRoots) (t : Tr) :
    jOutcSlotHead H V roots t = ⟨roots.a, roots.m, roots.h (outP H V roots.a roots.m t).1,
      (outP H V roots.a roots.m t).1, runOps H (outP H V roots.a roots.m t).2
        (rootAbsOps labH (roots.h (outP H V roots.a roots.m t).1) V.bp.hRows V.bp.logCols)⟩ := by
  unfold jOutcSlotHead
  simp only [outP, outcHeadOps_run, runOps_rootAbsOps]

/-- **The verifier's slot phase on a head's core** uses the draws at the head's `A` and `M` roots and absorbs its
`H` root. -/
theorem jOutcSlots_head (a m hx : Dig) (d : List Fp2) (y : Tr) (t : Tr) (slots : List SlotProof) :
    jOutcSlots H V ((⟨a, m, hx, d, y⟩ : EndpointSlotHead).slotCore slots) (V.frame H t)
      = match jStSlotsLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel (OutcV.bga (outP H V a m t).1).1
          (OutcV.bga (outP H V a m t).1).2.1 (OutcV.bga (outP H V a m t).1).2.2 [] 0 slots {} []
          (runOps H (outP H V a m t).2 (rootAbsOps labH hx V.bp.hRows V.bp.logCols)) with
        | .ok r => .ok ((outP H V a m t).1, r)
        | .error e => .error e := by
  unfold jOutcSlots
  simp only [outP, outcHeadOps_run, runOps_rootAbsOps, EndpointSlotHead.slotCore]
  rfl

end Head

/-! ## 2. The OUT-C stage -/

section Stage

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- The stage's `A`/`H` shape. -/
abbrev outShape (C : NativeConfig) : CommitShape := CommitShape.ofStage C.output.pub.lt C.output.blk

/-- The `A` opening check's geometry. -/
def geoA (V : OutcV) : OpenGeom := ⟨V.lay.aRows, V.lay.aSiteRows, none, V.lay.aProx, outcAGroups⟩

/-- The `H` opening check's geometry. -/
def geoH (V : OutcV) : OpenGeom := ⟨V.lay.hRows, V.lay.hSiteRows, some V.lay.hURows, V.lay.hProx, outcHGroups⟩

/-- The native OUT-C slot data (`algorithmsR`'s `outSlot`, typed at the configuration's stage parameters). -/
noncomputable def outSlotD (C : NativeConfig) (s : NativeSample) :
    (ix : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog C.output.bp C.output.bp.endpointLogN) :=
  (algorithmsR lr C U hbij).outSlot s

/-- **The OUT-C stage by queries** (`OwnedEndpoints.outc` at the native witness algorithms). -/
@[irreducible] noncomputable def outcStageOC (C : NativeConfig) (s : NativeSample) (lr' q : ℕ)
    (before : WireRun.RunState Committed) :
    OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)) :=
  (tableTreeOC lo C.stageTag (outShape C).depth s.output.a).bind fun lvA =>
  (tableTreeOC lo C.stageTag 12 (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m)).bind fun lvM =>
  let ar := (readRoot lvA).getD zeroDig
  let mr := (readRoot lvM).getD zeroDig
  (jOpsOC before.transcript (outcHeadOps C.output ar mr)).bind fun t1 =>
  (jcChVecOC t1 2).bind fun p =>
  if outcAlphaBad p.1 = true then .ret (.error "joint OUT-C owned slot failed") else
  (tableTreeOC lo C.stageTag (outShape C).depth (s.output.h p.1)).bind fun lvH =>
  let hr := (readRoot lvH).getD zeroDig
  (jOpsOC p.2 (rootAbsOps labH hr C.output.bp.hRows C.output.bp.logCols)).bind fun tH =>
  let head : EndpointSlotHead := ⟨ar, mr, hr, p.1, tH⟩
  ebind ((proveLoopOC C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel (outSlotD (lr := lr) U hbij C s)
      before.owner.sourceSeal.prepared .outC (OutcV.bga p.1).1 (OutcV.bga p.1).2.1 (OutcV.bga p.1).2.2
      C.output.lay.ns 0 (slotStart head before.owner.pairs before.joint.census)).bind fun x =>
        .ret (liftLocal "joint OUT-C owned slot failed" x)) fun sr =>
  ebind ((jcStSlotsLoopOC C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel (OutcV.bga p.1).1
      (OutcV.bga p.1).2.1 (OutcV.bga p.1).2.2 [] 0 sr.1 {} [] tH).bind fun x => .ret (match x with
        | .ok r => .ok (p.1, r)
        | .error e => .error e)) fun native =>
  ebind (.ret (readSlots sr.2 native.2)) fun r =>
  ebind (openMAHOC lo U hbij C.stageTag 8 C.output.lay.ns s.output.m lvM (outShape C) (outShape C) s.output.a
    (s.output.h p.1) lvA lvH (geoA C.output) (geoH C.output) C.output.lay.logN lr' q C.output.lay.aRows
    C.output.lay.hRows ar hr mr C.output.lay.nFunctionals true C.output.lay.logupSumClaim r) fun opened =>
  .ret (if (!r.acc.claims.inp.isEmpty) = true then .error "unexpected legacy OUT-C input boundary claim" else
    .ok (⟨none, opened.core head sr.1, []⟩, r.pairs, r.census, opened.afterH))

/-- The native OUT-C roots at `H`. -/
noncomputable def outRoots (H : HIn → Dig) (C : NativeConfig) (s : NativeSample) : EndpointSlotRoots :=
  ⟨rootOfR lr H C.stageTag (outShape C).depth s.output.a, maskRootOfR lr H C.stageTag C.output.lay.ns s.output.m,
    fun ch => rootOfR lr H C.stageTag (outShape C).depth (s.output.h ch)⟩

/-- The native OUT-C openers at `H`. -/
noncomputable def outOpen (H : HIn → Dig) (C : NativeConfig) (s : NativeSample) : OwnedEndpoints.LocalOpenings :=
  ⟨maskFromR lr H C.stageTag U hbij C.output.lay.ns s.output.m, pcsFromR lr H C.stageTag (outShape C) s.output.a,
    fun ch => pcsFromR lr H C.stageTag (outShape C) (s.output.h ch)⟩

/-- `algorithmsR`'s OUT-C fields are these. -/
theorem algorithmsR_outc (C : NativeConfig) (s : NativeSample) :
    (algorithmsR lr C U hbij).output = C.output ∧ (algorithmsR lr C U hbij).outRoots s = outRoots (lr := lr) C.H C s
      ∧ (algorithmsR lr C U hbij).outOpen s = outOpen (lr := lr) U hbij C.H C s :=
  ⟨rfl, rfl, rfl⟩

/-- **The OUT-C stage's run is `OwnedEndpoints.outc` at the native algorithms**, on every input, when the stage's
checks are the rule's. -/
theorem outcStageOC_run (G : QB L → Dig) (C : NativeConfig) (s : NativeSample) (lr' q : ℕ)
    (hM : C.output.maskVerify = maskFieldR lr C.stageTag 8)
    (hP : ∀ H cm root cl o t, C.output.pcsVerify H cm root cl o t = pcsAtR lr C.stageTag C.output.lay.logN lr' q H
      root (match cm with | .a => C.output.lay.aRows | _ => C.output.lay.hRows) cl o t)
    (before : WireRun.RunState Committed) :
    (outcStageOC lo U hbij C s lr' q before).run G
      = OwnedEndpoints.outc (liftH G) C.output (outRoots (lr := lr) (liftH G) C s)
          (outOpen (lr := lr) U hbij (liftH G) C s) (outSlotD (lr := lr) U hbij C s) before := by
  unfold outcStageOC
  simp only [OC.run_bind, OC.run, ebind_run, tableTree_root, Option.getD_some, rootOf_mask, jOpsOC_run,
    apply_ite (OC.run G), jcStSlotsLoopOC_run]
  rw [jcChVecOC_run, proveLoopOC_run]
  unfold OwnedEndpoints.outc ownedOutcSlots
  rw [jOutcSlotHead_eq]
  dsimp only [outRoots, outOpen]
  simp only [jOutcSlots_head]
  unfold outP
  generalize Tr.challengeFp2Vec (liftH G) (runOps (liftH G) before.transcript (outcHeadOps C.output
    (rootOfR lr (liftH G) C.stageTag (outShape C).depth s.output.a)
    (maskRootOfR lr (liftH G) C.stageTag C.output.lay.ns s.output.m))) 2 = p
  by_cases hb : outcAlphaBad p.1 = true
  · rw [ite_eq_left hb, ite_eq_left hb]
    rfl
  rw [ite_eq_right hb, ite_eq_right hb]
  refine bind_congrE' rfl fun sr => ?_
  refine bind_congrE' rfl fun native => ?_
  refine bind_congrE' rfl fun r => ?_
  refine bind_congrE' ?_ fun opened => ?_
  · rw [openMAHOC_run lo U hbij G C.stageTag 8 C.output.lay.ns s.output.m (outShape C) (outShape C) s.output.a
      s.output.h (geoA C.output) (geoH C.output) C.output.lay.logN lr' q C.output.lay.aRows C.output.lay.hRows p.1
      (runOps (liftH G) p.2 (rootAbsOps labH (rootOfR lr (liftH G) C.stageTag (outShape C).depth (s.output.h p.1))
        C.output.bp.hRows C.output.bp.logCols))
      C.output.lay.nFunctionals true C.output.lay.logupSumClaim r C.output.checkOpening (fun _ _ => rfl)
      (fun _ _ => rfl) C.output.pcsVerify (fun root cl o t => hP _ .a root cl o t)
      (fun root cl o t => hP _ .h root cl o t), hM]
  exact ite_congr' rfl (fun _ => rfl) fun _ => rfl

end Stage

/-! ## 3. Non-vacuity -/

section NonVac

/-- **Fixture**: the OUT-C head asks six absorbs (the frame's two, the `A` root's three, `M`). -/
theorem ncOutcOps_len (V : OutcV) (ar mr : Dig) : (outcHeadOps V ar mr).length = 6 := rfl

/-- **Failure fixture**: the draw pair `[0, entry 0]` (its `α` is the table entry at `z = 0`) is refused. -/
theorem ncOutcAlpha_bad : outcAlphaBad [Fp2.zero, u8Entry Fp2.zero 0] = true := by
  decide +kernel

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fp2
  premises g := g = Fp2.zero
  honestAccepts g := outcAlphaBad [g, u8Entry g 0] = true
    ∧ ∀ (V : OutcV) (ar mr : Dig), (outcHeadOps V ar mr).length = 6

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨Fp2.zero, rfl, ncOutcAlpha_bad, ncOutcOps_len⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLOutC
