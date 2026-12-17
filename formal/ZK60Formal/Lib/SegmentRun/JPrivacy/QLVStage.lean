/-
The shared query-log model of the honest prover, part 37: the receipt verifier's two stage verifiers by queries.

* **`incVerifyOC`** (`J.Run.jIncVerify`, IN-C with the census handle): the pure shape checks, the head (the frame,
  `absorb_root(A)`, `M`, the draws, `absorb_root(H)`), the stage slot loop (`QLStSlots.jcStSlotsLoopOC`), the mask
  check (`QLMaskV.maskFieldOC`), the `A` and `H` opening checks (`QLEpV.checkOpeningOC`) and PCS checks
  (`QLEpV.pcsAtOC`), the token endpoint's schedule check (`QLInC.checkTokenEpOC`) and PCS check;
  **`incVerifyOC_run`**: its run is `jIncVerify` on every input when the stage's checks are the rule's (the premises
  of `QLInC.incStageOC_run`);
* **`outcVerifyOC`** (`J.Run.jOutcVerify`) with **`outcVerifyOC_run`**, the same for OUT-C;
* budgets **`incVerifyOC_bounded`** (`incVB`, at the segment's slot count), `outcSlotsOC_bounded` and the shared
  check-then-PCS step `chkPcs_bounded` (the OUT-C verifier's whole budget is the next piece).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a segment with two closes is refused by `incVerifyOC` before any query
(`ncInc_closes`, the failure control on a concrete segment).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLStageB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLVStage

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcStSlotsLoopOC jcStSlotsLoopOC_run jcStSlotsLoopOC_bounded stSlotsB)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC maskFieldOC_run maskFieldOC_bounded maskVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (checkOpeningOC checkOpeningOC_run pcsAtOC pcsAtOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenB (claimB checkOpeningOC_bounded checkOpeningOC_claims pAtB pcsAtOC_bounded')
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockB (ebind_bounded_dep)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (rootAbsOps runOps_rootAbsOps incHeadOps headP headCh_eq slotT_eq
  checkTokenEpOC checkTokenEpOC_run geoA geoH)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outcHeadOps outcHeadOps_run outP)
open ZK60.Lib.SegmentRun.JPrivacy.QLStageB (checkTokenEpOC_bounded checkTokenEpOC_one stSlotsB_bp)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC jcChVecOC_run jcChVecOC_bounded)

/-! ## 1. The slot phases at any core -/

section Head

variable (H : HIn → Dig)

/-- **IN-C's slot phase at any core**: the draws at its `A` and `M` roots, its `H` root absorbed. -/
theorem jIncSlots_core (V : IncV) (core : Core) (t : Tr) :
    jIncSlots H V core (jIncFrame H V t)
      = jStSlotsLoop H (V.bp (incCtx V.pub (headP H V core.aRoot core.maskRoot t).1)) (incElog V.pub V.geo.bLogN)
          jIncSel Fp2.zero Fp2.zero Fp2.zero [] 0 core.slots {} []
          (runOps H (headP H V core.aRoot core.maskRoot t).2 (rootAbsOps labH core.hRoot V.lay.hRows V.lay.logN)) := by
  unfold jIncSlots
  simp only [slotT_eq, headCh_eq, headP]

/-- **OUT-C's slot phase at any core.** -/
theorem jOutcSlots_core (V : OutcV) (core : Core) (t : Tr) :
    jOutcSlots H V core (V.frame H t)
      = match jStSlotsLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel
          (OutcV.bga (outP H V core.aRoot core.maskRoot t).1).1
          (OutcV.bga (outP H V core.aRoot core.maskRoot t).1).2.1
          (OutcV.bga (outP H V core.aRoot core.maskRoot t).1).2.2 [] 0 core.slots {} []
          (runOps H (outP H V core.aRoot core.maskRoot t).2 (rootAbsOps labH core.hRoot V.bp.hRows V.bp.logCols)) with
        | .ok r => .ok ((outP H V core.aRoot core.maskRoot t).1, r)
        | .error e => .error e := by
  unfold jOutcSlots
  simp only [outP, outcHeadOps_run, runOps_rootAbsOps]
  rfl

end Head

/-! ## 2. The IN-C verifier -/

section InC

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`jIncVerify` by queries** (the stage's checks at the rule: mask at `S = 4`, `A`/`H` PCS at `(lr', q)`, the
token endpoint's PCS at `(elr, eq)`). -/
def incVerifyOC (V : IncV) (tag : MTag) (lr' q elr eq : ℕ) (epRoot : Dig) (seg : StageSeg) (t : Tr) :
    OC (QB L) Dig (Except String ((List (Lane × TermClaim) × List Block.ZClaim) × Tr)) :=
  ebind (.ret (refuseIf (seg.closes.length ≠ 1) "classifier: stage IN-C's segment parts are not the run schedule's"))
    fun _ =>
  ebind (.ret (pathsDepth "stage IN-C A" V.blk.path 0 seg.core.aOpen.columns)) fun _ =>
  ebind (.ret (pathsDepth "stage IN-C H" V.blk.path 0 seg.core.hOpen.columns)) fun _ =>
  ebind (.ret (pathsDepth "M" Block.W16R2.maskPath 0 seg.core.maskOpen.columns)) fun _ =>
  ebind (.ret (pathsDepth "input token endpoint" V.ed.path 0 (seg.closes.headD IncV.ozk0).columns)) fun _ =>
  ebind (.ret (refuseIf (seg.bRoot.isSome = true) "classifier: stage IN-C boundary root disagrees with its schedule"))
    fun _ =>
  (jOpsOC t (incHeadOps V seg.core.aRoot seg.core.maskRoot)).bind fun t1 =>
  (jcChVecOC t1 (incHeadDraws V.pub)).bind fun p =>
  (jOpsOC p.2 (rootAbsOps labH seg.core.hRoot V.lay.hRows V.lay.logN)).bind fun tH =>
  ebind (jcStSlotsLoopOC (V.bp (incCtx V.pub p.1)) (incElog V.pub V.geo.bLogN) jIncSel Fp2.zero Fp2.zero Fp2.zero
    [] 0 seg.core.slots {} [] tH) fun r =>
  ebind (.ret (refuseIf ((r.2.1.fs ++ r.2.1.hostFs).length ≠ V.lay.nFunctionals)
    "token I/O stage IN-C: functional count differs from the declared schedule")) fun _ =>
  ebind ((maskFieldOC lo tag 4 seg.core.maskRoot (r.2.1.fs ++ r.2.1.hostFs) seg.core.maskOpen r.2.2.2).bind
    fun x => .ret (withPre "stage IN-C M: " x)) fun t5 =>
  ebind (checkOpeningOC (geoA V) V.lay.logN r.2.1.claims.a t5) fun _ =>
  ebind ((pcsAtOC lo tag V.lay.logN lr' q seg.core.aRoot V.lay.aRows r.2.1.claims.a seg.core.aOpen t5).bind
    fun x => .ret (withPre "stage IN-C A: " x)) fun t6 =>
  ebind (checkOpeningOC (geoH V) V.lay.logN (r.2.1.claims.h ++ [V.lay.logupSumClaim]) t6) fun _ =>
  ebind ((pcsAtOC lo tag V.lay.logN lr' q seg.core.hRoot V.lay.hRows (r.2.1.claims.h ++ [V.lay.logupSumClaim])
    seg.core.hOpen t6).bind fun x => .ret (withPre "stage IN-C H (the LogUp sum claim is part of this opening): " x))
    fun t7 =>
  ebind (checkTokenEpOC r.2.1.claims.inp V.geo.epDataRows V.pub.epN t7) fun _ =>
  ebind ((pcsAtOC lo tag V.pub.epLogN elr eq epRoot V.geo.epRows r.2.1.claims.inp (seg.closes.headD IncV.ozk0)
    t7).bind fun x => .ret (withPre "input token endpoint: " x)) fun t8 =>
  .ret (.ok ((r.2.2.1, r.2.1.claims.out), t8))

theorem incCheck_a (H : HIn → Dig) (V : IncV) (cl : List Block.ZClaim) (t : Tr) :
    V.checkOpening H .a cl t = checkOpeningExec H (geoA V) V.lay.logN cl t := rfl

theorem incCheck_h (H : HIn → Dig) (V : IncV) (cl : List Block.ZClaim) (t : Tr) :
    V.checkOpening H .h cl t = checkOpeningExec H (geoH V) V.lay.logN cl t := rfl

/-- **The IN-C verifier's run is `jIncVerify`**, on every input, when the stage's checks are the rule's. -/
theorem incVerifyOC_run (G : QB L → Dig) (V : IncV) (tag : MTag) (lr' q elr eq : ℕ)
    (hM : V.maskVerify = maskFieldR lr tag 4)
    (hP : ∀ H cm root cl o t, V.pcsVerify H cm root cl o t = pcsAtR lr tag V.lay.logN lr' q H root
      (match cm with | .a => V.lay.aRows | _ => V.lay.hRows) cl o t)
    (hE : ∀ H root cl o t, V.epVerify H root cl o t = pcsAtR lr tag V.pub.epLogN elr eq H root V.geo.epRows cl o t)
    (epRoot : Dig) (seg : StageSeg) (t : Tr) :
    (incVerifyOC lo V tag lr' q elr eq epRoot seg t).run G = jIncVerify (liftH G) V epRoot seg t := by
  unfold incVerifyOC jIncVerify
  simp only [ebind_run, OC.run_bind, OC.run, jOpsOC_run, jcChVecOC_run, jcStSlotsLoopOC_run, maskFieldOC_run,
    checkOpeningOC_run, pcsAtOC_run, checkTokenEpOC_run, jIncSlots_core, headP, hM, hP, hE, incCheck_a, incCheck_h]
  rfl

end InC

/-! ## 3. The OUT-C verifier -/

section OutC

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The OUT-C `A` opening check's geometry. -/
def ogeoA (V : OutcV) : OpenGeom := ⟨V.lay.aRows, V.lay.aSiteRows, none, V.lay.aProx, outcAGroups⟩

/-- The OUT-C `H` opening check's geometry. -/
def ogeoH (V : OutcV) : OpenGeom := ⟨V.lay.hRows, V.lay.hSiteRows, some V.lay.hURows, V.lay.hProx, outcHGroups⟩

/-- **`jOutcSlots` by queries** at the frame's start transcript. -/
def outcSlotsOC (V : OutcV) (core : Core) (t : Tr) :
    OC (QB L) Dig (Except String (List Fp2 × List SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  (jOpsOC t (outcHeadOps V core.aRoot core.maskRoot)).bind fun t1 =>
  (jcChVecOC t1 2).bind fun p =>
  (jOpsOC p.2 (rootAbsOps labH core.hRoot V.bp.hRows V.bp.logCols)).bind fun tH =>
  (jcStSlotsLoopOC V.bp (fun _ => V.bp.endpointLogN) jOutcSel (OutcV.bga p.1).1 (OutcV.bga p.1).2.1
    (OutcV.bga p.1).2.2 [] 0 core.slots {} [] tH).bind fun x => .ret (match x with
      | .ok r => .ok (p.1, r)
      | .error e => .error e)

theorem outcSlotsOC_run (G : QB L → Dig) (V : OutcV) (core : Core) (t : Tr) :
    (outcSlotsOC V core t).run G = jOutcSlots (liftH G) V core (V.frame (liftH G) t) := by
  unfold outcSlotsOC
  rw [jOutcSlots_core]
  simp only [OC.run_bind, OC.run, jOpsOC_run, jcChVecOC_run, jcStSlotsLoopOC_run, outP]

/-- **`jOutcVerify` by queries** (mask at `S = 8`, `A`/`H` PCS at `(lr', q)`). -/
def outcVerifyOC (V : OutcV) (tag : MTag) (lr' q : ℕ) (seg : StageSeg) (t : Tr) :
    OC (QB L) Dig (Except String ((List (Lane × TermClaim) × List Block.ZClaim) × Tr)) :=
  ebind (.ret (refuseIf (seg.closes.length ≠ 0 ∨ seg.bRoot.isSome = true)
    "classifier: stage OUT-C's segment parts are not the run schedule's")) fun _ =>
  ebind (.ret (pathsDepth "stage OUT-C A" V.blk.path 0 seg.core.aOpen.columns)) fun _ =>
  ebind (.ret (pathsDepth "stage OUT-C H" V.blk.path 0 seg.core.hOpen.columns)) fun _ =>
  ebind (.ret (pathsDepth "M" Block.W16R2.maskPath 0 seg.core.maskOpen.columns)) fun _ =>
  ebind (outcSlotsOC V seg.core t) fun r =>
  ebind (.ret (refuseIf ((r.2.2.1.fs ++ r.2.2.1.hostFs).length ≠ V.lay.nFunctionals)
    "token I/O stage OUT-C: functional count differs from the declared schedule")) fun _ =>
  ebind ((maskFieldOC lo tag 8 seg.core.maskRoot (r.2.2.1.fs ++ r.2.2.1.hostFs) seg.core.maskOpen r.2.2.2.2).bind
    fun x => .ret (withPre "stage OUT-C M: " x)) fun t5 =>
  ebind (.ret (refuseIf (r.2.2.1.claims.out ≠ []) "classifier stage OUT-C: a claim on an output endpoint (there is none)"))
    fun _ =>
  ebind (checkOpeningOC (ogeoA V) V.lay.logN r.2.2.1.claims.a t5) fun _ =>
  ebind ((pcsAtOC lo tag V.lay.logN lr' q seg.core.aRoot V.lay.aRows r.2.2.1.claims.a seg.core.aOpen t5).bind
    fun x => .ret (withPre "stage OUT-C A: " x)) fun t6 =>
  ebind (checkOpeningOC (ogeoH V) V.lay.logN (r.2.2.1.claims.h ++ [V.lay.logupSumClaim]) t6) fun _ =>
  ebind ((pcsAtOC lo tag V.lay.logN lr' q seg.core.hRoot V.lay.hRows (r.2.2.1.claims.h ++ [V.lay.logupSumClaim])
    seg.core.hOpen t6).bind fun x => .ret (withPre "stage OUT-C H (the LogUp sum claim is part of this opening): " x))
    fun t7 =>
  .ret (.ok ((r.2.2.2.1, r.2.2.1.claims.inp), t7))

theorem outcCheck_a (H : HIn → Dig) (V : OutcV) (cl : List Block.ZClaim) (t : Tr) :
    V.checkOpening H .a cl t = checkOpeningExec H (ogeoA V) V.lay.logN cl t := rfl

theorem outcCheck_h (H : HIn → Dig) (V : OutcV) (cl : List Block.ZClaim) (t : Tr) :
    V.checkOpening H .h cl t = checkOpeningExec H (ogeoH V) V.lay.logN cl t := rfl

/-- **The OUT-C verifier's run is `jOutcVerify`**, on every input, when the stage's checks are the rule's. -/
theorem outcVerifyOC_run (G : QB L → Dig) (V : OutcV) (tag : MTag) (lr' q : ℕ)
    (hM : V.maskVerify = maskFieldR lr tag 8)
    (hP : ∀ H cm root cl o t, V.pcsVerify H cm root cl o t = pcsAtR lr tag V.lay.logN lr' q H root
      (match cm with | .a => V.lay.aRows | _ => V.lay.hRows) cl o t)
    (seg : StageSeg) (t : Tr) :
    (outcVerifyOC lo V tag lr' q seg t).run G = jOutcVerify (liftH G) V seg t := by
  unfold outcVerifyOC jOutcVerify
  simp only [ebind_run, OC.run_bind, OC.run, outcSlotsOC_run, maskFieldOC_run, checkOpeningOC_run, pcsAtOC_run, hM, hP,
    outcCheck_a, outcCheck_h]
  rfl

end OutC

/-! ## 4. Budgets -/

section Budget

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The `ebind` of a pure step costs its continuation. -/
theorem ebind_ret_bounded {ε γ δ : Type} (x : Except ε γ) (k : γ → OC (QB L) Dig (Except ε δ)) (n : ℕ)
    (hk : ∀ y, (k y).Bounded n) : (ebind (.ret x) k).Bounded n := by
  rcases x with e | y
  · trivial
  · exact hk y

/-- The IN-C verifier's budget at `nS` slots. -/
def incVB (bd : ℕ) (V : IncV) (nS lr' q elr eq : ℕ) : ℕ :=
  6 + (incHeadDraws V.pub + (3 + (stSlotsB (V.bp (incCtx V.pub [])) (incElog V.pub V.geo.bLogN) 0 nS +
    ((maskVB bd 4 + 0 + 0) + ((claimB (geoA V) + ((geoA V).rows + 0)) +
    ((pAtB bd V.lay.logN lr' q V.lay.aRows (claimB (geoA V)) + 0) + ((claimB (geoH V) + ((geoH V).rows + 0)) +
    ((pAtB bd V.lay.logN lr' q V.lay.hRows (claimB (geoH V)) + 0) + ((1 + (V.geo.epDataRows + epMaskRows + 0)) +
    ((pAtB bd V.pub.epLogN elr eq V.geo.epRows 1 + 0) + 0))))))))))

theorem incVerifyOC_bounded (V : IncV) (tag : MTag) (lr' q elr eq : ℕ) (epRoot : Dig) (seg : StageSeg) (t : Tr)
    (nS : ℕ) (hn : seg.core.slots.length = nS) :
    (incVerifyOC lo V tag lr' q elr eq epRoot seg t).Bounded (incVB lo.bd V nS lr' q elr eq) := by
  unfold incVerifyOC incVB
  refine ebind_ret_bounded _ _ _ fun _ => ebind_ret_bounded _ _ _ fun _ => ebind_ret_bounded _ _ _ fun _ =>
    ebind_ret_bounded _ _ _ fun _ => ebind_ret_bounded _ _ _ fun _ => ebind_ret_bounded _ _ _ fun _ => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 6 (by simp [incHeadOps, jIncFrameOps, rootAbsOps])) fun t1 => ?_
  refine OC.Bounded.bind (jcChVecOC_bounded _ _) fun p => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 3 (by simp [rootAbsOps])) fun tH => ?_
  refine ebind_bounded (OC.Bounded.mono (jcStSlotsLoopOC_bounded _ _ _ _ _ _ _ _ _ _ _ _)
    (by rw [hn, stSlotsB_bp V _ _ (incCtx V.pub [])])) fun r => ?_
  refine ebind_ret_bounded _ _ _ fun _ => ?_
  refine ebind_bounded (OC.Bounded.bind (maskFieldOC_bounded lo _ _ _ _ _ _) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0) fun t5 => ?_
  refine ebind_bounded_dep (Q := fun _ => r.2.1.claims.a.length ≤ claimB (geoA V))
    (checkOpeningOC_bounded _ _ _ t5) (checkOpeningOC_claims _ _ _ t5) fun _ hcA => ?_
  refine ebind_bounded (OC.Bounded.bind (OC.Bounded.mono (pcsAtOC_bounded' lo _ _ _ _ _ _ _ _ t5)
    (by unfold pAtB; omega)) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) fun t6 => ?_
  refine ebind_bounded_dep (Q := fun _ => (r.2.1.claims.h ++ [V.lay.logupSumClaim]).length ≤ claimB (geoH V))
    (checkOpeningOC_bounded _ _ _ t6) (checkOpeningOC_claims _ _ _ t6) fun _ hcH => ?_
  refine ebind_bounded (OC.Bounded.bind (OC.Bounded.mono (pcsAtOC_bounded' lo _ _ _ _ _ _ _ _ t6)
    (by unfold pAtB; omega)) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) fun t7 => ?_
  refine ebind_bounded_dep (Q := fun _ => r.2.1.claims.inp.length = 1) (checkTokenEpOC_bounded _ _ _ _)
    (checkTokenEpOC_one _ _ _ _) fun _ h1 => ?_
  refine ebind_bounded (OC.Bounded.bind (OC.Bounded.mono (pcsAtOC_bounded' lo _ _ _ _ _ _ _ _ t7)
    (by rw [h1])) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) fun t8 => ?_
  exact ret_bounded (I := QB L) (O := Dig) _ 0

/-- One opening check, then the PCS check on the same claims (error re-thrown under a prefix). -/
theorem chkPcs_bounded {γ : Type} (g : OpenGeom) (tag : MTag) (logN lr' q : ℕ) (root : Dig) (rows : ℕ)
    (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) (pre : String)
    (k : Tr → OC (QB L) Dig (Except String γ)) (b : ℕ) (hk : ∀ y, (k y).Bounded b) :
    (ebind (checkOpeningOC g logN cl t) fun _ =>
      ebind ((pcsAtOC lo tag logN lr' q root rows cl o t).bind fun x => .ret (withPre pre x)) k).Bounded
      (claimB g + (g.rows + 0) + ((pAtB lo.bd logN lr' q rows (claimB g) + 0) + b)) := by
  refine ebind_bounded_dep (Q := fun _ => cl.length ≤ claimB g)
    (checkOpeningOC_bounded g logN cl t) (checkOpeningOC_claims g logN cl t) fun _ hc => ?_
  exact ebind_bounded (OC.Bounded.bind (OC.Bounded.mono (pcsAtOC_bounded' lo tag logN lr' q root rows cl o t)
    (by unfold pAtB; omega)) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) hk

/-- The OUT-C slot phase's budget (the head and the stage slot loop). -/
theorem outcSlotsOC_bounded (V : OutcV) (core : Core) (t : Tr) :
    (outcSlotsOC (L := L) V core t).Bounded
      (6 + (2 + (3 + (stSlotsB V.bp (fun _ => V.bp.endpointLogN) 0 core.slots.length + 0)))) := by
  unfold outcSlotsOC
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 6 (by simp [outcHeadOps, QLOutC.outcFrameOps, rootAbsOps])) fun t1 => ?_
  refine OC.Bounded.bind (jcChVecOC_bounded _ _) fun p => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 3 (by simp [rootAbsOps])) fun tH => ?_
  exact OC.Bounded.bind (jcStSlotsLoopOC_bounded _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0

end Budget

/-! ## 5. Non-vacuity -/

section NonVac

/-- A segment with two closes (empty roots, slots and openings). -/
def ncSeg : StageSeg :=
  ⟨none, ⟨zeroDig, zeroDig, zeroDig, [], ⟨[], [], []⟩, IncV.ozk0, IncV.ozk0⟩, [IncV.ozk0, IncV.ozk0]⟩

/-- **Failure control.** The IN-C verifier refuses a segment with two closes, with no query. -/
theorem ncInc_closes (V : IncV) (tag : MTag) (lr' q elr eq : ℕ) (epRoot : Dig) (t : Tr) (G : QB 64 → Dig) :
    (incVerifyOC lrV2OC V tag lr' q elr eq epRoot ncSeg t).run G
      = .error "classifier: stage IN-C's segment parts are not the run schedule's" := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := StageSeg
  premises s := s = ncSeg
  honestAccepts s := s.closes.length = 2 ∧ ∀ (V : IncV) (tag : MTag) (t : Tr) (G : QB 64 → Dig),
    (incVerifyOC lrV2OC V tag 2 256 3 256 zeroDig s t).run G
      = .error "classifier: stage IN-C's segment parts are not the run schedule's"

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨ncSeg, rfl, rfl, fun V tag t G => ncInc_closes V tag 2 256 3 256 zeroDig t G⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLVStage
