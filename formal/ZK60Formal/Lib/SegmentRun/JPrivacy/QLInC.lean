/-
The shared query-log model of the honest prover, part 23: the IN-C stage.

`incStageOC` is `OwnedEndpoints.inc` at the native witness algorithms (`LeafRuleRun.algorithmsR`) by queries, with run
EQUAL to it under `liftH` on every input (`incStageOC_run`). The order and sharing:

* the `A` table's tree and the `M` table's tree, each committed ONCE (`QLOpen.tableTreeOC`);
* the frame (`pb-run-stage 0`, `pb-run-block`), `absorb_root(A)` and `M` (`incHeadOps`), then the head's draws;
* **the `α` refusal (`incAlphaBad`) is tested here, before any `H` work**;
* the `H` table's tree at the drawn values, committed ONCE; `absorb_root(H)`;
* the owned slot loop (`QLSlot.proveLoopOC`), then the verifier's slot loop on the SAME draws and transcript
  (`QLStSlots.jcStSlotsLoopOC`; the spine recomputes the head inside `jIncSlots`: equal values, `jIncSlotHead_eq`,
  `jIncSlots_head`, proved over abstract roots, never by a definitional check across an `H` root);
* the opening phase on the stored `M`, `A`, `H` trees (`QLOpenAH.openMAHOC`);
* the token endpoint's schedule check (`checkTokenEpOC`), then **the token opening on the STORED input-plane levels**
  `lvTok` (`QLOpenAH.pcsStoredOC`): the input plane is committed once, by the statement's prefix, and its levels are
  passed in (premise `hTok`: they are the token table's tree), so the token tree is never committed twice;
* the token endpoint's PCS check (`QLEpV.pcsAtOC`).

Run premises (`hM`, `hP`, `hE`): the stage's mask, `A`/`H` and token checks are the rule's (at the deployed
configuration they hold through `LeafRuleExec.incVAtR`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the token schedule check refuses the empty claim list with no query
(`ncTok_empty`), and on one well-placed claim it runs the opening challenges (`ncTok_runs`, not a constant refusal).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOpenB
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLStSlots
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRunC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLInC

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab ofMO)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints (Opened openM_A_H readSlots)
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart ownedIncSlots)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTree_root tableTree_path)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (proveLoopOC proveLoopOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcStSlotsLoopOC jcStSlotsLoopOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (openingChallengesOC openingChallengesOC_run pcsAtOC pcsAtOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenAH (pcsStoredOC pcsStoredOC_run openMAHOC openMAHOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (bind_congrE' hbE ite_congr' rootOf_mask)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR maskRootOfR maskFromR pcsFromR endpointFromR tokenFromR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC jcChVecOC_run)

/-! ## 1. The IN-C head, over abstract roots -/

section Head

variable (H : HIn → Dig) (V : IncV)

/-- `absorb_root` as operations. -/
def rootAbsOps (label : List UInt8) (root : Dig) (rows logCols : ℕ) : List Op :=
  [.absorb label root.toList, .absorb labRows (le64 (UInt64.ofNat rows)),
    .absorb labLogCols (le64 (UInt64.ofNat logCols))]

theorem runOps_rootAbsOps (t : Tr) (label : List UInt8) (root : Dig) (rows logCols : ℕ) :
    runOps H t (rootAbsOps label root rows logCols) = absorbRoot H t label root rows logCols := by
  simp only [rootAbsOps, runOps, absorbRoot, Tr.absorbU64]

/-- The IN-C head's absorbs: the frame, `absorb_root(A)`, `absorb(M)`. -/
def incHeadOps (ar mr : Dig) : List Op :=
  jIncFrameOps V ++ (rootAbsOps labA ar V.lay.aRows V.lay.logN ++ [.absorb labM mr.toList])

theorem incHeadOps_run (t : Tr) (core : Core) :
    runOps H t (incHeadOps V core.aRoot core.maskRoot) = V.headT H core (jIncFrame H V t) := by
  rw [incHeadOps, runOps_append, runOps_append, ← jIncFrame_ops, runOps_rootAbsOps]
  simp only [runOps, IncV.headT]

theorem headCh_eq (t : Tr) (core : Core) :
    V.headCh H core (jIncFrame H V t)
      = (runOps H t (incHeadOps V core.aRoot core.maskRoot)).challengeFp2Vec H (incHeadDraws V.pub) := by
  rw [incHeadOps_run]
  rfl

theorem slotT_eq (t : Tr) (core : Core) :
    V.slotT H core (jIncFrame H V t)
      = runOps H (V.headCh H core (jIncFrame H V t)).2 (rootAbsOps labH core.hRoot V.lay.hRows V.lay.logN) := by
  rw [runOps_rootAbsOps]
  rfl

/-- The head's draws and transcript at the `A` and `M` roots. -/
def headP (a m : Dig) (t : Tr) : List Fp2 × Tr :=
  (runOps H t (incHeadOps V a m)).challengeFp2Vec H (incHeadDraws V.pub)

/-- **The IN-C head**: the draws read only the `A` and `M` roots; the slots' transcript absorbs the `H` root at them. -/
theorem jIncSlotHead_eq (roots : EndpointSlotRoots) (t : Tr) :
    jIncSlotHead H V roots t = ⟨roots.a, roots.m, roots.h (headP H V roots.a roots.m t).1,
      (headP H V roots.a roots.m t).1, runOps H (headP H V roots.a roots.m t).2
        (rootAbsOps labH (roots.h (headP H V roots.a roots.m t).1) V.lay.hRows V.lay.logN)⟩ := by
  unfold jIncSlotHead
  simp only [slotT_eq, headCh_eq, EndpointSlotHead.slotCore, headP]

/-- **The verifier's slot phase on a head's core** uses the draws at the head's `A` and `M` roots and absorbs its
`H` root. -/
theorem jIncSlots_head (a m hx : Dig) (d : List Fp2) (y : Tr) (t : Tr) (slots : List SlotProof) :
    jIncSlots H V ((⟨a, m, hx, d, y⟩ : EndpointSlotHead).slotCore slots) (jIncFrame H V t)
      = jStSlotsLoop H (V.bp (incCtx V.pub (headP H V a m t).1)) (incElog V.pub V.geo.bLogN) jIncSel Fp2.zero
          Fp2.zero Fp2.zero [] 0 slots {} [] (runOps H (headP H V a m t).2 (rootAbsOps labH hx V.lay.hRows V.lay.logN)) := by
  unfold jIncSlots
  simp only [slotT_eq, headCh_eq, EndpointSlotHead.slotCore, headP]

end Head

/-! ## 2. The token endpoint's schedule check -/

section Tok

variable {L : ℕ}

/-- **`checkTokenEp` by queries.** -/
def checkTokenEpOC (cl : List Block.ZClaim) (data n : ℕ) (t : Tr) : OC (QB L) Dig (Except String Unit) :=
  match cl with
  | [c] =>
    match c.parts with
    | [p0, p1, p2] =>
      if partRows p0 n = (0, data) ∧ partRows p1 n = (data, data + 1) ∧ partRows p2 n = (data + 1, data + 2)
          ∧ c.parts.all (fun p => !p.coef.isZero) = true then
        openingChallengesOC [1] (data + epMaskRows) (data + 2) t
      else .ret (.error
        "token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)")
    | _ => .ret (.error
        "token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)")
  | _ => .ret (.error
      "token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)")

theorem checkTokenEpOC_run (G : QB L → Dig) (cl : List Block.ZClaim) (data n : ℕ) (t : Tr) :
    (checkTokenEpOC cl data n t).run G = checkTokenEp (liftH G) cl data n t := by
  unfold checkTokenEpOC checkTokenEp
  match cl with
  | [] => rfl
  | _ :: _ :: _ => rfl
  | [c] =>
    dsimp only
    match c.parts with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | _ :: _ :: _ :: _ :: _ => rfl
    | [p0, p1, p2] =>
      dsimp only
      rw [apply_ite (OC.run G)]
      exact ite_congr rfl (fun _ => openingChallengesOC_run G _ _ _ t) fun _ => rfl

end Tok

/-! ## 3. The IN-C stage -/

section Stage

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- The stage's `A`/`H` shape. -/
abbrev incShape (C : NativeConfig) : CommitShape := CommitShape.ofStage C.input.pub.lt C.input.blk

/-- The token endpoint's shape. -/
abbrev tokShape (C : NativeConfig) : CommitShape := CommitShape.ofStage C.input.pub.epLogN C.input.ed

/-- The `A` opening check's geometry. -/
def geoA (V : IncV) : OpenGeom := ⟨V.lay.aRows, V.lay.aSiteRows, none, V.lay.aProx, incAGroups⟩

/-- The `H` opening check's geometry. -/
def geoH (V : IncV) : OpenGeom := ⟨V.lay.hRows, V.lay.hSiteRows, some V.lay.hURows, V.lay.hProx, incHGroups⟩

/-- The native IN-C slot data (`algorithmsR`'s `inSlot`, typed at the configuration's stage parameters). -/
noncomputable def incSlotD (C : NativeConfig) (s : NativeSample) (ch : List Fp2) :
    (ix : ℕ) → Fp2 → ZK60.HonestClassify.SlotData
      (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN ix)) :=
  (algorithmsR lr C U hbij).inSlot s ch

/-- **The IN-C stage by queries** (`OwnedEndpoints.inc` at the native witness algorithms); `lvTok` are the stored
levels of the input plane (committed once by the statement's prefix). -/
@[irreducible] noncomputable def incStageOC (C : NativeConfig) (s : NativeSample) (lvTok : List (Array Dig))
    (lr' q elr eq : ℕ) (before : WireRun.RunState Committed) :
    OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)) :=
  (tableTreeOC lo C.stageTag (incShape C).depth s.input.a).bind fun lvA =>
  (tableTreeOC lo C.stageTag 12 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m)).bind fun lvM =>
  let ar := (readRoot lvA).getD zeroDig
  let mr := (readRoot lvM).getD zeroDig
  (jOpsOC before.transcript (incHeadOps C.input ar mr)).bind fun t1 =>
  (jcChVecOC t1 (incHeadDraws C.input.pub)).bind fun p =>
  if incAlphaBad (incCtx C.input.pub p.1) = true then .ret (.error "joint IN-C owned slot failed") else
  (tableTreeOC lo C.stageTag (incShape C).depth (s.input.h p.1)).bind fun lvH =>
  let hr := (readRoot lvH).getD zeroDig
  (jOpsOC p.2 (rootAbsOps labH hr C.input.lay.hRows C.input.lay.logN)).bind fun tH =>
  let head : EndpointSlotHead := ⟨ar, mr, hr, p.1, tH⟩
  ebind ((proveLoopOC (C.input.bp (incCtx C.input.pub p.1)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
      (incSlotD (lr := lr) U hbij C s p.1) before.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero
      C.input.lay.ns 0 (slotStart head before.owner.pairs before.joint.census)).bind fun x =>
        .ret (liftLocal "joint IN-C owned slot failed" x)) fun sr =>
  ebind (jcStSlotsLoopOC (C.input.bp (incCtx C.input.pub p.1)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
    Fp2.zero Fp2.zero Fp2.zero [] 0 sr.1 {} [] tH) fun native =>
  ebind (.ret (readSlots sr.2 native)) fun r =>
  ebind (openMAHOC lo U hbij C.stageTag 4 C.input.lay.ns s.input.m lvM (incShape C) (incShape C) s.input.a
    (s.input.h p.1) lvA lvH (geoA C.input) (geoH C.input) C.input.lay.logN lr' q C.input.lay.aRows C.input.lay.hRows
    ar hr mr C.input.lay.nFunctionals false C.input.lay.logupSumClaim r) fun opened =>
  ebind (checkTokenEpOC r.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN opened.afterH) fun _ =>
  ebind (pcsStoredOC lvTok (tokShape C) s.token C.tokenRoot r.acc.claims.inp opened.afterH) fun close =>
  ebind (pcsAtOC lo C.stageTag C.input.pub.epLogN elr eq C.tokenRoot C.input.geo.epRows r.acc.claims.inp close
    opened.afterH) fun afterToken =>
  .ret (if (!r.acc.claims.out.isEmpty) = true then .error "unexpected pending IN-C boundary claim" else
    .ok (⟨none, opened.core head sr.1, [close]⟩, r.pairs, r.census, afterToken))

/-- The native IN-C roots at `H`. -/
noncomputable def incRoots (H : HIn → Dig) (C : NativeConfig) (s : NativeSample) : EndpointSlotRoots :=
  ⟨rootOfR lr H C.stageTag (incShape C).depth s.input.a, maskRootOfR lr H C.stageTag C.input.lay.ns s.input.m,
    fun ch => rootOfR lr H C.stageTag (incShape C).depth (s.input.h ch)⟩

/-- The native IN-C openers at `H`. -/
noncomputable def incOpen (H : HIn → Dig) (C : NativeConfig) (s : NativeSample) : OwnedEndpoints.LocalOpenings :=
  ⟨maskFromR lr H C.stageTag U hbij C.input.lay.ns s.input.m, pcsFromR lr H C.stageTag (incShape C) s.input.a,
    fun ch => pcsFromR lr H C.stageTag (incShape C) (s.input.h ch)⟩

/-- `algorithmsR`'s IN-C fields are these. -/
theorem algorithmsR_inc (C : NativeConfig) (s : NativeSample) :
    (algorithmsR lr C U hbij).input = C.input ∧ (algorithmsR lr C U hbij).inRoots s = incRoots (lr := lr) C.H C s
      ∧ (algorithmsR lr C U hbij).inOpen s = incOpen (lr := lr) U hbij C.H C s
      ∧ (algorithmsR lr C U hbij).tokenOpen s = pcsFromR lr C.H C.stageTag (tokShape C) s.token :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The IN-C stage's run is `OwnedEndpoints.inc` at the native algorithms**, on every input, when the stage's checks
are the rule's and `lvTok` is the token table's tree. -/
theorem incStageOC_run (G : QB L → Dig) (C : NativeConfig) (s : NativeSample) (lr' q elr eq : ℕ)
    (hM : C.input.maskVerify = maskFieldR lr C.stageTag 4)
    (hP : ∀ H cm root cl o t, C.input.pcsVerify H cm root cl o t = pcsAtR lr C.stageTag C.input.lay.logN lr' q H root
      (match cm with | .a => C.input.lay.aRows | _ => C.input.lay.hRows) cl o t)
    (hE : ∀ H root cl o t, C.input.epVerify H root cl o t
      = pcsAtR lr C.stageTag C.input.pub.epLogN elr eq H root C.input.geo.epRows cl o t)
    (lvTok : List (Array Dig)) (hTok : lvTok = (tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G)
    (before : WireRun.RunState Committed) :
    (incStageOC lo U hbij C s lvTok lr' q elr eq before).run G
      = OwnedEndpoints.inc (liftH G) C.input (incRoots (lr := lr) (liftH G) C s) (incOpen (lr := lr) U hbij (liftH G) C s)
          (incSlotD (lr := lr) U hbij C s) C.tokenRoot (pcsFromR lr (liftH G) C.stageTag (tokShape C) s.token)
          before := by
  subst hTok
  unfold incStageOC
  simp only [OC.run_bind, OC.run, ebind_run, tableTree_root, Option.getD_some, rootOf_mask, jOpsOC_run,
    apply_ite (OC.run G), jcStSlotsLoopOC_run, checkTokenEpOC_run, pcsStoredOC_run lo G, pcsAtOC_run]
  rw [jcChVecOC_run, proveLoopOC_run]
  unfold OwnedEndpoints.inc ownedIncSlots
  rw [jIncSlotHead_eq]
  dsimp only [incRoots, incOpen]
  simp only [jIncSlots_head]
  unfold headP
  generalize Tr.challengeFp2Vec (liftH G) (runOps (liftH G) before.transcript (incHeadOps C.input
    (rootOfR lr (liftH G) C.stageTag (incShape C).depth s.input.a)
    (maskRootOfR lr (liftH G) C.stageTag C.input.lay.ns s.input.m))) (incHeadDraws C.input.pub) = p
  by_cases hb : incAlphaBad (incCtx C.input.pub p.1) = true
  · rw [ite_eq_left hb, ite_eq_left hb]
    rfl
  rw [ite_eq_right hb, ite_eq_right hb]
  refine bind_congrE' rfl fun sr => ?_
  refine bind_congrE' rfl fun native => ?_
  refine bind_congrE' rfl fun r => ?_
  refine bind_congrE' ?_ fun opened => ?_
  · rw [openMAHOC_run lo U hbij G C.stageTag 4 C.input.lay.ns s.input.m (incShape C) (incShape C) s.input.a s.input.h
      (geoA C.input) (geoH C.input) C.input.lay.logN lr' q C.input.lay.aRows C.input.lay.hRows p.1
      (runOps (liftH G) p.2 (rootAbsOps labH (rootOfR lr (liftH G) C.stageTag (incShape C).depth (s.input.h p.1))
        C.input.lay.hRows C.input.lay.logN))
      C.input.lay.nFunctionals false C.input.lay.logupSumClaim r C.input.checkOpening (fun _ _ => rfl)
      (fun _ _ => rfl) C.input.pcsVerify (fun root cl o t => hP _ .a root cl o t)
      (fun root cl o t => hP _ .h root cl o t), hM]
  refine bind_congrE' rfl fun _ => ?_
  refine bind_congrE' rfl fun close => ?_
  refine bind_congrE' (hE _ _ _ _ _).symm fun afterToken => ?_
  exact ite_congr' rfl (fun _ => rfl) fun _ => rfl

end Stage

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure fixture**: the empty token claim list is refused with no query. -/
theorem ncTok_empty (data n : ℕ) (t : Tr) :
    checkTokenEpOC (L := 64) [] data n t = .ret (.error
      "token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)") := rfl

/-- One token claim with its three parts on rows `[0,1)`, `[1,2)`, `[2,3)` at width `1`. -/
def ncTokClaim : Block.ZClaim :=
  ⟨[⟨0, 0, Fp2.one, []⟩, ⟨1, 0, Fp2.one, []⟩, ⟨2, 0, Fp2.one, []⟩], Fp2.zero⟩

/-- **Fixture**: on that well-placed claim the check runs the opening challenges (not a constant refusal). -/
theorem ncTok_runs (t : Tr) :
    checkTokenEpOC (L := 64) [ncTokClaim] 1 1 t = openingChallengesOC [1] (1 + epMaskRows) (1 + 2) t := by
  unfold checkTokenEpOC
  exact ite_eq_left (by decide)

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Block.ZClaim
  premises cl := cl = [ncTokClaim]
  honestAccepts cl := (∀ t : Tr, checkTokenEpOC (L := 64) cl 1 1 t = openingChallengesOC [1] (1 + epMaskRows) (1 + 2) t)
    ∧ ∀ t : Tr, checkTokenEpOC (L := 64) cl.tail 1 1 t = .ret (.error
      "token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)")

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[ncTokClaim], rfl, ncTok_runs, fun t => ncTok_empty 1 1 t⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLInC
