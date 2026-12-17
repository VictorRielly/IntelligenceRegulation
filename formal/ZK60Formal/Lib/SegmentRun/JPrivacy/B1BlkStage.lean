/-
Route (b1), D110, item 2c, step 5 (part 2d): the block stage's twin.

`blockStageT` is the tagged twin of `QLBlock.blockStageOC`, returning `BlkI` alongside the stage output so the final
receipt verifier twin can re-ask every block-stage step (header absorbs/draws, slot loop, mask verification, and tower
verification) with zero duplicate fresh points.

* `BlkI`: the stage's position information (mask tree offset + levels, header offsets, slot infos, mask prover block
  offsets, and tower `BInfo`).
* **`fgt_blockStageT`**: forgets to `QLBlock.blockStageOC`, with no premise.
* **`honest_blockStageT`**: honest at every oracle, given the leaf count over at most `N` rows, the deployed shape row
  bounds, `64 ≤ L`, and the tower code-log depths at most `64`.

Fixture: a stage whose pre-checks refuse asks nothing; failure control: its result is an error.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1SlotLoop
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1BlockEnd
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1EpReask
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBlock

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1BlkStage

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (GF)
open ZK60.HonestOpen (MTable mTab ofMO toMO_ofMO)
open ZK60.B6b.TowerExec (Role BlockSrc FirstGeo BlockCfg)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample NativeBlockSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open private liftLocal asCore from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC readRoot colLeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC commitAOC commitHOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC maskVerifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (bG nwCommitAOC nwCommitHOC blockSlotsOC towerOpenOC towerStepOC
  blockStageOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (commitRowsWithOC_of_some)
open ZK60.Lib.SegmentRun.JPrivacy.B1Suffix (LeafCnt commitSourceOC_some commitRowsWithOC_rows)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (BInfo b1_get_pfx b1_pfx_app)
open ZK60.Lib.SegmentRun.JPrivacy.B1Stage (towerOpenT fgt_towerOpenT honest_towerOpenT)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlockEnd (towerStepT toOC_towerStepT honest_towerStepT produceBlockTowerT_end
  verifyOfInfo)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCMask (mColsPs maskVerifyOC_reaskOk mvPQ)
open ZK60.Lib.SegmentRun.JPrivacy.B1EpReask (maskProveOC_queries maskProveOC_cols_ok)
open ZK60.Lib.SegmentRun.JPrivacy.B1Slot (SlotI honest_bindC_ofOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1SlotLoop (liftI ebindC proveLoopT fgt_proveLoopT honest_proveLoopT
  proveLoopT_some vLoopT toOC_vLoopT honest_vLoopT fgt_bindC_liftI fgt_ebindC liftI_ok run_ebindC rlog_ebindC
  honest_ebindC)

/-! ## 1. Forgetting and source-commitment helpers -/

section Gen

variable {Q D α β : Type}

theorem b1bs_fgt_bC {γ : Type} {f : β → γ} {A : OC Q D α} {K : α → OC Q D γ} (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (ht : toOC t = A) (hk : ∀ a m, fgt f (k a m) = K a) :
    fgt f (bindC t c k) = A.bind K := by
  rw [fgt_bindC_eq t c k hk, ht]

theorem b1bs_fgt_ebC {ε δ δ' : Type} {S : OC Q D (Except ε α)} {K : α → OC Q D (Except ε β)}
    (T : TOC Q D (Except ε (α × δ))) (c : ℕ) (k : α × δ → ℕ → TOC Q D (Except ε (β × δ')))
    (hT : fgt (Except.map Prod.fst) T = S) (hk : ∀ x m, fgt (Except.map Prod.fst) (k x m) = K x.1) :
    fgt (Except.map Prod.fst) (ebindC T c k) = ebind S K :=
  fgt_ebindC T c k S K hT hk

theorem b1bs_honest_bind {α β : Type} [Inhabited Q] (H : Q → D) (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (log : List Q) (ht : Honest H t log)
    (hk : ∀ a m l, a = t.run H → m = c + (rlog H t).length → l = log ++ rlog H t → Honest H (k a m) l) :
    Honest H (bindC t c k) log :=
  (honest_bindC H t c k log).mpr ⟨ht, hk _ _ _ rfl rfl rfl⟩

theorem b1bs_ebind_ok {ε : Type} (a : α) (K : α → OC Q D (Except ε β)) : ebind (.ret (.ok a)) K = K a := rfl

theorem b1bs_ebind_map {ε γ : Type} (A : OC Q D γ) (f : γ → Except ε α) (K : α → OC Q D (Except ε β)) :
    ebind (A.bind fun x => .ret (f x)) K = A.bind fun x => match f x with
      | .error e => .ret (.error e)
      | .ok a => K a := by
  unfold ebind
  rw [b1_oc_bind_assoc]
  rfl

theorem nwCommitAOC_some {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (Gr : QB L → Dig) (C : NativeConfig)
    (ms : NativeBlockSample) (a : Committed) (h : (nwCommitAOC lo C ms).run Gr = some a) :
    OC.queries Gr (nwCommitAOC lo C ms) =
        OC.queries Gr (treeOC lo (C.towerTags (bG C).a.role) (bG C).a a.oracle.rows a.oracle.salts) ∧
      a.oracle.tree = (treeOC lo (C.towerTags (bG C).a.role) (bG C).a a.oracle.rows a.oracle.salts).run Gr ∧
      a.oracle.shape = (bG C).a ∧ a.oracle.rows.length = (bG C).a.lanes := by
  unfold nwCommitAOC at h ⊢
  cases hp : BlockSources.packSource BlockSources.shieldA ms.a with
  | none => rw [hp] at h; cases h
  | some data =>
      rw [hp] at h
      dsimp only at h ⊢
      exact commitSourceOC_some lo Gr C.towerTags (bG C).a _ ms.aSalt a h

theorem nwCommitHOC_some {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (Gr : QB L → Dig) (C : NativeConfig)
    (ms : NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) (hcm : Committed)
    (h : (nwCommitHOC lo C ms bga).run Gr = some hcm) :
    OC.queries Gr (nwCommitHOC lo C ms bga) =
        OC.queries Gr (treeOC lo (C.towerTags (bG C).h.role) (bG C).h hcm.oracle.rows hcm.oracle.salts) ∧
      hcm.oracle.tree = (treeOC lo (C.towerTags (bG C).h.role) (bG C).h hcm.oracle.rows hcm.oracle.salts).run Gr ∧
      hcm.oracle.shape = (bG C).h ∧ hcm.oracle.rows.length = (bG C).h.lanes := by
  unfold nwCommitHOC at h ⊢
  cases hp : BlockSources.packSource BlockSources.shieldH (ms.h bga) with
  | none => rw [hp] at h; cases h
  | some data =>
      rw [hp] at h
      dsimp only at h ⊢
      unfold commitHOC at h ⊢
      rw [OC.run_bind] at h
      rw [OC.queries_bind]
      cases ho : (QLCommit.commitRowsWithOC lo C.towerTags (bG C).h (bG C).uWords _ ms.hSalt).run Gr with
      | none => rw [ho] at h; cases h
      | some od =>
          rw [ho] at h
          simp only [OC.run, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hq, ht, hs, -⟩ := commitRowsWithOC_of_some lo Gr C.towerTags (bG C).h (bG C).uWords _ ms.hSalt od ho
          refine ⟨?_, ht, hs, commitRowsWithOC_rows lo Gr C.towerTags (bG C).h (bG C).uWords _ ms.hSalt od ho⟩
          rw [queries_ret, List.append_nil]
          exact hq

end Gen

/-! ## 2. The block stage twin -/

section Stage

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- The mask verification's list: the opening's transcript block `o, …, m - 1`, then the mask tree's columns. -/
def maskList (cL off : ℕ) (lv : List (Array Dig)) (o m : ℕ) (mo : Block.MaskOpening) : List ℕ :=
  (List.range (m - o)).map (o + ·) ++ mColsPs cL off lv (toMO mo).columns

/-- Position information exported by a block stage for the final receipt verifier's re-run. -/
structure BlkI where
  offM : ℕ
  lvM : List (Array Dig)
  offRootA : ℕ
  offSq1 : ℕ
  offSq2 : ℕ
  offSq3 : ℕ
  offRootH : ℕ
  slotIs : List SlotI
  offMaskP : ℕ
  endMaskP : ℕ
  bInfo : BInfo
  deriving Inhabited

/-- **The block stage's twin.** Returns the stage result paired with `BlkI` for the verifier re-run. -/
noncomputable def blockStageT (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (cL c : ℕ) :
    TOC (QB L) Dig (Except String ((JFrame × LivePairs × Census × Tr) × BlkI)) :=
  match (C.middle k).preChecks with
  | .error e => ret (.error e)
  | .ok _ =>
  bindC (ofOC (nwCommitAOC lo C (s.middle k))) c fun ca cA =>
  bindC (ofOC (tableTreeOC lo C.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask))) cA fun lvM cM =>
  let ar := (ca.map fun r => r.oracle.root).getD C.blockKey
  let mr := (readRoot lvM).getD zeroDig
  bindC (ofOC (jOpsOC before.transcript (jRootOpsA jSrcAV2 (asCore ar ar mr)))) cM fun t1 c1 =>
  bindC (ofOC (jcSqOC t1)) c1 fun b c2 =>
  bindC (ofOC (jcSqOC b.2)) c2 fun g c3 =>
  bindC (ofOC (jcSqOC g.2)) c3 fun a c4 =>
  let bga := (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1)
  if bad k bga = true then ret (.error "joint block table denominator is zero") else
  bindC (ofOC (nwCommitHOC lo C (s.middle k) bga)) c4 fun ch cH =>
  let hr := (ch.map fun r => r.oracle.root).getD C.blockKey
  let core := asCore ar hr mr
  bindC (ofOC (jOpsOC a.2 (jRootOpsH jSrcHV2 core))) cH fun tH c5 =>
  ebindC (bindC (proveLoopT (C.middle k) (fun _ => (C.middle k).endpointLogN) (selected k.val)
      (fun _ => ConcreteSlots.slotData U hbij (atLog (C.middle k) (C.middle k).endpointLogN) (readBlock U (s.middle k))
        (selected k.val) (ConcreteSlots.scheduledPlane s.prepared (.block k.val)) (s.middle k).mask)
      before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 (C.middle k).geom.slots.length 0
      ⟨[], {}, [], tH, before.owner.pairs, before.joint.census⟩ c5) c5 fun x _ =>
        ret (liftI (liftLocal "joint block owned slot failed") x)) c5 fun ss c6 =>
  bindC (vLoopT (C.middle k) k.val bga.1 bga.2.1 bga.2.2 [] 0 ss.1.1 {} [] tH ss.2 c6) c6 fun nx c7 =>
  match (match nx with
    | .ok r => (.ok (bga, r) : Except String ((Fp2 × Fp2 × Fp2) × List SlotRec × Acc × List (Lane × TermClaim) × Tr))
    | .error e => .error e) with
  | .error e => ret (.error e)
  | .ok native =>
  match OwnedEndpoints.readSlots ss.1.2 native.2 with
  | .error e => ret (.error e)
  | .ok state =>
  if (state.acc.fs ++ state.acc.hostFs).length ≠ (C.middle k).nFunctionals then
    ret (.error "joint block functional count") else
  bindC (ofOC (maskProveOC U hbij (rootFp 9) (rootFp 12) lvM (s.middle k).mask 23
    ((state.acc.fs ++ state.acc.hostFs).map toMF) state.tr)) c7 fun mp c8 =>
  match pathsDepth "M" (C.middle k).maskPath 0 (ofMO mp.1).columns with
  | .error e => ret (.error e)
  | .ok _ =>
  bindC (bindC (reaskL (maskList cL cA lvM c7 c8 (ofMO mp.1)) (maskVerifyOC lo C.stageTag (rootFp 9) (rootFp 12)
      core.maskRoot 23 ((state.acc.fs ++ state.acc.hostFs).map toMF) (toMO (ofMO mp.1)) state.tr)) c8 fun e _ =>
      ret (mapErr (mErrMsg (ofMO mp.1)) e)) c8 fun fm c9 =>
  match fm with
  | .error e => ret (.error e)
  | .ok afterMask =>
  match openingInput BlockSources.mapShieldClaims state.acc.claims.a
    (state.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
  | .error e => ret (.error e)
  | .ok sv =>
  bindC (towerOpenT lo C (s.middle k) ca ch core.aRoot core.hRoot sv.1 sv.2.1 sv.2.2 afterMask c c4 cL c9) c9
    fun o c10 =>
  match o.1 with
  | .error e => ret (.error e)
  | .ok towerBytes =>
  bindC (towerStepT lo C core.aRoot core.hRoot state.acc.claims.a (state.acc.claims.h ++ [(C.middle k).logupSumClaim])
    towerBytes afterMask (o.2.getD default)) c10 fun e _ =>
  ret (match (match e with
      | some t => (.ok t : Except String Tr)
      | none => .error "joint block compact opening did not verify") with
    | .error x => .error x
    | .ok ending =>
      if (!state.acc.claims.inp.isEmpty || !state.acc.claims.out.isEmpty) = true then
        .error "joint block has an unhandled boundary claim"
      else .ok ((⟨core.aRoot, core.hRoot, core.maskRoot, ss.1.1, ofMO mp.1, towerBytes⟩, state.pairs, state.census,
        ending), ⟨cA, lvM, cM, c1, c2, c3, cH, ss.2, c7, c8, o.2.getD default⟩))

/-- **The block stage's twin forgets to `QLBlock.blockStageOC`**, with no premise. -/
theorem fgt_blockStageT (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (cL c : ℕ) :
    fgt (Except.map Prod.fst) (blockStageT lo U hbij C bad s k before cL c) =
      blockStageOC lo U hbij C bad s k before := by
  unfold blockStageT blockStageOC
  rcases (C.middle k).preChecks with e | u
  · rfl
  rw [b1bs_ebind_ok]
  refine b1bs_fgt_bC _ c _ (toOC_ofOC _) fun ca cA => ?_
  refine b1bs_fgt_bC _ cA _ (toOC_ofOC _) fun lvM cM => ?_
  refine b1bs_fgt_bC _ cM _ (toOC_ofOC _) fun t1 c1 => ?_
  refine b1bs_fgt_bC _ c1 _ (toOC_ofOC _) fun b c2 => ?_
  refine b1bs_fgt_bC _ c2 _ (toOC_ofOC _) fun g c3 => ?_
  refine b1bs_fgt_bC _ c3 _ (toOC_ofOC _) fun a c4 => ?_
  dsimp only
  by_cases hbad : bad k (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1) = true
  · simp only [hbad, ↓reduceIte]; rfl
  simp only [hbad, Bool.false_eq_true, ↓reduceIte]
  refine b1bs_fgt_bC _ c4 _ (toOC_ofOC _) fun ch cH => ?_
  refine b1bs_fgt_bC _ cH _ (toOC_ofOC _) fun tH c5 => ?_
  refine b1bs_fgt_ebC _ c5 _ (fgt_bindC_liftI _ c5 _ _ (fgt_proveLoopT _ _ _ _ _ _ _ _ _ _ _ _ c5)) fun ss c6 => ?_
  unfold blockSlotsOC
  rw [b1bs_ebind_map]
  refine b1bs_fgt_bC _ c6 _ (toOC_vLoopT _ _ _ _ _ _ _ _ _ _ _ ss.2 c6) fun nx c7 => ?_
  rcases nx with e | r
  · rfl
  dsimp only
  rcases OwnedEndpoints.readSlots ss.1.2 r with e | state
  · rfl
  dsimp only; rw [b1bs_ebind_ok]
  by_cases hf : (state.acc.fs ++ state.acc.hostFs).length ≠ (C.middle k).nFunctionals
  · rw [ite_eq_left hf, ite_eq_left hf]; rfl
  rw [ite_eq_right hf, ite_eq_right hf]
  refine b1bs_fgt_bC _ c7 _ (toOC_ofOC _) fun mp c8 => ?_
  rw [b1bs_ebind_ok]
  rcases pathsDepth "M" (C.middle k).maskPath 0 (ofMO mp.1).columns with e | u
  · rfl
  dsimp only; rw [b1bs_ebind_ok]
  refine b1bs_fgt_bC _ c8 _ ?_ fun fm c9 => ?_
  · unfold maskFieldOC
    rw [toOC_bindC_eq (G := fun e => OC.ret (mapErr (mErrMsg (ofMO mp.1)) e)) _ c8 _ (fun _ _ => rfl), toOC_reaskL]
  · rcases fm with e | afterMask
    · rfl
    dsimp only
    rcases openingInput BlockSources.mapShieldClaims state.acc.claims.a
        (state.acc.claims.h ++ [(C.middle k).logupSumClaim]) with e | sv
    · rfl
    dsimp only; rw [b1bs_ebind_ok]
    let core := asCore ((ca.map fun r => r.oracle.root).getD C.blockKey)
      ((ch.map fun r => r.oracle.root).getD C.blockKey) ((readRoot lvM).getD zeroDig)
    have hft := fgt_towerOpenT lo C (s.middle k) ca ch core.aRoot core.hRoot sv.1 sv.2.1 sv.2.2 afterMask c c4 cL c9
    unfold fgt at hft
    rw [← hft]
    unfold ebind
    rw [b1_oc_bind_assoc]
    refine fgt_bindC_eq _ c9 _ fun o c10 => ?_
    rcases o.1 with e | towerBytes
    · rfl
    · dsimp only [OC.bind]
      rw [b1_oc_bind_assoc, ← toOC_towerStepT lo C core.aRoot core.hRoot state.acc.claims.a
        (state.acc.claims.h ++ [(C.middle k).logupSumClaim]) towerBytes afterMask (o.2.getD default)]
      refine fgt_bindC_eq _ c10 _ fun e _ => ?_
      rcases e with _ | ending
      · rfl
      · dsimp only [OC.bind]; split_ifs <;> rfl

/-- **The block stage's twin is honest** at every oracle, given the leaf count over at most `N` rows, the row bounds,
`64 ≤ L`, and the tower code-log depths at most `64`. -/
theorem honest_blockStageT (Gr : QB L → Dig) (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed) (cL N c : ℕ) (log : List (QB L))
    (hc : log.length = c)
    (hMaskLC : ∀ i < 2 ^ 12,
      (OC.queries Gr (colLeafOC lo C.stageTag ((mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask).cols i)
        ((mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask).salts i))).length = cL)
    (hLC : LeafCnt lo Gr cL N) (hNA : (bG C).a.lanes ≤ N) (hNH : (bG C).h.lanes ≤ N) (hN2 : (bG C).w2.lanes ≤ N)
    (hN3 : (jCfgV2 C.blockKey C.nttLog).later.w3.lanes ≤ N)
    (hN4 : (jCfgV2 C.blockKey C.nttLog).later.w4.lanes ≤ N)
    (hNM : ((jCfgV2 C.blockKey C.nttLog).later.w4.withRole .baseMask).lanes ≤ N) (h64 : 64 ≤ L)
    (hd : (jCfgV2 C.blockKey C.nttLog).later.w2.codeLog ≤ 64 ∧
      (jCfgV2 C.blockKey C.nttLog).later.w3.codeLog ≤ 64 ∧
      (jCfgV2 C.blockKey C.nttLog).later.w4.codeLog ≤ 64) :
    Honest Gr (blockStageT lo U hbij C bad s k before cL c) log := by
  unfold blockStageT
  rcases (C.middle k).preChecks with e | u
  · trivial
  refine honest_bindC_ofOC Gr _ c _ log fun ca cA logA hca hcA hlogA => ?_
  have hlogA_len : logA.length = cA := by rw [hlogA, List.length_append, hc, hcA]
  refine honest_bindC_ofOC Gr _ cA _ logA fun lvM cM logM hlvM hcM hlogM => ?_
  have hlogM_len : logM.length = cM := by rw [hlogM, List.length_append, hlogA_len, hcM]
  refine honest_bindC_ofOC Gr _ cM _ logM fun t1 c1 log1 _ hc1 hlog1 => ?_
  refine honest_bindC_ofOC Gr _ c1 _ log1 fun b c2 log2 _ hc2 hlog2 => ?_
  refine honest_bindC_ofOC Gr _ c2 _ log2 fun g c3 log3 _ hc3 hlog3 => ?_
  refine honest_bindC_ofOC Gr _ c3 _ log3 fun a c4 log4 _ hc4 hlog4 => ?_
  have hlog4_len : log4.length = c4 := by
    simp only [hlog4, hlog3, hlog2, hlog1, hc4, hc3, hc2, hc1, List.length_append, hlogM_len, Nat.add_assoc]
  have hpfx_M4 : logM <+: log4 := by
    rw [hlog4, hlog3, hlog2, hlog1]; simp only [List.append_assoc]; exact List.prefix_append _ _
  have hpfx_A4 : logA <+: log4 := (hlogM ▸ List.prefix_append logA _).trans hpfx_M4
  dsimp only
  by_cases hbad : bad k (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1) = true
  · rw [ite_eq_left hbad]; trivial
  rw [ite_eq_right hbad]
  set bga := (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1)
  refine honest_bindC_ofOC Gr _ c4 _ log4 fun ch cH logH hch hcH hlogH => ?_
  have hlogH_len : logH.length = cH := by rw [hlogH, List.length_append, hlog4_len, hcH]
  refine honest_bindC_ofOC Gr _ cH _ logH fun tH c5 log5 _ hc5 hlog5 => ?_
  have hlog5_len : log5.length = c5 := by rw [hlog5, List.length_append, hlogH_len, hc5]
  refine b1bs_honest_bind Gr _ c5 _ log5 ?_ fun r5 c6 log6 hr5 hc6 hlog6 => ?_
  · refine b1bs_honest_bind Gr _ c5 _ log5 (honest_proveLoopT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlog5_len) fun _ _ _ _ _ _ => trivial
  cases r5 with
  | error e => trivial
  | ok ss =>
      dsimp only
      have hss : (bindC (proveLoopT (C.middle k) (fun _ => (C.middle k).endpointLogN) (selected k.val)
            (fun _ => ConcreteSlots.slotData U hbij (atLog (C.middle k) (C.middle k).endpointLogN)
              (readBlock U (s.middle k)) (selected k.val)
              (ConcreteSlots.scheduledPlane s.prepared (.block k.val)) (s.middle k).mask)
            before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 (C.middle k).geom.slots.length 0
            ⟨[], {}, [], tH, before.owner.pairs, before.joint.census⟩ c5) c5 fun x _ =>
              ret (liftI (liftLocal "joint block owned slot failed") x)).run Gr = .ok ss := hr5.symm
      rw [run_bindC] at hss
      obtain ⟨⟨slots, st'⟩, hpl, hok_ss⟩ := liftI_ok (liftLocal "joint block owned slot failed")
        (fun _ _ h => by cases h) _ ss hss
      have hss1 : ss.1 = (slots, st') := by unfold liftLocal at hok_ss; exact (Except.ok.inj hok_ss).symm
      have hlog6_eq : log6 = log5 ++ rlog Gr (proveLoopT (C.middle k) (fun _ => (C.middle k).endpointLogN)
          (selected k.val) (fun _ => ConcreteSlots.slotData U hbij (atLog (C.middle k) (C.middle k).endpointLogN)
            (readBlock U (s.middle k)) (selected k.val)
            (ConcreteSlots.scheduledPlane s.prepared (.block k.val)) (s.middle k).mask)
          before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 (C.middle k).geom.slots.length 0
          ⟨[], {}, [], tH, before.owner.pairs, before.joint.census⟩ c5) := by
        rw [hlog6, rlog_bindC, B1Later.b1_rlog_ret, List.append_nil]
      have hslots := proveLoopT_some Gr (C.middle k) _ _ _ _ _ _ _ _ _ 0 _ _ slots st' ss.2 hpl log5 hlog5_len
      have hlog6_len : log6.length = c6 := by rw [hlog6, List.length_append, hlog5_len, hc6]
      refine b1bs_honest_bind Gr _ c6 _ log6 ?_ fun nx c7 log7 _ hc7 hlog7 => ?_
      · rw [hss1, hlog6_eq]
        exact honest_vLoopT Gr (C.middle k) k.val _ _ _ [] 0 slots {} [] tH ss.2 c6 _ hslots.1
      have hlog7_len : log7.length = c7 := by rw [hlog7, List.length_append, hlog6_len, hc7]
      have hpfx_57 : log5 <+: log7 := (hlog6 ▸ List.prefix_append log5 _).trans (hlog7 ▸ List.prefix_append log6 _)
      have hpfx_H7 : logH <+: log7 := (hlog5 ▸ List.prefix_append logH _).trans hpfx_57
      have hpfx_M7 : logM <+: log7 := hpfx_M4.trans ((hlogH ▸ List.prefix_append log4 _).trans hpfx_H7)
      have hpfx_A7 : logA <+: log7 := hpfx_A4.trans ((hlogH ▸ List.prefix_append log4 _).trans hpfx_H7)
      rcases nx with e | r
      · trivial
      dsimp only
      rcases OwnedEndpoints.readSlots ss.1.2 r with e | state
      · trivial
      dsimp only
      by_cases hf : (state.acc.fs ++ state.acc.hostFs).length ≠ (C.middle k).nFunctionals
      · rw [ite_eq_left hf]; trivial
      rw [ite_eq_right hf]
      refine honest_bindC_ofOC Gr _ c7 _ log7 fun mp c8 log8 hmp hc8 hlog8 => ?_
      have hlog8_len : log8.length = c8 := by rw [hlog8, List.length_append, hlog7_len, hc8]
      rcases pathsDepth "M" (C.middle k).maskPath 0 (ofMO mp.1).columns with e | u
      · trivial
      dsimp only
      refine b1bs_honest_bind Gr _ c8 _ log8 ?_ fun fm c9 log9 _ hc9 hlog9 => ?_
      · refine b1bs_honest_bind Gr _ c8 _ log8 ?_ fun _ _ _ _ _ _ => trivial
        refine honest_reaskL Gr _ _ _ ?_
        unfold maskList
        rw [hc8, hmp, hlvM, toMO_ofMO, Nat.add_sub_cancel_left]
        have hmq := maskProveOC_queries U hbij Gr
          ((tableTreeOC lo C.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)).run Gr)
          (s.middle k).mask 23 ((state.acc.fs ++ state.acc.hostFs).map toMF) state.tr
        rw [hmq]
        refine maskVerifyOC_reaskOk lo Gr C.stageTag (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) (rootFp 9)
          (rootFp 12) _ 23 _ _ state.tr c7 log8 (fun i hi => ?_) cL hMaskLC h64 cA (fun x q hx => ?_)
          (maskProveOC_cols_ok lo U hbij Gr C.stageTag (s.middle k).mask 23 _ state.tr)
        · rw [← hmq] at hi ⊢
          rw [hlog8, hlvM, B1Later.b1_getElem?_off _ _ _ _ hlog7_len]
        · have hm_get : logM[cA + x]? = some q := by
            rw [hlogM, B1Later.b1_getElem?_off _ _ _ _ hlogA_len]; exact hx
          exact b1_get_pfx (hpfx_M7.trans (hlog8 ▸ List.prefix_append log7 _)) hm_get
      have hlog9_len : log9.length = c9 := by rw [hlog9, List.length_append, hlog8_len, hc9]
      have hpfx_79 : log7 <+: log9 := (hlog8 ▸ List.prefix_append log7 _).trans (hlog9 ▸ List.prefix_append log8 _)
      rcases fm with e | afterMask
      · trivial
      dsimp only
      rcases hsv : openingInput BlockSources.mapShieldClaims state.acc.claims.a
          (state.acc.claims.h ++ [(C.middle k).logupSumClaim]) with e | sv
      · trivial
      dsimp only
      cases ca with
      | none =>
          refine b1bs_honest_bind Gr _ c9 _ log9 (by unfold towerOpenT; trivial) fun o _ _ ho _ _ => ?_
          rw [ho]; unfold towerOpenT; dsimp only [run]; trivial
      | some aCm =>
        cases ch with
        | none =>
            refine b1bs_honest_bind Gr _ c9 _ log9 (by unfold towerOpenT; trivial) fun o _ _ ho _ _ => ?_
            rw [ho]; unfold towerOpenT; dsimp only [run]; trivial
        | some hCm =>
            obtain ⟨hqA, htA, _, hrA⟩ := nwCommitAOC_some lo Gr C (s.middle k) aCm hca.symm
            obtain ⟨hqH, htH, _, hrH⟩ := nwCommitHOC_some lo Gr C (s.middle k) bga hCm hch.symm
            have hlogA_at : ∀ x q,
                (OC.queries Gr (treeOC lo (C.towerTags (bG C).a.role) (bG C).a aCm.oracle.rows aCm.oracle.salts))[x]? = some q →
                log9[c + x]? = some q := fun x q hx => by
              have h1 : logA[c + x]? = some q := by
                rw [hlogA, B1Later.b1_getElem?_off _ _ _ _ hc, hqA]; exact hx
              exact b1_get_pfx (hpfx_A7.trans hpfx_79) h1
            have hlogH_at : ∀ x q,
                (OC.queries Gr (treeOC lo (C.towerTags (bG C).h.role) (bG C).h hCm.oracle.rows hCm.oracle.salts))[x]? = some q →
                log9[c4 + x]? = some q := fun x q hx => by
              have h1 : logH[c4 + x]? = some q := by
                rw [hlogH, B1Later.b1_getElem?_off _ _ _ _ hlog4_len, hqH]; exact hx
              exact b1_get_pfx (hpfx_H7.trans hpfx_79) h1
            refine b1bs_honest_bind Gr _ c9 _ log9
              (honest_towerOpenT lo Gr C (s.middle k) aCm hCm _ _ sv.1 sv.2.1 sv.2.2 afterMask c c4 cL N c9 log9
                hlog9_len htA htH hrA hrH hlogA_at hlogH_at hLC hNA hNH hN2 hN3 hN4 hNM h64 hd)
              fun o c10 log10 ho hc10 hlog10 => ?_
            rcases o with ⟨e | towerBytes, biOpt⟩
            · trivial
            dsimp only
            refine b1bs_honest_bind Gr _ c10 _ log10 ?_ fun _ _ _ _ _ _ => trivial
            refine honest_towerStepT lo Gr C _ _ state.acc.claims.a (state.acc.claims.h ++ [(C.middle k).logupSumClaim])
              towerBytes afterMask (biOpt.getD default) log10 fun hs bal sc hsl hm => ?_
            unfold openingInput at hsv
            rw [hsl] at hsv
            dsimp only [Bind.bind, Except.bind] at hsv
            cases hbal : balanceOk bal
            · simp only [hbal, Bool.not_false, ↓reduceIte] at hsv; cases hsv
            simp only [hbal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm, Except.ok.injEq] at hsv
            subst hsv
            have ho' := ho.symm
            unfold towerOpenT at ho'
            dsimp only at ho'
            split_ifs at ho' with g1 g2
            · cases ho'
            · cases ho'
            · rw [run_bindC] at ho'
              cases hpbt : (B1Block.produceBlockTowerT lo C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) aCm hCm sc
                  afterMask (s.middle k).tower c c4 cL c9).run Gr with
              | none => rw [hpbt] at ho'; cases ho'
              | some out =>
                  rw [hpbt] at ho'
                  obtain ⟨rfl, rfl⟩ := ho'
                  have hg1 := g1; push Not at hg1
                  have hg2 := g2; push Not at hg2
                  obtain ⟨hAroot, hHroot⟩ := hg1
                  obtain ⟨hva, hvh⟩ := hg2
                  obtain ⟨L9, hL9, hHT, hpre⟩ := produceBlockTowerT_end lo Gr C.towerTags (bG C)
                    (jCfgV2 C.blockKey C.nttLog) aCm hCm sc afterMask (s.middle k).tower c c4 cL N c9 log9
                    hlog9_len htA htH hrA hrH hlogA_at hlogH_at hLC hNA hNH hN2 hN3 hN4 hNM h64 hd out hpbt
                  refine ⟨L9, hL9, ?_, ?_⟩
                  · rwa [hAroot, hHroot, hva, hvh] at hHT
                  · rw [hAroot, hHroot, hva, hvh] at hpre
                    rw [hlog10]
                    unfold towerOpenT
                    dsimp only
                    rw [ite_eq_right g1, ite_eq_right g2, rlog_bindC, B1Later.b1_rlog_ret, List.append_nil]
                    exact hpre

end Stage

/-! ## 3. Non-vacuity: refused pre-checks fixture and failure control -/

section NonVac

/-- **Non-vacuity**: `maskList` concatenates the transcript block indices and mask column indices; failure control:
at `o = m` and empty columns, `maskList` is empty, whereas at `o = 0, m = 2` it has length `2`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises p := p.1 = 0 ∧ p.2 = 2
  honestAccepts p :=
    (maskList 1 0 [] p.1 p.2 ⟨[], [], []⟩).length = 2 ∧
    (maskList 1 0 [] p.2 p.2 ⟨[], [], []⟩).length = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0, 2), ⟨rfl, rfl⟩, by decide, by decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1BlkStage
