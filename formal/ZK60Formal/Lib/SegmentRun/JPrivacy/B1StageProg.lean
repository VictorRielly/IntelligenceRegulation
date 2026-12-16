/-
Route (b1), D110: fixed-schedule `PProg` models and compositional `SliceSpecJ` proofs for all 28 stages of
Profile J v2:
1. Shared stage helpers: exact-schedule `trAbsOpsSliceSpecJ_exact`, stage header absorb pair lists
   (`rootAbsPairs`, `incHeadPairs`, `jStagePairs`, `jRootAPairs`, `jRootHPairs`, `outcHeadPairs`),
   `StgSame` reference slot lengths (`167`, `1258`, `290`), and `openMAHFixedProg_run`;
2. Stage `IN-C` (`jIncFixedProgGen` / `jIncFixedProg` + `jIncSliceSpecJ_gen` / `jIncSliceSpecJ`);
3. Interior block `k : Fin 26` (`jBlkFixedProgGen` / `jBlkFixedProg` + `jBlkSliceSpecJ_gen` / `jBlkSliceSpecJ`)
   and inductive 26-block chain (`jBlkChainFixedProg` + `jBlkChainSliceSpecJ`);
4. Stage `OUT-C` (`jOutcFixedProgGen` / `jOutcFixedProg` + `jOutcSliceSpecJ_gen` / `jOutcSliceSpecJ`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTopB
import ZK60Formal.HonestShieldZKFixedSegs

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1StageProg

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ZKHonest ZK60.HonestShield
open ZK60.HonestOpen (Table MTable mTab)
open ZK60.B6b.TowerExec (BlockSrc FirstGeo SiteJ)
open ZK60.J (blocks sites Lane Stage)
open ZK60.J.Run (jBindOps jStageOps jIncSel jOutcSel)
open ZK60.J.Blk (JFrame jSrcAV2 jSrcHV2 shpAV2 shpHV2 laterV2 jRootOpsA jRootOpsH srcOps selected
  labDataRows labCodeLog labPads)
open ZK60.ProtocolClassify (StgSame shdP_U shdP_hbij labRunStage labRunBlock abLabShape)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner)
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open private asCore from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR pathOfR bMaskR bOpenR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (rootAbsOps incHeadOps)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outcHeadOps)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity

/-! ## 1. Shared Helpers, Stage Header Absorb Lists, and `openMAHFixedProg_run` -/

section Helpers

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Carry an invariant fact `P` through any `SliceSpecJ`. -/
private theorem keepFact {α : Type} {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α}
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (P : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (h : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched pre post) :
    SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched
      (fun H v => P H v ∧ pre H v) (fun H v a => P H v ∧ post H v a) :=
  h.congr rfl le_rfl le_rfl le_rfl rfl (fun _ ht => ht) (fun _ _ hp => hp.2) (fun _ _ _ hp hr => ⟨hp.1, hr⟩)

private theorem trChainAfterVec_pos {b n : ℕ} (s : TrChainState b) (hn : 0 < n) :
    trChainAfterVec b s n = trChainTip b n hn := by
  unfold trChainAfterVec; exact dite_eq_right (Nat.ne_of_gt hn)

/-- Exact-schedule `SliceSpecJ` for `trAbsOpsFixedProg`, eliminating the existential schedule. -/
theorem trAbsOpsSliceSpecJ_exact {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag)
    (ops : List (List UInt8 × List UInt8)) (hlab : ∀ p ∈ ops, p.1.length ≤ 64)
    (t : Tr) (base : ℕ) (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) :
    SliceSpecJ Lq depS cs (trAbsOpsFixedProg Lq hL20 tk t ops hlab)
      base ops.length ops.length 0 0 st
      (trStateUpd st tk (trChainAfterVec base (st tk) ops.length))
      (fun _ => False) (absVecSchedJ tk base (st tk).trTip)
      (fun _ v => t.state = v (st tk).trTip)
      (fun _ v t' => t'.state = v (trChainAfterVec base (st tk) ops.length).trTip
        ∧ t'.counter = t.counter ∧ (ops ≠ [] → t'.key = tk.key)) := by
  obtain ⟨sc, hsc, hspec⟩ := trAbsOpsFixedSliceSpecJ hL20 depS cs tk ops hlab t base st htip
  exact sliceSpecJ_congrSched hspec hsc

/-- Pos-tag digest formed from two consecutive `v` entries (`v i`, `v (i + 1)`). -/
def posTagOfVJ (v : ℕ → Dig) (i : ℕ) : Dig :=
  ⟨(challengeFp2Of (v i)).toBytes ++ (challengeFp2Of (v (i + 1))).toBytes,
    by simp [Exec.Block.fp2_toBytes_length]⟩

/-- Post-`posTagKeyed` transcript state: `trTip` preserved, `afterPosTag = true`. -/
def trChainAfterPos (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true) :
    TrChainState (base + 2) :=
  ⟨true, st.trTip, fun _ => by have := st.htip_lt htip; omega, true, fun _ => rfl⟩

/-- `SliceSpecJ.seq` with automatic `trStateCast` on `stOut` (keeps `len₁, len₂, len` opaque in the cast proof). -/
theorem sliceSpecJ_seqCast {α β : Type} {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α} {f : α → PProg (QB Lq) Dig β}
    {base len₁ len₂ len nT₁ nT₂ nT nL₁ nL₂ nL nN₁ nN₂ nN : ℕ}
    {stIn : JTrTag → TrChainState base}
    {stMid : JTrTag → TrChainState (base + len₁)}
    {stOut : JTrTag → TrChainState (base + len)}
    {trees₁ trees₂ trees : JTreeId → Prop}
    {sched₁ sched₂ : ℕ → RawPtSpecJ}
    {pre pre' : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {mid : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    {post post' : (QB Lq → Dig) → (ℕ → Dig) → β → Prop}
    (hlen : len₁ + len₂ = len)
    (h1 : SliceSpecJ Lq depS cs p base len₁ nT₁ nL₁ nN₁ stIn stMid trees₁ sched₁ pre mid)
    (h2 : ∀ a, SliceSpecJ Lq depS cs (f a) (base + len₁) len₂ nT₂ nL₂ nN₂ stMid
      (trStateCast (by omega : base + len = base + len₁ + len₂) stOut) trees₂ sched₂
      (fun H v => mid H v a) post)
    (hdisj : ∀ t, trees₁ t → ¬ trees₂ t)
    (hT : nT₁ + nT₂ ≤ nT) (hL : nL₁ + nL₂ ≤ nL) (hN : nN₁ + nN₂ ≤ nN)
    (htr : ∀ t, trees₁ t ∨ trees₂ t → trees t)
    (hpre : ∀ H v, pre' H v → pre H v)
    (hpost : ∀ H v b, pre' H v → post H v b → post' H v b) :
    SliceSpecJ Lq depS cs (p.andThen f) base len nT nL nN stIn stOut trees
      (spliceSchedJ (base + len₁) sched₁ sched₂) pre' post' :=
  h1.seq h2 hdisj hlen hT hL hN
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    htr hpre hpost

private theorem trStateCast_comp {a b c : ℕ} (h1 : a = b) (h2 : b = c) (st : JTrTag → TrChainState a) :
    trStateCast h2 (trStateCast h1 st) = trStateCast (h1.trans h2) st := by
  funext tk; apply TrChainState.ext <;> rfl

private theorem trStateCast_eq_of {a b c : ℕ} {h1 : a = c} {h2 : b = c}
    {st₁ : JTrTag → TrChainState a} {st₂ : JTrTag → TrChainState b}
    (h : ∀ tk, (st₁ tk).hasTip = (st₂ tk).hasTip ∧ (st₁ tk).trTip = (st₂ tk).trTip ∧
      (st₁ tk).afterPosTag = (st₂ tk).afterPosTag) :
    trStateCast h1 st₁ = trStateCast h2 st₂ := by
  funext tk; exact TrChainState.ext (h tk).1 (h tk).2.1 (h tk).2.2

private theorem trStateCast_trTip {a b : ℕ} (h : a = b) (st : JTrTag → TrChainState a) (tk : JTrTag) :
    (trStateCast h st tk).trTip = (st tk).trTip := rfl

/-- Map the return value of a `SliceSpecJ` via `.andThen fun a => .ret (g a)` without expanding `len`. -/
theorem sliceSpecJ_mapRet {α β : Type} {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α} (g : α → β)
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre pre' : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {mid : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    {post : (QB Lq → Dig) → (ℕ → Dig) → β → Prop}
    (h : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched pre mid)
    (hpre : ∀ H v, pre' H v → pre H v)
    (hpost : ∀ H v a, pre' H v → mid H v a → post H v (g a)) :
    SliceSpecJ Lq depS cs (p.andThen fun a => .ret (g a)) base len nT nL nN stIn stOut trees sched pre' post :=
  sliceSpecJ_congrSched
    ((keepFact pre' h).seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (stOut := stOut)
      (fun a =>
        retSliceSpecJ (g a) (base + len) stOut
          (fun H v => pre' H v ∧ mid H v a) post
          (fun H v hp => hpost H v a hp.1 hp.2)
          (fun _ => .absorb .stage 0))
      (fun _ _ hf => False.elim hf) rfl le_rfl le_rfl le_rfl
      (fun _ => by dsimp only [trStateKeep, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
      (fun _ ht => by rcases ht with ht | hf; exact ht; exact False.elim hf)
      (fun H v hp => ⟨hp, hpre H v hp⟩) (fun _ _ _ _ hr => hr))
    (fun _ _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

/-- Reference `IN-C` `BlockParams` from `QLTopB.cCfg`. -/
def jIncP0 : BlockParams := cCfg.input.bp (incCtx cCfg.input.pub [])

theorem slotsFixedLen_jIncP0 : slotsFixedLen jIncP0 0 4 = 167 := by decide

theorem slotsFixedLen_cBlkP : slotsFixedLen cBlkP 0 23 = 1258 := by decide

theorem slotsFixedLen_cOutcP : slotsFixedLen cCfg.output.bp 0 8 = 290 := by decide

theorem openMAH_inc_len : openMAHFixedLen 4 3 41 3 4 76 4 shdP_stgPrm.nQ = 338 := by decide

theorem openMAH_outc_len : openMAHFixedLen 8 29 76 16 10 38 5 shdP_stgPrm.nQ = 389 := by decide

theorem tokAudit_len : openingAuditFixedLen 1 6 1 shdP_epPrm.nQ = 73 := by decide

theorem blkMask_len : zkBMaskFixedLen 23 = 115 := by decide

private theorem leBytes_lenS (k n : ℕ) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

private theorem le64_lenS (u : UInt64) : (le64 u).length = 8 := by
  simp [le64, leBytes_lenS]

/-- The 3 absorb pairs of `QLInC.rootAbsOps`. -/
def rootAbsPairs (label : List UInt8) (root : Dig) (rows logCols : ℕ) : List (List UInt8 × List UInt8) :=
  [(label, root.toList), (labRows, le64 (UInt64.ofNat rows)), (labLogCols, le64 (UInt64.ofNat logCols))]

theorem rootAbsPairs_lab64 (label : List UInt8) (hlab : label.length ≤ 64) (root : Dig) (rows logCols : ℕ) :
    ∀ p ∈ rootAbsPairs label root rows logCols, p.1.length ≤ 64 := by
  intro p hp
  simp only [rootAbsPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hlab
  · dsimp only; decide
  · dsimp only; decide

theorem rootAbsPairs_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (label : List UInt8) (hlab : label.length ≤ 64)
    (root : Dig) (rows logCols : ℕ) :
    ∀ p ∈ rootAbsPairs label root rows logCols, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [rootAbsPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · dsimp only; rw [List.Vector.toList_length]; omega
  · have : labRows.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labLogCols.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega

theorem rootAbsPairs_foldl_eq (H : HIn → Dig) (t : Tr) (label : List UInt8) (root : Dig) (rows logCols : ℕ) :
    (rootAbsPairs label root rows logCols).foldl (fun t p => t.absorb H p.1 p.2) t =
      runOps H t (rootAbsOps label root rows logCols) := rfl

/-- The 6 absorb pairs of `QLInC.incHeadOps`. -/
def incHeadPairs (V : IncV) (ar mr : Dig) : List (List UInt8 × List UInt8) :=
  [(labRunStage, le64 0), (labRunBlock, V.pub.embDigest.toList),
   (labA, ar.toList), (labRows, le64 (UInt64.ofNat V.lay.aRows)),
   (labLogCols, le64 (UInt64.ofNat V.lay.logN)), (labM, mr.toList)]

theorem incHeadPairs_lab64 (V : IncV) (ar mr : Dig) :
    ∀ p ∈ incHeadPairs V ar mr, p.1.length ≤ 64 := by
  intro p hp
  simp only [incHeadPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

theorem incHeadPairs_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (V : IncV) (ar mr : Dig) :
    ∀ p ∈ incHeadPairs V ar mr, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [incHeadPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have : labRunStage.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labRunBlock.length ≤ 64 := by decide
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : labA.length ≤ 64 := by decide
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : labRows.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labLogCols.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labM.length ≤ 64 := by decide
    dsimp only; rw [List.Vector.toList_length]; omega

theorem incHeadPairs_foldl_eq (H : HIn → Dig) (t : Tr) (V : IncV) (ar mr : Dig) :
    (incHeadPairs V ar mr).foldl (fun t p => t.absorb H p.1 p.2) t =
      runOps H t (incHeadOps V ar mr) := rfl

/-- The 2 absorb pairs of `jStageOps`. -/
def jStagePairs (k : ℕ) (d : Dig) : List (List UInt8 × List UInt8) :=
  [(labRunStage, le64 (UInt64.ofNat (k + 1))), (labRunBlock, d.toList)]

theorem jStagePairs_lab64 (k : ℕ) (d : Dig) :
    ∀ p ∈ jStagePairs k d, p.1.length ≤ 64 := by
  intro p hp
  simp only [jStagePairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> (dsimp only; decide)

theorem jStagePairs_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (k : ℕ) (d : Dig) :
    ∀ p ∈ jStagePairs k d, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [jStagePairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have : labRunStage.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labRunBlock.length ≤ 64 := by decide
    dsimp only; rw [List.Vector.toList_length]; omega

theorem jStagePairs_foldl_eq (H : HIn → Dig) (t : Tr) (k : ℕ) (d : Dig) :
    (jStagePairs k d).foldl (fun t p => t.absorb H p.1 p.2) t =
      runOps H t (jStageOps k d) := rfl

/-- The 6 absorb pairs of `srcOps`. -/
def srcPairs (label : List UInt8) (root : Dig) (s : ZK60.J.Blk.SrcShape) : List (List UInt8 × List UInt8) :=
  [(label, root.toList), (labRows, le64 (UInt64.ofNat s.lanes)),
   (labLogCols, le64 (UInt64.ofNat s.widthLog)), (labDataRows, le64 (UInt64.ofNat s.dataRows)),
   (labCodeLog, le64 (UInt64.ofNat s.codeLog)), (labPads, le64 (UInt64.ofNat s.pads))]

/-- The 7 absorb pairs of `jRootOpsA jSrcAV2 (asCore ar ar mr)`. -/
def jRootAPairs (ar mr : Dig) : List (List UInt8 × List UInt8) :=
  [(labA, ar.toList), (labRows, le64 (UInt64.ofNat jSrcAV2.lanes)),
   (labLogCols, le64 (UInt64.ofNat jSrcAV2.widthLog)), (labDataRows, le64 (UInt64.ofNat jSrcAV2.dataRows)),
   (labCodeLog, le64 (UInt64.ofNat jSrcAV2.codeLog)), (labPads, le64 (UInt64.ofNat jSrcAV2.pads)),
   (labM, mr.toList)]

theorem jRootAPairs_lab64 (ar mr : Dig) : ∀ p ∈ jRootAPairs ar mr, p.1.length ≤ 64 := by
  intro p hp
  simp only [jRootAPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

theorem jRootAPairs_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (ar mr : Dig) :
    ∀ p ∈ jRootAPairs ar mr, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [jRootAPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have : labA.length ≤ 64 := by decide
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : labRows.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labLogCols.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labDataRows.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labCodeLog.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labPads.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labM.length ≤ 64 := by decide
    dsimp only; rw [List.Vector.toList_length]; omega

theorem jRootAPairs_foldl_eq (H : HIn → Dig) (t : Tr) (ar mr : Dig) :
    (jRootAPairs ar mr).foldl (fun t p => t.absorb H p.1 p.2) t =
      runOps H t (jRootOpsA jSrcAV2 (asCore ar ar mr)) := rfl

/-- The 6 absorb pairs of `jRootOpsH jSrcHV2 (asCore ar hr mr)`. -/
def jRootHPairs (hr : Dig) : List (List UInt8 × List UInt8) :=
  srcPairs labH hr jSrcHV2

theorem jRootHPairs_lab64 (hr : Dig) : ∀ p ∈ jRootHPairs hr, p.1.length ≤ 64 := by
  intro p hp
  simp only [jRootHPairs, srcPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

theorem jRootHPairs_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (hr : Dig) :
    ∀ p ∈ jRootHPairs hr, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [jRootHPairs, srcPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have : labH.length ≤ 64 := by decide
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : labRows.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labLogCols.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labDataRows.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labCodeLog.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labPads.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega

theorem jRootHPairs_foldl_eq (H : HIn → Dig) (t : Tr) (ar hr mr : Dig) :
    (jRootHPairs hr).foldl (fun t p => t.absorb H p.1 p.2) t =
      runOps H t (jRootOpsH jSrcHV2 (asCore ar hr mr)) := rfl

/-- The 6 absorb pairs of `QLOutC.outcHeadOps`. -/
def outcHeadPairs (V : OutcV) (ar mr : Dig) : List (List UInt8 × List UInt8) :=
  [(labRunStage, le64 (UInt64.ofNat V.stageIndex)), (labRunBlock, V.pub.wDigest.toList),
   (labA, ar.toList), (labRows, le64 (UInt64.ofNat V.bp.aRows)),
   (labLogCols, le64 (UInt64.ofNat V.bp.logCols)), (labM, mr.toList)]

theorem outcHeadPairs_lab64 (V : OutcV) (ar mr : Dig) :
    ∀ p ∈ outcHeadPairs V ar mr, p.1.length ≤ 64 := by
  intro p hp
  simp only [outcHeadPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

theorem outcHeadPairs_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (V : OutcV) (ar mr : Dig) :
    ∀ p ∈ outcHeadPairs V ar mr, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [outcHeadPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have : labRunStage.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labRunBlock.length ≤ 64 := by decide
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : labA.length ≤ 64 := by decide
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : labRows.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labLogCols.length ≤ 64 := by decide
    dsimp only; rw [le64_lenS]; omega
  · have : labM.length ≤ 64 := by decide
    dsimp only; rw [List.Vector.toList_length]; omega

theorem outcHeadPairs_foldl_eq (H : HIn → Dig) (t : Tr) (V : OutcV) (ar mr : Dig) :
    (outcHeadPairs V ar mr).foldl (fun t p => t.absorb H p.1 p.2) t =
      runOps H t (outcHeadOps V ar mr) := rfl

private theorem idxLoop_key (H : HIn → Dig) (dom : ℕ) :
    ∀ (fuel : ℕ) (t0 : Tr) (rem : ℕ) (acc : List ℕ), (idxLoop H dom fuel t0 rem acc).2.key = t0.key
  | 0, _, _, _ => rfl
  | fuel + 1, t0, rem, acc => by
    unfold idxLoop
    split_ifs
    · rfl
    · rfl
    · exact idxLoop_key H dom fuel (t0.squeeze H).2 (rem - 4) _

private theorem challengeIndices_key (H : HIn → Dig) (dom count : ℕ) (t0 : Tr) :
    ((t0.challengeIndices H count dom).getD ([], t0)).2.key = t0.key := by
  unfold Tr.challengeIndices
  split_ifs
  · exact idxLoop_key H dom count t0 count []
  · rfl

private theorem bMaskR_key (H : HIn → Dig) (tag : MTag) (M : MTable) (S : ℕ)
    (fs : List Exec.Block.MaskFunctional) (t : Tr) :
    (bMaskR lrV2 H tag shdP_U shdP_hbij M S fs t).2.key = t.key := by
  have hkeyCh : ∀ (n : ℕ) (t0 : Tr), (t0.challengeFp2Vec H n).2.key = t0.key := by
    intro n; induction n with | zero => intro _; rfl | succ _ ih => intro _; exact ih _
  have h1 : (HonestOpen.mT2 H shdP_U shdP_hbij (rootFp 9) M S (fs.map toMF) t).key = t.key := by
    unfold HonestOpen.mT2 HonestOpen.mT1
    exact hkeyCh (2 * S + 2) _
  have h2 : (bMaskR lrV2 H tag shdP_U shdP_hbij M S fs t).2 =
      (HonestOpen.mIdx H shdP_U shdP_hbij (rootFp 9) M S (fs.map toMF) t).2 := rfl
  rw [h2]
  unfold HonestOpen.mIdx
  exact (challengeIndices_key H mDom mQ _).trans h1

private theorem bOpenR_key (H : HIn → Dig) (tag : MTag) (prm : PcsPrm) (depth : ℕ)
    (T : Table) (cl : List Exec.Block.ZClaim) (t : Tr) :
    (bOpenR lrV2 H tag prm depth T cl t).2.key = t.key := by
  have hkeyAbs : ∀ (vs : List (List Fp2)) (t0 : Tr), (absorbVecs H vs t0).key = t0.key := by
    intro vs; induction vs with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
  have hkeyCh : ∀ (n : ℕ) (t0 : Tr), (t0.challengeFp2Vec H n).2.key = t0.key := by
    intro n; induction n with | zero => intro _; rfl | succ _ ih => intro _; exact ih _
  have hkeyRhos : ∀ (rows : ℕ) (gs : List (List Fp2 × List (List Fp2 × Fp2))) (t0 : Tr),
      (zkRhosAux H rows gs t0).2.2.key = t0.key := by
    intro rows gs; induction gs with
    | nil => intro t0; exact hkeyCh rows t0
    | cons g _ ih => intro t0; exact (ih _).trans (hkeyCh g.2.length t0)
  have h1 : (HonestOpen.pT2 H prm T (cl.map toZClaim) t).key = t.key := by
    unfold HonestOpen.pT2 HonestOpen.pRhos
    change (absorbVecs H _ _).key = t.key
    rw [hkeyAbs, hkeyRhos]
  unfold bOpenR LeafRuleProver.pcsProveR HonestOpen.pIdx
  exact (challengeIndices_key H prm.nn prm.nQ _).trans h1

/-- Exact `.run` lemma for `openMAHFixedProg` against `bMaskR lrV2`, `checkOpeningExec`, and `bOpenR lrV2`. -/
theorem openMAHFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ) (hprmFit : prm.n + prm.qPad ≤ 20000)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table)
    (hrowsA : rowsA = TA.rows.length) (hgrA : gA.rows = rowsA) (hggA : gA.groups = nGroupsA)
    (hrowsH : rowsH = TH.rows.length) (hgrH : gH.rows = rowsH) (hggH : gH.groups = nGroupsH)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (st : SlotCursor)
    (htKey : st.tr.key = JTrTag.stage.key) (G : QB Lq → Dig)
    (hsumA : ∀ og, auditClaims st.acc.claims.a (2 ^ prm.logCols) gA.rows gA.siteRows gA.sumRows gA.prox = .ok () →
      openingGroupsAt st.acc.claims.a prm.logCols = .ok og → og.length = gA.groups → (og.map Prod.snd).sum = nClaimsA)
    (hsumH : ∀ og, auditClaims (st.acc.claims.h ++ [logup]) (2 ^ prm.logCols) gH.rows gH.siteRows gH.sumRows gH.prox = .ok () →
      openingGroupsAt (st.acc.claims.h ++ [logup]) prm.logCols = .ok og → og.length = gH.groups → (og.map Prod.snd).sum = nClaimsH)
    (htreeM : ∀ (j : ℕ) (hj : j < 2 ^ 12), treeM.path j hj = pathOfR lrV2 (liftH G) tag 12 (mTab S (cosetPt (rootFp 12)) M) j)
    (htreeA : ∀ (j : ℕ) (hj : j < 2 ^ depth), treeA.path j hj = pathOfR lrV2 (liftH G) tag depth TA j)
    (htreeH : ∀ (j : ℕ) (hj : j < 2 ^ depth), treeH.path j hj = pathOfR lrV2 (liftH G) tag depth TH j)
    (hfs : (st.acc.fs ++ st.acc.hostFs).length = nF)
    (houtOk : outStage = true → st.acc.claims.out.isEmpty = true) :
    let fs := st.acc.fs ++ st.acc.hostFs
    let mR := bMaskR lrV2 (liftH G) tag shdP_U shdP_hbij M S fs st.tr
    let res := (openMAHFixedProg Lq hL20 shdP_U shdP_hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M TA TH treeM treeA treeH nF outStage logup true st).run G
    match checkOpeningExec (liftH G) gA prm.logCols st.acc.claims.a mR.2 with
    | .error _ => res.1 = none
    | .ok () =>
      let aR := bOpenR lrV2 (liftH G) tag prm depth TA st.acc.claims.a mR.2
      match checkOpeningExec (liftH G) gH prm.logCols (st.acc.claims.h ++ [logup]) aR.2 with
      | .error _ => res.1 = none
      | .ok () =>
        let hR := bOpenR lrV2 (liftH G) tag prm depth TH (st.acc.claims.h ++ [logup]) aR.2
        res = (some ⟨mR.1, aR.1, hR.1, mR.2, aR.2, hR.2⟩, hR.2) := by
  dsimp only
  have hmOk : (true && decide ((st.acc.fs ++ st.acc.hostFs).length = nF)) = true := by
    simp [hfs]
  have haOk : (true && !(outStage && !st.acc.claims.out.isEmpty)) = true := by
    cases outStage with
    | false => rfl
    | true => simp [houtOk rfl]
  have hfitPcs := pcsCombVec_fit hL20 prm hprmFit
  have hM := zkBMaskFixedProg_runR Lq hL20 tag JTrTag.stage.key shdP_U shdP_hbij M S treeM
    (st.acc.fs ++ st.acc.hostFs) st.tr htKey G (polyWords_fit_maskQ hL20 _) (polyWords_fit_maskProx hL20 _) htreeM
  have hmKey : (bMaskR lrV2 (liftH G) tag shdP_U shdP_hbij M S (st.acc.fs ++ st.acc.hostFs) st.tr).2.key = JTrTag.stage.key :=
    (bMaskR_key (liftH G) tag M S _ st.tr).trans htKey
  have hA := openingAuditFixedProg_runR Lq hL20 tag JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA hnn hnQ
    gA TA hrowsA hgrA hggA treeA st.acc.claims.a _ hmKey G hfitPcs.1 hfitPcs.2 hsumA htreeA
  dsimp only at hA
  unfold openMAHFixedProg
  simp only [hmOk, haOk, PProg.run_andThen]
  rw [hM]
  cases hcA : checkOpeningExec (liftH G) gA prm.logCols st.acc.claims.a
      (bMaskR lrV2 (liftH G) tag shdP_U shdP_hbij M S (st.acc.fs ++ st.acc.hostFs) st.tr).2 with
  | error e =>
    rw [hcA] at hA
    dsimp only [PProg.run]
    rw [hA]
  | ok u =>
    cases u
    rw [hcA] at hA
    rw [hA]
    dsimp only [Option.isSome_some]
    have haKey : (bOpenR lrV2 (liftH G) tag prm depth TA st.acc.claims.a _).2.key = JTrTag.stage.key :=
      (bOpenR_key (liftH G) tag prm depth TA _ _).trans hmKey
    have hH := openingAuditFixedProg_runR Lq hL20 tag JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH hnn hnQ
      gH TH hrowsH hgrH hggH treeH (st.acc.claims.h ++ [logup]) _ haKey G hfitPcs.1 hfitPcs.2 hsumH htreeH
    dsimp only at hH
    cases hcH : checkOpeningExec (liftH G) gH prm.logCols (st.acc.claims.h ++ [logup])
        (bOpenR lrV2 (liftH G) tag prm depth TA st.acc.claims.a _).2 with
    | error e =>
      rw [hcH] at hH
      dsimp only [PProg.run]
      rw [hH]
    | ok u' =>
      cases u'
      rw [hcH] at hH
      rw [hH]; rfl

end Helpers

/-! ## 2. Fixed-Schedule Stage `IN-C` (`jIncFixedProg`) -/

section IncStage

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Stage output type shared by IN-C, Block `k`, and OUT-C:
`Option (nextState × emittedFrame × endPosTag)` paired with the stage's final transcript `Tr`. -/
abbrev JStageOut := Option (WireRun.RunState Committed × Frame × Dig) × Tr

/-- Sub-program 1 of IN-C (`4` `.pt`s): `posTagKeyed` (2) + `jBindOpsFixedProg` (2). -/
def jIncBindProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (C : NativeConfig)
    (before : WireRun.RunState Committed) : PProg (QB Lq) Dig (Dig × Tr) :=
  (posTagKeyed Lq (by omega) JTrTag.stage.key before.transcript).andThen fun wireStart =>
  (jBindOpsFixedProg Lq hL20 before.transcript (C.statementDigest before.binding) before.owner.sourceSeal.root).andThen fun tBind =>
    .ret (wireStart, tBind)

def jIncBindSchedJ (base tip jRootIdx : ℕ) : ℕ → RawPtSpecJ :=
  spliceSchedJ (base + 2)
    (rawPtSpecToJ .stage jV2StageTag.node ∘ fun j => if j = base then .squeeze tip else .squeeze base)
    (fun j => if j = base + 2 then .absorbJStmt tip else .absorbJRoot jRootIdx)

theorem jIncBindSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig) (before : WireRun.RunState Committed)
    (base jRootIdx : ℕ) (hrootLt : jRootIdx < base) (st : JTrTag → TrChainState base)
    (htip : (st .stage).hasTip = true) (hnoPos : (st .stage).afterPosTag = false)
    (hge : (st .stage).trTip ≤ jRootIdx) :
    SliceSpecJ Lq depS cs (jIncBindProg Lq hL20 C before)
      base 4 4 0 0 st (trStateUpd st .stage (trChainTip base 4 (by decide)))
      (fun _ => False) (jIncBindSchedJ base (st .stage).trTip jRootIdx)
      (fun _ v => before.transcript.state = v (st .stage).trTip ∧ before.owner.sourceSeal.root = v jRootIdx)
      (fun _ v r => r.1 = posTagOfVJ v base ∧ r.2.key = JTrTag.stage.key ∧ r.2.state = v (base + 3)) := by
  let b1 := base + 2
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainAfterPos base (st .stage) htip)
  let stEnd : JTrTag → TrChainState (base + 4) := trStateUpd st .stage (trChainTip base 4 (by decide))
  unfold jIncBindProg jIncBindSchedJ
  have h1 := keepFact (fun _ v => before.transcript.state = v (st .stage).trTip ∧ before.owner.sourceSeal.root = v jRootIdx)
    (posTagSliceSpecJ (by omega) depS cs .stage before.transcript base st htip hnoPos)
  refine SliceSpecJ.seq (len₂ := 2) (nT₂ := 2) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by omega) stEnd) h1 (fun wireStart => ?_)
    (fun _ hf => False.elim hf) (by omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp, hp.1⟩) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = (st .stage).trTip := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have h2 := jBindOpsSliceSpecJ hL20 depS cs before.transcript (C.statementDigest before.binding)
    before.owner.sourceSeal.root b1 jRootIdx (by omega) st1 htip1 (by rw [htip1_val]; exact hge)
  rw [htip1_val] at h2
  have h2k := keepFact (fun _ v => wireStart = posTagOfVJ v base) h2
  refine sliceSpecJ_congrSched (h2k.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun tBind =>
    retSliceSpecJ (wireStart, tBind) (b1 + 2) (trStateUpd st1 .stage (trChainTip b1 2 (by decide)))
      (fun _ v => wireStart = posTagOfVJ v base ∧ tBind.key = some jV2StageTranscript ∧
        tBind.state = v (b1 + 1) ∧ tBind.counter = before.transcript.counter)
      (fun _ v r => r.1 = posTagOfVJ v base ∧ r.2.key = JTrTag.stage.key ∧ r.2.state = v (base + 3))
      (fun _ _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩) (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        exact ⟨rfl, rfl, rfl⟩
      · simp only [stEnd, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp.2, hp.1⟩) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

/-- Sub-program 2 of IN-C: commit `A` (`tidA`) + commit `M` (`tidM`) + `incHeadPairs` (6) + 15 draws. -/
noncomputable def jIncAMHeadProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeConfig) (s : NativeSample) (tBind : Tr) :
    PProg (QB Lq) Dig (MerkleLevels (jTreeDepth tidA) × MerkleLevels (jTreeDepth tidM) × List Fp2 × Tr) :=
  (commitTableFixedProg Lq hL20 cs tidA s.input.a).andThen fun treeA =>
  (commitTableFixedProg Lq hL20 cs tidM (mTab 4 (cosetPt (rootFp 12)) s.input.m)).andThen fun treeM =>
  (trAbsOpsFixedProg Lq hL20 .stage tBind (incHeadPairs C.input treeA.getRoot treeM.getRoot)
    (incHeadPairs_lab64 C.input _ _)).andThen fun t1 =>
  (trChallengeFp2VecKeyed Lq (by omega) JTrTag.stage.key 15 t1).andThen fun rCh =>
    .ret (treeA, treeM, rCh.1, rCh.2)

def jIncAMHeadLen (tidA tidM : JTreeId) : ℕ :=
  treePtLen tidA + treePtLen tidM + 21

def jIncAMHeadSchedGen (tidA tidM : JTreeId) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + treePtLen tidA
  let b2 := b1 + treePtLen tidM
  let b3 := b2 + 6
  spliceSchedJ b1 (jMerkleSched tidA jV2StageTag.node base) <|
  spliceSchedJ b2 (jMerkleSched tidM jV2StageTag.node b1) <|
  spliceSchedJ b3 (absVecSchedJ .stage b2 tip) <|
  (rawPtSpecToJ .stage jV2StageTag.node ∘ squeezeVecSched b3 (b3 - 1))

theorem jIncAMHeadSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM : JTreeId) (hAM : tidA ≠ tidM)
    (C : NativeConfig) (s : NativeSample) (tBind : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let len := jIncAMHeadLen tidA tidM
    SliceSpecJ Lq depS cs (jIncAMHeadProg Lq hL20 cs tidA tidM C s tBind)
      base len 21 (2 ^ jTreeDepth tidA + 2 ^ jTreeDepth tidM)
      ((2 ^ jTreeDepth tidA - 1) + (2 ^ jTreeDepth tidM - 1))
      st (trStateUpd st .stage (trChainTip base len (by unfold len jIncAMHeadLen; omega)))
      (fun t => t = tidA ∨ t = tidM) (jIncAMHeadSchedGen tidA tidM base (st .stage).trTip)
      (fun _ v => tBind.state = v (st .stage).trTip)
      (fun _ v r => r.1 = levelsOfV v (jTreeDepth tidA) base ∧
        r.2.1 = levelsOfV v (jTreeDepth tidM) (base + treePtLen tidA) ∧
        r.2.2.2.state = v (base + len - 1)) := by
  intro len
  let b1 := base + treePtLen tidA
  let b2 := b1 + treePtLen tidM
  let b3 := b2 + 6
  let st1 : JTrTag → TrChainState b1 := trStateKeep (treePtLen tidA) st
  let st2 : JTrTag → TrChainState b2 := trStateKeep (treePtLen tidM) st1
  let st3 : JTrTag → TrChainState b3 := trStateUpd st2 .stage (trChainAfterVec b2 (st2 .stage) 6)
  let stEnd : JTrTag → TrChainState (base + len) :=
    trStateUpd st .stage (trChainTip base len (by unfold len jIncAMHeadLen; omega))
  unfold jIncAMHeadProg jIncAMHeadSchedGen
  have h1 := keepFact (fun _ v => tBind.state = v (st .stage).trTip)
    (commitTableSliceSpecJ hL20 depS cs tidA s.input.a base st (fun _ v => tBind.state = v (st .stage).trTip))
  refine SliceSpecJ.seq (len₂ := treePtLen tidM + 21) (nT₂ := 21)
    (nL₂ := 2 ^ jTreeDepth tidM) (nN₂ := 2 ^ jTreeDepth tidM - 1)
    (stOut₂ := trStateCast (by unfold len jIncAMHeadLen; omega) stEnd)
    (trees₂ := fun t => t = tidM) h1 (fun treeA => ?_)
    (fun t h1' h2' => by rw [h1'] at h2'; exact hAM h2')
    (by unfold len jIncAMHeadLen; omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr h)
    (fun _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ hr => hr)
  have h2 := keepFact (fun _ v => tBind.state = v (st .stage).trTip ∧ treeA = levelsOfV v (jTreeDepth tidA) base)
    (commitTableSliceSpecJ hL20 depS cs tidM (mTab 4 (cosetPt (rootFp 12)) s.input.m) b1 st1
      (fun _ v => tBind.state = v (st .stage).trTip ∧ treeA = levelsOfV v (jTreeDepth tidA) base))
  refine SliceSpecJ.seq (len₂ := 21) (nT₂ := 21) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by unfold len jIncAMHeadLen; omega) stEnd) h2 (fun treeM => ?_)
    (fun _ _ hf => False.elim hf) (by omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | hf; exact h; exact False.elim hf)
    (fun _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.1, hp.2.1⟩) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .stage).hasTip = true := htip
  have htip2_val : (st2 .stage).trTip = (st .stage).trTip := rfl
  have h30 := trAbsOpsSliceSpecJ_exact hL20 depS cs .stage (incHeadPairs C.input treeA.getRoot treeM.getRoot)
    (incHeadPairs_lab64 C.input _ _) tBind b2 st2 htip2
  rw [htip2_val] at h30
  have h3 := keepFact (fun _ v => treeA = levelsOfV v (jTreeDepth tidA) base ∧
      treeM = levelsOfV v (jTreeDepth tidM) b1) h30
  refine SliceSpecJ.seq (len₂ := 15) (nT₂ := 15) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by dsimp only [len]; unfold jIncAMHeadLen; omega) stEnd) h3 (fun t1 => ?_)
    (fun _ hf => False.elim hf) (by rfl) (le_of_eq rfl) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨⟨hp.1.2, hp.2.1⟩, hp.1.1⟩) (fun _ _ _ _ hr => hr)
  have htip3 : (st3 .stage).hasTip = true := by
    dsimp only [st3]; rw [trStateUpd_self]; rfl
  have hnoPos3 : (st3 .stage).afterPosTag = false := by
    dsimp only [st3]; rw [trStateUpd_self]; rfl
  have htip3_val : (st3 .stage).trTip = b3 - 1 := by
    dsimp only [st3]; rw [trStateUpd_self, trChainAfterVec_pos _ (by decide)]; rfl
  have h40 := trChallengeFp2VecSliceSpecJ (by omega) depS cs .stage 15 t1 b3 st3 htip3 hnoPos3
  rw [htip3_val] at h40
  have h4 := keepFact (fun _ v => treeA = levelsOfV v (jTreeDepth tidA) base ∧
      treeM = levelsOfV v (jTreeDepth tidM) b1) h40
  refine sliceSpecJ_congrSched (h4.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun rCh =>
    retSliceSpecJ (treeA, treeM, rCh.1, rCh.2) (b3 + 15)
      (trStateUpd st3 .stage (trChainAfterVec b3 (st3 .stage) 15))
      (fun _ v => (treeA = levelsOfV v (jTreeDepth tidA) base ∧ treeM = levelsOfV v (jTreeDepth tidM) b1) ∧
        rCh.1 = (List.range 15).map (fun k => challengeFp2Of (v (b3 + k))) ∧
        rCh.2.state = v (trChainAfterVec b3 (st3 .stage) 15).trTip)
      (fun _ v r => r.1 = levelsOfV v (jTreeDepth tidA) base ∧ r.2.1 = levelsOfV v (jTreeDepth tidM) b1 ∧
        r.2.2.2.state = v (base + len - 1))
      (fun _ _ hr => ⟨hr.1.1, hr.1.2, by
        have ht : (trChainAfterVec b3 (st3 .stage) 15).trTip = base + len - 1 := by
          rw [trChainAfterVec_pos _ (by decide)]; dsimp only [trChainTip, b3, b2, b1, len]; unfold jIncAMHeadLen; omega
        rw [ht] at hr; exact hr.2.2⟩)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        rw [trChainAfterVec_pos _ (by decide)]
        refine ⟨rfl, ?_, rfl⟩
        dsimp only [trChainTip, b3, b2, b1, len]; unfold jIncAMHeadLen; omega
      · simp only [stEnd, st3, st2, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp.1, by
      have hlen6 : (incHeadPairs C.input treeA.getRoot treeM.getRoot).length = 6 := rfl
      have ht : (trChainAfterVec b2 (st2 .stage) (incHeadPairs C.input treeA.getRoot treeM.getRoot).length).trTip = b3 - 1 := by
        rw [hlen6, trChainAfterVec_pos _ (by decide)]; rfl
      rw [ht] at hp; exact hp.2.1⟩)
    (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

/-- Sub-program 3 of IN-C: commit `H` (`tidH`) + `rootAbsPairs labH` (3) + `ownedSlotsFixedProg` (4 slots, `167`). -/
noncomputable def jIncSlotsProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (active : Bool) (ar mr : Dig) (ch : List Fp2) (tCh : Tr) :
    PProg (QB Lq) Dig (MerkleLevels (jTreeDepth tidH) × EndpointSlotHead × Option (List SlotProof × SlotCursor) × Tr) :=
  (commitTableFixedProg Lq hL20 cs tidH (s.input.h ch)).andThen fun treeH =>
  (trAbsOpsFixedProg Lq hL20 .stage tCh (rootAbsPairs labH treeH.getRoot C.input.lay.hRows C.input.lay.logN)
    (rootAbsPairs_lab64 labH (by decide) _ _ _)).andThen fun tH =>
  (ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
    ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch) before.owner.sourceSeal.prepared .inC
    Fp2.zero Fp2.zero Fp2.zero 4 active 0
    (slotStart ⟨ar, mr, treeH.getRoot, ch, tH⟩ before.owner.pairs before.joint.census)).andThen fun rSl =>
    .ret (treeH, ⟨ar, mr, treeH.getRoot, ch, tH⟩, rSl.1, rSl.2)

def jIncSlotsLen (tidH : JTreeId) : ℕ :=
  treePtLen tidH + 3 + 167

def jIncSlotsSchedGen (tidH : JTreeId) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + treePtLen tidH
  let b2 := b1 + 3
  spliceSchedJ b1 (jMerkleSched tidH jV2StageTag.node base) <|
  spliceSchedJ b2 (absVecSchedJ .stage b1 tip) <|
  (rawPtSpecToJ .stage jV2StageTag.node ∘ slotsFixedSched jIncP0 0 4 b2 (b2 - 1))

theorem jIncSlotsSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (tCh : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let len := jIncSlotsLen tidH
    SliceSpecJ Lq depS cs (jIncSlotsProg Lq hL20 cs tidH C s before active ar mr ch tCh)
      base len 170 (2 ^ jTreeDepth tidH) (2 ^ jTreeDepth tidH - 1)
      st (trStateUpd st .stage (trChainTip base len (by unfold len jIncSlotsLen; omega)))
      (fun t => t = tidH) (jIncSlotsSchedGen tidH base (st .stage).trTip)
      (fun _ v => tCh.state = v (st .stage).trTip)
      (fun _ v r => r.1 = levelsOfV v (jTreeDepth tidH) base ∧ r.2.2.2.state = v (base + len - 1) ∧
        ∀ sps cur', r.2.2.1 = some (sps, cur') → cur'.tr = r.2.2.2) := by
  intro len
  let b1 := base + treePtLen tidH
  let b2 := b1 + 3
  let st1 : JTrTag → TrChainState b1 := trStateKeep (treePtLen tidH) st
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .stage (trChainAfterVec b1 (st1 .stage) 3)
  let stEnd : JTrTag → TrChainState (base + len) :=
    trStateUpd st .stage (trChainTip base len (by unfold len jIncSlotsLen; omega))
  unfold jIncSlotsProg jIncSlotsSchedGen
  have h1 := keepFact (fun _ v => tCh.state = v (st .stage).trTip)
    (commitTableSliceSpecJ hL20 depS cs tidH (s.input.h ch) base st (fun _ v => tCh.state = v (st .stage).trTip))
  refine SliceSpecJ.seq (len₂ := 170) (nT₂ := 170) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by unfold len jIncSlotsLen; omega) stEnd) h1 (fun treeH => ?_)
    (fun _ _ hf => False.elim hf) (by unfold len jIncSlotsLen; omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | hf; exact h; exact False.elim hf)
    (fun _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := htip
  have htip1_val : (st1 .stage).trTip = (st .stage).trTip := rfl
  have h20 := trAbsOpsSliceSpecJ_exact hL20 depS cs .stage
    (rootAbsPairs labH treeH.getRoot C.input.lay.hRows C.input.lay.logN)
    (rootAbsPairs_lab64 labH (by decide) _ _ _) tCh b1 st1 htip1
  rw [htip1_val] at h20
  have h2 := keepFact (fun _ v => treeH = levelsOfV v (jTreeDepth tidH) base) h20
  refine SliceSpecJ.seq (len₂ := 167) (nT₂ := 167) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by dsimp only [len]; unfold jIncSlotsLen; omega) stEnd) h2 (fun tH => ?_)
    (fun _ hf => False.elim hf) (by rfl) (le_of_eq rfl) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp.2.1, hp.1⟩) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .stage).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have hnoPos2 : (st2 .stage).afterPosTag = false := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .stage).trTip = b2 - 1 := by
    dsimp only [st2]; rw [trStateUpd_self, trChainAfterVec_pos _ (by decide)]; rfl
  have hslLen : slotsFixedLen (C.input.bp (incCtx C.input.pub ch)) 0 4 = 167 := by
    rw [slotsFixedLen_of_stgSame (hStg _)]; exact slotsFixedLen_jIncP0
  have hslSched : slotsFixedSched (C.input.bp (incCtx C.input.pub ch)) 0 4 b2 (b2 - 1) =
      slotsFixedSched jIncP0 0 4 b2 (b2 - 1) :=
    slotsFixedSched_of_stgSame (hStg _) 0 4 b2 (b2 - 1)
  have h30 := ownedSlotsSliceSpecJ hL20 depS cs (C.input.bp (incCtx C.input.pub ch))
    (incElog C.input.pub C.input.geo.bLogN) jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch)
    before.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 b2 active
    (slotStart ⟨ar, mr, treeH.getRoot, ch, tH⟩ before.owner.pairs before.joint.census) st2 htip2 hnoPos2
  rw [htip2_val, hslSched] at h30
  have h31 := h30.congr (stOut' := trStateUpd st2 .stage (trChainTip b2 167 (by decide)))
    hslLen (by rw [hslLen]) le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        rw [trChainAfterVec_pos _ (by rw [hslLen]; decide)]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip, hslLen]
      · dsimp only [trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;> simp only [TrChainState.cast])
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => by
      have ht : (trChainAfterVec b2 (st2 .stage) (slotsFixedLen (C.input.bp (incCtx C.input.pub ch)) 0 4)).trTip = b2 + 167 - 1 := by
        rw [trChainAfterVec_pos _ (by rw [hslLen]; decide)]; simp only [trChainTip, hslLen]
      rw [ht] at hr; exact hr)
  have h3 := keepFact (fun _ v => treeH = levelsOfV v (jTreeDepth tidH) base) h31
  refine sliceSpecJ_congrSched (h3.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun rSl =>
    retSliceSpecJ (treeH, (⟨ar, mr, treeH.getRoot, ch, tH⟩ : EndpointSlotHead), rSl.1, rSl.2) (b2 + 167)
      (trStateUpd st2 .stage (trChainTip b2 167 (by decide)))
      (fun _ v => treeH = levelsOfV v (jTreeDepth tidH) base ∧
        rSl.2.state = v (b2 + 167 - 1) ∧ ∀ sps cur', rSl.1 = some (sps, cur') → cur'.tr = rSl.2)
      (fun _ v r => r.1 = levelsOfV v (jTreeDepth tidH) base ∧ r.2.2.2.state = v (base + len - 1) ∧
        ∀ sps cur', r.2.2.1 = some (sps, cur') → cur'.tr = r.2.2.2)
      (fun _ _ hr => ⟨hr.1, by rw [show base + len - 1 = b2 + 167 - 1 by dsimp only [len, b2, b1]; unfold jIncSlotsLen; omega]; exact hr.2.1, hr.2.2⟩)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        refine ⟨rfl, ?_, rfl⟩; dsimp only [trChainTip, b2, b1, len]; unfold jIncSlotsLen; omega
      · simp only [stEnd, st2, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp.1, by
      have hlen3 : (rootAbsPairs labH treeH.getRoot C.input.lay.hRows C.input.lay.logN).length = 3 := rfl
      have ht : (trChainAfterVec b1 (st1 .stage) (rootAbsPairs labH treeH.getRoot C.input.lay.hRows C.input.lay.logN).length).trTip = b2 - 1 := by
        rw [hlen3, trChainAfterVec_pos _ (by decide)]; rfl
      rw [ht] at hp; exact hp.2.1⟩)
    (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

/-- Pure assembly helper for IN-C final `.ret`. -/
def jIncAssemble (C : NativeConfig) (before : WireRun.RunState Committed) (tBind : Tr)
    (wireStart endTag : Dig) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (rMAH : Option OwnedEndpoints.Opened)
    (rTok : Option Exec.Block.OpeningZk) (trEnd : Tr) : JStageOut :=
  match rSl with
  | none => (none, trEnd)
  | some (sps, cur') =>
    match rMAH with
    | none => (none, trEnd)
    | some opened =>
      match rTok with
      | none => (none, trEnd)
      | some close =>
        if cur'.acc.claims.out.isEmpty then
          let seg : StageSeg := ⟨none, opened.core head sps, [close]⟩
          let openedSt : WireRun.RunState Committed :=
            ⟨before.cursor, tBind, before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩
          match encodeInJPure (InWire.jInStageGeom C.input) seg before.owner.sourceSeal.root before.binding wireStart endTag with
          | .ok frame => (some (stateAfter openedSt Cursor.inC.next cur'.pairs cur'.census trEnd, frame, endTag), trEnd)
          | .error _ => (none, trEnd)
        else (none, trEnd)

private theorem jIncAssemble_snd (C : NativeConfig) (before : WireRun.RunState Committed) (tBind : Tr)
    (wireStart endTag : Dig) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (rMAH : Option OwnedEndpoints.Opened)
    (rTok : Option Exec.Block.OpeningZk) (trEnd : Tr) :
    (jIncAssemble C before tBind wireStart endTag head rSl rMAH rTok trEnd).2 = trEnd := by
  unfold jIncAssemble
  cases rSl with
  | none => rfl
  | some p =>
    cases rMAH with
    | none => rfl
    | some opened =>
      cases rTok with
      | none => rfl
      | some close =>
        dsimp only
        split
        · cases encodeInJPure (InWire.jInStageGeom C.input) _ _ _ _ _ <;> rfl
        · rfl

private theorem jIncAssemble_some (C : NativeConfig) (before : WireRun.RunState Committed) (tBind : Tr)
    (wireStart endTag : Dig) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (rMAH : Option OwnedEndpoints.Opened)
    (rTok : Option Exec.Block.OpeningZk) (trEnd : Tr)
    (st' : WireRun.RunState Committed) (f : Frame) (e : Dig)
    (heq : (jIncAssemble C before tBind wireStart endTag head rSl rMAH rTok trEnd).1 = some (st', f, e)) :
    st'.transcript = trEnd ∧ e = endTag := by
  unfold jIncAssemble at heq
  cases rSl with
  | none => cases heq
  | some p =>
    cases rMAH with
    | none => cases heq
    | some opened =>
      cases rTok with
      | none => cases heq
      | some close =>
        dsimp only at heq
        split at heq
        · cases henc : encodeInJPure (InWire.jInStageGeom C.input)
              ⟨none, opened.core head p.1, [close]⟩ before.owner.sourceSeal.root before.binding wireStart endTag with
          | error _ => rw [henc] at heq; cases heq
          | ok fr => rw [henc] at heq; cases heq; exact ⟨rfl, rfl⟩
        · cases heq

/-- Sub-program 4 of IN-C (`413` `.pt`s): `openMAHFixedProg` (338) + `openingAuditFixedProg Tok` (73) + `posTagKeyed` (2). -/
noncomputable def jIncOpenEndProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (treeTok : MerkleLevels 11) (treeA treeH : MerkleLevels 14) (treeM : MerkleLevels 12)
    (wireStart : Dig) (tBind : Tr) (ch : List Fp2) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (trSl : Tr) :
    PProg (QB Lq) Dig JStageOut :=
  let cur1 : SlotCursor := match rSl with
    | some (_, cur') => cur'
    | none => { slotStart head before.owner.pairs before.joint.census with tr := trSl }
  (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA C.input) (QLInC.geoH C.input) s.input.m s.input.a (s.input.h ch)
      treeM treeA treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl.isSome cur1).andThen fun rMAH =>
  (openingAuditFixedProg Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1
      shdP_epOpenGeom s.token treeTok (rSl.isSome && rMAH.1.isSome)
      (tokenEpHdrOk cur1.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
      cur1.acc.claims.inp rMAH.2).andThen fun rTok =>
  (posTagKeyed Lq (by omega) JTrTag.stage.key rTok.2).andThen fun endTag =>
    .ret (jIncAssemble C before tBind wireStart endTag head rSl rMAH.1 rTok.1 rTok.2)

def jIncOpenEndSchedJ (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 338
  let b2 := b1 + 73
  spliceSchedJ b1 (openMAHFixedSched 4 3 41 3 4 76 4 256 base tip) <|
  spliceSchedJ b2 (rawPtSpecToJ .stage jV2StageTag.node ∘ openingAuditFixedSched 1 6 1 256 b1 (b1 - 1)) <|
  (rawPtSpecToJ .stage jV2StageTag.node ∘ fun j => if j = b2 then .squeeze (b2 - 1) else .squeeze b2)

theorem jIncOpenEndSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig) (s : NativeSample)
    (before : WireRun.RunState Committed) (treeTok : MerkleLevels 11)
    (treeA treeH : MerkleLevels 14) (treeM : MerkleLevels 12)
    (wireStart : Dig) (tBind : Tr) (ch : List Fp2) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (trSl : Tr)
    (base : ℕ) (st : JTrTag → TrChainState base)
    (htip : (st .stage).hasTip = true) (hnoPos : (st .stage).afterPosTag = false) :
    let stEnd : JTrTag → TrChainState (base + 413) :=
      trStateUpd st .stage (trChainAfterPos (base + 411) (trChainTip base 411 (by decide)) rfl)
    SliceSpecJ Lq depS cs
      (jIncOpenEndProg Lq hL20 C s before treeTok treeA treeH treeM wireStart tBind ch head rSl trSl)
      base 413 413 0 0 st stEnd (fun _ => False) (jIncOpenEndSchedJ base (st .stage).trTip)
      (fun _ v => trSl.state = v (st .stage).trTip ∧ ∀ sps cur', rSl = some (sps, cur') → cur'.tr = trSl)
      (fun _ v res => res.2.state = v (base + 410) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + 411)) := by
  intro stEnd
  let b1 := base + 338
  let b2 := b1 + 73
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base 338 (by decide))
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .stage (trChainTip b1 73 (by decide))
  unfold jIncOpenEndProg jIncOpenEndSchedJ
  let cur1 : SlotCursor := match rSl with
    | some (_, cur') => cur'
    | none => { slotStart head before.owner.pairs before.joint.census with tr := trSl }
  have h1 := openMAHSliceSpecJ hL20 depS cs shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
    (QLInC.geoA C.input) (QLInC.geoH C.input) s.input.m s.input.a (s.input.h ch)
    treeM treeA treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl.isSome cur1 base st htip hnoPos
  refine SliceSpecJ.seq (len₂ := 75) (nT₂ := 75) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by omega) stEnd)
    (h1.congr (stOut' := st1) openMAH_inc_len (by rw [openMAH_inc_len]) le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .stage
        · subst htk; dsimp only [st1, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip, openMAH_inc_len]
        · dsimp only [st1, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp only [TrChainState.cast])
      (fun _ h => h)
      (fun _ _ hp => by
        have hcur1Tr : cur1.tr = trSl := by
          dsimp only [cur1]
          cases h : rSl with
          | none => rfl
          | some p => exact hp.2 p.1 p.2 h
        rw [hcur1Tr]; exact hp.1)
      (fun _ _ _ _ hr => by rwa [openMAH_inc_len] at hr))
    (fun rMAH => ?_) (fun _ hf => False.elim hf) (by omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 .stage).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = b1 - 1 := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have h20 := openingAuditSliceSpecJ hL20 depS cs shdP_epPrm 11 1 6 1 shdP_epOpenGeom s.token treeTok
    (rSl.isSome && rMAH.1.isSome) (tokenEpHdrOk cur1.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
    cur1.acc.claims.inp rMAH.2 b1 st1 htip1 hnoPos1
  rw [htip1_val] at h20
  have h2 := h20.congr (stOut' := st2) tokAudit_len (by rw [tokAudit_len]) le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [st2, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip, tokAudit_len]
      · dsimp only [st2, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;> simp only [TrChainState.cast])
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => by rwa [tokAudit_len] at hr)
  refine SliceSpecJ.seq (len₂ := 2) (nT₂ := 2) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by omega) stEnd) h2 (fun rTok => ?_) (fun _ hf => False.elim hf)
    (by omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .stage).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have hnoPos2 : (st2 .stage).afterPosTag = false := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .stage).trTip = b2 - 1 := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have h30 := posTagSliceSpecJ (by omega) depS cs .stage rTok.2 b2 st2 htip2 hnoPos2
  have h3 := keepFact (fun _ v => rTok.2.state = v (b2 - 1)) h30
  refine sliceSpecJ_congrSched (h3.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun endTag =>
    retSliceSpecJ (jIncAssemble C before tBind wireStart endTag head rSl rMAH.1 rTok.1 rTok.2) (b2 + 2)
      (trStateUpd st2 .stage (trChainAfterPos b2 (st2 .stage) htip2))
      (fun _ v => rTok.2.state = v (b2 - 1) ∧ endTag = posTagOfVJ v b2)
      (fun _ v res => res.2.state = v (base + 410) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + 411))
      (fun _ _ hr => by
        have hst := jIncAssemble_snd C before tBind wireStart endTag head rSl rMAH.1 rTok.1 rTok.2
        refine ⟨by rw [hst, show base + 410 = b2 - 1 by omega]; exact hr.1, fun st' f e heq => ?_⟩
        rw [hst]
        have ⟨htr, he⟩ := jIncAssemble_some C before tBind wireStart endTag head rSl rMAH.1 rTok.1 rTok.2 st' f e heq
        exact ⟨htr, by rw [he, show base + 411 = b2 by omega]; exact hr.2⟩)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        exact ⟨rfl, by dsimp only [trChainAfterPos]; rw [htip2_val]; rfl, rfl⟩
      · simp only [stEnd, st2, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp, by rw [htip2_val]; exact hp⟩) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)]; dsimp only [Function.comp_apply]; rw [htip2_val])

/-- Full Stage `IN-C` fixed-schedule `PProg` parameterized by opaque `tidA tidM tidH`. -/
noncomputable def jIncFixedProgGen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (C : NativeConfig) (s : NativeSample) (treeTok : MerkleLevels 11)
    (active : Bool) (before : WireRun.RunState Committed) :
    PProg (QB Lq) Dig JStageOut :=
  (jIncBindProg Lq hL20 C before).andThen fun rBind =>
  (jIncAMHeadProg Lq hL20 cs tidA tidM C s rBind.2).andThen fun rAM =>
  (jIncSlotsProg Lq hL20 cs tidH C s before
    (active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub rAM.2.2.1))
    rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).andThen fun rSl =>
  jIncOpenEndProg Lq hL20 C s before treeTok
    (cast (congrArg MerkleLevels hdA) rAM.1)
    (cast (congrArg MerkleLevels hdH) rSl.1)
    (cast (congrArg MerkleLevels hdM) rAM.2.1)
    rBind.1 rBind.2 rAM.2.2.1 rSl.2.1 rSl.2.2.1 rSl.2.2.2

/-- Concrete Stage `IN-C` fixed-schedule `PProg` at `(.inl .inA, .inl (.segM 0), .inl .inH)`. -/
noncomputable def jIncFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (treeTok : MerkleLevels 11)
    (active : Bool) (before : WireRun.RunState Committed) :
    PProg (QB Lq) Dig JStageOut :=
  jIncFixedProgGen Lq hL20 cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) rfl rfl rfl
    C s treeTok active before

def jIncTrLen : ℕ := 608

def jIncLenGen (tidA tidM tidH : JTreeId) : ℕ :=
  4 + jIncAMHeadLen tidA tidM + jIncSlotsLen tidH + 413

def jIncLen : ℕ := jIncLenGen (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH)

def jIncTrees (t : JTreeId) : Prop :=
  t = .inl .inA ∨ t = .inl (.segM ⟨0, by decide⟩) ∨ t = .inl .inH

def jIncSchedGen (tidA tidM tidH : JTreeId) (base tip jRootIdx : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 4
  let b2 := b1 + jIncAMHeadLen tidA tidM
  let b3 := b2 + jIncSlotsLen tidH
  spliceSchedJ b1 (jIncBindSchedJ base tip jRootIdx) <|
  spliceSchedJ b2 (jIncAMHeadSchedGen tidA tidM b1 (b1 - 1)) <|
  spliceSchedJ b3 (jIncSlotsSchedGen tidH b2 (b2 - 1)) <|
  jIncOpenEndSchedJ b3 (b3 - 1)

def jIncSchedJ (base tip jRootIdx : ℕ) : ℕ → RawPtSpecJ :=
  jIncSchedGen (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) base tip jRootIdx

theorem jIncSliceSpecJ_gen {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM tidH : JTreeId)
    (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (hAM : tidA ≠ tidM) (hAH : tidA ≠ tidH) (hMH : tidM ≠ tidH)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (treeTok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (base jRootIdx : ℕ) (hrootLt : jRootIdx < base)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true)
    (hnoPos : (st .stage).afterPosTag = false) (hge : (st .stage).trTip ≤ jRootIdx) :
    let len := jIncLenGen tidA tidM tidH
    let stEnd : JTrTag → TrChainState (base + len) :=
      trStateUpd st .stage ((trChainAfterPos (base + (len - 2)) (trChainTip base (len - 2)
        (by dsimp only [len]; unfold jIncLenGen jIncAMHeadLen jIncSlotsLen; omega)) rfl).cast
        (by dsimp only [len]; unfold jIncLenGen jIncAMHeadLen jIncSlotsLen; omega))
    SliceSpecJ Lq depS cs
      (jIncFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s treeTok active before)
      base len jIncTrLen
      (2 ^ jTreeDepth tidA + 2 ^ jTreeDepth tidM + 2 ^ jTreeDepth tidH)
      ((2 ^ jTreeDepth tidA - 1) + (2 ^ jTreeDepth tidM - 1) + (2 ^ jTreeDepth tidH - 1))
      st stEnd (fun t => t = tidA ∨ t = tidM ∨ t = tidH)
      (jIncSchedGen tidA tidM tidH base (st .stage).trTip jRootIdx)
      (fun _ v => before.transcript.state = v (st .stage).trTip ∧ before.owner.sourceSeal.root = v jRootIdx)
      (fun _ v res => res.2.state = v (base + len - 3) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + len - 2)) := by
  intro len stEnd
  let l2 := jIncAMHeadLen tidA tidM
  let l3 := jIncSlotsLen tidH
  let l4 := 413
  let b1 := base + 4
  let b2 := b1 + l2
  let b3 := b2 + l3
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base 4 (by decide))
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .stage (trChainTip b1 l2 (by dsimp only [l2]; unfold jIncAMHeadLen; omega))
  let st3 : JTrTag → TrChainState b3 := trStateUpd st2 .stage (trChainTip b2 l3 (by dsimp only [l3]; unfold jIncSlotsLen; omega))
  unfold jIncFixedProgGen jIncSchedGen
  have h1 := jIncBindSliceSpecJ hL20 depS cs C before base jRootIdx hrootLt st htip hnoPos hge
  refine SliceSpecJ.seq (len₂ := l2 + l3 + l4) (nT₂ := 21 + 170 + 413)
    (nL₂ := 2 ^ jTreeDepth tidA + 2 ^ jTreeDepth tidM + 2 ^ jTreeDepth tidH)
    (nN₂ := (2 ^ jTreeDepth tidA - 1) + (2 ^ jTreeDepth tidM - 1) + (2 ^ jTreeDepth tidH - 1))
    (stOut₂ := trStateCast (by dsimp only [len, l2, l3, l4]; unfold jIncLenGen; omega) stEnd)
    (trees₂ := fun t => t = tidA ∨ t = tidM ∨ t = tidH) h1 (fun rBind => ?_)
    (fun _ hf => False.elim hf)
    (by dsimp only [len, l2, l3, l4]; unfold jIncLenGen; omega) (by unfold jIncTrLen; omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with hf | h; exact False.elim hf; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = b1 - 1 := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have h20 := jIncAMHeadSliceSpecJ hL20 depS cs tidA tidM hAM C s rBind.2 b1 st1 htip1
  rw [htip1_val] at h20
  refine SliceSpecJ.seq (len₂ := l3 + l4) (nT₂ := 170 + 413)
    (nL₂ := 2 ^ jTreeDepth tidH) (nN₂ := 2 ^ jTreeDepth tidH - 1)
    (stOut₂ := trStateCast (by dsimp only [len, l2, l3, l4]; unfold jIncLenGen; omega) stEnd)
    (trees₂ := fun t => t = tidH) h20 (fun rAM => ?_)
    (fun t h1' h2' => by rw [h2'] at h1'; rcases h1' with h | h; exact hAH h.symm; exact hMH h.symm)
    (by omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
    (fun _ _ hp => hp.2.2) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .stage).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .stage).trTip = b2 - 1 := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have h30 := jIncSlotsSliceSpecJ hL20 depS cs tidH C hStg s before
    (active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub rAM.2.2.1))
    rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2 b2 st2 htip2
  rw [htip2_val] at h30
  refine SliceSpecJ.seq (len₂ := l4) (nT₂ := 413) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by dsimp only [len, l2, l3, l4]; unfold jIncLenGen; omega) stEnd)
    h30 (fun rSl => ?_) (fun _ _ hf => False.elim hf)
    (by omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | hf; exact h; exact False.elim hf)
    (fun _ _ hp => hp.2.2) (fun _ _ _ _ hr => hr)
  have htip3 : (st3 .stage).hasTip = true := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have hnoPos3 : (st3 .stage).afterPosTag = false := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have htip3_val : (st3 .stage).trTip = b3 - 1 := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have h40 := jIncOpenEndSliceSpecJ hL20 depS cs C s before treeTok
    (cast (congrArg MerkleLevels hdA) rAM.1)
    (cast (congrArg MerkleLevels hdH) rSl.1)
    (cast (congrArg MerkleLevels hdM) rAM.2.1)
    rBind.1 rBind.2 rAM.2.2.1 rSl.2.1 rSl.2.2.1 rSl.2.2.2 b3 st3 htip3 hnoPos3
  rw [htip3_val] at h40
  exact h40.congr rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterPos, trChainTip]
        dsimp only [b3, b2, b1, len, l2, l3, l4]; unfold jIncLenGen; omega
      · dsimp only [stEnd, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;>
          simp only [st3, st2, st1, TrChainState.cast, trStateUpd_ne _ htk])
    (fun _ h => h)
    (fun _ _ hp => hp.2)
    (fun _ _ res _ hr => by
      rw [show base + len - 3 = b3 + 410 by dsimp only [b3, b2, b1, len, l2, l3, l4]; unfold jIncLenGen; omega,
        show base + len - 2 = b3 + 411 by dsimp only [b3, b2, b1, len, l2, l3, l4]; unfold jIncLenGen; omega]
      exact hr)

theorem jIncSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (treeTok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (base jRootIdx : ℕ) (hrootLt : jRootIdx < base)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true)
    (hnoPos : (st .stage).afterPosTag = false) (hge : (st .stage).trTip ≤ jRootIdx) :
    let stEnd : JTrTag → TrChainState (base + jIncLen) :=
      trStateUpd st .stage ((trChainAfterPos (base + (jIncLen - 2)) (trChainTip base (jIncLen - 2)
        (by unfold jIncLen jIncLenGen jIncAMHeadLen jIncSlotsLen; omega)) rfl).cast
        (by unfold jIncLen jIncLenGen jIncAMHeadLen jIncSlotsLen; omega))
    SliceSpecJ Lq depS cs (jIncFixedProg Lq hL20 cs C s treeTok active before)
      base jIncLen jIncTrLen
      (2 ^ 14 + 2 ^ 12 + 2 ^ 14) ((2 ^ 14 - 1) + (2 ^ 12 - 1) + (2 ^ 14 - 1))
      st stEnd jIncTrees (jIncSchedJ base (st .stage).trTip jRootIdx)
      (fun _ v => before.transcript.state = v (st .stage).trTip ∧ before.owner.sourceSeal.root = v jRootIdx)
      (fun _ v res => res.2.state = v (base + jIncLen - 3) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + jIncLen - 2)) :=
  jIncSliceSpecJ_gen hL20 depS cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) rfl rfl rfl
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    C hStg s treeTok active before base jRootIdx hrootLt st htip hnoPos hge

end IncStage

/-! ## 3. Fixed-Schedule Block `k : Fin 26` (`jBlkFixedProg`) & 26-Block Chain (`jBlkChainFixedProg`) -/

section BlkStage

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Fixed block first-rung geometry at `jV1OpeningTranscript`, `nttLog = 21`. -/
def jBlkFirstGeo : FirstGeo := blockFirstGeometry jV1OpeningTranscript 21

/-- Source rows for block `k`'s `A` tower tree. -/
def blkSrcA (ms : NativeWiring.NativeBlockSample) : SourceRows :=
  ⟨((BlockSources.packSource BlockSources.shieldA ms.a).getD []).map Fp2.fromBase,
    ms.aPads.map Fp2.fromBase, []⟩

/-- Source rows for block `k`'s `H` tower tree at draws `bga`. -/
def blkSrcH (ms : NativeWiring.NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) : SourceRows :=
  ⟨((BlockSources.packSource BlockSources.shieldH (ms.h bga)).getD []).map Fp2.fromBase,
    ms.hPads.map Fp2.fromBase, ms.firstU⟩

/-- Extract `(β, γ, α)` from a 3-element draw vector. -/
def bgaOfList (xs : List Fp2) : Fp2 × Fp2 × Fp2 :=
  (xs.getD 0 Fp2.zero, xs.getD 1 Fp2.zero, xs.getD 2 Fp2.zero)

/-- Sub-program 1 of Block `k`: `jStagePairs` (2) + commit `A` (`tidA`) + commit `M` (`tidM`). -/
noncomputable def jBlkCommitAMProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeConfig) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) :
    PProg (QB Lq) Dig (Tr × OracleData × MerkleLevels (jTreeDepth tidM)) :=
  (trAbsOpsFixedProg Lq hL20 .stage before.transcript (jStagePairs k.val (C.blockDigest k.val))
      (jStagePairs_lab64 k.val _)).andThen fun tStage =>
  (commitTowerTreeFixedProg Lq hL20 cs tidA jBlkFirstGeo.a jBlkFirstGeo.a.maskWords
      (blkSrcA (s.middle k)) (s.middle k).aSalt).andThen fun odA =>
  (commitTableFixedProg Lq hL20 cs tidM (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)).andThen fun treeM =>
    .ret (tStage, odA, treeM)

def jBlkCommitAMLen (tidA tidM : JTreeId) : ℕ :=
  2 + treePtLen tidA + treePtLen tidM

def jBlkCommitAMSchedGen (tidA tidM : JTreeId) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 2
  let b2 := b1 + treePtLen tidA
  spliceSchedJ b1 (absVecSchedJ .stage base tip) <|
  spliceSchedJ b2 (jMerkleSched tidA (jV2TowerTags jBlkFirstGeo.a.role).node b1) <|
  jMerkleSched tidM jV2StageTag.node b2

theorem jBlkCommitAMSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM : JTreeId) (hAM : tidA ≠ tidM)
    (C : NativeConfig) (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed)
    (base : ℕ) (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let len := jBlkCommitAMLen tidA tidM
    let stEnd : JTrTag → TrChainState (base + len) :=
      trStateCast (by unfold len jBlkCommitAMLen; omega)
        (trStateKeep (treePtLen tidA + treePtLen tidM) (trStateUpd st .stage (trChainTip base 2 (by decide))))
    SliceSpecJ Lq depS cs (jBlkCommitAMProg Lq hL20 cs tidA tidM C s k before)
      base len 2 (2 ^ jTreeDepth tidA + 2 ^ jTreeDepth tidM)
      ((2 ^ jTreeDepth tidA - 1) + (2 ^ jTreeDepth tidM - 1))
      st stEnd (fun t => t = tidA ∨ t = tidM)
      (jBlkCommitAMSchedGen tidA tidM base (st .stage).trTip)
      (fun _ v => before.transcript.state = v (st .stage).trTip)
      (fun _ v r => r.1.state = v (base + 1) ∧ r.2.1.root = v (base + 2 + treePtLen tidA - 1) ∧
        r.2.2 = levelsOfV v (jTreeDepth tidM) (base + 2 + treePtLen tidA)) := by
  intro len stEnd
  let b1 := base + 2
  let b2 := b1 + treePtLen tidA
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base 2 (by decide))
  let st2 : JTrTag → TrChainState b2 := trStateKeep (treePtLen tidA) st1
  unfold jBlkCommitAMProg jBlkCommitAMSchedGen
  have h10 := trAbsOpsSliceSpecJ_exact hL20 depS cs .stage
    (jStagePairs k.val (C.blockDigest k.val)) (jStagePairs_lab64 k.val _) before.transcript base st htip
  have h1 := h10.congr (nT' := 2) (stOut' := st1)
    (show (jStagePairs k.val (C.blockDigest k.val)).length = 2 by rfl)
    (le_of_eq (show (jStagePairs k.val (C.blockDigest k.val)).length = 2 by rfl)) le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [st1, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        have hlen2 : (jStagePairs k.val (C.blockDigest k.val)).length = 2 := rfl
        apply TrChainState.ext <;> (simp only [TrChainState.cast]; rw [hlen2, trChainAfterVec_pos _ (by decide)])
      · dsimp only [st1, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;> simp only [TrChainState.cast])
    (fun _ h => h) (fun _ _ hp => hp)
    (fun _ _ t _ ht => by
      have hlen2 : (jStagePairs k.val (C.blockDigest k.val)).length = 2 := rfl
      rw [hlen2, trChainAfterVec_pos _ (by decide)] at ht; exact ht.1)
  refine SliceSpecJ.seq (len₂ := treePtLen tidA + treePtLen tidM) (nT₂ := 0)
    (nL₂ := 2 ^ jTreeDepth tidA + 2 ^ jTreeDepth tidM)
    (nN₂ := (2 ^ jTreeDepth tidA - 1) + (2 ^ jTreeDepth tidM - 1))
    (stOut₂ := trStateCast (by dsimp only [len]; unfold jBlkCommitAMLen; omega) stEnd)
    (trees₂ := fun t => t = tidA ∨ t = tidM) h1 (fun tStage => ?_)
    (fun _ hf => False.elim hf)
    (by dsimp only [len]; unfold jBlkCommitAMLen; omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with hf | h; exact False.elim hf; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have h20 := sliceSpecJ_congrSched
    (commitTowerTreeSliceSpecJ hL20 depS cs tidA jBlkFirstGeo.a jBlkFirstGeo.a.maskWords
      (blkSrcA (s.middle k)) (s.middle k).aSalt b1 st1 (fun _ v => tStage.state = v (base + 1)))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])
  have h2 := keepFact (fun _ v => tStage.state = v (base + 1)) h20
  refine SliceSpecJ.seq (len₂ := treePtLen tidM) (nT₂ := 0)
    (nL₂ := 2 ^ jTreeDepth tidM) (nN₂ := 2 ^ jTreeDepth tidM - 1)
    (stOut₂ := trStateCast (by unfold len jBlkCommitAMLen; omega) stEnd)
    (trees₂ := fun t => t = tidM) h2 (fun odA => ?_)
    (fun t h1' h2' => by rw [h1'] at h2'; exact hAM h2')
    (by unfold treePtLen; omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr h)
    (fun _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ hr => hr)
  have h30 := commitTableSliceSpecJ hL20 depS cs tidM (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)
    b2 st2 (fun _ v => tStage.state = v (base + 1) ∧ odA.root = v (b2 - 1))
  have h3 := keepFact (fun _ v => tStage.state = v (base + 1) ∧ odA.root = v (b2 - 1)) h30
  refine sliceSpecJ_congrSched (h3.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun treeM =>
    retSliceSpecJ (tStage, odA, treeM) (b2 + treePtLen tidM) (trStateKeep (treePtLen tidM) st2)
      (fun _ v => (tStage.state = v (base + 1) ∧ odA.root = v (b2 - 1)) ∧
        treeM = levelsOfV v (jTreeDepth tidM) b2 ∧ treeM.getRoot = v (b2 + treePtLen tidM - 1))
      (fun _ v r => r.1.state = v (base + 1) ∧ r.2.1.root = v (base + 2 + treePtLen tidA - 1) ∧
        r.2.2 = levelsOfV v (jTreeDepth tidM) (base + 2 + treePtLen tidA))
      (fun _ _ hr => ⟨hr.1.1, hr.1.2, hr.2.1⟩) (fun _ => .absorb .stage 0))
    (fun _ _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      dsimp only [stEnd, st2, trStateCast, trStateKeep, TrChainState.cast]
      exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | hf; exact h; exact False.elim hf)
    (fun _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.1, hp.2.1⟩) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

/-- Sub-program 2 of Block `k`: `jRootAPairs` (7) + 3 draws + commit `H` (`tidH`) + `jRootHPairs` (6). -/
def jBlkDrawHProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (s : NativeSample) (k : Fin blocks) (ar mr : Dig) (tStage : Tr) :
    PProg (QB Lq) Dig ((Fp2 × Fp2 × Fp2) × OracleData × Tr) :=
  (trAbsOpsFixedProg Lq hL20 .stage tStage (jRootAPairs ar mr) (jRootAPairs_lab64 ar mr)).andThen fun tA =>
  (trChallengeFp2VecKeyed Lq (by omega) JTrTag.stage.key 3 tA).andThen fun rBga =>
  (commitTowerTreeFixedProg Lq hL20 cs tidH jBlkFirstGeo.h jBlkFirstGeo.uWords
      (blkSrcH (s.middle k) (bgaOfList rBga.1)) (s.middle k).hSalt).andThen fun odH =>
  (trAbsOpsFixedProg Lq hL20 .stage rBga.2 (jRootHPairs odH.root) (jRootHPairs_lab64 odH.root)).andThen fun tH =>
    .ret (bgaOfList rBga.1, odH, tH)

def jBlkDrawHLen (tidH : JTreeId) : ℕ :=
  7 + 3 + treePtLen tidH + 6

def jBlkDrawHSchedGen (tidH : JTreeId) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 7
  let b2 := b1 + 3
  let b3 := b2 + treePtLen tidH
  spliceSchedJ b1 (absVecSchedJ .stage base tip) <|
  spliceSchedJ b2 (rawPtSpecToJ .stage jV2StageTag.node ∘ squeezeVecSched b1 (b1 - 1)) <|
  spliceSchedJ b3 (jMerkleSched tidH (jV2TowerTags jBlkFirstGeo.h.role).node b2) <|
  absVecSchedJ .stage b3 (b2 - 1)

theorem jBlkDrawHSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId) (s : NativeSample) (k : Fin blocks)
    (ar mr : Dig) (tStage : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let len := jBlkDrawHLen tidH
    SliceSpecJ Lq depS cs (jBlkDrawHProg Lq hL20 cs tidH s k ar mr tStage)
      base len 16 (2 ^ jTreeDepth tidH) (2 ^ jTreeDepth tidH - 1)
      st (trStateUpd st .stage (trChainTip base len (by unfold len jBlkDrawHLen; omega)))
      (fun t => t = tidH) (jBlkDrawHSchedGen tidH base (st .stage).trTip)
      (fun _ v => tStage.state = v (st .stage).trTip)
      (fun _ v r => r.2.1.root = v (base + 10 + treePtLen tidH - 1) ∧ r.2.2.state = v (base + len - 1)) := by
  intro len
  let b1 := base + 7
  let b2 := b1 + 3
  let b3 := b2 + treePtLen tidH
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base 7 (by decide))
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .stage (trChainTip b1 3 (by decide))
  let st3 : JTrTag → TrChainState b3 := trStateKeep (treePtLen tidH) st2
  let stEnd : JTrTag → TrChainState (base + len) :=
    trStateUpd st .stage (trChainTip base len (by unfold len jBlkDrawHLen; omega))
  unfold jBlkDrawHProg jBlkDrawHSchedGen
  have h10 := trAbsOpsSliceSpecJ_exact hL20 depS cs .stage (jRootAPairs ar mr) (jRootAPairs_lab64 ar mr) tStage base st htip
  have h1 := h10.congr (nT' := 7) (stOut' := st1) (show (jRootAPairs ar mr).length = 7 by rfl)
    (le_of_eq (show (jRootAPairs ar mr).length = 7 by rfl)) le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [st1, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        have hlen7 : (jRootAPairs ar mr).length = 7 := rfl
        apply TrChainState.ext <;> (simp only [TrChainState.cast]; rw [hlen7, trChainAfterVec_pos _ (by decide)])
      · dsimp only [st1, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;> simp only [TrChainState.cast])
    (fun _ h => h) (fun _ _ hp => hp)
    (fun _ _ t _ ht => by
      have hlen7 : (jRootAPairs ar mr).length = 7 := rfl
      rw [hlen7, trChainAfterVec_pos _ (by decide)] at ht; exact ht.1)
  refine SliceSpecJ.seq (len₂ := 3 + treePtLen tidH + 6) (nT₂ := 9)
    (nL₂ := 2 ^ jTreeDepth tidH) (nN₂ := 2 ^ jTreeDepth tidH - 1)
    (stOut₂ := trStateCast (by dsimp only [len]; unfold jBlkDrawHLen; omega) stEnd)
    (trees₂ := fun t => t = tidH) h1 (fun tA => ?_)
    (fun _ hf => False.elim hf)
    (by dsimp only [len]; unfold jBlkDrawHLen; omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with hf | h; exact False.elim hf; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 .stage).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = b1 - 1 := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have h20 := trChallengeFp2VecSliceSpecJ (by omega) depS cs .stage 3 tA b1 st1 htip1 hnoPos1
  rw [htip1_val] at h20
  have h2 := h20.congr (stOut' := st2) rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [st2, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        rw [trChainAfterVec_pos _ (by decide)]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip]
      · dsimp only [st2, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;> simp only [TrChainState.cast])
    (fun _ h => h) (fun _ _ hp => hp)
    (fun _ _ r _ hr => by rw [trChainAfterVec_pos _ (by decide)] at hr; exact hr.2)
  refine SliceSpecJ.seq (len₂ := treePtLen tidH + 6) (nT₂ := 6)
    (nL₂ := 2 ^ jTreeDepth tidH) (nN₂ := 2 ^ jTreeDepth tidH - 1)
    (stOut₂ := trStateCast (by dsimp only [len]; unfold jBlkDrawHLen; omega) stEnd)
    (trees₂ := fun t => t = tidH) h2 (fun rBga => ?_)
    (fun _ hf => False.elim hf)
    (by omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with hf | h; exact False.elim hf; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have h30 := sliceSpecJ_congrSched
    (commitTowerTreeSliceSpecJ hL20 depS cs tidH jBlkFirstGeo.h jBlkFirstGeo.uWords
      (blkSrcH (s.middle k) (bgaOfList rBga.1)) (s.middle k).hSalt b2 st2 (fun _ v => rBga.2.state = v (b2 - 1)))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])
  have h3 := keepFact (fun _ v => rBga.2.state = v (b2 - 1)) h30
  refine SliceSpecJ.seq (len₂ := 6) (nT₂ := 6) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by unfold len jBlkDrawHLen; omega) stEnd) h3 (fun odH => ?_)
    (fun _ _ hf => False.elim hf)
    (by unfold treePtLen; omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | hf; exact h; exact False.elim hf)
    (fun _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ hr => hr)
  have htip3 : (st3 .stage).hasTip = true := by dsimp only [st3, st2, trStateKeep]; rw [trStateUpd_self]; rfl
  have htip3_val : (st3 .stage).trTip = b2 - 1 := by dsimp only [st3, st2, trStateKeep]; rw [trStateUpd_self]; rfl
  have h40 := trAbsOpsSliceSpecJ_exact hL20 depS cs .stage (jRootHPairs odH.root) (jRootHPairs_lab64 odH.root)
    rBga.2 b3 st3 htip3
  rw [htip3_val] at h40
  have h4 := keepFact (fun _ v => odH.root = v (b3 - 1)) h40
  refine sliceSpecJ_congrSched (h4.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun tH =>
    retSliceSpecJ (bgaOfList rBga.1, odH, tH) (b3 + 6)
      (trStateUpd st3 .stage (trChainAfterVec b3 (st3 .stage) 6))
      (fun _ v => odH.root = v (b3 - 1) ∧
        tH.state = v (trChainAfterVec b3 (st3 .stage) 6).trTip ∧
        tH.counter = rBga.2.counter ∧ (jRootHPairs odH.root ≠ [] → tH.key = JTrTag.stage.key))
      (fun _ v r => r.2.1.root = v (base + 10 + treePtLen tidH - 1) ∧ r.2.2.state = v (base + len - 1))
      (fun _ _ hr => ⟨hr.1, by
        have ht : (trChainAfterVec b3 (st3 .stage) 6).trTip = base + len - 1 := by
          rw [trChainAfterVec_pos _ (by decide)]; dsimp only [trChainTip, b3, b2, b1, len]; unfold jBlkDrawHLen; omega
        rw [ht] at hr; exact hr.2.1⟩)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) (by rfl) (le_of_eq rfl) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        rw [trChainAfterVec_pos _ (by decide)]
        refine ⟨rfl, ?_, rfl⟩
        dsimp only [trChainTip, b3, b2, b1, len]; unfold jBlkDrawHLen; omega
      · simp only [stEnd, st3, st2, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp.2.1, hp.1⟩) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by
      have hlen6 : (jRootHPairs odH.root).length = 6 := rfl
      rw [hlen6]
      unfold spliceSchedJ; rw [ite_eq_left (by dsimp only [b3, b2, b1]; omega)])

/-- Sub-program 3 of Block `k` (`1373` `.pt`s): `ownedSlotsFixedProg` (23 slots, `1258`) + `zkBMaskFixedProg` (`115`). -/
noncomputable def jBlkBodyProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (C : NativeConfig) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool)
    (bga : Fp2 × Fp2 × Fp2) (treeM : MerkleLevels 12) (tH : Tr) :
    PProg (QB Lq) Dig (Option (List SlotProof × SlotCursor) × Block.MaskOpening × Tr) :=
  (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k) before.owner.sourceSeal.prepared (.block k.val)
      bga.1 bga.2.1 bga.2.2 23 active 0 ⟨[], {}, [], tH, before.owner.pairs, before.joint.census⟩).andThen fun rSl =>
  let cur1 : SlotCursor := match rSl.1 with
    | some (_, cur') => cur'
    | none => ⟨[], {}, [], rSl.2, before.owner.pairs, before.joint.census⟩
  let fs := cur1.acc.fs ++ cur1.acc.hostFs
  (zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
      (rSl.1.isSome && decide (fs.length = (C.middle k).nFunctionals))
      (s.middle k).mask 23 treeM fs cur1.tr).andThen fun rMask =>
    .ret (rSl.1, rMask.1, rMask.2)

def jBlkBodySchedJ (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 1258
  spliceSchedJ b1 (rawPtSpecToJ .stage jV2StageTag.node ∘ slotsFixedSched cBlkP 0 23 base tip) <|
  (rawPtSpecToJ .stage jV2StageTag.node ∘ zkBMaskFixedSched 23 b1 (b1 - 1))

theorem jBlkBodySliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
    (hStg : ∀ k : Fin blocks, StgSame (C.middle k) cBlkP)
    (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool)
    (bga : Fp2 × Fp2 × Fp2) (treeM : MerkleLevels 12) (tH : Tr)
    (base : ℕ) (st : JTrTag → TrChainState base)
    (htip : (st .stage).hasTip = true) (hnoPos : (st .stage).afterPosTag = false) :
    SliceSpecJ Lq depS cs (jBlkBodyProg Lq hL20 C s k before active bga treeM tH)
      base 1373 1373 0 0 st (trStateUpd st .stage (trChainTip base 1373 (by decide)))
      (fun _ => False) (jBlkBodySchedJ base (st .stage).trTip)
      (fun _ v => tH.state = v (st .stage).trTip)
      (fun _ v res => res.2.2.state = v (base + 1372)) := by
  let b1 := base + 1258
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base 1258 (by decide))
  let stEnd : JTrTag → TrChainState (base + 1373) := trStateUpd st .stage (trChainTip base 1373 (by decide))
  unfold jBlkBodyProg jBlkBodySchedJ
  have hslLen : slotsFixedLen (C.middle k) 0 23 = 1258 := by
    rw [slotsFixedLen_of_stgSame (hStg k)]; exact slotsFixedLen_cBlkP
  have hslSched : slotsFixedSched (C.middle k) 0 23 base (st .stage).trTip =
      slotsFixedSched cBlkP 0 23 base (st .stage).trTip :=
    slotsFixedSched_of_stgSame (hStg k) 0 23 base (st .stage).trTip
  have h10 := ownedSlotsSliceSpecJ hL20 depS cs (C.middle k) (fun _ => (C.middle k).endpointLogN)
    (selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k) before.owner.sourceSeal.prepared
    (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 base active
    ⟨[], {}, [], tH, before.owner.pairs, before.joint.census⟩ st htip hnoPos
  rw [hslSched] at h10
  have h1 := h10.congr (stOut' := st1) hslLen (by rw [hslLen]) le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [st1, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        rw [trChainAfterVec_pos _ (by rw [hslLen]; decide)]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip, hslLen]
      · dsimp only [st1, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;> simp only [TrChainState.cast])
    (fun _ h => h) (fun _ _ hp => hp)
    (fun _ _ _ _ hr => by
      have ht : (trChainAfterVec base (st .stage) (slotsFixedLen (C.middle k) 0 23)).trTip = b1 - 1 := by
        rw [trChainAfterVec_pos _ (by rw [hslLen]; decide)]; simp only [trChainTip, hslLen, b1]
      rw [ht] at hr; exact hr)
  refine SliceSpecJ.seq (len₂ := 115) (nT₂ := 115) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by omega) stEnd) h1 (fun rSl => ?_)
    (fun _ hf => False.elim hf) (by omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 .stage).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = b1 - 1 := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  let cur1 : SlotCursor := match rSl.1 with
    | some (_, cur') => cur'
    | none => ⟨[], {}, [], rSl.2, before.owner.pairs, before.joint.census⟩
  have h20 := zkBMaskSliceSpecJ hL20 depS cs shdP_U shdP_hbij
    (rSl.1.isSome && decide ((cur1.acc.fs ++ cur1.acc.hostFs).length = (C.middle k).nFunctionals))
    (s.middle k).mask 23 treeM (cur1.acc.fs ++ cur1.acc.hostFs) cur1.tr b1 st1 htip1 hnoPos1
  rw [htip1_val] at h20
  have h2 := h20.congr (stOut' := trStateUpd st1 .stage (trChainTip b1 115 (by decide)))
    (pre' := fun _ v => rSl.2.state = v (b1 - 1) ∧ ∀ sps cur', rSl.1 = some (sps, cur') → cur'.tr = rSl.2)
    blkMask_len (by rw [blkMask_len]) le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip, blkMask_len]
      · dsimp only [trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;> simp only [TrChainState.cast])
    (fun _ h => h)
    (fun _ _ hp => by
      have hcur1Tr : cur1.tr = rSl.2 := by
        dsimp only [cur1]
        cases h : rSl.1 with
        | none => rfl
        | some p => exact hp.2 p.1 p.2 h
      rw [hcur1Tr]; exact hp.1)
    (fun _ _ _ _ hr => by rwa [blkMask_len] at hr)
  refine sliceSpecJ_congrSched (h2.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun rMask =>
    retSliceSpecJ (rSl.1, rMask.1, rMask.2) (b1 + 115) (trStateUpd st1 .stage (trChainTip b1 115 (by decide)))
      (fun _ v => rMask.2.state = v (b1 + 115 - 1))
      (fun _ v res => res.2.2.state = v (base + 1372))
      (fun _ _ hr => by rw [show base + 1372 = b1 + 115 - 1 by omega]; exact hr)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        exact ⟨rfl, rfl, rfl⟩
      · simp only [stEnd, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

/-- Pure assembly helper for Block `k` final `.ret`. -/
def jBlkAssemble (C : NativeConfig) (k : Fin blocks) (blkActive : Bool)
    (before : WireRun.RunState Committed) (wireStart endTag aRoot hRoot mRoot : Dig)
    (rSl : Option (List SlotProof × SlotCursor)) (maskOpen : Block.MaskOpening)
    (towBytes : List UInt8) (trEnd : Tr) : JStageOut :=
  match rSl with
  | none => (none, trEnd)
  | some (sps, cur') =>
    let preOk : Bool := match (C.middle k).preChecks with | .ok () => true | .error _ => false
    let pathOk : Bool := match pathsDepth "M" (C.middle k).maskPath 0 maskOpen.columns with | .ok () => true | .error _ => false
    let srcOk : Bool := match openingInput BlockSources.mapShieldClaims cur'.acc.claims.a
        (cur'.acc.claims.h ++ [(C.middle k).logupSumClaim]) with | .ok _ => true | .error _ => false
    if blkActive && preOk && pathOk && srcOk &&
        decide ((cur'.acc.fs ++ cur'.acc.hostFs).length = (C.middle k).nFunctionals) &&
        cur'.acc.claims.inp.isEmpty && cur'.acc.claims.out.isEmpty then
      let f : JFrame := ⟨aRoot, hRoot, mRoot, sps, maskOpen, towBytes⟩
      match encodeBlockJPure (C.middle k).geom true k f before.binding wireStart endTag with
      | .ok frame =>
        let after : WireRun.RunState Committed :=
          ⟨(Cursor.block k).next, trEnd, before.binding, before.root,
            ⟨cur'.pairs.next, cur'.census⟩, ⟨before.owner.sourceSeal, cur'.pairs⟩⟩
        (some (after, frame, endTag), trEnd)
      | .error _ => (none, trEnd)
    else (none, trEnd)

private theorem jBlkAssemble_snd (C : NativeConfig) (k : Fin blocks) (blkActive : Bool)
    (before : WireRun.RunState Committed) (wireStart endTag aRoot hRoot mRoot : Dig)
    (rSl : Option (List SlotProof × SlotCursor)) (maskOpen : Block.MaskOpening)
    (towBytes : List UInt8) (trEnd : Tr) :
    (jBlkAssemble C k blkActive before wireStart endTag aRoot hRoot mRoot rSl maskOpen towBytes trEnd).2 = trEnd := by
  unfold jBlkAssemble
  cases rSl with
  | none => rfl
  | some p =>
    dsimp only
    split_ifs
    · cases encodeBlockJPure (C.middle k).geom true k _ before.binding wireStart endTag <;> rfl
    · rfl

private theorem jBlkAssemble_some (C : NativeConfig) (k : Fin blocks) (blkActive : Bool)
    (before : WireRun.RunState Committed) (wireStart endTag aRoot hRoot mRoot : Dig)
    (rSl : Option (List SlotProof × SlotCursor)) (maskOpen : Block.MaskOpening)
    (towBytes : List UInt8) (trEnd : Tr)
    (st' : WireRun.RunState Committed) (f : Frame) (e : Dig)
    (heq : (jBlkAssemble C k blkActive before wireStart endTag aRoot hRoot mRoot rSl maskOpen towBytes trEnd).1 =
      some (st', f, e)) :
    st'.transcript = trEnd ∧ e = endTag := by
  unfold jBlkAssemble at heq
  cases rSl with
  | none => cases heq
  | some p =>
    dsimp only at heq
    split_ifs at heq
    · cases henc : encodeBlockJPure (C.middle k).geom true k
          ⟨aRoot, hRoot, mRoot, p.1, maskOpen, towBytes⟩ before.binding wireStart endTag with
      | error _ => rw [henc] at heq; cases heq
      | ok fr => rw [henc] at heq; cases heq; exact ⟨rfl, rfl⟩

/-- Sub-program 4 of Block `k`: `blockTowerFixedProg k` + `posTagKeyed` (2) + `jBlkAssemble`. -/
def jBlkEndProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (k : Fin blocks) (blkActive : Bool)
    (before : WireRun.RunState Committed) (wireStart : Dig)
    (ca ch : Committed) (mRoot : Dig) (rSl : Option (List SlotProof × SlotCursor))
    (maskOpen : Block.MaskOpening) (afterMask : Tr) :
    PProg (QB Lq) Dig JStageOut :=
  let src : BlockSrc := match rSl with
    | none => ⟨[], [], false⟩
    | some (_, cur') =>
      match openingInput BlockSources.mapShieldClaims cur'.acc.claims.a
          (cur'.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
      | .ok (src0, _, _) => src0
      | .error _ => ⟨[], [], false⟩
  (blockTowerFixedProg Lq hL20 cs k ca ch src afterMask (s.middle k).tower).andThen fun rTow =>
  (posTagKeyed Lq (by omega) JTrTag.stage.key rTow.2).andThen fun endTag =>
    .ret (jBlkAssemble C k blkActive before wireStart endTag ca.oracle.root ch.oracle.root mRoot
      rSl maskOpen rTow.1 rTow.2)

private theorem blkTowerSuffixOff_pos (k : Fin blocks) : 0 < blkTowerSuffixOff k := by
  unfold blkTowerSuffixOff blkTowerFirstTrLen blkTowerClaims; omega

private theorem blkTowerLen_pos (k : Fin blocks) : 0 < blkTowerLen k := by
  unfold blkTowerLen; have := blkTowerSuffixOff_pos k; omega

private theorem blkTowerSuffix_le_len (k : Fin blocks) :
    blkTowerSuffixOff k + suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) ≤
      blkTowerLen k := by
  unfold blkTowerLen; omega

def jBlkEndSchedJ (k : Fin blocks) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + blkTowerLen k
  spliceSchedJ b1 (blockTowerSchedJ k base tip) <|
  (rawPtSpecToJ .stage jV2StageTag.node ∘ fun j => if j = b1 then .squeeze (b1 - 1) else .squeeze b1)

def jBlkEndStOut (k : Fin blocks) (base : ℕ) (st : JTrTag → TrChainState base) :
    JTrTag → TrChainState (base + (blkTowerLen k + 2)) :=
  fun tk =>
    match tk with
    | .stage =>
      trChainAfterPos (base + blkTowerLen k)
        (trChainTip base (blkTowerLen k) (blkTowerLen_pos k)) rfl
    | .blkOpen =>
      let s := trChainTip base (blkTowerSuffixOff k + suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)))
        (Nat.add_pos_left (blkTowerSuffixOff_pos k) _)
      ⟨s.hasTip, s.trTip, fun hh => by have := s.htip_lt hh; have := blkTowerSuffix_le_len k; omega, s.afterPosTag, s.hpos⟩
    | .jointOpen =>
      ⟨(st .jointOpen).hasTip, (st .jointOpen).trTip,
        fun hh => by have := (st .jointOpen).htip_lt hh; omega, (st .jointOpen).afterPosTag, (st .jointOpen).hpos⟩

theorem jBlkEndSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig) (s : NativeSample) (k : Fin blocks)
    (blkActive : Bool) (before : WireRun.RunState Committed) (wireStart : Dig)
    (ca ch : Committed) (mRoot : Dig) (rSl : Option (List SlotProof × SlotCursor))
    (maskOpen : Block.MaskOpening) (afterMask : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    let len := blkTowerLen k + 2
    SliceSpecJ Lq depS cs
      (jBlkEndProg Lq hL20 cs C s k blkActive before wireStart ca ch mRoot rSl maskOpen afterMask)
      base len (blkTowerTrLen + 2) (blkTowerLeafLen k) (blkTowerNodeLen k)
      st (jBlkEndStOut k base st)
      (fun t => t = .inr (.blkW2 k) ∨ t = .inr (.blkW3 k) ∨ t = .inr (.blkW4 k) ∨ t = .inr (.blkBaseMask k))
      (jBlkEndSchedJ k base (st .stage).trTip)
      (fun _ v => afterMask.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + blkTowerLen k - 1) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + blkTowerLen k)) := by
  intro depS len
  let b1 := base + blkTowerLen k
  let st1 : JTrTag → TrChainState b1 := fun tk =>
    match tk with
    | .stage => trChainTip base (blkTowerLen k) (blkTowerLen_pos k)
    | .blkOpen =>
      let s := trChainTip base (blkTowerSuffixOff k + suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)))
        (Nat.add_pos_left (blkTowerSuffixOff_pos k) _)
      ⟨s.hasTip, s.trTip, fun hh => by have := s.htip_lt hh; have := blkTowerSuffix_le_len k; omega, s.afterPosTag, s.hpos⟩
    | .jointOpen =>
      ⟨(st .jointOpen).hasTip, (st .jointOpen).trTip,
        fun hh => by have := (st .jointOpen).htip_lt hh; omega, (st .jointOpen).afterPosTag, (st .jointOpen).hpos⟩
  unfold jBlkEndProg jBlkEndSchedJ
  let src : BlockSrc := match rSl with
    | none => ⟨[], [], false⟩
    | some (_, cur') =>
      match openingInput BlockSources.mapShieldClaims cur'.acc.claims.a
          (cur'.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
      | .ok (src0, _, _) => src0
      | .error _ => ⟨[], [], false⟩
  have h1 := blockTowerSliceSpecJ hL20 domain shape hdom hsh cs k ca ch src afterMask (s.middle k).tower base st htip
  refine SliceSpecJ.seq (len₂ := 2) (nT₂ := 2) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by omega) (jBlkEndStOut k base st)) h1 (fun rTow => ?_)
    (fun _ _ hf => False.elim hf) rfl le_rfl (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | hf; exact h; exact False.elim hf)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := rfl
  have hnoPos1 : (st1 .stage).afterPosTag = false := rfl
  have h20 := posTagSliceSpecJ (by omega) depS cs .stage rTow.2 b1 st1 htip1 hnoPos1
  have h2 := keepFact (fun _ v => rTow.2.state = v (b1 - 1)) h20
  have h2s := sliceSpecJ_congrSched (h2.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0)
    (stOut := trStateUpd st1 .stage (trChainAfterPos b1 (st1 .stage) htip1)) (fun endTag =>
    retSliceSpecJ (jBlkAssemble C k blkActive before wireStart endTag ca.oracle.root ch.oracle.root mRoot
        rSl maskOpen rTow.1 rTow.2)
      (b1 + 2) (trStateUpd st1 .stage (trChainAfterPos b1 (st1 .stage) htip1))
      (fun _ v => rTow.2.state = v (b1 - 1) ∧ endTag = posTagOfVJ v b1)
      (fun _ v res => res.2.state = v (base + blkTowerLen k - 1) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + blkTowerLen k))
      (fun _ _ hr => by
        have hst := jBlkAssemble_snd C k blkActive before wireStart endTag ca.oracle.root ch.oracle.root mRoot
          rSl maskOpen rTow.1 rTow.2
        refine ⟨by rw [hst]; exact hr.1, fun st' f e heq => ?_⟩
        rw [hst]
        have ⟨htr, he⟩ := jBlkAssemble_some C k blkActive before wireStart endTag ca.oracle.root ch.oracle.root mRoot
          rSl maskOpen rTow.1 rTow.2 st' f e heq
        exact ⟨htr, by rw [he]; exact hr.2⟩)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) rfl le_rfl le_rfl le_rfl
    (fun tk' => by dsimp only [trStateKeep, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])
  exact h2s.congr rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      cases tk' with
      | stage => dsimp only [jBlkEndStOut, st1, trStateCast]; rw [trStateUpd_self]
      | blkOpen => dsimp only [jBlkEndStOut, st1, trStateCast]; rw [trStateUpd_ne _ (by decide)]
      | jointOpen => dsimp only [jBlkEndStOut, st1, trStateCast]; rw [trStateUpd_ne _ (by decide)])
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)

/-- Parametric Block `k` fixed-schedule `PProg` over opaque `tidA tidM tidH`. -/
noncomputable def jBlkFixedProgGen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    PProg (QB Lq) Dig JStageOut :=
  (jBlkCommitAMProg Lq hL20 cs tidA tidM C s k before).andThen fun rAM =>
  (jBlkDrawHProg Lq hL20 cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).andThen fun rH =>
  let blkActive : Bool :=
    active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
      (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
      (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome &&
      !bad k rH.1
  (jBlkBodyProg Lq hL20 C s k before blkActive rH.1
      (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2).andThen fun rB =>
  jBlkEndProg Lq hL20 cs C s k blkActive before wireStart
    ⟨blkSrcA (s.middle k), rAM.2.1⟩ ⟨blkSrcH (s.middle k) rH.1, rH.2.1⟩
    rAM.2.2.getRoot rB.1 rB.2.1 rB.2.2

/-- Concrete Block `k` fixed-schedule `PProg` at `(.inr (.blkA k), .inl (.segM (k+1)), .inr (.blkH k))`. -/
noncomputable def jBlkFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    PProg (QB Lq) Dig JStageOut :=
  jBlkFixedProgGen Lq hL20 cs
    (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
    (.inr (.blkH k)) rfl C bad s k active before wireStart

def jBlkTrLen : ℕ := 2 + 16 + 1373 + blkTowerTrLen + 2

def jBlkLenGen (tidA tidM tidH : JTreeId) (k : Fin blocks) : ℕ :=
  jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH + 1373 + (blkTowerLen k + 2)

/-- Uniform per-block `.pt` length (definitionally equal across all `k : Fin 26`). -/
def jBlkLen : ℕ :=
  jBlkLenGen (.inr (.blkA ⟨0, by decide⟩)) (.inl (.segM ⟨1, by decide⟩)) (.inr (.blkH ⟨0, by decide⟩)) ⟨0, by decide⟩

def jBlkLeafLen : ℕ :=
  2 ^ 21 + 2 ^ 12 + 2 ^ 21 + blkTowerLeafLen ⟨0, by decide⟩

def jBlkNodeLen : ℕ :=
  (2 ^ 21 - 1) + (2 ^ 12 - 1) + (2 ^ 21 - 1) + blkTowerNodeLen ⟨0, by decide⟩

theorem jBlkLen_eq (k : Fin blocks) :
    jBlkLenGen (.inr (.blkA k))
      (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
      (.inr (.blkH k)) k = jBlkLen := rfl

theorem jBlkLeafLen_eq (k : Fin blocks) :
    2 ^ jTreeDepth (.inr (.blkA k)) + 2 ^ jTreeDepth (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) +
      2 ^ jTreeDepth (.inr (.blkH k)) + blkTowerLeafLen k = jBlkLeafLen := rfl

theorem jBlkNodeLen_eq (k : Fin blocks) :
    (2 ^ jTreeDepth (.inr (.blkA k)) - 1) +
      (2 ^ jTreeDepth (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) - 1) +
      (2 ^ jTreeDepth (.inr (.blkH k)) - 1) + blkTowerNodeLen k = jBlkNodeLen := rfl

def jBlkTrees (k : Fin blocks) (t : JTreeId) : Prop :=
  t = .inr (.blkA k) ∨
    t = .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩) ∨
    t = .inr (.blkH k) ∨
    t = .inr (.blkW2 k) ∨ t = .inr (.blkW3 k) ∨ t = .inr (.blkW4 k) ∨ t = .inr (.blkBaseMask k)

theorem jBlkTrees_disj {k₁ k₂ : Fin blocks} (hne : k₁ ≠ k₂) {t : JTreeId}
    (h1 : jBlkTrees k₁ t) (h2 : jBlkTrees k₂ t) : False := by
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h2 with h | h | h | h | h | h | h
  all_goals first
    | cases h; exact hne rfl
    | (have hv : k₁.val + 1 = k₂.val + 1 := by
        injection h with h1'; injection h1' with h2'; exact congrArg Fin.val h2'
       exact hne (Fin.ext (by omega)))
    | cases h

def jBlkSchedGen (tidA tidM tidH : JTreeId) (k : Fin blocks) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + jBlkCommitAMLen tidA tidM
  let b2 := b1 + jBlkDrawHLen tidH
  let b3 := b2 + 1373
  spliceSchedJ b1 (jBlkCommitAMSchedGen tidA tidM base tip) <|
  spliceSchedJ b2 (jBlkDrawHSchedGen tidH b1 (base + 1)) <|
  spliceSchedJ b3 (jBlkBodySchedJ b2 (b2 - 1)) <|
  jBlkEndSchedJ k b3 (b3 - 1)

def jBlkSchedJ (k : Fin blocks) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  jBlkSchedGen (.inr (.blkA k))
    (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
    (.inr (.blkH k)) k base tip

def jBlkStEndGen (tidA tidM tidH : JTreeId) (k : Fin blocks) (base : ℕ) (st : JTrTag → TrChainState base) :
    JTrTag → TrChainState (base + jBlkLenGen tidA tidM tidH k) :=
  let off := jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH + 1373
  trStateCast (by unfold jBlkLenGen; dsimp only [off]; omega) (jBlkEndStOut k (base + off) (trStateKeep off st))

def jBlkStEnd (base : ℕ) (st : JTrTag → TrChainState base) :
    JTrTag → TrChainState (base + jBlkLen) :=
  jBlkStEndGen (.inr (.blkA ⟨0, by decide⟩)) (.inl (.segM ⟨1, by decide⟩)) (.inr (.blkH ⟨0, by decide⟩)) ⟨0, by decide⟩ base st

theorem jBlkSliceSpecJ_gen {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (k : Fin blocks)
    (hAM : tidA ≠ tidM) (hAH : tidA ≠ tidH) (hMH : tidM ≠ tidH)
    (hA_tow : tidA ≠ .inr (.blkW2 k) ∧ tidA ≠ .inr (.blkW3 k) ∧ tidA ≠ .inr (.blkW4 k) ∧ tidA ≠ .inr (.blkBaseMask k))
    (hM_tow : tidM ≠ .inr (.blkW2 k) ∧ tidM ≠ .inr (.blkW3 k) ∧ tidM ≠ .inr (.blkW4 k) ∧ tidM ≠ .inr (.blkBaseMask k))
    (hH_tow : tidH ≠ .inr (.blkW2 k) ∧ tidH ≠ .inr (.blkW3 k) ∧ tidH ≠ .inr (.blkW4 k) ∧ tidH ≠ .inr (.blkBaseMask k))
    (C : NativeConfig) (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig)
    (base : ℕ) (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    let len := jBlkLenGen tidA tidM tidH k
    SliceSpecJ Lq depS cs
      (jBlkFixedProgGen Lq hL20 cs tidA tidM tidH hdM C bad s k active before wireStart)
      base len jBlkTrLen
      (2 ^ jTreeDepth tidA + 2 ^ jTreeDepth tidM + 2 ^ jTreeDepth tidH + blkTowerLeafLen k)
      ((2 ^ jTreeDepth tidA - 1) + (2 ^ jTreeDepth tidM - 1) + (2 ^ jTreeDepth tidH - 1) + blkTowerNodeLen k)
      st (jBlkStEndGen tidA tidM tidH k base st)
      (fun t => t = tidA ∨ t = tidM ∨ t = tidH ∨
        t = .inr (.blkW2 k) ∨ t = .inr (.blkW3 k) ∨ t = .inr (.blkW4 k) ∨ t = .inr (.blkBaseMask k))
      (jBlkSchedGen tidA tidM tidH k base (st .stage).trTip)
      (fun _ v => before.transcript.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + len - 3) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + len - 2)) := by
  intro depS len
  let l1 := jBlkCommitAMLen tidA tidM
  let l2 := jBlkDrawHLen tidH
  let l3 := 1373
  let l4 := blkTowerLen k + 2
  let b1 := base + l1
  let b2 := b1 + l2
  let b3 := b2 + l3
  let st1 : JTrTag → TrChainState b1 :=
    trStateCast (by dsimp only [b1, l1]; unfold jBlkCommitAMLen; omega)
      (trStateKeep (treePtLen tidA + treePtLen tidM) (trStateUpd st .stage (trChainTip base 2 (by decide))))
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .stage (trChainTip b1 l2 (by dsimp only [l2]; unfold jBlkDrawHLen; omega))
  let st3 : JTrTag → TrChainState b3 := trStateUpd st2 .stage (trChainTip b2 l3 (by decide))
  let stEnd := jBlkStEndGen tidA tidM tidH k base st
  unfold jBlkFixedProgGen jBlkSchedGen
  have h1 := jBlkCommitAMSliceSpecJ hL20 depS cs tidA tidM hAM C s k before base st htip
  refine sliceSpecJ_seqCast (len₂ := l2 + l3 + l4) (nT₂ := 16 + 1373 + (blkTowerTrLen + 2))
    (nL₂ := 2 ^ jTreeDepth tidH + blkTowerLeafLen k)
    (nN₂ := (2 ^ jTreeDepth tidH - 1) + blkTowerNodeLen k)
    (trees₂ := fun t => t = tidH ∨ t = .inr (.blkW2 k) ∨ t = .inr (.blkW3 k) ∨ t = .inr (.blkW4 k) ∨ t = .inr (.blkBaseMask k))
    (by dsimp only [len, l1, l2, l3, l4]; unfold jBlkLenGen; omega) h1 (fun rAM => ?_)
    (fun t h1' h2' => by
      rcases h1' with rfl | rfl <;> rcases h2' with h | h | h | h | h
      · exact hAH h
      · exact hA_tow.1 h
      · exact hA_tow.2.1 h
      · exact hA_tow.2.2.1 h
      · exact hA_tow.2.2.2 h
      · exact hMH h
      · exact hM_tow.1 h
      · exact hM_tow.2.1 h
      · exact hM_tow.2.2.1 h
      · exact hM_tow.2.2.2 h)
    (by unfold jBlkTrLen; omega) (by omega) (by omega)
    (fun _ h => by
      rcases h with (h | h) | (h | h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := by
    simp only [st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = base + 1 := by
    simp only [st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_self, trChainTip]; omega
  have h20 := jBlkDrawHSliceSpecJ hL20 depS cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1 b1 st1 htip1
  rw [htip1_val] at h20
  refine sliceSpecJ_seqCast (len₂ := l3 + l4) (nT₂ := 1373 + (blkTowerTrLen + 2))
    (nL₂ := blkTowerLeafLen k) (nN₂ := blkTowerNodeLen k)
    (trees₂ := fun t => t = .inr (.blkW2 k) ∨ t = .inr (.blkW3 k) ∨ t = .inr (.blkW4 k) ∨ t = .inr (.blkBaseMask k))
    (by omega) h20 (fun rH => ?_)
    (fun t h1' h2' => by
      rw [h1'] at h2'
      rcases h2' with h | h | h | h
      · exact hH_tow.1 h
      · exact hH_tow.2.1 h
      · exact hH_tow.2.2.1 h
      · exact hH_tow.2.2.2 h)
    (by omega) (by omega) (by omega)
    (fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr h)
    (fun _ _ hp => hp.1) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .stage).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have hnoPos2 : (st2 .stage).afterPosTag = false := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .stage).trTip = b2 - 1 := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  let blkActive : Bool :=
    active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
      (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
      (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome &&
      !bad k rH.1
  have h30 := jBlkBodySliceSpecJ hL20 depS cs C hStg s k before blkActive rH.1
    (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2 b2 st2 htip2 hnoPos2
  rw [htip2_val] at h30
  refine sliceSpecJ_seqCast (len₂ := l4) (nT₂ := blkTowerTrLen + 2)
    (nL₂ := blkTowerLeafLen k) (nN₂ := blkTowerNodeLen k)
    (trees₂ := fun t => t = .inr (.blkW2 k) ∨ t = .inr (.blkW3 k) ∨ t = .inr (.blkW4 k) ∨ t = .inr (.blkBaseMask k))
    (by omega) h30 (fun rB => ?_)
    (fun _ hf => False.elim hf)
    (by omega) (by omega) (by omega)
    (fun _ h => by rcases h with hf | h; exact False.elim hf; exact h)
    (fun _ _ hp => hp.2) (fun _ _ _ _ hr => hr)
  have htip3 : (st3 .stage).hasTip = true := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have htip3_val : (st3 .stage).trTip = b3 - 1 := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have h40 := jBlkEndSliceSpecJ hL20 domain shape hdom hsh cs C s k blkActive before wireStart
    ⟨blkSrcA (s.middle k), rAM.2.1⟩ ⟨blkSrcH (s.middle k) rH.1, rH.2.1⟩
    rAM.2.2.getRoot rB.1 rB.2.1 rB.2.2 b3 st3 htip3
  rw [htip3_val] at h40
  exact h40.congr rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      cases tk' with
      | stage =>
        dsimp only [stEnd, jBlkStEndGen, jBlkEndStOut, trStateCast]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterPos, trChainTip]
        dsimp only [b3, b2, b1, l1, l2, l3]; omega
      | blkOpen =>
        dsimp only [stEnd, jBlkStEndGen, jBlkEndStOut, trStateCast]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip]
        dsimp only [b3, b2, b1, l1, l2, l3]; omega
      | jointOpen =>
        have hne : JTrTag.jointOpen ≠ JTrTag.stage := by decide
        dsimp only [stEnd, jBlkStEndGen, jBlkEndStOut, trStateCast]
        apply TrChainState.ext <;>
          simp only [st3, st2, st1, TrChainState.cast, trStateKeep, trStateCast, trStateUpd_ne _ hne])
    (fun _ h => h)
    (fun _ _ hp => by rw [show b3 - 1 = b2 + 1372 by dsimp only [b3, l3]; omega]; exact hp)
    (fun _ _ res _ hr => by
      rw [show base + len - 3 = b3 + blkTowerLen k - 1 by dsimp only [b3, b2, b1, len, l1, l2, l3, l4]; unfold jBlkLenGen; omega,
        show base + len - 2 = b3 + blkTowerLen k by dsimp only [b3, b2, b1, len, l1, l2, l3, l4]; unfold jBlkLenGen; omega]
      exact hr)

theorem jBlkSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig)
    (base : ℕ) (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    SliceSpecJ Lq depS cs
      (jBlkFixedProg Lq hL20 cs C bad s k active before wireStart)
      base jBlkLen jBlkTrLen jBlkLeafLen jBlkNodeLen
      st (jBlkStEnd base st) (jBlkTrees k) (jBlkSchedJ k base (st .stage).trTip)
      (fun _ v => before.transcript.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + jBlkLen - 3) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + jBlkLen - 2)) :=
  (jBlkSliceSpecJ_gen hL20 domain shape hdom hsh cs
    (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
    (.inr (.blkH k)) rfl k
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    C hStg bad s active before wireStart base st htip).congr
    (stOut' := jBlkStEnd base st)
    (jBlkLen_eq k) (le_of_eq rfl) (le_of_eq (jBlkLeafLen_eq k)) (le_of_eq (jBlkNodeLen_eq k))
    (funext fun tk' => by
      cases tk' with
      | stage =>
        dsimp only [jBlkStEnd, jBlkStEndGen, jBlkEndStOut, trStateCast]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterPos, trChainTip]
        rfl
      | blkOpen =>
        dsimp only [jBlkStEnd, jBlkStEndGen, jBlkEndStOut, trStateCast]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip]
        rfl
      | jointOpen =>
        dsimp only [jBlkStEnd, jBlkStEndGen, jBlkEndStOut, trStateCast]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trStateKeep])
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)

/-- Output type for `jBlkChainFixedProg`: `Option (nextState × blockFrames × lastEndTag)` paired with `Tr`. -/
abbrev JBlkChainOut := Option (WireRun.RunState Committed × List Frame × Dig) × Tr

/-- Pure cons helper for `jBlkChainFixedProg`. -/
def jBlkChainCons (f : Frame) (rest : JBlkChainOut) : JBlkChainOut :=
  match rest.1 with
  | none => (none, rest.2)
  | some (st'', fs, endTag'') => (some (st'', f :: fs, endTag''), rest.2)

/-- Inductive fixed-schedule chain over `count` consecutive interior blocks starting at `start`. -/
noncomputable def jBlkChainFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) :
    (start count : ℕ) → start + count ≤ blocks → Bool → WireRun.RunState Committed → Dig →
    PProg (QB Lq) Dig JBlkChainOut
  | _, 0, _, active, before, prevTag =>
    .ret (if active then some (before, [], prevTag) else none, before.transcript)
  | start, m + 1, hbound, active, before, prevTag =>
    (jBlkFixedProg Lq hL20 cs C bad s ⟨start, by omega⟩ active before prevTag).andThen fun r =>
      match r.1 with
      | none =>
        (jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) false
            { before with transcript := r.2 } prevTag).andThen fun rest =>
          .ret (none, rest.2)
      | some (st', f, endTag') =>
        (jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) true
            st' endTag').andThen fun rest =>
          .ret (jBlkChainCons f rest)

def jBlkChainTrees (start count : ℕ) (t : JTreeId) : Prop :=
  ∃ k : Fin blocks, start ≤ k.val ∧ k.val < start + count ∧ jBlkTrees k t

def jBlkChainSchedJ : (start count : ℕ) → start + count ≤ blocks → ℕ → ℕ → ℕ → RawPtSpecJ
  | _, 0, _, _, _ => fun _ => .absorb .stage 0
  | start, m + 1, hbound, base, tip =>
    spliceSchedJ (base + jBlkLen) (jBlkSchedJ ⟨start, by omega⟩ base tip)
      (jBlkChainSchedJ (start + 1) m (by omega) (base + jBlkLen) (base + jBlkLen - 3))

def jBlkChainStOut (base : ℕ) : (count : ℕ) → (JTrTag → TrChainState base) →
    (JTrTag → TrChainState (base + jBlkLen * count))
  | 0, st => trStateKeep 0 st
  | m + 1, st =>
    trStateCast (by rw [Nat.mul_succ]; omega)
      (jBlkStEnd (base + jBlkLen * m) (trStateKeep (jBlkLen * m) st))

theorem jBlkChainStOut_tip (base m : ℕ) (st : JTrTag → TrChainState base) :
    (jBlkChainStOut base (m + 1) st .stage).trTip = base + jBlkLen * (m + 1) - 3 := by
  dsimp only [jBlkChainStOut, jBlkStEnd, jBlkStEndGen, jBlkEndStOut, trStateCast, TrChainState.cast,
    trChainAfterPos, trChainTip]
  have hlen : jBlkLen =
      jBlkCommitAMLen (.inr (.blkA ⟨0, by decide⟩)) (.inl (.segM ⟨1, by decide⟩)) +
        jBlkDrawHLen (.inr (.blkH ⟨0, by decide⟩)) + 1373 + (blkTowerLen ⟨0, by decide⟩ + 2) := rfl
  rw [Nat.mul_succ]
  omega

private theorem jBlkStEnd_stage_trTip (base : ℕ) (st : JTrTag → TrChainState base) :
    (jBlkStEnd base st .stage).trTip = base + jBlkLen - 3 := by
  have h := jBlkChainStOut_tip base 0 st
  dsimp only [jBlkChainStOut, jBlkStEnd, jBlkStEndGen, jBlkEndStOut, trStateCast, TrChainState.cast,
    trChainAfterPos, trChainTip] at h ⊢
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h
  exact h

private theorem jBlkStEnd_jointOpen (base : ℕ) (st : JTrTag → TrChainState base) :
    (jBlkStEnd base st .jointOpen).hasTip = (st .jointOpen).hasTip ∧
    (jBlkStEnd base st .jointOpen).trTip = (st .jointOpen).trTip ∧
    (jBlkStEnd base st .jointOpen).afterPosTag = (st .jointOpen).afterPosTag :=
  ⟨rfl, rfl, rfl⟩

private theorem trStateKeep_fields {b : ℕ} (d : ℕ) (st : JTrTag → TrChainState b) (tk : JTrTag) :
    (trStateKeep d st tk).hasTip = (st tk).hasTip ∧
    (trStateKeep d st tk).trTip = (st tk).trTip ∧
    (trStateKeep d st tk).afterPosTag = (st tk).afterPosTag :=
  ⟨rfl, rfl, rfl⟩

private theorem jBlkChainStOut_succ (base m : ℕ) (st : JTrTag → TrChainState base) :
    jBlkChainStOut base (m + 1) st =
      trStateCast (by rw [Nat.mul_succ]; omega)
        (jBlkChainStOut (base + jBlkLen) m (jBlkStEnd base st)) := by
  cases m with
  | zero =>
    dsimp only [jBlkChainStOut]
    apply trStateCast_eq_of
    intro tk'
    cases tk' with
    | stage =>
      dsimp only [trStateCast, trStateKeep, TrChainState.cast, jBlkStEnd, jBlkStEndGen, jBlkEndStOut,
        trChainAfterPos, trChainTip]
      exact ⟨rfl, rfl, rfl⟩
    | blkOpen =>
      dsimp only [trStateCast, trStateKeep, TrChainState.cast, jBlkStEnd, jBlkStEndGen, jBlkEndStOut, trChainTip]
      exact ⟨rfl, rfl, rfl⟩
    | jointOpen =>
      obtain ⟨h1, h2, h3⟩ := jBlkStEnd_jointOpen (base + jBlkLen * 0) (trStateKeep (jBlkLen * 0) st)
      obtain ⟨p1, p2, p3⟩ := trStateKeep_fields (jBlkLen * 0) st .jointOpen
      obtain ⟨q1, q2, q3⟩ := trStateKeep_fields 0 (jBlkStEnd base st) .jointOpen
      obtain ⟨k1, k2, k3⟩ := jBlkStEnd_jointOpen base st
      exact ⟨(h1.trans p1).trans (k1.symm.trans q1.symm),
        (h2.trans p2).trans (k2.symm.trans q2.symm),
        (h3.trans p3).trans (k3.symm.trans q3.symm)⟩
  | succ m' =>
    have hbase : base + jBlkLen * (m' + 1) = base + jBlkLen + jBlkLen * m' := by
      rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm (jBlkLen * m') jBlkLen, ← Nat.add_assoc]
    dsimp only [jBlkChainStOut]
    rw [trStateCast_comp]
    apply trStateCast_eq_of
    intro tk'
    cases tk' with
    | stage =>
      dsimp only [trStateCast, trStateKeep, TrChainState.cast, jBlkStEnd, jBlkStEndGen, jBlkEndStOut,
        trChainAfterPos, trChainTip]
      exact ⟨rfl, by rw [hbase], rfl⟩
    | blkOpen =>
      dsimp only [trStateCast, trStateKeep, TrChainState.cast, jBlkStEnd, jBlkStEndGen, jBlkEndStOut, trChainTip]
      exact ⟨rfl, by rw [hbase], rfl⟩
    | jointOpen =>
      obtain ⟨h1, h2, h3⟩ := jBlkStEnd_jointOpen (base + jBlkLen * (m' + 1)) (trStateKeep (jBlkLen * (m' + 1)) st)
      obtain ⟨p1, p2, p3⟩ := trStateKeep_fields (jBlkLen * (m' + 1)) st .jointOpen
      obtain ⟨r1, r2, r3⟩ := jBlkStEnd_jointOpen (base + jBlkLen + jBlkLen * m') (trStateKeep (jBlkLen * m') (jBlkStEnd base st))
      obtain ⟨q1, q2, q3⟩ := trStateKeep_fields (jBlkLen * m') (jBlkStEnd base st) .jointOpen
      obtain ⟨k1, k2, k3⟩ := jBlkStEnd_jointOpen base st
      exact ⟨(h1.trans p1).trans (k1.symm.trans (q1.symm.trans r1.symm)),
        (h2.trans p2).trans (k2.symm.trans (q2.symm.trans r2.symm)),
        (h3.trans p3).trans (k3.symm.trans (q3.symm.trans r3.symm))⟩

theorem jBlkChainSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) :
    ∀ (count start : ℕ) (hbound : start + count ≤ blocks) (active : Bool)
      (before : WireRun.RunState Committed) (prevTag : Dig) (base : ℕ)
      (st : JTrTag → TrChainState base), (st .stage).hasTip = true →
      let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
      SliceSpecJ Lq depS cs
        (jBlkChainFixedProg Lq hL20 cs C bad s start count hbound active before prevTag)
        base (jBlkLen * count) (jBlkTrLen * count) (jBlkLeafLen * count) (jBlkNodeLen * count)
        st (jBlkChainStOut base count st)
        (jBlkChainTrees start count) (jBlkChainSchedJ start count hbound base (st .stage).trTip)
        (fun _ v => before.transcript.state = v (st .stage).trTip)
        (fun _ v res => res.2.state = v (jBlkChainStOut base count st .stage).trTip ∧
          ∀ st' fs e, res.1 = some (st', fs, e) →
            st'.transcript = res.2 ∧ (count = 0 → e = prevTag) ∧
            (0 < count → e = posTagOfVJ v (base + jBlkLen * count - 2)))
  | 0, start, _, active, before, prevTag, base, st, _ =>
    (retSliceSpecJ _ base st
      (fun _ v => before.transcript.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (jBlkChainStOut base 0 st .stage).trTip ∧
        ∀ st' fs e, res.1 = some (st', fs, e) →
          st'.transcript = res.2 ∧ (0 = 0 → e = prevTag) ∧
          (0 < 0 → e = posTagOfVJ v (base + jBlkLen * 0 - 2)))
      (fun _ _ hp => ⟨hp, fun st' fs e heq => by
        dsimp only at heq; split_ifs at heq; cases heq; exact ⟨rfl, fun _ => rfl, fun h => by omega⟩⟩)
      (fun _ => .absorb .stage 0)).congr
      rfl le_rfl le_rfl le_rfl
      (funext fun _ => rfl)
      (fun _ h => False.elim h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  | m + 1, start, hbound, active, before, prevTag, base, st, htip => by
    intro depS
    let b1 := base + jBlkLen
    let st1 : JTrTag → TrChainState b1 := jBlkStEnd base st
    have htip1 : (st1 .stage).hasTip = true := rfl
    have htip1_val : (st1 .stage).trTip = b1 - 3 := jBlkStEnd_stage_trTip base st
    have hstEnd : jBlkChainStOut base (m + 1) st =
        trStateCast (by rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm (jBlkLen * m) jBlkLen, ← Nat.add_assoc])
          (jBlkChainStOut b1 m st1) :=
      jBlkChainStOut_succ base m st
    have h1 := jBlkSliceSpecJ hL20 domain shape hdom hsh cs C hStg bad s ⟨start, by omega⟩
      active before prevTag base st htip
    unfold jBlkChainFixedProg jBlkChainSchedJ
    refine sliceSpecJ_seqCast (len₂ := jBlkLen * m) (nT₂ := jBlkTrLen * m)
      (nL₂ := jBlkLeafLen * m) (nN₂ := jBlkNodeLen * m)
      (trees₂ := jBlkChainTrees (start + 1) m)
      (by rw [Nat.mul_succ, Nat.add_comm]) h1 (fun r => ?_)
      (fun t h1' h2' => by
        obtain ⟨k', hk1, _, hkt⟩ := h2'
        exact jBlkTrees_disj (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega) h1' hkt)
      (le_of_eq (by rw [Nat.mul_succ, Nat.add_comm]))
      (le_of_eq (by rw [Nat.mul_succ, Nat.add_comm]))
      (le_of_eq (by rw [Nat.mul_succ, Nat.add_comm]))
      (fun t h => by
        rcases h with h | ⟨k', hk1, hk2, hkt⟩
        · exact ⟨⟨start, by omega⟩, le_rfl, by dsimp only; omega, h⟩
        · exact ⟨k', by omega, by omega, hkt⟩)
      (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
    have htipEq : (jBlkChainStOut b1 m st1 .stage).trTip = (jBlkChainStOut base (m + 1) st .stage).trTip := by
      rw [hstEnd, trStateCast_trTip]
    cases hr1 : r.1 with
    | none =>
      have h2 := jBlkChainSliceSpecJ hL20 domain shape hdom hsh cs C hStg bad s
        m (start + 1) (by omega) false { before with transcript := r.2 } prevTag b1 st1 htip1
      rw [htip1_val] at h2
      exact (sliceSpecJ_mapRet
        (fun rest : JBlkChainOut =>
          ((none : Option (WireRun.RunState Committed × List Frame × Dig)), rest.2)) h2
        (fun _ _ hp => hp.1)
        (fun _ _ rest _ hrest => ⟨by rw [← htipEq]; exact hrest.1, fun _ _ _ h => by cases h⟩)).congr
        rfl le_rfl le_rfl le_rfl
        (by rw [hstEnd, trStateCast_comp])
        (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
    | some p =>
      obtain ⟨st', f, endTag'⟩ := p
      have h20 := jBlkChainSliceSpecJ hL20 domain shape hdom hsh cs C hStg bad s
        m (start + 1) (by omega) true st' endTag' b1 st1 htip1
      rw [htip1_val] at h20
      exact (sliceSpecJ_mapRet (jBlkChainCons f) h20
        (fun _ _ hp => by rw [(hp.2 st' f endTag' rfl).1]; exact hp.1)
        (fun _ v rest hp hrest => by
          have hend : endTag' = posTagOfVJ v (base + jBlkLen - 2) := (hp.2 st' f endTag' rfl).2
          have hcons2 : (jBlkChainCons f rest).2 = rest.2 := by
            unfold jBlkChainCons; cases rest.1 <;> rfl
          refine ⟨by rw [hcons2, ← htipEq]; exact hrest.1, fun st'' fs e heq => ?_⟩
          rw [hcons2]
          unfold jBlkChainCons at heq
          cases hro : rest.1 with
          | none => rw [hro] at heq; cases heq
          | some q =>
            obtain ⟨st0, fs0, e0⟩ := q
            rw [hro] at heq; cases heq
            have hsub := hrest.2 st'' fs0 e hro
            refine ⟨hsub.1, fun hz => absurd hz (Nat.succ_ne_zero m), fun _ => ?_⟩
            cases m with
            | zero =>
              rw [Nat.mul_one, hsub.2.1 rfl]; exact hend
            | succ m' =>
              have hidx : base + jBlkLen * (m' + 1 + 1) = b1 + jBlkLen * (m' + 1) := by
                dsimp only [b1]
                rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm (jBlkLen * (m' + 1)) jBlkLen, ← Nat.add_assoc]
              rw [hidx]
              exact hsub.2.2 (Nat.succ_pos m'))).congr
        rfl le_rfl le_rfl le_rfl
        (by rw [hstEnd, trStateCast_comp])
        (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)

end BlkStage

/-! ## 4. Fixed-Schedule Stage `OUT-C` (`jOutcFixedProg`) -/

section OutcStage

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Sub-program 1 of OUT-C: commit `A` (`tidA`) + commit `M` (`tidM`) + `outcHeadPairs` (6) + 2 draws. -/
noncomputable def jOutcHeadProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed) :
    PProg (QB Lq) Dig (MerkleLevels (jTreeDepth tidA) × MerkleLevels (jTreeDepth tidM) × List Fp2 × Tr) :=
  (commitTableFixedProg Lq hL20 cs tidA s.output.a).andThen fun treeA =>
  (commitTableFixedProg Lq hL20 cs tidM (mTab 8 (cosetPt (rootFp 12)) s.output.m)).andThen fun treeM =>
  (trAbsOpsFixedProg Lq hL20 .stage before.transcript (outcHeadPairs C.output treeA.getRoot treeM.getRoot)
      (outcHeadPairs_lab64 C.output _ _)).andThen fun t1 =>
  (trChallengeFp2VecKeyed Lq (by omega) JTrTag.stage.key 2 t1).andThen fun rCh =>
    .ret (treeA, treeM, rCh.1, rCh.2)

def jOutcHeadLen (tidA tidM : JTreeId) : ℕ :=
  treePtLen tidA + treePtLen tidM + 8

def jOutcHeadSchedGen (tidA tidM : JTreeId) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + treePtLen tidA
  let b2 := b1 + treePtLen tidM
  let b3 := b2 + 6
  spliceSchedJ b1 (jMerkleSched tidA jV2StageTag.node base) <|
  spliceSchedJ b2 (jMerkleSched tidM jV2StageTag.node b1) <|
  spliceSchedJ b3 (absVecSchedJ .stage b2 tip) <|
  (rawPtSpecToJ .stage jV2StageTag.node ∘ squeezeVecSched b3 (b3 - 1))

theorem jOutcHeadSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM : JTreeId) (hAM : tidA ≠ tidM)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let len := jOutcHeadLen tidA tidM
    SliceSpecJ Lq depS cs (jOutcHeadProg Lq hL20 cs tidA tidM C s before)
      base len 8 (2 ^ jTreeDepth tidA + 2 ^ jTreeDepth tidM)
      ((2 ^ jTreeDepth tidA - 1) + (2 ^ jTreeDepth tidM - 1))
      st (trStateUpd st .stage (trChainTip base len (by unfold len jOutcHeadLen; omega)))
      (fun t => t = tidA ∨ t = tidM) (jOutcHeadSchedGen tidA tidM base (st .stage).trTip)
      (fun _ v => before.transcript.state = v (st .stage).trTip)
      (fun _ v r => r.1 = levelsOfV v (jTreeDepth tidA) base ∧
        r.2.1 = levelsOfV v (jTreeDepth tidM) (base + treePtLen tidA) ∧
        r.2.2.2.state = v (base + len - 1)) := by
  intro len
  let b1 := base + treePtLen tidA
  let b2 := b1 + treePtLen tidM
  let b3 := b2 + 6
  let st1 : JTrTag → TrChainState b1 := trStateKeep (treePtLen tidA) st
  let st2 : JTrTag → TrChainState b2 := trStateKeep (treePtLen tidM) st1
  let st3 : JTrTag → TrChainState b3 := trStateUpd st2 .stage (trChainAfterVec b2 (st2 .stage) 6)
  let stEnd : JTrTag → TrChainState (base + len) :=
    trStateUpd st .stage (trChainTip base len (by unfold len jOutcHeadLen; omega))
  unfold jOutcHeadProg jOutcHeadSchedGen
  have h1 := keepFact (fun _ v => before.transcript.state = v (st .stage).trTip)
    (commitTableSliceSpecJ hL20 depS cs tidA s.output.a base st (fun _ v => before.transcript.state = v (st .stage).trTip))
  refine SliceSpecJ.seq (len₂ := treePtLen tidM + 8) (nT₂ := 8)
    (nL₂ := 2 ^ jTreeDepth tidM) (nN₂ := 2 ^ jTreeDepth tidM - 1)
    (stOut₂ := trStateCast (by unfold len jOutcHeadLen; omega) stEnd)
    (trees₂ := fun t => t = tidM) h1 (fun treeA => ?_)
    (fun t h1' h2' => by rw [h1'] at h2'; exact hAM h2')
    (by unfold len jOutcHeadLen; omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr h)
    (fun _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ hr => hr)
  have h2 := keepFact (fun _ v => before.transcript.state = v (st .stage).trTip ∧ treeA = levelsOfV v (jTreeDepth tidA) base)
    (commitTableSliceSpecJ hL20 depS cs tidM (mTab 8 (cosetPt (rootFp 12)) s.output.m) b1 st1
      (fun _ v => before.transcript.state = v (st .stage).trTip ∧ treeA = levelsOfV v (jTreeDepth tidA) base))
  refine SliceSpecJ.seq (len₂ := 8) (nT₂ := 8) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by unfold len jOutcHeadLen; omega) stEnd) h2 (fun treeM => ?_)
    (fun _ _ hf => False.elim hf) (by omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | hf; exact h; exact False.elim hf)
    (fun _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.1, hp.2.1⟩) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .stage).hasTip = true := htip
  have htip2_val : (st2 .stage).trTip = (st .stage).trTip := rfl
  have h30 := trAbsOpsSliceSpecJ_exact hL20 depS cs .stage (outcHeadPairs C.output treeA.getRoot treeM.getRoot)
    (outcHeadPairs_lab64 C.output _ _) before.transcript b2 st2 htip2
  rw [htip2_val] at h30
  have h3 := keepFact (fun _ v => treeA = levelsOfV v (jTreeDepth tidA) base ∧
      treeM = levelsOfV v (jTreeDepth tidM) b1) h30
  refine SliceSpecJ.seq (len₂ := 2) (nT₂ := 2) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by dsimp only [len]; unfold jOutcHeadLen; omega) stEnd) h3 (fun t1 => ?_)
    (fun _ hf => False.elim hf) (by rfl) (le_of_eq rfl) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨⟨hp.1.2, hp.2.1⟩, hp.1.1⟩) (fun _ _ _ _ hr => hr)
  have htip3 : (st3 .stage).hasTip = true := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have hnoPos3 : (st3 .stage).afterPosTag = false := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have htip3_val : (st3 .stage).trTip = b3 - 1 := by
    dsimp only [st3]; rw [trStateUpd_self, trChainAfterVec_pos _ (by decide)]; rfl
  have h40 := trChallengeFp2VecSliceSpecJ (by omega) depS cs .stage 2 t1 b3 st3 htip3 hnoPos3
  rw [htip3_val] at h40
  have h4 := keepFact (fun _ v => treeA = levelsOfV v (jTreeDepth tidA) base ∧
      treeM = levelsOfV v (jTreeDepth tidM) b1) h40
  refine sliceSpecJ_congrSched (h4.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun rCh =>
    retSliceSpecJ (treeA, treeM, rCh.1, rCh.2) (b3 + 2)
      (trStateUpd st3 .stage (trChainAfterVec b3 (st3 .stage) 2))
      (fun _ v => (treeA = levelsOfV v (jTreeDepth tidA) base ∧ treeM = levelsOfV v (jTreeDepth tidM) b1) ∧
        rCh.1 = (List.range 2).map (fun k => challengeFp2Of (v (b3 + k))) ∧
        rCh.2.state = v (trChainAfterVec b3 (st3 .stage) 2).trTip)
      (fun _ v r => r.1 = levelsOfV v (jTreeDepth tidA) base ∧ r.2.1 = levelsOfV v (jTreeDepth tidM) b1 ∧
        r.2.2.2.state = v (base + len - 1))
      (fun _ _ hr => ⟨hr.1.1, hr.1.2, by
        have ht : (trChainAfterVec b3 (st3 .stage) 2).trTip = base + len - 1 := by
          rw [trChainAfterVec_pos _ (by decide)]; dsimp only [trChainTip, b3, b2, b1, len]; unfold jOutcHeadLen; omega
        rw [ht] at hr; exact hr.2.2⟩)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        rw [trChainAfterVec_pos _ (by decide)]
        refine ⟨rfl, ?_, rfl⟩
        dsimp only [trChainTip, b3, b2, b1, len]; unfold jOutcHeadLen; omega
      · simp only [stEnd, st3, st2, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp.1, by
      have hlen6 : (outcHeadPairs C.output treeA.getRoot treeM.getRoot).length = 6 := rfl
      have ht : (trChainAfterVec b2 (st2 .stage) (outcHeadPairs C.output treeA.getRoot treeM.getRoot).length).trTip = b3 - 1 := by
        rw [hlen6, trChainAfterVec_pos _ (by decide)]; rfl
      rw [ht] at hp; exact hp.2.1⟩)
    (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

/-- Sub-program 2 of OUT-C: commit `H` (`tidH`) + `rootAbsPairs labH` (3) + `ownedSlotsFixedProg` (8 slots, `290`). -/
noncomputable def jOutcSlotsProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (active : Bool) (ar mr : Dig) (ch : List Fp2) (tCh : Tr) :
    PProg (QB Lq) Dig (MerkleLevels (jTreeDepth tidH) × EndpointSlotHead × Option (List SlotProof × SlotCursor) × Tr) :=
  (commitTableFixedProg Lq hL20 cs tidH (s.output.h ch)).andThen fun treeH =>
  (trAbsOpsFixedProg Lq hL20 .stage tCh (rootAbsPairs labH treeH.getRoot C.output.bp.hRows C.output.bp.logCols)
      (rootAbsPairs_lab64 labH (by decide) _ _ _)).andThen fun tH =>
  (ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
      ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) before.owner.sourceSeal.prepared .outC
      (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 active 0
      (slotStart ⟨ar, mr, treeH.getRoot, ch, tH⟩ before.owner.pairs before.joint.census)).andThen fun rSl =>
    .ret (treeH, ⟨ar, mr, treeH.getRoot, ch, tH⟩, rSl.1, rSl.2)

def jOutcSlotsLen (tidH : JTreeId) : ℕ :=
  treePtLen tidH + 3 + 290

def jOutcSlotsSchedGen (tidH : JTreeId) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + treePtLen tidH
  let b2 := b1 + 3
  spliceSchedJ b1 (jMerkleSched tidH jV2StageTag.node base) <|
  spliceSchedJ b2 (absVecSchedJ .stage b1 tip) <|
  (rawPtSpecToJ .stage jV2StageTag.node ∘ slotsFixedSched cCfg.output.bp 0 8 b2 (b2 - 1))

theorem jOutcSlotsSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId) (C : NativeConfig)
    (hStg : StgSame C.output.bp cCfg.output.bp)
    (s : NativeSample) (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (tCh : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let len := jOutcSlotsLen tidH
    SliceSpecJ Lq depS cs (jOutcSlotsProg Lq hL20 cs tidH C s before active ar mr ch tCh)
      base len 293 (2 ^ jTreeDepth tidH) (2 ^ jTreeDepth tidH - 1)
      st (trStateUpd st .stage (trChainTip base len (by unfold len jOutcSlotsLen; omega)))
      (fun t => t = tidH) (jOutcSlotsSchedGen tidH base (st .stage).trTip)
      (fun _ v => tCh.state = v (st .stage).trTip)
      (fun _ v r => r.1 = levelsOfV v (jTreeDepth tidH) base ∧ r.2.2.2.state = v (base + len - 1) ∧
        ∀ sps cur', r.2.2.1 = some (sps, cur') → cur'.tr = r.2.2.2) := by
  intro len
  let b1 := base + treePtLen tidH
  let b2 := b1 + 3
  let st1 : JTrTag → TrChainState b1 := trStateKeep (treePtLen tidH) st
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .stage (trChainAfterVec b1 (st1 .stage) 3)
  let stEnd : JTrTag → TrChainState (base + len) :=
    trStateUpd st .stage (trChainTip base len (by unfold len jOutcSlotsLen; omega))
  unfold jOutcSlotsProg jOutcSlotsSchedGen
  have h1 := keepFact (fun _ v => tCh.state = v (st .stage).trTip)
    (commitTableSliceSpecJ hL20 depS cs tidH (s.output.h ch) base st (fun _ v => tCh.state = v (st .stage).trTip))
  refine SliceSpecJ.seq (len₂ := 293) (nT₂ := 293) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by unfold len jOutcSlotsLen; omega) stEnd) h1 (fun treeH => ?_)
    (fun _ _ hf => False.elim hf) (by unfold len jOutcSlotsLen; omega) (by omega) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | hf; exact h; exact False.elim hf)
    (fun _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := htip
  have htip1_val : (st1 .stage).trTip = (st .stage).trTip := rfl
  have h20 := trAbsOpsSliceSpecJ_exact hL20 depS cs .stage
    (rootAbsPairs labH treeH.getRoot C.output.bp.hRows C.output.bp.logCols)
    (rootAbsPairs_lab64 labH (by decide) _ _ _) tCh b1 st1 htip1
  rw [htip1_val] at h20
  have h2 := keepFact (fun _ v => treeH = levelsOfV v (jTreeDepth tidH) base) h20
  refine SliceSpecJ.seq (len₂ := 290) (nT₂ := 290) (nL₂ := 0) (nN₂ := 0)
    (stOut₂ := trStateCast (by dsimp only [len]; unfold jOutcSlotsLen; omega) stEnd) h2 (fun tH => ?_)
    (fun _ hf => False.elim hf) (by rfl) (le_of_eq rfl) (by omega) (by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp.2.1, hp.1⟩) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .stage).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have hnoPos2 : (st2 .stage).afterPosTag = false := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .stage).trTip = b2 - 1 := by
    dsimp only [st2]; rw [trStateUpd_self, trChainAfterVec_pos _ (by decide)]; rfl
  have hslLen : slotsFixedLen C.output.bp 0 8 = 290 := by
    rw [slotsFixedLen_of_stgSame hStg]; exact slotsFixedLen_cOutcP
  have hslSched : slotsFixedSched C.output.bp 0 8 b2 (b2 - 1) =
      slotsFixedSched cCfg.output.bp 0 8 b2 (b2 - 1) :=
    slotsFixedSched_of_stgSame hStg 0 8 b2 (b2 - 1)
  have h30 := ownedSlotsSliceSpecJ hL20 depS cs C.output.bp (fun _ => C.output.bp.endpointLogN)
    jOutcSel ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) before.owner.sourceSeal.prepared .outC
    (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 0 b2 active
    (slotStart ⟨ar, mr, treeH.getRoot, ch, tH⟩ before.owner.pairs before.joint.census) st2 htip2 hnoPos2
  rw [htip2_val, hslSched] at h30
  have h31 := h30.congr (stOut' := trStateUpd st2 .stage (trChainTip b2 290 (by decide)))
    hslLen (by rw [hslLen]) le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        rw [trChainAfterVec_pos _ (by rw [hslLen]; decide)]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip, hslLen]
      · dsimp only [trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
        apply TrChainState.ext <;> simp only [TrChainState.cast])
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => by
      have ht : (trChainAfterVec b2 (st2 .stage) (slotsFixedLen C.output.bp 0 8)).trTip = b2 + 290 - 1 := by
        rw [trChainAfterVec_pos _ (by rw [hslLen]; decide)]; simp only [trChainTip, hslLen]
      rw [ht] at hr; exact hr)
  have h3 := keepFact (fun _ v => treeH = levelsOfV v (jTreeDepth tidH) base) h31
  refine sliceSpecJ_congrSched (h3.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0) (fun rSl =>
    retSliceSpecJ (treeH, (⟨ar, mr, treeH.getRoot, ch, tH⟩ : EndpointSlotHead), rSl.1, rSl.2) (b2 + 290)
      (trStateUpd st2 .stage (trChainTip b2 290 (by decide)))
      (fun _ v => treeH = levelsOfV v (jTreeDepth tidH) base ∧
        rSl.2.state = v (b2 + 290 - 1) ∧ ∀ sps cur', rSl.1 = some (sps, cur') → cur'.tr = rSl.2)
      (fun _ v r => r.1 = levelsOfV v (jTreeDepth tidH) base ∧ r.2.2.2.state = v (base + len - 1) ∧
        ∀ sps cur', r.2.2.1 = some (sps, cur') → cur'.tr = r.2.2.2)
      (fun _ _ hr => ⟨hr.1, by rw [show base + len - 1 = b2 + 290 - 1 by dsimp only [len, b2, b1]; unfold jOutcSlotsLen; omega]; exact hr.2.1, hr.2.2⟩)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        refine ⟨rfl, ?_, rfl⟩; dsimp only [trChainTip, b2, b1, len]; unfold jOutcSlotsLen; omega
      · simp only [stEnd, st2, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp.1, by
      have hlen3 : (rootAbsPairs labH treeH.getRoot C.output.bp.hRows C.output.bp.logCols).length = 3 := rfl
      have ht : (trChainAfterVec b1 (st1 .stage) (rootAbsPairs labH treeH.getRoot C.output.bp.hRows C.output.bp.logCols).length).trTip = b2 - 1 := by
        rw [hlen3, trChainAfterVec_pos _ (by decide)]; rfl
      rw [ht] at hp; exact hp.2.1⟩)
    (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

/-- Pure assembly helper for OUT-C final `.ret`. -/
def jOutcAssemble (C : NativeConfig) (before : WireRun.RunState Committed)
    (wireStart endTag : Dig) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (rMAH : Option OwnedEndpoints.Opened)
    (towBytes : List UInt8) (trEnd : Tr) : JStageOut :=
  match rSl with
  | none => (none, trEnd)
  | some (sps, cur') =>
    match rMAH with
    | none => (none, trEnd)
    | some opened =>
      if before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root ∧ cur'.acc.claims.inp.isEmpty then
        let seg : StageSeg := ⟨none, opened.core head sps, []⟩
        let g := OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk
        match InWire.validateStageWireShape g seg with
        | .error _ => (none, trEnd)
        | .ok () =>
          match finishCensusProjection ⟨cur'.pairs.next, cur'.census⟩ with
          | none => (none, trEnd)
          | some finC =>
            match WideExec.projectWide finC with
            | none => (none, trEnd)
            | some _ =>
              match encodeJOutPure g OutWire.shield3bOutJointGeo seg towBytes before.binding wireStart endTag with
              | .error _ => (none, trEnd)
              | .ok frame => (some (stateAfter before .done cur'.pairs finC trEnd, frame, endTag), trEnd)
      else (none, trEnd)

private theorem jOutcAssemble_snd (C : NativeConfig) (before : WireRun.RunState Committed)
    (wireStart endTag : Dig) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (rMAH : Option OwnedEndpoints.Opened)
    (towBytes : List UInt8) (trEnd : Tr) :
    (jOutcAssemble C before wireStart endTag head rSl rMAH towBytes trEnd).2 = trEnd := by
  unfold jOutcAssemble
  cases rSl with
  | none => rfl
  | some p =>
    cases rMAH with
    | none => rfl
    | some opened =>
      dsimp only
      split
      · cases InWire.validateStageWireShape _ _ with
        | error _ => rfl
        | ok u =>
          cases u
          dsimp only
          cases finishCensusProjection _ with
          | none => rfl
          | some fc =>
            dsimp only
            cases WideExec.projectWide fc with
            | none => rfl
            | some _ =>
              dsimp only
              cases encodeJOutPure _ _ _ _ _ _ _ <;> rfl
      · rfl

private theorem jOutcAssemble_some (C : NativeConfig) (before : WireRun.RunState Committed)
    (wireStart endTag : Dig) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (rMAH : Option OwnedEndpoints.Opened)
    (towBytes : List UInt8) (trEnd : Tr)
    (st' : WireRun.RunState Committed) (f : Frame) (e : Dig)
    (heq : (jOutcAssemble C before wireStart endTag head rSl rMAH towBytes trEnd).1 = some (st', f, e)) :
    st'.transcript = trEnd ∧ e = endTag := by
  unfold jOutcAssemble at heq
  cases rSl with
  | none => cases heq
  | some p =>
    cases rMAH with
    | none => cases heq
    | some opened =>
      dsimp only at heq
      split at heq
      · cases hv : InWire.validateStageWireShape (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk)
            ⟨none, opened.core head p.1, []⟩ with
        | error _ => rw [hv] at heq; cases heq
        | ok u =>
          cases u; rw [hv] at heq; dsimp only at heq
          cases hf : finishCensusProjection ⟨p.2.pairs.next, p.2.census⟩ with
          | none => rw [hf] at heq; cases heq
          | some fc =>
            rw [hf] at heq; dsimp only at heq
            cases hw : WideExec.projectWide fc with
            | none => rw [hw] at heq; cases heq
            | some ww =>
              rw [hw] at heq; dsimp only at heq
              cases henc : encodeJOutPure (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk)
                  OutWire.shield3bOutJointGeo ⟨none, opened.core head p.1, []⟩ towBytes before.binding wireStart endTag with
              | error _ => rw [henc] at heq; cases heq
              | ok fr => rw [henc] at heq; cases heq; exact ⟨rfl, rfl⟩
      · cases heq

/-- Sub-program 3 of OUT-C: `openMAHFixedProg` (`389`) + `jointTowerFixedProg` + `posTagKeyed` (`2`). -/
noncomputable def jOutcOpenEndProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (treeA treeH : MerkleLevels 14) (treeM : MerkleLevels 12)
    (wireStart : Dig) (ch : List Fp2) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (trSl : Tr) :
    PProg (QB Lq) Dig JStageOut :=
  let cur1 : SlotCursor := match rSl with
    | some (_, cur') => cur'
    | none => { slotStart head before.owner.pairs before.joint.census with tr := trSl }
  let claims : List SiteJ :=
    (match finishCensusProjection ⟨cur1.pairs.next, cur1.census⟩ with
     | some c => WideExec.projectWide c
     | none => none).getD []
  (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA C.output) (QLOutC.geoH C.output) s.output.m s.output.a (s.output.h ch)
      treeM treeA treeH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.isSome cur1).andThen fun rMAH =>
  (jointTowerFixedProg Lq hL20 cs before.owner.sourceSeal.source claims rMAH.2 s.joint.switch).andThen fun rTow =>
  (posTagKeyed Lq (by omega) JTrTag.stage.key rTow.2).andThen fun endTag =>
    .ret (jOutcAssemble C before wireStart endTag head rSl rMAH.1 rTow.1 rTow.2)

def jOutcOpenEndLen : ℕ := 389 + jointTowerLen + 2

def jOutcOpenEndSchedJ (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 389
  let b2 := b1 + jointTowerLen
  spliceSchedJ b1 (openMAHFixedSched 8 29 76 16 10 38 5 256 base tip) <|
  spliceSchedJ b2 (jointTowerSchedJ b1 (b1 - 1)) <|
  (rawPtSpecToJ .stage jV2StageTag.node ∘ fun j => if j = b2 then .squeeze (b2 - 1) else .squeeze b2)

private theorem jointTowerSuffixOff_pos : 0 < jointTowerSuffixOff := by
  unfold jointTowerSuffixOff jointTowerFirstTrLen jointOuterAbsLen; omega

private theorem jointTowerLen_pos : 0 < jointTowerLen := by
  unfold jointTowerLen; have := jointTowerSuffixOff_pos; omega

private theorem jointTowerSuffix_le_len :
    jointTowerSuffixOff + suffixLen OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) ≤
      jointTowerLen := by
  unfold jointTowerLen; omega

def jOutcOpenEndStOut (base : ℕ) (st : JTrTag → TrChainState base) :
    JTrTag → TrChainState (base + jOutcOpenEndLen) :=
  fun tk =>
    match tk with
    | .stage =>
      trChainAfterPos (base + (389 + jointTowerLen))
        (trChainTip base (389 + jointTowerLen) (Nat.add_pos_right 389 jointTowerLen_pos)) rfl
        |> TrChainState.cast (by unfold jOutcOpenEndLen; omega)
    | .blkOpen =>
      ⟨(st .blkOpen).hasTip, (st .blkOpen).trTip,
        fun hh => by have := (st .blkOpen).htip_lt hh; omega, (st .blkOpen).afterPosTag, (st .blkOpen).hpos⟩
    | .jointOpen =>
      let s := trChainTip (base + 389)
        (jointTowerSuffixOff + suffixLen OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask))
        (Nat.add_pos_left jointTowerSuffixOff_pos _)
      ⟨s.hasTip, s.trTip, fun hh => by have := s.htip_lt hh; have := jointTowerSuffix_le_len; unfold jOutcOpenEndLen; omega,
        s.afterPosTag, s.hpos⟩

theorem jOutcOpenEndSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig) (s : NativeSample)
    (before : WireRun.RunState Committed) (treeA treeH : MerkleLevels 14) (treeM : MerkleLevels 12)
    (wireStart : Dig) (ch : List Fp2) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor)) (trSl : Tr)
    (base : ℕ) (st : JTrTag → TrChainState base)
    (htip : (st .stage).hasTip = true) (hnoPos : (st .stage).afterPosTag = false) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    SliceSpecJ Lq depS cs
      (jOutcOpenEndProg Lq hL20 cs C s before treeA treeH treeM wireStart ch head rSl trSl)
      base jOutcOpenEndLen (389 + jointTowerTrLen + 2) jointTowerLeafLen jointTowerNodeLen
      st (jOutcOpenEndStOut base st)
      (fun t => t = .inr .jointW2 ∨ t = .inr .jointW3 ∨ t = .inr .jointW4 ∨ t = .inr .jointBaseMask)
      (jOutcOpenEndSchedJ base (st .stage).trTip)
      (fun _ v => trSl.state = v (st .stage).trTip ∧ ∀ sps cur', rSl = some (sps, cur') → cur'.tr = trSl)
      (fun _ v res => res.2.state = v (base + jOutcOpenEndLen - 3) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + jOutcOpenEndLen - 2)) := by
  intro depS
  let b1 := base + 389
  let b2 := b1 + jointTowerLen
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base 389 (by decide))
  let st2 : JTrTag → TrChainState b2 := fun tk =>
    match tk with
    | .stage => trChainTip b1 jointTowerLen jointTowerLen_pos
    | .blkOpen =>
      ⟨(st1 .blkOpen).hasTip, (st1 .blkOpen).trTip,
        fun hh => by have := (st1 .blkOpen).htip_lt hh; omega, (st1 .blkOpen).afterPosTag, (st1 .blkOpen).hpos⟩
    | .jointOpen =>
      let s := trChainTip b1
        (jointTowerSuffixOff + suffixLen OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask))
        (Nat.add_pos_left jointTowerSuffixOff_pos _)
      ⟨s.hasTip, s.trTip, fun hh => by have := s.htip_lt hh; have := jointTowerSuffix_le_len; omega, s.afterPosTag, s.hpos⟩
  unfold jOutcOpenEndProg jOutcOpenEndSchedJ
  let cur1 : SlotCursor := match rSl with
    | some (_, cur') => cur'
    | none => { slotStart head before.owner.pairs before.joint.census with tr := trSl }
  let claims : List SiteJ :=
    (match finishCensusProjection ⟨cur1.pairs.next, cur1.census⟩ with
     | some c => WideExec.projectWide c
     | none => none).getD []
  have h1 := openMAHSliceSpecJ hL20 depS cs shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
    (QLOutC.geoA C.output) (QLOutC.geoH C.output) s.output.m s.output.a (s.output.h ch)
    treeM treeA treeH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.isSome cur1 base st htip hnoPos
  refine sliceSpecJ_seqCast (len₂ := jointTowerLen + 2) (nT₂ := jointTowerTrLen + 2)
    (nL₂ := jointTowerLeafLen) (nN₂ := jointTowerNodeLen)
    (trees₂ := fun t => t = .inr .jointW2 ∨ t = .inr .jointW3 ∨ t = .inr .jointW4 ∨ t = .inr .jointBaseMask)
    (by unfold jOutcOpenEndLen; omega)
    (h1.congr (stOut' := st1) openMAH_outc_len (by rw [openMAH_outc_len]) le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .stage
        · subst htk; dsimp only [st1, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip, openMAH_outc_len]
        · dsimp only [st1, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp only [TrChainState.cast])
      (fun _ h => h)
      (fun _ _ hp => by
        have hcur1Tr : cur1.tr = trSl := by
          dsimp only [cur1]
          cases h : rSl with
          | none => rfl
          | some p => exact hp.2 p.1 p.2 h
        rw [hcur1Tr]; exact hp.1)
      (fun _ _ _ _ hr => by rwa [openMAH_outc_len] at hr))
    (fun rMAH => ?_) (fun _ hf => False.elim hf)
    (by omega) (by omega) (by omega)
    (fun _ h => by rcases h with hf | h; exact False.elim hf; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = b1 - 1 := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have h20 := jointTowerSliceSpecJ hL20 domain shape hdom hsh cs
    before.owner.sourceSeal.source claims rMAH.2 s.joint.switch b1 st1 htip1
  rw [htip1_val] at h20
  refine sliceSpecJ_seqCast (len₂ := 2) (nT₂ := 2) (nL₂ := 0) (nN₂ := 0)
    rfl h20 (fun rTow => ?_) (fun _ _ hf => False.elim hf)
    le_rfl (by omega) (by omega)
    (fun _ h => by rcases h with h | hf; exact h; exact False.elim hf)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .stage).hasTip = true := rfl
  have hnoPos2 : (st2 .stage).afterPosTag = false := rfl
  have h30 := posTagSliceSpecJ (by omega) depS cs .stage rTow.2 b2 st2 htip2 hnoPos2
  have h3 := keepFact (fun _ v => rTow.2.state = v (b2 - 1)) h30
  have h3s := sliceSpecJ_congrSched (h3.seq (len₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0)
    (stOut := trStateUpd st2 .stage (trChainAfterPos b2 (st2 .stage) htip2)) (fun endTag =>
    retSliceSpecJ (jOutcAssemble C before wireStart endTag head rSl rMAH.1 rTow.1 rTow.2) (b2 + 2)
      (trStateUpd st2 .stage (trChainAfterPos b2 (st2 .stage) htip2))
      (fun _ v => rTow.2.state = v (b2 - 1) ∧ endTag = posTagOfVJ v b2)
      (fun _ v res => res.2.state = v (base + jOutcOpenEndLen - 3) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + jOutcOpenEndLen - 2))
      (fun _ _ hr => by
        have hst := jOutcAssemble_snd C before wireStart endTag head rSl rMAH.1 rTow.1 rTow.2
        refine ⟨by rw [hst, show base + jOutcOpenEndLen - 3 = b2 - 1 by unfold jOutcOpenEndLen; dsimp only [b2, b1]; omega]; exact hr.1,
          fun st' f e heq => ?_⟩
        rw [hst]
        have ⟨htr, he⟩ := jOutcAssemble_some C before wireStart endTag head rSl rMAH.1 rTow.1 rTow.2 st' f e heq
        exact ⟨htr, by rw [he, show base + jOutcOpenEndLen - 2 = b2 by unfold jOutcOpenEndLen; dsimp only [b2, b1]; omega]; exact hr.2⟩)
      (fun _ => .absorb .stage 0))
    (fun _ hf => False.elim hf) rfl le_rfl le_rfl le_rfl
    (fun tk' => by dsimp only [trStateKeep, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])
  exact h3s.congr rfl le_rfl le_rfl le_rfl
    (by
      rw [trStateCast_comp]
      refine trStateCast_eq_of fun tk' => ?_
      cases tk' with
      | stage =>
        dsimp only [jOutcOpenEndStOut, st2]; rw [trStateUpd_self]
        refine ⟨rfl, ?_, rfl⟩
        dsimp only [TrChainState.cast, trChainAfterPos, trChainTip, b2, b1]; omega
      | blkOpen =>
        dsimp only [jOutcOpenEndStOut]; rw [trStateUpd_ne _ (by decide)]
        dsimp only [st2, st1]; rw [trStateUpd_ne _ (by decide)]; exact ⟨rfl, rfl, rfl⟩
      | jointOpen =>
        dsimp only [jOutcOpenEndStOut, st2]; rw [trStateUpd_ne _ (by decide)]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)

/-- Parametric OUT-C fixed-schedule `PProg` over opaque `tidA tidM tidH`. -/
noncomputable def jOutcFixedProgGen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (C : NativeConfig) (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    PProg (QB Lq) Dig JStageOut :=
  (jOutcHeadProg Lq hL20 cs tidA tidM C s before).andThen fun rAM =>
  (jOutcSlotsProg Lq hL20 cs tidH C s before
      (active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) &&
        !outcAlphaBad rAM.2.2.1)
      rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).andThen fun rSl =>
  jOutcOpenEndProg Lq hL20 cs C s before
    (cast (congrArg MerkleLevels hdA) rAM.1)
    (cast (congrArg MerkleLevels hdH) rSl.1)
    (cast (congrArg MerkleLevels hdM) rAM.2.1)
    wireStart rAM.2.2.1 rSl.2.1 rSl.2.2.1 rSl.2.2.2

/-- Concrete OUT-C fixed-schedule `PProg` at `(.inl .outA, .inl (.segM 27), .inl .outH)`. -/
noncomputable def jOutcFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    PProg (QB Lq) Dig JStageOut :=
  jOutcFixedProgGen Lq hL20 cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) rfl rfl rfl
    C s active before wireStart

def jOutcTrLen : ℕ := 8 + 293 + 389 + jointTowerTrLen + 2

def jOutcLenGen (tidA tidM tidH : JTreeId) : ℕ :=
  jOutcHeadLen tidA tidM + jOutcSlotsLen tidH + jOutcOpenEndLen

def jOutcLen : ℕ := jOutcLenGen (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH)

def jOutcLeafLen : ℕ := 2 ^ 14 + 2 ^ 12 + 2 ^ 14 + jointTowerLeafLen

def jOutcNodeLen : ℕ := (2 ^ 14 - 1) + (2 ^ 12 - 1) + (2 ^ 14 - 1) + jointTowerNodeLen

def jOutcTrees (t : JTreeId) : Prop :=
  t = .inl .outA ∨ t = .inl (.segM ⟨27, by decide⟩) ∨ t = .inl .outH ∨
    t = .inr .jointW2 ∨ t = .inr .jointW3 ∨ t = .inr .jointW4 ∨ t = .inr .jointBaseMask

def jOutcSchedGen (tidA tidM tidH : JTreeId) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + jOutcHeadLen tidA tidM
  let b2 := b1 + jOutcSlotsLen tidH
  spliceSchedJ b1 (jOutcHeadSchedGen tidA tidM base tip) <|
  spliceSchedJ b2 (jOutcSlotsSchedGen tidH b1 (b1 - 1)) <|
  jOutcOpenEndSchedJ b2 (b2 - 1)

def jOutcSchedJ (base tip : ℕ) : ℕ → RawPtSpecJ :=
  jOutcSchedGen (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) base tip

def jOutcStEndGen (tidA tidM tidH : JTreeId) (base : ℕ) (st : JTrTag → TrChainState base) :
    JTrTag → TrChainState (base + jOutcLenGen tidA tidM tidH) :=
  let off := jOutcHeadLen tidA tidM + jOutcSlotsLen tidH
  trStateCast (by unfold jOutcLenGen; dsimp only [off]; omega)
    (jOutcOpenEndStOut (base + off) (trStateKeep off st))

def jOutcStEnd (base : ℕ) (st : JTrTag → TrChainState base) :
    JTrTag → TrChainState (base + jOutcLen) :=
  jOutcStEndGen (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) base st

theorem jOutcSliceSpecJ_gen {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM tidH : JTreeId)
    (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (hAM : tidA ≠ tidM) (hAH : tidA ≠ tidH) (hMH : tidM ≠ tidH)
    (hA_tow : tidA ≠ .inr .jointW2 ∧ tidA ≠ .inr .jointW3 ∧ tidA ≠ .inr .jointW4 ∧ tidA ≠ .inr .jointBaseMask)
    (hM_tow : tidM ≠ .inr .jointW2 ∧ tidM ≠ .inr .jointW3 ∧ tidM ≠ .inr .jointW4 ∧ tidM ≠ .inr .jointBaseMask)
    (hH_tow : tidH ≠ .inr .jointW2 ∧ tidH ≠ .inr .jointW3 ∧ tidH ≠ .inr .jointW4 ∧ tidH ≠ .inr .jointBaseMask)
    (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig)
    (base : ℕ) (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    let len := jOutcLenGen tidA tidM tidH
    SliceSpecJ Lq depS cs
      (jOutcFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s active before wireStart)
      base len jOutcTrLen
      (2 ^ jTreeDepth tidA + 2 ^ jTreeDepth tidM + 2 ^ jTreeDepth tidH + jointTowerLeafLen)
      ((2 ^ jTreeDepth tidA - 1) + (2 ^ jTreeDepth tidM - 1) + (2 ^ jTreeDepth tidH - 1) + jointTowerNodeLen)
      st (jOutcStEndGen tidA tidM tidH base st)
      (fun t => t = tidA ∨ t = tidM ∨ t = tidH ∨
        t = .inr .jointW2 ∨ t = .inr .jointW3 ∨ t = .inr .jointW4 ∨ t = .inr .jointBaseMask)
      (jOutcSchedGen tidA tidM tidH base (st .stage).trTip)
      (fun _ v => before.transcript.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + len - 3) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + len - 2)) := by
  intro depS len
  let l1 := jOutcHeadLen tidA tidM
  let l2 := jOutcSlotsLen tidH
  let l3 := jOutcOpenEndLen
  let b1 := base + l1
  let b2 := b1 + l2
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base l1 (by dsimp only [l1]; unfold jOutcHeadLen; omega))
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .stage (trChainTip b1 l2 (by dsimp only [l2]; unfold jOutcSlotsLen; omega))
  let stEnd := jOutcStEndGen tidA tidM tidH base st
  unfold jOutcFixedProgGen jOutcSchedGen
  have h1 := jOutcHeadSliceSpecJ hL20 depS cs tidA tidM hAM C s before base st htip
  refine sliceSpecJ_seqCast (len₂ := l2 + l3) (nT₂ := 293 + (389 + jointTowerTrLen + 2))
    (nL₂ := 2 ^ jTreeDepth tidH + jointTowerLeafLen)
    (nN₂ := (2 ^ jTreeDepth tidH - 1) + jointTowerNodeLen)
    (trees₂ := fun t => t = tidH ∨ t = .inr .jointW2 ∨ t = .inr .jointW3 ∨ t = .inr .jointW4 ∨ t = .inr .jointBaseMask)
    (by dsimp only [len, l1, l2, l3]; unfold jOutcLenGen; omega) h1 (fun rAM => ?_)
    (fun t h1' h2' => by
      rcases h1' with rfl | rfl <;> rcases h2' with h | h | h | h | h
      · exact hAH h
      · exact hA_tow.1 h
      · exact hA_tow.2.1 h
      · exact hA_tow.2.2.1 h
      · exact hA_tow.2.2.2 h
      · exact hMH h
      · exact hM_tow.1 h
      · exact hM_tow.2.1 h
      · exact hM_tow.2.2.1 h
      · exact hM_tow.2.2.2 h)
    (by unfold jOutcTrLen; omega) (by omega) (by omega)
    (fun _ h => by
      rcases h with (h | h) | (h | h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = b1 - 1 := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have h20 := jOutcSlotsSliceSpecJ hL20 depS cs tidH C hStg s before
    (active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) &&
      !outcAlphaBad rAM.2.2.1)
    rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2 b1 st1 htip1
  rw [htip1_val] at h20
  refine sliceSpecJ_seqCast (len₂ := l3) (nT₂ := 389 + jointTowerTrLen + 2)
    (nL₂ := jointTowerLeafLen) (nN₂ := jointTowerNodeLen)
    (trees₂ := fun t => t = .inr .jointW2 ∨ t = .inr .jointW3 ∨ t = .inr .jointW4 ∨ t = .inr .jointBaseMask)
    (by omega) h20 (fun rSl => ?_)
    (fun t h1' h2' => by
      rw [h1'] at h2'
      rcases h2' with h | h | h | h
      · exact hH_tow.1 h
      · exact hH_tow.2.1 h
      · exact hH_tow.2.2.1 h
      · exact hH_tow.2.2.2 h)
    (by omega) (by omega) (by omega)
    (fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr h)
    (fun _ _ hp => hp.2.2) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .stage).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have hnoPos2 : (st2 .stage).afterPosTag = false := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .stage).trTip = b2 - 1 := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have h30 := jOutcOpenEndSliceSpecJ hL20 domain shape hdom hsh cs C s before
    (cast (congrArg MerkleLevels hdA) rAM.1)
    (cast (congrArg MerkleLevels hdH) rSl.1)
    (cast (congrArg MerkleLevels hdM) rAM.2.1)
    wireStart rAM.2.2.1 rSl.2.1 rSl.2.2.1 rSl.2.2.2 b2 st2 htip2 hnoPos2
  rw [htip2_val] at h30
  exact h30.congr rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      cases tk' with
      | stage =>
        dsimp only [stEnd, jOutcStEndGen, jOutcOpenEndStOut, trStateCast]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterPos, trChainTip]
        dsimp only [b2, b1, l1, l2]; omega
      | blkOpen =>
        have hne : JTrTag.blkOpen ≠ JTrTag.stage := by decide
        dsimp only [stEnd, jOutcStEndGen, jOutcOpenEndStOut, trStateCast]
        apply TrChainState.ext <;>
          simp only [st2, st1, TrChainState.cast, trStateKeep, trStateUpd_ne _ hne]
      | jointOpen =>
        dsimp only [stEnd, jOutcStEndGen, jOutcOpenEndStOut, trStateCast]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip]
        dsimp only [b2, b1, l1, l2]; omega)
    (fun _ h => h)
    (fun _ _ hp => hp.2)
    (fun _ _ res _ hr => by
      rw [show base + len - 3 = b2 + jOutcOpenEndLen - 3 by dsimp only [b2, b1, len, l1, l2, l3]; unfold jOutcLenGen; omega,
        show base + len - 2 = b2 + jOutcOpenEndLen - 2 by dsimp only [b2, b1, len, l1, l2, l3]; unfold jOutcLenGen; omega]
      exact hr)

theorem jOutcSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
    (hStg : StgSame C.output.bp cCfg.output.bp)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig)
    (base : ℕ) (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    SliceSpecJ Lq depS cs
      (jOutcFixedProg Lq hL20 cs C s active before wireStart)
      base jOutcLen jOutcTrLen jOutcLeafLen jOutcNodeLen
      st (jOutcStEnd base st) jOutcTrees (jOutcSchedJ base (st .stage).trTip)
      (fun _ v => before.transcript.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + jOutcLen - 3) ∧
        ∀ st' f e, res.1 = some (st', f, e) → st'.transcript = res.2 ∧ e = posTagOfVJ v (base + jOutcLen - 2)) :=
  jOutcSliceSpecJ_gen hL20 domain shape hdom hsh cs
    (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) rfl rfl rfl
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    C hStg s active before wireStart base st htip

end OutcStage

/-! ## 5. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

theorem b1StageProg_fixture :
    jIncTrLen = 608 ∧ jBlkTrLen = 1393 + blkTowerTrLen ∧
    jIncTrLen ≠ jBlkTrLen ∧
    jBlkTrees ⟨0, by decide⟩ (.inr (.blkA ⟨0, by decide⟩)) ∧
    ¬ jBlkTrees ⟨1, by decide⟩ (.inr (.blkA ⟨0, by decide⟩)) := by
  refine ⟨rfl, rfl, ?_, Or.inl rfl, ?_⟩
  · unfold jIncTrLen jBlkTrLen blkTowerTrLen blkTowerFirstTrLen blkTowerClaims; omega
  · intro h; exact jBlkTrees_disj (by decide) (Or.inl rfl) h

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = jIncTrLen
  honestAccepts n := n = 608 ∧ n ≠ jBlkTrLen ∧
    jBlkTrees ⟨0, by decide⟩ (.inr (.blkA ⟨0, by decide⟩)) ∧
    ¬ jBlkTrees ⟨1, by decide⟩ (.inr (.blkA ⟨0, by decide⟩))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨jIncTrLen, rfl, b1StageProg_fixture.1, b1StageProg_fixture.2.2.1,
    b1StageProg_fixture.2.2.2.1, b1StageProg_fixture.2.2.2.2⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1StageProg
