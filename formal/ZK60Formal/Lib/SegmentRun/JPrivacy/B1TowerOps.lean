/-
Route (b1), D110: fixed-schedule `PProg` building blocks for Profile J v2 headers, binds, challenge-index loops,
BAT draws, row-fold rounds, tower Merkle tree commits (`commitRowsWithR lrV2`), and pure `packCandidate` helpers.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1SliceCore
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleProver
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ZKHonest ZK60.HonestShield
open ZK60.B6b.TowerExec
open ZK60.J (blocks)
open ZK60.J.Run (labJStmt labJRoot jBindOps jStageOps)
open ZK60.ProtocolClassify (ClsStmt ClsHdrW clsStart clsHdrOf clsHdrOps abLabShape abLabExp abLabPub abLabPar abLabCal
  abLabSch abLabVer abLabChk abExpMsg abExpMsg_length)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData encodeCoeffRow physicalRows sourceRowsOkWith)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState cubeSumQuadratic makeRound makeRounds makeRound_replays replayFold)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 colLeafR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packR commitRowsWithR commitRowsR firstEncodeR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open private vget wantMask treeLevels from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private stepCoefficients transmitted from ZK60Formal.Lib.SegmentRun.JHonest.ProverFold
open private packCandidate from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private geometry plainRecord foldBytes wellSized from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

/-! ## 1. Pure-`.pt` Lifts of R13 Keyed Transcript Combinators -/

section R13Lifts

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem trChallengeFp2Keyed_purePt (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig) (t : Tr) :
    PurePt (trChallengeFp2Keyed Lq h47 key t) 1 :=
  ((trSqueezeKeyed_purePt Lq h47 key t).andThen fun _ => PurePt.ret _).mono (by omega)

theorem trSqueezeVecKeyed_purePt (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig) :
    ∀ (n : ℕ) (t : Tr), PurePt (trSqueezeVecKeyed Lq h47 key n t) n
  | 0, _ => PurePt.ret _
  | n + 1, t =>
    ((trSqueezeKeyed_purePt Lq h47 key t).andThen fun r =>
      (trSqueezeVecKeyed_purePt Lq h47 key n r.2).andThen fun _ => PurePt.ret _).mono (by omega)

theorem trChallengeFp2VecKeyed_purePt (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig) :
    ∀ (n : ℕ) (t : Tr), PurePt (trChallengeFp2VecKeyed Lq h47 key n t) n
  | 0, _ => PurePt.ret _
  | n + 1, t =>
    ((trChallengeFp2Keyed_purePt Lq h47 key t).andThen fun r =>
      (trChallengeFp2VecKeyed_purePt Lq h47 key n r.2).andThen fun _ => PurePt.ret _).mono (by omega)

theorem posTagKeyed_purePt (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig) (t : Tr) :
    PurePt (posTagKeyed Lq h47 key t) 2 :=
  ((trChallengeFp2Keyed_purePt Lq h47 key t).andThen fun a =>
    (trChallengeFp2Keyed_purePt Lq h47 key a.2).andThen fun _ => PurePt.ret _).mono (by omega)

theorem trChallengeFp2SliceSpecJ {Lq : ℕ} (h47 : 47 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (t : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) (hnoPos : (st tk).afterPosTag = false) :
    SliceSpecJ Lq depS cs (trChallengeFp2Keyed Lq h47 tk.key t) base 1 1 0 0 st
      (trStateUpd st tk (trChainTip base 1 Nat.zero_lt_one)) (fun _ => False)
      (rawPtSpecToJ tk jV2StageTag.node ∘
        spliceSched (base + 1) (fun _ => .squeeze (st tk).trTip) (fun _ => .absorb 0))
      (fun _ v => t.state = v (st tk).trTip)
      (fun _ v r => r.1 = challengeFp2Of (v base) ∧ r.2.key = tk.key ∧ r.2.state = v base) :=
  SliceSpecJ.of_r13_purePt (trChallengeFp2Keyed_purePt Lq h47 tk.key t)
    (trChallengeFp2SliceSpec h47 (jKeySep_stageTag tk) [] [] (Classical.choice inferInstance) t base (st tk) htip hnoPos)

theorem trSqueezeVecSliceSpecJ {Lq : ℕ} (h47 : 47 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (n : ℕ) (t : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) (hnoPos : (st tk).afterPosTag = false) :
    SliceSpecJ Lq depS cs (trSqueezeVecKeyed Lq h47 tk.key n t) base n n 0 0 st
      (trStateUpd st tk (trChainAfterVec base (st tk) n)) (fun _ => False)
      (rawPtSpecToJ tk jV2StageTag.node ∘ squeezeVecSched base (st tk).trTip)
      (fun _ v => t.state = v (st tk).trTip)
      (fun _ v r => r.1 = (List.range n).map (fun k => v (base + k))
        ∧ r.2.state = v (trChainAfterVec base (st tk) n).trTip) :=
  SliceSpecJ.of_r13_purePt (trSqueezeVecKeyed_purePt Lq h47 tk.key n t)
    (trSqueezeVecSliceSpec h47 (jKeySep_stageTag tk) [] [] (Classical.choice inferInstance) n t base (st tk) htip hnoPos)

theorem trChallengeFp2VecSliceSpecJ {Lq : ℕ} (h47 : 47 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (n : ℕ) (t : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) (hnoPos : (st tk).afterPosTag = false) :
    SliceSpecJ Lq depS cs (trChallengeFp2VecKeyed Lq h47 tk.key n t) base n n 0 0 st
      (trStateUpd st tk (trChainAfterVec base (st tk) n)) (fun _ => False)
      (rawPtSpecToJ tk jV2StageTag.node ∘ squeezeVecSched base (st tk).trTip)
      (fun _ v => t.state = v (st tk).trTip)
      (fun _ v r => r.1 = (List.range n).map (fun k => challengeFp2Of (v (base + k)))
        ∧ r.2.state = v (trChainAfterVec base (st tk) n).trTip) :=
  SliceSpecJ.of_r13_purePt (trChallengeFp2VecKeyed_purePt Lq h47 tk.key n t)
    (trChallengeFp2VecSliceSpec h47 (jKeySep_stageTag tk) [] [] (Classical.choice inferInstance) n t base (st tk) htip hnoPos)

theorem posTagSliceSpecJ {Lq : ℕ} (h47 : 47 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (t : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) (hnoPos : (st tk).afterPosTag = false) :
    let stOutTk : TrChainState (base + 2) :=
      ⟨true, (st tk).trTip, fun _ => by have := (st tk).htip_lt htip; omega, true, fun _ => rfl⟩
    SliceSpecJ Lq depS cs (posTagKeyed Lq h47 tk.key t) base 2 2 0 0 st
      (trStateUpd st tk stOutTk) (fun _ => False)
      (rawPtSpecToJ tk jV2StageTag.node ∘ fun j => if j = base then .squeeze (st tk).trTip else .squeeze base)
      (fun _ v => t.state = v (st tk).trTip)
      (fun _ v dg => dg = ⟨(challengeFp2Of (v base)).toBytes ++ (challengeFp2Of (v (base + 1))).toBytes,
        by simp [Exec.Block.fp2_toBytes_length]⟩) :=
  SliceSpecJ.of_r13_purePt (posTagKeyed_purePt Lq h47 tk.key t)
    (posTagSliceSpec h47 (jKeySep_stageTag tk) [] [] (Classical.choice inferInstance) t base (st tk) htip hnoPos)

end R13Lifts

/-! ## 2. Generic All-Absorb Sequence (`trAbsOpsFixedProg`, `padAbsOps`) -/

section AbsOps

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Pad or truncate an absorb-op list `(label, data)` to exact fixed length `n`. -/
def padAbsOps (n : ℕ) (ops : List (List UInt8 × List UInt8)) : List (List UInt8 × List UInt8) :=
  ops.take n ++ List.replicate (n - ops.length) ([], [])

theorem padAbsOps_length (n : ℕ) (ops : List (List UInt8 × List UInt8)) : (padAbsOps n ops).length = n := by
  unfold padAbsOps; simp only [List.length_append, List.length_take, List.length_replicate]; omega

theorem padAbsOps_eq {n : ℕ} {ops : List (List UInt8 × List UInt8)} (h : ops.length = n) :
    padAbsOps n ops = ops := by
  unfold padAbsOps; rw [h, Nat.sub_self, List.replicate_zero, List.append_nil, ← h, List.take_length]

theorem padAbsOps_lab64 {n : ℕ} {ops : List (List UInt8 × List UInt8)}
    (h : ∀ p ∈ ops, p.1.length ≤ 64) : ∀ p ∈ padAbsOps n ops, p.1.length ≤ 64 := by
  intro p hp
  simp only [padAbsOps, List.mem_append, List.mem_replicate] at hp
  rcases hp with h1 | ⟨_, rfl⟩
  · exact h p (List.mem_of_mem_take h1)
  · decide

/-- Extract `(label, data)` pairs from an all-absorb `List Op`. -/
def opsToAbs : List Op → List (List UInt8 × List UInt8)
  | [] => []
  | .absorb l d :: rest => (l, d) :: opsToAbs rest
  | .squeeze :: rest => opsToAbs rest

theorem foldl_opsToAbs (H : HIn → Dig) : ∀ (ops : List Op) (t : Tr),
    (∀ op ∈ ops, ∃ l d, op = .absorb l d) →
    (opsToAbs ops).foldl (fun t p => t.absorb H p.1 p.2) t = runOps H t ops
  | [], _, _ => rfl
  | .absorb l d :: rest, t, hall => by
    simp only [opsToAbs, List.foldl_cons, runOps]
    exact foldl_opsToAbs H rest (t.absorb H l d) (fun op hop => hall op (List.mem_cons_of_mem _ hop))
  | .squeeze :: _, _, hall => by
    obtain ⟨_, _, h⟩ := hall .squeeze List.mem_cons_self; cases h

/-- Fixed-length sequence of `trAbsorbKeyed` absorbs on tag `tk : JTrTag`. -/
def trAbsOpsFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) :
    Tr → (ops : List (List UInt8 × List UInt8)) → (∀ p ∈ ops, p.1.length ≤ 64) → PProg (QB Lq) Dig Tr
  | t, [], _ => .ret t
  | t, (l, d) :: rest, hlab =>
    (trAbsorbKeyed Lq hL20 tk.key t l (hlab _ List.mem_cons_self) d).andThen fun t' =>
      trAbsOpsFixedProg Lq hL20 tk t' rest (fun p hp => hlab p (List.mem_cons_of_mem _ hp))

theorem trAbsOpsFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (G : QB Lq → Dig) :
    ∀ (t : Tr) (ops : List (List UInt8 × List UInt8)) (hlab : ∀ p ∈ ops, p.1.length ≤ 64),
      t.key = tk.key →
      (∀ p ∈ ops, 48 + p.1.length + p.2.length ≤ Lq) →
      (trAbsOpsFixedProg Lq hL20 tk t ops hlab).run G = ops.foldl (fun t p => t.absorb (liftH G) p.1 p.2) t
  | _, [], _, _, _ => rfl
  | t, (l, d) :: rest, hlab, hkey, hfit => by
    unfold trAbsOpsFixedProg
    rw [PProg.run_andThen, trAbsorbKeyed_run Lq hL20 tk.key t hkey l _ d (hfit _ List.mem_cons_self) G]
    have hkey' : (t.absorb (liftH G) l d).key = tk.key := hkey
    exact trAbsOpsFixedProg_run Lq hL20 tk G _ rest _ hkey' (fun p hp => hfit p (List.mem_cons_of_mem _ hp))

theorem trAbsOpsFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) :
    ∀ (t : Tr) (ops : List (List UInt8 × List UInt8)) (hlab : ∀ p ∈ ops, p.1.length ≤ 64),
      (trAbsOpsFixedProg Lq hL20 tk t ops hlab).PtLen ops.length
  | _, [], _ => rfl
  | t, (l, d) :: rest, hlab => by
    unfold trAbsOpsFixedProg
    have h1 := PProg.PtLen.andThen (trAbsorbKeyed_ptLen Lq hL20 tk.key t l (hlab _ List.mem_cons_self) d)
      (fun t' => trAbsOpsFixedProg_ptLen Lq hL20 tk t' rest (fun p hp => hlab p (List.mem_cons_of_mem _ hp)))
    simpa only [List.length_cons, Nat.add_comm] using h1

theorem trAbsOpsFixedProg_purePt (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) :
    ∀ (t : Tr) (ops : List (List UInt8 × List UInt8)) (hlab : ∀ p ∈ ops, p.1.length ≤ 64),
      PurePt (trAbsOpsFixedProg Lq hL20 tk t ops hlab) ops.length
  | _, [], _ => PurePt.ret _
  | t, (l, d) :: rest, hlab => by
    unfold trAbsOpsFixedProg
    exact ((trAbsorbKeyed_purePt Lq hL20 tk.key t l _ d).andThen
      fun t' => trAbsOpsFixedProg_purePt Lq hL20 tk t' rest _).mono (by simp; omega)

/-- Schedule for `n` consecutive `.absorb tk` queries starting at `base` from `tip`. -/
def absVecSchedJ (tk : JTrTag) (base tip : ℕ) (j : ℕ) : RawPtSpecJ :=
  if j = base then .absorb tk tip else .absorb tk (j - 1)

theorem trAbsOpsFixedSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) :
    ∀ (ops : List (List UInt8 × List UInt8)) (hlab : ∀ p ∈ ops, p.1.length ≤ 64)
      (t : Tr) (base : ℕ) (st : JTrTag → TrChainState base), (st tk).hasTip = true →
      ∃ sched : ℕ → RawPtSpecJ,
        (∀ j, base ≤ j → j < base + ops.length → sched j = absVecSchedJ tk base (st tk).trTip j) ∧
        SliceSpecJ Lq depS cs (trAbsOpsFixedProg Lq hL20 tk t ops hlab)
          base ops.length ops.length 0 0 st
          (trStateUpd st tk (trChainAfterVec base (st tk) ops.length))
          (fun _ => False) sched
          (fun _ v => t.state = v (st tk).trTip)
          (fun _ v t' => t'.state = v (trChainAfterVec base (st tk) ops.length).trTip
            ∧ t'.counter = t.counter ∧ (ops ≠ [] → t'.key = tk.key))
  | [], _, t, base, st, htip =>
    ⟨absVecSchedJ tk base (st tk).trTip, fun _ _ _ => rfl,
      (retSliceSpecJ t base st
        (fun _ v => t.state = v (st tk).trTip)
        (fun _ v t' => t'.state = v (st tk).trTip ∧ t'.counter = t.counter ∧ ([] ≠ ([] : List (List UInt8 × List UInt8)) → t'.key = tk.key))
        (fun _ _ hp => ⟨hp, rfl, fun h => absurd rfl h⟩) (absVecSchedJ tk base (st tk).trTip)).congr
        rfl le_rfl le_rfl le_rfl
        (funext fun tk' => by
          by_cases htk : tk' = tk
          · rcases htk with rfl
            rw [trStateUpd_self]; apply TrChainState.ext <;> simp [trStateCast, TrChainState.cast, trStateKeep, trChainAfterVec]
          · rw [trStateUpd_ne st htk]; apply TrChainState.ext <;> simp [trStateCast, TrChainState.cast, trStateKeep])
        (fun _ h => h) (fun _ _ hp => hp)
        (fun _ _ t' _ ht' => ⟨by simp only [trChainAfterVec]; exact ht'.1, ht'.2.1, ht'.2.2⟩)⟩
  | (l, d) :: rest, hlab, t, base, st, htip => by
    let st1 := trStateUpd st tk (trChainTip base 1 Nat.zero_lt_one)
    have h1 := trAbsorbSliceSpecJ hL20 depS cs tk t l (hlab _ List.mem_cons_self) d base st htip
    have htip1 : (st1 tk).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
    have htip1_val : (st1 tk).trTip = base := by dsimp only [st1]; rw [trStateUpd_self]; rfl
    let dummyTr : Tr := ⟨zeroDig, 0, tk.key⟩
    obtain ⟨sched₂, hsched₂, _⟩ := trAbsOpsFixedSliceSpecJ hL20 depS cs tk rest
      (fun p hp => hlab p (List.mem_cons_of_mem _ hp)) dummyTr (base + 1) st1 htip1
    have h2 : ∀ t', SliceSpecJ Lq depS cs
        (trAbsOpsFixedProg Lq hL20 tk t' rest (fun p hp => hlab p (List.mem_cons_of_mem _ hp)))
        (base + 1) rest.length rest.length 0 0 st1
        (trStateUpd st1 tk (trChainAfterVec (base + 1) (st1 tk) rest.length))
        (fun _ => False) sched₂
        (fun _ v => t'.key = tk.key ∧ t'.state = v base ∧ t'.counter = t.counter)
        (fun _ v t'' => t''.state = v (trChainAfterVec (base + 1) (st1 tk) rest.length).trTip
          ∧ t''.counter = t.counter ∧ t''.key = tk.key) := by
      intro t'
      obtain ⟨sc, hsc, hspec⟩ := trAbsOpsFixedSliceSpecJ hL20 depS cs tk rest
        (fun p hp => hlab p (List.mem_cons_of_mem _ hp)) t' (base + 1) st1 htip1
      have hsc_eq : ∀ j, base + 1 ≤ j → j < base + 1 + rest.length → sc j = sched₂ j := fun j hlo hhi =>
        (hsc j hlo hhi).trans (hsched₂ j hlo hhi).symm
      refine
        { hptLen := hspec.hptLen
          hdepInD := hspec.hdepInD
          hstep := hspec.hstep
          hcntT := by
            have hEq : (Finset.range rest.length).filter (fun k => (sched₂ (base + 1 + k)).kind = .tr) =
                (Finset.range rest.length).filter (fun k => (sc (base + 1 + k)).kind = .tr) :=
              Finset.filter_congr fun k hk => by
                have := Finset.mem_range.mp hk
                rw [hsc_eq (base + 1 + k) (by omega) (by omega)]
            rw [hEq]; exact hspec.hcntT
          hcntL := by
            have hEq : (Finset.range rest.length).filter (fun k => (sched₂ (base + 1 + k)).kind = .leaf) =
                (Finset.range rest.length).filter (fun k => (sc (base + 1 + k)).kind = .leaf) :=
              Finset.filter_congr fun k hk => by
                have := Finset.mem_range.mp hk
                rw [hsc_eq (base + 1 + k) (by omega) (by omega)]
            rw [hEq]; exact hspec.hcntL
          hcntN := by
            have hEq : (Finset.range rest.length).filter (fun k => (sched₂ (base + 1 + k)).kind = .node) =
                (Finset.range rest.length).filter (fun k => (sc (base + 1 + k)).kind = .node) :=
              Finset.filter_congr fun k hk => by
                have := Finset.mem_range.mp hk
                rw [hsc_eq (base + 1 + k) (by omega) (by omega)]
            rw [hEq]; exact hspec.hcntN
          hleaf_tree := fun j id hlo hhi hs => by rw [← hsc_eq j hlo hhi] at hs; exact hspec.hleaf_tree j id hlo hhi hs
          hleaf_inj := fun i j id₁ id₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
            rw [← hsc_eq i hi1 hi2] at hsi; rw [← hsc_eq j hj1 hj2] at hsj
            exact hspec.hleaf_inj i j id₁ id₂ hi1 hi2 hj1 hj2 hsi hsj hij
          hnode_bounds := fun j nk L R hlo hhi hs => by rw [← hsc_eq j hlo hhi] at hs; exact hspec.hnode_bounds j nk L R hlo hhi hs
          hnode_disj := fun i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
            rw [← hsc_eq i hi1 hi2] at hsi; rw [← hsc_eq j hj1 hj2] at hsj
            exact hspec.hnode_disj i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij
          htr_lt := fun j tk' hlo hhi htr => by
            rw [← hsc_eq j hlo hhi] at htr ⊢; exact hspec.htr_lt j tk' hlo hhi htr
          htr_entry := fun j tk' hlo hhi htr ht => by
            rw [← hsc_eq j hlo hhi] at htr ⊢; exact hspec.htr_entry j tk' hlo hhi htr ht
          htr_exit := fun i tk' hlo hhi htr => by
            rw [← hsc_eq i hlo hhi] at htr ⊢; exact hspec.htr_exit i tk' hlo hhi htr
          htr_internal := fun i j tk' hi1 hij hj2 hti htj => by
            rw [← hsc_eq i hi1 (by omega)] at hti ⊢; rw [← hsc_eq j (by omega) hj2] at htj ⊢
            exact hspec.htr_internal i j tk' hi1 hij hj2 hti htj
          hpt_match := fun H v j hp hlo hhi => by
            rw [← hsc_eq j hlo hhi]; exact hspec.hpt_match H v j (by rw [htip1_val]; exact hp.2.1) hlo hhi
          hpost := fun H v hp => by
            have hpo := hspec.hpost H v (by rw [htip1_val]; exact hp.2.1)
            refine ⟨hpo.1, hpo.2.1.trans hp.2.2, ?_⟩
            cases rest with
            | nil => exact hp.1
            | cons _ _ => exact hpo.2.2 (List.cons_ne_nil _ _) }
    have htipEq : (trChainAfterVec (base + 1) (st1 tk) rest.length).trTip =
        (trChainAfterVec base (st tk) ((l, d) :: rest).length).trTip := by
      simp only [List.length_cons, trChainAfterVec, Nat.succ_ne_zero, ↓reduceDIte, trChainTip]
      by_cases hr : rest.length = 0
      · rw [dite_eq_left hr, htip1_val]; omega
      · rw [dite_eq_right hr]; dsimp only [trChainTip]; omega
    refine ⟨spliceSchedJ (base + 1) (fun _ => .absorb tk (st tk).trTip) sched₂, ?_, ?_⟩
    · intro j hlo hhi
      unfold spliceSchedJ absVecSchedJ
      by_cases hjb : j = base
      · subst hjb; rw [ite_eq_left (Nat.lt_succ_self j), ite_eq_left rfl]
      · rw [ite_eq_right (by omega : ¬ j < base + 1), ite_eq_right hjb,
          hsched₂ j (by omega) (by simp only [List.length_cons] at hhi; omega)]
        unfold absVecSchedJ
        by_cases hj1 : j = base + 1
        · subst hj1; rw [ite_eq_left rfl, htip1_val]; simp
        · rw [ite_eq_right hj1]
    · exact h1.seq h2 (fun _ hf => False.elim hf)
        (by simp; omega) (by simp; omega) le_rfl le_rfl
        (fun tk' => by
          by_cases htk : tk' = tk
          · rcases htk with rfl
            rw [trStateUpd_self, trStateUpd_self]
            refine ⟨?_, htipEq, ?_⟩
            · simp only [List.length_cons, trChainAfterVec, Nat.succ_ne_zero, ↓reduceDIte, trChainTip]
              by_cases hr : rest.length = 0 <;> simp [hr, htip1]
            · simp only [List.length_cons, trChainAfterVec, Nat.succ_ne_zero, ↓reduceDIte, trChainTip]
              by_cases hr : rest.length = 0 <;> simp [hr, st1, trStateUpd_self, trChainTip]
          · rw [trStateUpd_ne st1 htk, trStateUpd_ne st htk]
            dsimp only [st1]; rw [trStateUpd_ne st htk]
            exact ⟨rfl, rfl, rfl⟩)
        (fun _ h => by rcases h with h | h <;> exact h)
        (fun _ _ hp => hp)
        (fun _ _ t'' _ ht'' => ⟨by rw [← htipEq]; exact ht''.1, ht''.2.1, fun _ => ht''.2.2⟩)

/-- All-absorb sequence starting from an `.absorbLast tk m` query (`(l0, d0) :: rest`), advancing `st tk` to
`trChainTip base (rest.length + 1)`. Works whether `(st tk).hasTip` is `false` or `true` (provided `trTip ≤ m`). -/
theorem trAbsOpsFromLastSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (t : Tr)
    (l0 d0 : List UInt8) (rest : List (List UInt8 × List UInt8))
    (hlab : ∀ p ∈ (l0, d0) :: rest, p.1.length ≤ 64)
    (base m : ℕ) (hm : m < base) (st : JTrTag → TrChainState base)
    (hge : (st tk).hasTip = true → (st tk).trTip ≤ m)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (hlast : ∀ H v, pre H v →
      qLastDig (tk.key, ⟨absorbMsg t.state l0 (fitBytes Lq l0 d0),
        fitBytes_fit Lq hL20 t.state l0 d0 (hlab _ List.mem_cons_self)⟩) = v m) :
    ∃ sched : ℕ → RawPtSpecJ,
      (∀ j, base ≤ j → j < base + (rest.length + 1) →
        sched j = if j = base then .absorbLast tk m else .absorb tk (j - 1)) ∧
      SliceSpecJ Lq depS cs (trAbsOpsFixedProg Lq hL20 tk t ((l0, d0) :: rest) hlab)
        base (rest.length + 1) (rest.length + 1) 0 0 st
        (trStateUpd st tk (trChainTip base (rest.length + 1) (Nat.succ_pos _)))
        (fun _ => False) sched pre
        (fun _ v t' => t'.key = tk.key ∧ t'.state = v (base + rest.length) ∧ t'.counter = t.counter) := by
  let st1 := trStateUpd st tk (trChainTip base 1 Nat.zero_lt_one)
  have h1 := trAbsorbLastSliceSpecJ hL20 depS cs tk t l0 (hlab _ List.mem_cons_self) d0 base m hm st hge pre hlast
  have htip1 : (st1 tk).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 tk).trTip = base := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  let dummyTr : Tr := ⟨zeroDig, 0, tk.key⟩
  obtain ⟨sched₂, hsched₂, _⟩ := trAbsOpsFixedSliceSpecJ hL20 depS cs tk rest
    (fun p hp => hlab p (List.mem_cons_of_mem _ hp)) dummyTr (base + 1) st1 htip1
  have htipEq : (trChainAfterVec (base + 1) (st1 tk) rest.length).trTip = base + rest.length := by
    unfold trChainAfterVec
    by_cases hr : rest.length = 0
    · rw [dite_eq_left hr, htip1_val]; omega
    · rw [dite_eq_right hr]; dsimp only [trChainTip]; omega
  have h2 : ∀ t', SliceSpecJ Lq depS cs
      (trAbsOpsFixedProg Lq hL20 tk t' rest (fun p hp => hlab p (List.mem_cons_of_mem _ hp)))
      (base + 1) rest.length rest.length 0 0 st1
      (trStateUpd st1 tk (trChainAfterVec (base + 1) (st1 tk) rest.length))
      (fun _ => False) sched₂
      (fun _ v => t'.key = tk.key ∧ t'.state = v base ∧ t'.counter = t.counter)
      (fun _ v t'' => t''.key = tk.key ∧ t''.state = v (base + rest.length) ∧ t''.counter = t.counter) := by
    intro t'
    obtain ⟨sc, hsc, hspec⟩ := trAbsOpsFixedSliceSpecJ hL20 depS cs tk rest
      (fun p hp => hlab p (List.mem_cons_of_mem _ hp)) t' (base + 1) st1 htip1
    have hsc_eq : ∀ j, base + 1 ≤ j → j < base + 1 + rest.length → sc j = sched₂ j := fun j hlo hhi =>
      (hsc j hlo hhi).trans (hsched₂ j hlo hhi).symm
    refine
      { hptLen := hspec.hptLen
        hdepInD := hspec.hdepInD
        hstep := hspec.hstep
        hcntT := by
          have hEq : (Finset.range rest.length).filter (fun k => (sched₂ (base + 1 + k)).kind = .tr) =
              (Finset.range rest.length).filter (fun k => (sc (base + 1 + k)).kind = .tr) :=
            Finset.filter_congr fun k hk => by
              have := Finset.mem_range.mp hk; rw [hsc_eq (base + 1 + k) (by omega) (by omega)]
          rw [hEq]; exact hspec.hcntT
        hcntL := by
          have hEq : (Finset.range rest.length).filter (fun k => (sched₂ (base + 1 + k)).kind = .leaf) =
              (Finset.range rest.length).filter (fun k => (sc (base + 1 + k)).kind = .leaf) :=
            Finset.filter_congr fun k hk => by
              have := Finset.mem_range.mp hk; rw [hsc_eq (base + 1 + k) (by omega) (by omega)]
          rw [hEq]; exact hspec.hcntL
        hcntN := by
          have hEq : (Finset.range rest.length).filter (fun k => (sched₂ (base + 1 + k)).kind = .node) =
              (Finset.range rest.length).filter (fun k => (sc (base + 1 + k)).kind = .node) :=
            Finset.filter_congr fun k hk => by
              have := Finset.mem_range.mp hk; rw [hsc_eq (base + 1 + k) (by omega) (by omega)]
          rw [hEq]; exact hspec.hcntN
        hleaf_tree := fun j id hlo hhi hs => by rw [← hsc_eq j hlo hhi] at hs; exact hspec.hleaf_tree j id hlo hhi hs
        hleaf_inj := fun i j id₁ id₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
          rw [← hsc_eq i hi1 hi2] at hsi; rw [← hsc_eq j hj1 hj2] at hsj
          exact hspec.hleaf_inj i j id₁ id₂ hi1 hi2 hj1 hj2 hsi hsj hij
        hnode_bounds := fun j nk L R hlo hhi hs => by rw [← hsc_eq j hlo hhi] at hs; exact hspec.hnode_bounds j nk L R hlo hhi hs
        hnode_disj := fun i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
          rw [← hsc_eq i hi1 hi2] at hsi; rw [← hsc_eq j hj1 hj2] at hsj
          exact hspec.hnode_disj i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij
        htr_lt := fun j tk' hlo hhi htr => by rw [← hsc_eq j hlo hhi] at htr ⊢; exact hspec.htr_lt j tk' hlo hhi htr
        htr_entry := fun j tk' hlo hhi htr ht => by rw [← hsc_eq j hlo hhi] at htr ⊢; exact hspec.htr_entry j tk' hlo hhi htr ht
        htr_exit := fun i tk' hlo hhi htr => by rw [← hsc_eq i hlo hhi] at htr ⊢; exact hspec.htr_exit i tk' hlo hhi htr
        htr_internal := fun i j tk' hi1 hij hj2 hti htj => by
          rw [← hsc_eq i hi1 (by omega)] at hti ⊢; rw [← hsc_eq j (by omega) hj2] at htj ⊢
          exact hspec.htr_internal i j tk' hi1 hij hj2 hti htj
        hpt_match := fun H v j hp hlo hhi => by
          rw [← hsc_eq j hlo hhi]; exact hspec.hpt_match H v j (by rw [htip1_val]; exact hp.2.1) hlo hhi
        hpost := fun H v hp => by
          have hpo := hspec.hpost H v (by rw [htip1_val]; exact hp.2.1)
          refine ⟨?_, by rw [← htipEq]; exact hpo.1, hpo.2.1.trans hp.2.2⟩
          cases rest with
          | nil => exact hp.1
          | cons _ _ => exact hpo.2.2 (List.cons_ne_nil _ _) }
  refine ⟨spliceSchedJ (base + 1) (fun _ => .absorbLast tk m) sched₂, ?_, ?_⟩
  · intro j hlo hhi
    unfold spliceSchedJ
    by_cases hjb : j = base
    · subst hjb; rw [ite_eq_left (Nat.lt_succ_self j), ite_eq_left rfl]
    · rw [ite_eq_right (by omega : ¬ j < base + 1), ite_eq_right hjb, hsched₂ j (by omega) (by omega)]
      unfold absVecSchedJ
      by_cases hj1 : j = base + 1
      · subst hj1; rw [ite_eq_left rfl, htip1_val]; simp
      · rw [ite_eq_right hj1]
  · exact h1.seq h2 (fun _ hf => False.elim hf)
      (by omega) (by omega) le_rfl le_rfl
      (fun tk' => by
        by_cases htk : tk' = tk
        · rcases htk with rfl
          rw [trStateUpd_self, trStateUpd_self]
          refine ⟨?_, by rw [htipEq]; simp [trChainTip], ?_⟩
          · unfold trChainAfterVec; by_cases hr : rest.length = 0 <;> simp [hr, htip1, trChainTip]
          · unfold trChainAfterVec
            by_cases hr : rest.length = 0 <;> simp [hr, st1, trStateUpd_self, trChainTip]
        · rw [trStateUpd_ne st1 htk, trStateUpd_ne st htk]
          dsimp only [st1]; rw [trStateUpd_ne st htk]
          exact ⟨rfl, rfl, rfl⟩)
      (fun _ h => by rcases h with h | h <;> exact h)
      (fun _ _ hp => hp) (fun _ _ _ _ ht => ht)

end AbsOps

/-! ## 3. Challenge-Index Loop (`chIdxFixedProg`), BAT Draws (`drawsFixedProg`), and Row Fold (`foldRoundsFixedProg`) -/

section TowerPrims

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Decode `n` indices in `[0, bound)` from a list of squeezed digests (`(n + 3) / 4` digests). -/
def decodeChIdx (bound n : ℕ) (ds : List Dig) : List ℕ :=
  (ds.flatMap fun d => (chunks8 d).map fun c => leNat c &&& (bound - 1)).take n

private theorem sqDs_zero (H : HIn → Dig) (t : Tr) : sqDs H t 0 = [] := rfl

private theorem sqDs_succ (H : HIn → Dig) (t : Tr) (n : ℕ) :
    sqDs H t (n + 1) = (t.squeeze H).1 :: sqDs H (t.squeeze H).2 n := rfl

private theorem idxLoop_eq_decode (H : HIn → Dig) (bound : ℕ) :
    ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ), rem ≤ fuel →
      idxLoop H bound fuel t rem acc =
        (acc ++ decodeChIdx bound rem (sqDs H t ((rem + 3) / 4)),
         runOps H t (List.replicate ((rem + 3) / 4) Op.squeeze))
  | 0, t, rem, acc, hrf => by
    have hr0 : rem = 0 := by omega
    subst hr0; simp [idxLoop, decodeChIdx, sqDs_zero, runOps]
  | fuel + 1, t, rem, acc, hrf => by
    unfold idxLoop
    by_cases hr0 : rem = 0
    · subst hr0; simp [decodeChIdx, sqDs_zero, runOps]
    · rw [ite_eq_right hr0]
      let r := t.squeeze H
      let vals := (chunks8 r.1).map (fun c => leNat c &&& (bound - 1))
      have hvals_len : vals.length = 4 := rfl
      by_cases hle4 : rem ≤ 4
      · rw [ite_eq_left hle4]
        have hq1 : (rem + 3) / 4 = 1 := by omega
        rw [hq1, sqDs_succ, sqDs_zero, List.replicate_succ, List.replicate_zero, runOps, runOps]
        simp only [decodeChIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      · rw [ite_eq_right hle4]
        have hq : (rem + 3) / 4 = ((rem - 4 + 3) / 4) + 1 := by omega
        rw [hq, sqDs_succ, List.replicate_succ, runOps]
        rw [idxLoop_eq_decode H bound fuel r.2 (rem - 4) (acc ++ vals) (by omega)]
        refine Prod.ext ?_ rfl
        simp only [decodeChIdx, List.flatMap_cons, List.append_assoc]
        congr 1
        symm
        have hlen4 : ((chunks8 (t.squeeze H).1).map fun c => leNat c &&& (bound - 1)).length = 4 := rfl
        rw [List.take_append, hlen4]
        congr 1
        exact List.take_of_length_le (by rw [hlen4]; omega)

/-- Fixed-schedule `Tr.challengeIndices`: emits exactly `(n + 3) / 4` squeezes on tag `tk`. -/
def chIdxFixedProg (Lq : ℕ) (h47 : 47 ≤ Lq) (tk : JTrTag) (n bound : ℕ) (t : Tr) :
    PProg (QB Lq) Dig (List ℕ × Tr) :=
  (trSqueezeVecKeyed Lq h47 tk.key ((n + 3) / 4) t).andThen fun r =>
    .ret (decodeChIdx bound n r.1, r.2)

theorem chIdxFixedProg_run (Lq : ℕ) (h47 : 47 ≤ Lq) (tk : JTrTag) (n bound : ℕ) (t : Tr)
    (htKey : t.key = tk.key) (hpow : isPow2 bound = true) (G : QB Lq → Dig) :
    some ((chIdxFixedProg Lq h47 tk n bound t).run G) = t.challengeIndices (liftH G) n bound := by
  unfold chIdxFixedProg Tr.challengeIndices
  rw [ite_eq_left hpow, PProg.run_andThen, trSqueezeVecKeyed_run Lq h47 tk.key G _ t htKey]
  dsimp only [PProg.run]
  rw [idxLoop_eq_decode (liftH G) bound n t n [] le_rfl, List.nil_append]

theorem chIdxFixedSliceSpecJ {Lq : ℕ} (h47 : 47 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (n bound : ℕ) (t : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) (hnoPos : (st tk).afterPosTag = false) :
    let m := (n + 3) / 4
    SliceSpecJ Lq depS cs (chIdxFixedProg Lq h47 tk n bound t) base m m 0 0 st
      (trStateUpd st tk (trChainAfterVec base (st tk) m)) (fun _ => False)
      (spliceSchedJ (base + m) (rawPtSpecToJ tk jV2StageTag.node ∘ squeezeVecSched base (st tk).trTip)
        (fun _ => .absorb .stage 0))
      (fun _ v => t.state = v (st tk).trTip)
      (fun _ v r => r.1 = decodeChIdx bound n ((List.range m).map (fun k => v (base + k)))
        ∧ r.2.state = v (trChainAfterVec base (st tk) m).trTip) := by
  intro m
  have h1 := trSqueezeVecSliceSpecJ h47 depS cs tk m t base st htip hnoPos
  exact h1.seq
    (fun r => retSliceSpecJ (decodeChIdx bound n r.1, r.2) (base + m)
      (trStateUpd st tk (trChainAfterVec base (st tk) m))
      (fun _ v => r.1 = (List.range m).map (fun k => v (base + k))
        ∧ r.2.state = v (trChainAfterVec base (st tk) m).trTip)
      (fun _ v res => res.1 = decodeChIdx bound n ((List.range m).map (fun k => v (base + k)))
        ∧ res.2.state = v (trChainAfterVec base (st tk) m).trTip)
      (fun _ _ hr => ⟨congrArg (decodeChIdx bound n) hr.1, hr.2⟩))
    (fun _ hf => False.elim hf) (Nat.add_zero m) (by omega) le_rfl le_rfl
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)

/-- Pure BAT combination of `(sc, a_i, u_i)` draws on `gens`. -/
def combineBatDraws (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (ws : List Fp2) :
    Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) :=
  let sc := ws.headD Fp2.zero
  let rec go : List (ℕ × Fp2 × Fp2) → List Fp2 → Fp2 → List (ℕ × Fp2 × Fp2) → Fp2 × List (ℕ × Fp2 × Fp2)
    | [], _, tg, ps => (tg, ps)
    | g :: gs, a :: u :: rest, tg, ps =>
      go gs rest ((tg.add (a.mul g.2.1)).add (u.mul g.2.2)) (ps ++ [(g.1, a, u)])
    | _, _, tg, ps => (tg, ps)
  let (tg, ps) := go gens ws.tail (target.mul sc) []
  (sc, tg, ps)

private theorem drawStep_foldl_eq (H : HIn → Dig) :
    ∀ (gens : List (ℕ × Fp2 × Fp2)) (t : Tr) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)),
      let r := t.challengeFp2Vec H (2 * gens.length)
      gens.foldl (drawStep H true) (some (tg, ps, t)) =
        some (combineBatDraws.go gens r.1 tg ps |>.1, combineBatDraws.go gens r.1 tg ps |>.2, r.2)
  | [], t, tg, ps => rfl
  | g :: gs, t, tg, ps => by
    have h2 : 2 * (g :: gs).length = (2 * gs.length) + 2 := by simp; omega
    simp only [List.foldl_cons, drawStep, drawField, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hr : t.challengeFp2Vec H (2 * (g :: gs).length) =
        let r1 := t.challengeFp2 H
        let r2 := r1.2.challengeFp2 H
        let r3 := r2.2.challengeFp2Vec H (2 * gs.length)
        (r1.1 :: r2.1 :: r3.1, r3.2) := by
      rw [h2]; rfl
    rw [hr]
    dsimp only [combineBatDraws.go]
    exact drawStep_foldl_eq H gs ((t.challengeFp2 H).2.challengeFp2 H).2 _ _

/-- Fixed-schedule `B6b.TowerExec.draws ... true`: emits `1` absorb + `1 + 2 * n` squeezes = `2 + 2 * n` points. -/
def drawsFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (n : ℕ)
    (t : Tr) (label : List UInt8) (hlab : label.length ≤ 64) (target : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) : PProg (QB Lq) Dig (Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) :=
  (trAbsorbKeyed Lq hL20 tk.key t label hlab (ascii "scalar,ordered-source-and-u")).andThen fun t1 =>
    (trChallengeFp2VecKeyed Lq (by omega) tk.key (1 + 2 * n) t1).andThen fun r =>
      let (sc, tg, ps) := combineBatDraws target gens r.1
      .ret (sc, tg, ps, r.2)

theorem drawsFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (n : ℕ)
    (t : Tr) (label : List UInt8) (hlab : label.length ≤ 64) (target : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (htKey : t.key = tk.key) (hlen : gens.length = n)
    (G : QB Lq → Dig) :
    some ((drawsFixedProg Lq hL20 tk n t label hlab target gens).run G) =
      B6b.TowerExec.draws (liftH G) t label target gens true := by
  unfold drawsFixedProg B6b.TowerExec.draws
  have hfit : 48 + label.length + (ascii "scalar,ordered-source-and-u").length ≤ Lq := by
    have h27 : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
    omega
  rw [PProg.run_andThen, trAbsorbKeyed_run Lq hL20 tk.key t htKey label hlab _ hfit G,
    PProg.run_andThen,
    trChallengeFp2VecKeyed_run Lq (by omega) tk.key G (1 + 2 * n)
      (t.absorb (liftH G) label (ascii "scalar,ordered-source-and-u")) htKey]
  rw [show 1 + 2 * n = (2 * gens.length) + 1 by omega]
  simp only [PProg.run, drawField, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Tr.challengeFp2Vec, combineBatDraws, List.headD_cons, List.tail_cons]
  rw [drawStep_foldl_eq (liftH G) gens
    ((t.absorb (liftH G) label (ascii "scalar,ordered-source-and-u")).challengeFp2 (liftH G)).2
    (target.mul ((t.absorb (liftH G) label (ascii "scalar,ordered-source-and-u")).challengeFp2 (liftH G)).1) []]
  rfl

theorem drawsFixedSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (n : ℕ)
    (t : Tr) (label : List UInt8) (hlab : label.length ≤ 64) (target : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) :
    let len := 2 + 2 * n
    ∃ sched : ℕ → RawPtSpecJ,
      SliceSpecJ Lq depS cs (drawsFixedProg Lq hL20 tk n t label hlab target gens)
        base len len 0 0 st (trStateUpd st tk (trChainTip base len (by omega)))
        (fun _ => False) sched
        (fun _ v => t.state = v (st tk).trTip)
        (fun _ v res => res.2.2.2.state = v (base + 1 + 2 * n)) := by
  intro len
  let st1 := trStateUpd st tk (trChainTip base 1 Nat.zero_lt_one)
  have h1 := trAbsorbSliceSpecJ hL20 depS cs tk t label hlab (ascii "scalar,ordered-source-and-u") base st htip
  have htip1 : (st1 tk).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 tk).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 tk).trTip = base := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  let sc2 := spliceSchedJ (base + 1 + (1 + 2 * n))
    (rawPtSpecToJ tk jV2StageTag.node ∘ squeezeVecSched (base + 1) base) (fun _ => .absorb .stage 0)
  have h2 : ∀ t1 : Tr, SliceSpecJ Lq depS cs
      ((trChallengeFp2VecKeyed Lq (by omega) tk.key (1 + 2 * n) t1).andThen fun r =>
        let (sc, tg, ps) := combineBatDraws target gens r.1; .ret (sc, tg, ps, r.2))
      (base + 1) (1 + 2 * n) (1 + 2 * n) 0 0 st1
      (trStateUpd st1 tk (trChainAfterVec (base + 1) (st1 tk) (1 + 2 * n)))
      (fun _ => False) sc2
      (fun _ v => t1.key = tk.key ∧ t1.state = v base ∧ t1.counter = t.counter)
      (fun _ v res => res.2.2.2.state = v (base + 1 + 2 * n)) := by
    intro t1
    have hch := trChallengeFp2VecSliceSpecJ (by omega) depS cs tk (1 + 2 * n) t1 (base + 1) st1 htip1 hnoPos1
    rw [htip1_val] at hch
    exact hch.seq
      (fun r => retSliceSpecJ (let (sc, tg, ps) := combineBatDraws target gens r.1; (sc, tg, ps, r.2))
        (base + 1 + (1 + 2 * n))
        (trStateUpd st1 tk (trChainAfterVec (base + 1) (st1 tk) (1 + 2 * n)))
        (fun _ v => r.1 = (List.range (1 + 2 * n)).map (fun k => challengeFp2Of (v (base + 1 + k)))
          ∧ r.2.state = v (trChainAfterVec (base + 1) (st1 tk) (1 + 2 * n)).trTip)
        (fun _ v res => res.2.2.2.state = v (base + 1 + 2 * n))
        (fun _ _ hr => by
          have ht : (trChainAfterVec (base + 1) (st1 tk) (1 + 2 * n)).trTip = base + 1 + 2 * n := by
            simp only [trChainAfterVec, show 1 + 2 * n ≠ 0 by omega, ↓reduceDIte, trChainTip]; omega
          rw [ht] at hr; exact hr.2))
      (fun _ hf => False.elim hf) (Nat.add_zero _) (by omega) le_rfl le_rfl
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h <;> exact h)
      (fun _ _ hp => hp.2.1) (fun _ _ _ _ hr => hr)
  refine ⟨spliceSchedJ (base + 1) (fun _ => .absorb tk (st tk).trTip) sc2, ?_⟩
  exact h1.seq h2 (fun _ hf => False.elim hf)
    (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = tk
      · rcases htk with rfl
        rw [trStateUpd_self, trStateUpd_self]
        simp only [trChainAfterVec, show 1 + 2 * n ≠ 0 by omega, ↓reduceDIte, trChainTip]
        exact ⟨trivial, by omega, trivial⟩
      · rw [trStateUpd_ne st1 htk, trStateUpd_ne st htk]
        dsimp only [st1]; rw [trStateUpd_ne st htk]
        exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)

/-- `makeRounds` followed by `replayFold` returns the exact `written` state. -/
theorem makeRounds_replayFold (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2)
    (n : ℕ) (init written : RoundState) (words : List (Fp2 × Fp2))
    (h : makeRounds H k u eps n init = some (words, written)) :
    foldRounds H words init.point init.sum init.tr init.coeff =
      some (written.point, written.sum, written.tr, written.coeff) := by
  induction n generalizing init written words with
  | zero =>
    unfold makeRounds at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
    rfl
  | succ n ih =>
    unfold makeRounds at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨w, mid⟩, hw, ⟨ws, fin⟩, hws, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    obtain ⟨x, hadv, hpt, hcf, _, _⟩ := makeRound_replays H k u eps init mid w hw
    unfold foldRounds
    rw [hadv]
    dsimp only [Option.bind_some]
    rw [← hpt, ← hcf]
    exact ih mid fin ws hws

theorem replayFold_of_makeRounds (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2)
    (n : ℕ) (init written : RoundState) (words : List (Fp2 × Fp2))
    (h : makeRounds H k u eps n init = some (words, written)) :
    replayFold H init written words = some written := by
  unfold replayFold
  rw [makeRounds_replayFold H k u eps n init written words h]
  rfl

/-- Fixed-schedule `n` row-fold rounds (`makeRounds`): emits `2 * n` points (`1` absorb + `1` squeeze per round). -/
def foldRoundsFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (k : ℕ) (u : List Fp2) (eps : Fp2) :
    ℕ → RoundState → PProg (QB Lq) Dig (List (Fp2 × Fp2) × RoundState)
  | 0, s => .ret ([], s)
  | n + 1, s =>
    let poly := stepCoefficients k u eps s
    let words := transmitted poly
    have hlab : (ascii "b6b-source-fold-round").length ≤ 64 := by decide +kernel
    (trAbsorbKeyed Lq hL20 tk.key s.tr (ascii "b6b-source-fold-round") hlab
        ([words.1, words.2].flatMap Fp2.toBytes)).andThen fun t1 =>
      (trChallengeFp2Keyed Lq (by omega) tk.key t1).andThen fun r =>
        let lin := (s.sum.sub (dbl words.1)).sub words.2
        let target := words.1.add (r.1.mul (lin.add (r.1.mul words.2)))
        let next : RoundState := ⟨s.point ++ [r.1], target, r.2, shrink s.coeff r.1, shrink s.data r.1, shrink s.pads r.1⟩
        (foldRoundsFixedProg Lq hL20 tk k u eps n next).andThen fun rs =>
          .ret (words :: rs.1, rs.2)

private theorem advance_eq_some (H : HIn → Dig) (m : Fp2 × Fp2) (s0 : Fp2) (t : Tr)
    (x target : Fp2) (t' : Tr) (h : advance H m s0 t = some (x, target, t')) :
    x = ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).challengeFp2 H).1 ∧
    t' = ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).challengeFp2 H).2 ∧
    target = m.1.add (x.mul (((s0.sub (dbl m.1)).sub m.2).add (x.mul m.2))) := by
  unfold advance at h
  by_cases hc : (canon m.1 && canon m.2) = true
  · rw [ite_eq_left hc] at h
    set r := (t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).challengeFp2 H
    by_cases hcan : canon r.1 = true
    · rw [ite_eq_left hcan] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right hcan] at h; cases h
  · rw [ite_eq_right hc] at h; cases h

private theorem makeRound_words_eq (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2)
    (s mid : RoundState) (w : Fp2 × Fp2) (h : makeRound H k u eps s = some (w, mid)) :
    w = transmitted (stepCoefficients k u eps s) := by
  unfold makeRound at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact (Prod.mk.inj (Option.some.inj h)).1.symm

theorem foldRoundsFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (k : ℕ) (u : List Fp2) (eps : Fp2)
    (G : QB Lq → Dig) (n : ℕ) (s : RoundState) (ms : List (Fp2 × Fp2)) (fin : RoundState)
    (hkey : s.tr.key = tk.key) (h : makeRounds (liftH G) k u eps n s = some (ms, fin)) :
    (foldRoundsFixedProg Lq hL20 tk k u eps n s).run G = (ms, fin) := by
  induction n generalizing s ms fin with
  | zero =>
    unfold makeRounds at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
    rfl
  | succ n ih =>
    unfold makeRounds at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨w, mid⟩, hw, ⟨ws, fin'⟩, hws, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    have hwEq : w = transmitted (stepCoefficients k u eps s) := makeRound_words_eq (liftH G) k u eps s mid w hw
    obtain ⟨x, hadv, hpt, hcf, hdt, hpd⟩ := makeRound_replays (liftH G) k u eps s mid w hw
    obtain ⟨hx, htr, hsum⟩ := advance_eq_some (liftH G) w s.sum s.tr x mid.sum mid.tr hadv
    have hmid : mid = ⟨s.point ++ [x], mid.sum, mid.tr, shrink s.coeff x, shrink s.data x, shrink s.pads x⟩ := by
      cases mid; simp only [RoundState.mk.injEq] at hpt hcf hdt hpd ⊢; exact ⟨hpt, trivial, trivial, hcf, hdt, hpd⟩
    unfold foldRoundsFixedProg
    dsimp only
    rw [← hwEq]
    have hfit : 48 + (ascii "b6b-source-fold-round").length +
        ([w.1, w.2].flatMap Fp2.toBytes).length ≤ Lq := by
      have h21 : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
      have h32 : ([w.1, w.2].flatMap Fp2.toBytes).length = 32 := by
        simp [Exec.Block.fp2_toBytes_length]
      omega
    rw [PProg.run_andThen, trAbsorbKeyed_run Lq hL20 tk.key s.tr hkey _ _ _ hfit G,
      PProg.run_andThen,
      trChallengeFp2Keyed_run Lq (by omega) tk.key
        (s.tr.absorb (liftH G) (ascii "b6b-source-fold-round") ([w.1, w.2].flatMap Fp2.toBytes)) hkey G,
      PProg.run_andThen]
    have hnext : (⟨s.point ++ [((s.tr.absorb (liftH G) (ascii "b6b-source-fold-round") ([w.1, w.2].flatMap Fp2.toBytes)).challengeFp2 (liftH G)).1],
        w.1.add (((s.tr.absorb (liftH G) (ascii "b6b-source-fold-round") ([w.1, w.2].flatMap Fp2.toBytes)).challengeFp2 (liftH G)).1.mul
          (((s.sum.sub (dbl w.1)).sub w.2).add (((s.tr.absorb (liftH G) (ascii "b6b-source-fold-round") ([w.1, w.2].flatMap Fp2.toBytes)).challengeFp2 (liftH G)).1.mul w.2))),
        ((s.tr.absorb (liftH G) (ascii "b6b-source-fold-round") ([w.1, w.2].flatMap Fp2.toBytes)).challengeFp2 (liftH G)).2,
        shrink s.coeff ((s.tr.absorb (liftH G) (ascii "b6b-source-fold-round") ([w.1, w.2].flatMap Fp2.toBytes)).challengeFp2 (liftH G)).1,
        shrink s.data ((s.tr.absorb (liftH G) (ascii "b6b-source-fold-round") ([w.1, w.2].flatMap Fp2.toBytes)).challengeFp2 (liftH G)).1,
        shrink s.pads ((s.tr.absorb (liftH G) (ascii "b6b-source-fold-round") ([w.1, w.2].flatMap Fp2.toBytes)).challengeFp2 (liftH G)).1⟩ : RoundState) = mid := by
      rw [hmid, hsum, hx, htr]; rfl
    have hkey' : mid.tr.key = tk.key := by rw [htr]; exact hkey
    rw [hnext, ih mid ws fin' hkey' hws]
    rfl

/-- Schedule for `2 * n` alternating absorb/squeeze fold points starting at `base` from `tip`. -/
def foldSchedJ (tk : JTrTag) (base tip : ℕ) (j : ℕ) : RawPtSpecJ :=
  if (j - base) % 2 = 0 then
    if j = base then .absorb tk tip else .absorb tk (j - 1)
  else .squeeze tk (j - 1)

theorem foldRoundsFixedSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (k : ℕ) (u : List Fp2) (eps : Fp2) :
    ∀ (n : ℕ) (s : RoundState) (base : ℕ) (st : JTrTag → TrChainState base), (st tk).hasTip = true →
      ∃ sched : ℕ → RawPtSpecJ,
        (∀ j, base ≤ j → j < base + 2 * n → sched j = foldSchedJ tk base (st tk).trTip j) ∧
        SliceSpecJ Lq depS cs (foldRoundsFixedProg Lq hL20 tk k u eps n s)
          base (2 * n) (2 * n) 0 0 st
          (trStateUpd st tk (trChainAfterVec base (st tk) (2 * n)))
          (fun _ => False) sched
          (fun _ v => s.tr.state = v (st tk).trTip)
          (fun _ v res => res.2.tr.state = v (trChainAfterVec base (st tk) (2 * n)).trTip)
  | 0, s, base, st, _ =>
    ⟨foldSchedJ tk base (st tk).trTip, fun _ _ _ => rfl,
      (retSliceSpecJ ([], s) base st
        (fun _ v => s.tr.state = v (st tk).trTip)
        (fun _ v res => res.2.tr.state = v (st tk).trTip)
        (fun _ _ hp => hp) (foldSchedJ tk base (st tk).trTip)).congr
        rfl le_rfl le_rfl le_rfl
        (funext fun tk' => by
          by_cases htk : tk' = tk
          · rcases htk with rfl
            rw [trStateUpd_self]; apply TrChainState.ext <;> simp [trStateCast, TrChainState.cast, trStateKeep, trChainAfterVec]
          · rw [trStateUpd_ne st htk]; apply TrChainState.ext <;> simp [trStateCast, TrChainState.cast, trStateKeep])
        (fun _ h => h) (fun _ _ hp => hp)
        (fun _ _ _ _ hr => by simp only [trChainAfterVec]; exact hr)⟩
  | n + 1, s, base, st, htip => by
    let poly := stepCoefficients k u eps s
    let words := transmitted poly
    have hlab : (ascii "b6b-source-fold-round").length ≤ 64 := by decide +kernel
    let st1 := trStateUpd st tk (trChainTip base 1 Nat.zero_lt_one)
    let st2 := trStateUpd st1 tk (trChainTip (base + 1) 1 Nat.zero_lt_one)
    have h1 := trAbsorbSliceSpecJ hL20 depS cs tk s.tr (ascii "b6b-source-fold-round") hlab
      ([words.1, words.2].flatMap Fp2.toBytes) base st htip
    have htip1 : (st1 tk).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
    have hnoPos1 : (st1 tk).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
    have htip1_val : (st1 tk).trTip = base := by dsimp only [st1]; rw [trStateUpd_self]; rfl
    have htip2 : (st2 tk).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
    have htip2_val : (st2 tk).trTip = base + 1 := by dsimp only [st2]; rw [trStateUpd_self]; rfl
    let dummyS : RoundState := ⟨[], Fp2.zero, ⟨zeroDig, 0, tk.key⟩, [], [], []⟩
    obtain ⟨schedRest, hschedRest, _⟩ := foldRoundsFixedSliceSpecJ hL20 depS cs tk k u eps n dummyS (base + 2) st2 htip2
    have htipEq : (trChainAfterVec (base + 2) (st2 tk) (2 * n)).trTip =
        (trChainAfterVec base (st tk) (2 * (n + 1))).trTip := by
      simp only [trChainAfterVec, show 2 * (n + 1) ≠ 0 by omega, ↓reduceDIte, trChainTip]
      by_cases hn : 2 * n = 0
      · rw [dite_eq_left hn, htip2_val]; omega
      · rw [dite_eq_right hn]; dsimp only [trChainTip]; omega
    let scTail := spliceSchedJ (base + 2)
      (rawPtSpecToJ tk jV2StageTag.node ∘ spliceSched (base + 2) (fun _ => .squeeze base) (fun _ => .absorb 0))
      (spliceSchedJ (base + 2 + 2 * n) schedRest (fun _ => .absorb .stage 0))
    have htail : ∀ t1 : Tr, SliceSpecJ Lq depS cs
        ((trChallengeFp2Keyed Lq (by omega) tk.key t1).andThen fun r =>
          let lin := (s.sum.sub (dbl words.1)).sub words.2
          let target := words.1.add (r.1.mul (lin.add (r.1.mul words.2)))
          let next : RoundState := ⟨s.point ++ [r.1], target, r.2, shrink s.coeff r.1, shrink s.data r.1, shrink s.pads r.1⟩
          (foldRoundsFixedProg Lq hL20 tk k u eps n next).andThen fun rs => .ret (words :: rs.1, rs.2))
        (base + 1) (1 + 2 * n) (1 + 2 * n) 0 0 st1
        (trStateCast (by omega) (trStateUpd st2 tk (trChainAfterVec (base + 2) (st2 tk) (2 * n))))
        (fun _ => False) scTail
        (fun _ v => t1.key = tk.key ∧ t1.state = v base ∧ t1.counter = s.tr.counter)
        (fun _ v res => res.2.tr.state = v (trChainAfterVec base (st tk) (2 * (n + 1))).trTip) := by
      intro t1
      have hsq := trChallengeFp2SliceSpecJ (by omega) depS cs tk t1 (base + 1) st1 htip1 hnoPos1
      have h3 : ∀ r : Fp2 × Tr, SliceSpecJ Lq depS cs
          (let lin := (s.sum.sub (dbl words.1)).sub words.2
           let target := words.1.add (r.1.mul (lin.add (r.1.mul words.2)))
           let next : RoundState := ⟨s.point ++ [r.1], target, r.2, shrink s.coeff r.1, shrink s.data r.1, shrink s.pads r.1⟩
           (foldRoundsFixedProg Lq hL20 tk k u eps n next).andThen fun rs => .ret (words :: rs.1, rs.2))
          (base + 2) (2 * n) (2 * n) 0 0 st2
          (trStateUpd st2 tk (trChainAfterVec (base + 2) (st2 tk) (2 * n)))
          (fun _ => False) (spliceSchedJ (base + 2 + 2 * n) schedRest (fun _ => .absorb .stage 0))
          (fun _ v => r.1 = challengeFp2Of (v (base + 1)) ∧ r.2.key = tk.key ∧ r.2.state = v (base + 1))
          (fun _ v res => res.2.tr.state = v (trChainAfterVec base (st tk) (2 * (n + 1))).trTip) := by
        intro r
        dsimp only
        let next : RoundState := ⟨s.point ++ [r.1], words.1.add (r.1.mul (((s.sum.sub (dbl words.1)).sub words.2).add (r.1.mul words.2))),
          r.2, shrink s.coeff r.1, shrink s.data r.1, shrink s.pads r.1⟩
        obtain ⟨sc, hsc, hspec⟩ := foldRoundsFixedSliceSpecJ hL20 depS cs tk k u eps n next (base + 2) st2 htip2
        have hsc_eq : ∀ j, base + 2 ≤ j → j < base + 2 + 2 * n → sc j = schedRest j := fun j hlo hhi =>
          (hsc j hlo hhi).trans (hschedRest j hlo hhi).symm
        have hspec' : SliceSpecJ Lq depS cs (foldRoundsFixedProg Lq hL20 tk k u eps n next)
            (base + 2) (2 * n) (2 * n) 0 0 st2
            (trStateUpd st2 tk (trChainAfterVec (base + 2) (st2 tk) (2 * n)))
            (fun _ => False) schedRest
            (fun _ v => next.tr.state = v (st2 tk).trTip)
            (fun _ v res => res.2.tr.state = v (trChainAfterVec (base + 2) (st2 tk) (2 * n)).trTip) :=
          { hptLen := hspec.hptLen
            hdepInD := hspec.hdepInD
            hstep := hspec.hstep
            hcntT := by
              have hEq : (Finset.range (2 * n)).filter (fun k => (schedRest (base + 2 + k)).kind = .tr) =
                  (Finset.range (2 * n)).filter (fun k => (sc (base + 2 + k)).kind = .tr) :=
                Finset.filter_congr fun j hj => by
                  have := Finset.mem_range.mp hj; rw [hsc_eq (base + 2 + j) (by omega) (by omega)]
              rw [hEq]; exact hspec.hcntT
            hcntL := by
              have hEq : (Finset.range (2 * n)).filter (fun k => (schedRest (base + 2 + k)).kind = .leaf) =
                  (Finset.range (2 * n)).filter (fun k => (sc (base + 2 + k)).kind = .leaf) :=
                Finset.filter_congr fun j hj => by
                  have := Finset.mem_range.mp hj; rw [hsc_eq (base + 2 + j) (by omega) (by omega)]
              rw [hEq]; exact hspec.hcntL
            hcntN := by
              have hEq : (Finset.range (2 * n)).filter (fun k => (schedRest (base + 2 + k)).kind = .node) =
                  (Finset.range (2 * n)).filter (fun k => (sc (base + 2 + k)).kind = .node) :=
                Finset.filter_congr fun j hj => by
                  have := Finset.mem_range.mp hj; rw [hsc_eq (base + 2 + j) (by omega) (by omega)]
              rw [hEq]; exact hspec.hcntN
            hleaf_tree := fun j id hlo hhi hs => by rw [← hsc_eq j hlo hhi] at hs; exact hspec.hleaf_tree j id hlo hhi hs
            hleaf_inj := fun i j id₁ id₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
              rw [← hsc_eq i hi1 hi2] at hsi; rw [← hsc_eq j hj1 hj2] at hsj
              exact hspec.hleaf_inj i j id₁ id₂ hi1 hi2 hj1 hj2 hsi hsj hij
            hnode_bounds := fun j nk L R hlo hhi hs => by rw [← hsc_eq j hlo hhi] at hs; exact hspec.hnode_bounds j nk L R hlo hhi hs
            hnode_disj := fun i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
              rw [← hsc_eq i hi1 hi2] at hsi; rw [← hsc_eq j hj1 hj2] at hsj
              exact hspec.hnode_disj i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij
            htr_lt := fun j tk' hlo hhi htr => by rw [← hsc_eq j hlo hhi] at htr ⊢; exact hspec.htr_lt j tk' hlo hhi htr
            htr_entry := fun j tk' hlo hhi htr ht => by rw [← hsc_eq j hlo hhi] at htr ⊢; exact hspec.htr_entry j tk' hlo hhi htr ht
            htr_exit := fun i tk' hlo hhi htr => by rw [← hsc_eq i hlo hhi] at htr ⊢; exact hspec.htr_exit i tk' hlo hhi htr
            htr_internal := fun i j tk' hi1 hij hj2 hti htj => by
              rw [← hsc_eq i hi1 (by omega)] at hti ⊢; rw [← hsc_eq j (by omega) hj2] at htj ⊢
              exact hspec.htr_internal i j tk' hi1 hij hj2 hti htj
            hpt_match := fun H v j hp hlo hhi => by rw [← hsc_eq j hlo hhi]; exact hspec.hpt_match H v j hp hlo hhi
            hpost := hspec.hpost }
        exact hspec'.seq
          (fun rs => retSliceSpecJ (words :: rs.1, rs.2) (base + 2 + 2 * n)
            (trStateUpd st2 tk (trChainAfterVec (base + 2) (st2 tk) (2 * n)))
            (fun _ v => rs.2.tr.state = v (trChainAfterVec (base + 2) (st2 tk) (2 * n)).trTip)
            (fun _ v res => res.2.tr.state = v (trChainAfterVec base (st tk) (2 * (n + 1))).trTip)
            (fun _ _ hrs => by rw [← htipEq]; exact hrs))
          (fun _ hf => False.elim hf) (Nat.add_zero _) (by omega) le_rfl le_rfl
          (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h <;> exact h)
          (fun _ _ hp => by rw [htip2_val]; exact hp.2.2) (fun _ _ _ _ hr => hr)
      rw [htip1_val] at hsq
      exact hsq.seq h3 (fun _ hf => False.elim hf)
        rfl le_rfl le_rfl le_rfl (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
        (fun _ h => by rcases h with h | h <;> exact h)
        (fun _ _ hp => hp.2.1) (fun _ _ _ _ hr => hr)
    refine ⟨spliceSchedJ (base + 1) (fun _ => .absorb tk (st tk).trTip) scTail, ?_, ?_⟩
    · intro j hlo hhi
      dsimp only [scTail]; unfold spliceSchedJ foldSchedJ
      by_cases hjb : j = base
      · subst hjb; simp
      · rw [ite_eq_right (by omega : ¬ j < base + 1)]
        by_cases hj1 : j = base + 1
        · subst hj1
          rw [ite_eq_left (by omega : base + 1 < base + 2)]
          have hmod : (base + 1 - base) % 2 ≠ 0 := by omega
          rw [ite_eq_right hmod]
          simp [Function.comp, spliceSched, rawPtSpecToJ]
        · rw [ite_eq_right (by omega : ¬ j < base + 2), ite_eq_left (by omega : j < base + 2 + 2 * n),
            hschedRest j (by omega) (by omega)]
          unfold foldSchedJ
          have hmod : (j - (base + 2)) % 2 = (j - base) % 2 := by omega
          rw [hmod]
          by_cases hm : (j - base) % 2 = 0
          · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_right hjb]
            by_cases hj2 : j = base + 2
            · subst hj2; rw [ite_eq_left rfl, htip2_val]; simp
            · rw [ite_eq_right hj2]
          · rw [ite_eq_right hm, ite_eq_right hm]
    · exact h1.seq htail (fun _ hf => False.elim hf)
        (by omega) (by omega) le_rfl le_rfl
        (fun tk' => by
          dsimp only [trStateCast, TrChainState.cast]
          by_cases htk : tk' = tk
          · rcases htk with rfl
            rw [trStateUpd_self, trStateUpd_self]
            refine ⟨?_, htipEq, ?_⟩
            · simp only [trChainAfterVec, show 2 * (n + 1) ≠ 0 by omega, ↓reduceDIte, trChainTip]
              by_cases hn : 2 * n = 0 <;> simp [hn, htip2]
            · simp only [trChainAfterVec, show 2 * (n + 1) ≠ 0 by omega, ↓reduceDIte, trChainTip]
              by_cases hn : 2 * n = 0 <;> simp [hn, st2, trStateUpd_self, trChainTip]
          · simp only [trStateUpd_ne _ htk, st2, st1]
            exact ⟨trivial, trivial, trivial⟩)
        (fun _ h => by rcases h with h | h <;> exact h)
        (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)

end TowerPrims

/-! ## 4. Profile J v2 Run Header (`jHdrFixedProg`) & Joint Bind (`jBindOpsFixedProg`) -/

section HdrAndBind

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The 7 `.pt` header absorbs (`clsHdrOps.tail`, starting with `abLabExp` exposing `inRoot`). -/
def jHdrTailOps (w : ClsHdrW) (inRoot : Dig) (verdict : ℕ) : List (List UInt8 × List UInt8) :=
  [(abLabExp, abExpMsg w.inDig inRoot), (abLabPub, w.pubSt.toList), (abLabPar, w.params),
   (abLabCal, w.calib.toList), (abLabSch, w.sched.toList), (abLabVer, [UInt8.ofNat verdict]),
   (abLabChk, w.chunk)]

theorem jHdrTailOps_lab64 (w : ClsHdrW) (inRoot : Dig) (verdict : ℕ) :
    ∀ p ∈ jHdrTailOps w inRoot verdict, p.1.length ≤ 64 := by
  intro p hp
  simp only [jHdrTailOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

/-- Fixed-schedule Profile J v2 run header (`2` `.dep`s in `jDepList` + `7` `.pt`s `[base..base+6]`). -/
def jHdrFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (domain : List UInt8) (w : ClsHdrW)
    (hdom : (startMsg domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + w.shape.length ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) : PProg (QB Lq) Dig Tr :=
  .dep (some jV2StageTranscript, ⟨startMsg domain, hdom⟩) fun d0 =>
  .dep (some jV2StageTranscript, ⟨absorbMsg d0 abLabShape w.shape, by rw [absorbMsg_length_eq]; exact hsh⟩) fun d1 =>
    trAbsOpsFixedProg Lq hL20 .stage ⟨d1, 0, some jV2StageTranscript⟩ (jHdrTailOps w inRoot verdict)
      (jHdrTailOps_lab64 w inRoot verdict)

theorem jHdrFixedProg_run {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (domain : List UInt8)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hdom : (startMsg domain).length ≤ Lq)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) (G : QB Lq → Dig) :
    (jHdrFixedProg Lq hL20 domain (hw hdr) hdom
      (by have : abLabShape.length = 9 := by decide
          omega) inRoot verdict).run G =
      clsStart domain (some jV2StageTranscript) hw (liftH G) ⟨hdr, inRoot, verdict⟩ := by
  have hsh : 48 + abLabShape.length + (hw hdr).shape.length ≤ Lq := by
    have : abLabShape.length = 9 := by decide
    omega
  have hfit7 : ∀ p ∈ jHdrTailOps (hw hdr) inRoot verdict, 48 + p.1.length + p.2.length ≤ Lq := by
    intro p hp
    have hd : ∀ d : Dig, d.toList.length = 32 := fun d => d.2
    have hx := abExpMsg_length (hw hdr).inDig inRoot
    simp only [jHdrTailOps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : abLabExp.length ≤ 32 := by decide
      dsimp only; omega
    · have : abLabPub.length ≤ 32 := by decide
      have := hd (hw hdr).pubSt; dsimp only; omega
    · have : abLabPar.length ≤ 32 := by decide
      dsimp only; omega
    · have : abLabCal.length ≤ 32 := by decide
      have := hd (hw hdr).calib; dsimp only; omega
    · have : abLabSch.length ≤ 32 := by decide
      have := hd (hw hdr).sched; dsimp only; omega
    · have : abLabVer.length ≤ 32 := by decide
      dsimp only; simp only [List.length_singleton]; omega
    · have : abLabChk.length ≤ 32 := by decide
      dsimp only; omega
  unfold jHdrFixedProg clsStart clsHdrOf clsHdrOps
  dsimp only [PProg.run]
  rw [trAbsOpsFixedProg_run Lq hL20 .stage G _ _ _ rfl hfit7]
  have hq0 : G (some jV2StageTranscript, ⟨startMsg domain, hdom⟩) =
      liftH G ⟨some jV2StageTranscript, startMsg domain⟩ := (liftH_eq G _ _ hdom).symm
  have hq1 : G (some jV2StageTranscript, ⟨absorbMsg (G (some jV2StageTranscript, ⟨startMsg domain, hdom⟩)) abLabShape (hw hdr).shape,
      by rw [absorbMsg_length_eq]; exact hsh⟩) =
      liftH G ⟨some jV2StageTranscript, absorbMsg (liftH G ⟨some jV2StageTranscript, startMsg domain⟩) abLabShape (hw hdr).shape⟩ := by
    rw [hq0]; exact (liftH_eq G _ _ (by rw [absorbMsg_length_eq]; exact hsh)).symm
  rw [hq1]
  rfl

theorem jHdrFixedSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain : List UInt8) (w : ClsHdrW)
    (hdom : (startMsg domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + w.shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (inRoot : Dig) (verdict : ℕ)
    (base m : ℕ) (hm : m < base) (st : JTrTag → TrChainState base)
    (hnoTip : (st .stage).hasTip = false) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain w.shape hdom hsh H : Set (QB Lq))
    ∃ sched : ℕ → RawPtSpecJ,
      (∀ j, base ≤ j → j < base + 7 →
        sched j = if j = base then .absorbLast .stage m else .absorb .stage (j - 1)) ∧
      SliceSpecJ Lq depS cs (jHdrFixedProg Lq hL20 domain w hdom hsh inRoot verdict)
        base 7 7 0 0 st (trStateUpd st .stage (trChainTip base 7 (by decide)))
        (fun _ => False) sched
        (fun _ v => inRoot = v m)
        (fun _ v t' => t'.key = some jV2StageTranscript ∧ t'.state = v (base + 6) ∧ t'.counter = 0) := by
  intro depS
  have hlast : ∀ (d1 : Dig) (H : QB Lq → Dig) (v : ℕ → Dig), inRoot = v m →
      qLastDig (JTrTag.stage.key, ⟨absorbMsg d1 abLabExp (fitBytes Lq abLabExp (abExpMsg w.inDig inRoot)),
        fitBytes_fit Lq hL20 d1 abLabExp (abExpMsg w.inDig inRoot) (by decide)⟩) = v m := by
    intro d1 H v hir
    have hfit : 48 + abLabExp.length + (abExpMsg w.inDig inRoot).length ≤ Lq := by
      have : abLabExp.length = 11 := by decide
      have := abExpMsg_length w.inDig inRoot; omega
    have heq : fitBytes Lq abLabExp (abExpMsg w.inDig inRoot) = abExpMsg w.inDig inRoot :=
      fitBytes_eq Lq abLabExp (abExpMsg w.inDig inRoot) hfit
    have hq : ((JTrTag.stage.key, ⟨absorbMsg d1 abLabExp (fitBytes Lq abLabExp (abExpMsg w.inDig inRoot)),
        fitBytes_fit Lq hL20 d1 abLabExp (abExpMsg w.inDig inRoot) (by decide)⟩) : QB Lq) =
      (JTrTag.stage.key, ⟨absorbMsg d1 abLabExp (abExpMsg w.inDig inRoot),
        by rw [absorbMsg_length_eq]; exact hfit⟩) :=
      Prod.ext rfl (Subtype.ext (by dsimp only; rw [heq]))
    rw [hq, qLastDig_abLabExp, hir]
  obtain ⟨sched, hsched, hbase⟩ := trAbsOpsFromLastSliceSpecJ hL20 depS cs .stage
    ⟨zeroDig, 0, some jV2StageTranscript⟩ abLabExp (abExpMsg w.inDig inRoot) (jHdrTailOps w inRoot verdict).tail
    (jHdrTailOps_lab64 w inRoot verdict) base m hm st (fun ht => by rw [hnoTip] at ht; cases ht)
    (fun _ v => inRoot = v m) (hlast zeroDig)
  refine ⟨sched, hsched, ?_⟩
  have hspecAt : ∀ (d1 : Dig), SliceSpecJ Lq depS cs
      (trAbsOpsFixedProg Lq hL20 .stage ⟨d1, 0, some jV2StageTranscript⟩ (jHdrTailOps w inRoot verdict)
        (jHdrTailOps_lab64 w inRoot verdict))
      base 7 7 0 0 st (trStateUpd st .stage (trChainTip base 7 (by decide)))
      (fun _ => False) sched (fun _ v => inRoot = v m)
      (fun _ v t' => t'.key = some jV2StageTranscript ∧ t'.state = v (base + 6) ∧ t'.counter = 0) := by
    intro d1
    obtain ⟨sc, hsc, hs⟩ := trAbsOpsFromLastSliceSpecJ hL20 depS cs .stage
      ⟨d1, 0, some jV2StageTranscript⟩ abLabExp (abExpMsg w.inDig inRoot) (jHdrTailOps w inRoot verdict).tail
      (jHdrTailOps_lab64 w inRoot verdict) base m hm st (fun ht => by rw [hnoTip] at ht; cases ht)
      (fun _ v => inRoot = v m) (hlast d1)
    have hsc_eq : ∀ j, base ≤ j → j < base + 7 → sc j = sched j := fun j hlo hhi =>
      (hsc j hlo hhi).trans (hsched j hlo hhi).symm
    exact
      { hptLen := hs.hptLen
        hdepInD := hs.hdepInD
        hstep := hs.hstep
        hcntT := hbase.hcntT
        hcntL := hbase.hcntL
        hcntN := hbase.hcntN
        hleaf_tree := hbase.hleaf_tree
        hleaf_inj := hbase.hleaf_inj
        hnode_bounds := hbase.hnode_bounds
        hnode_disj := hbase.hnode_disj
        htr_lt := hbase.htr_lt
        htr_entry := hbase.htr_entry
        htr_exit := hbase.htr_exit
        htr_internal := hbase.htr_internal
        hpt_match := fun H v j hp hlo hhi => by rw [← hsc_eq j hlo hhi]; exact hs.hpt_match H v j hp hlo hhi
        hpost := hs.hpost }
  exact
    { hptLen := fun _ _ => (hspecAt zeroDig).hptLen
      hdepInD := fun H => by
        refine ⟨Finset.mem_coe.mpr (List.mem_toFinset.mpr (by simp [jDepList])), ?_⟩
        refine ⟨Finset.mem_coe.mpr (List.mem_toFinset.mpr (by simp [jDepList])), ?_⟩
        exact (hspecAt _).hdepInD H
      hstep := hbase.hstep
      hcntT := hbase.hcntT
      hcntL := hbase.hcntL
      hcntN := hbase.hcntN
      hleaf_tree := hbase.hleaf_tree
      hleaf_inj := hbase.hleaf_inj
      hnode_bounds := hbase.hnode_bounds
      hnode_disj := hbase.hnode_disj
      htr_lt := hbase.htr_lt
      htr_entry := hbase.htr_entry
      htr_exit := hbase.htr_exit
      htr_internal := hbase.htr_internal
      hpt_match := fun H v j hp hlo hhi => (hspecAt _).hpt_match H v j hp hlo hhi
      hpost := fun H v hp => (hspecAt _).hpost H v hp }

/-- Fixed-schedule `jBindOps` (`2` `.pt`s: `labJStmt` as `.absorbJStmt`, `labJRoot` as `.absorbJRoot`). -/
def jBindOpsFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (t : Tr) (sd root : Dig) : PProg (QB Lq) Dig Tr :=
  (trAbsorbKeyed Lq hL20 JTrTag.stage.key t labJStmt (by decide) sd.toList).andThen fun t1 =>
    trAbsorbKeyed Lq hL20 JTrTag.stage.key t1 labJRoot (by decide) root.toList

theorem jBindOpsFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (t : Tr) (sd root : Dig)
    (htKey : t.key = some jV2StageTranscript) (G : QB Lq → Dig) :
    (jBindOpsFixedProg Lq hL20 t sd root).run G = runOps (liftH G) t (jBindOps sd root) := by
  have h1 : 48 + labJStmt.length + sd.toList.length ≤ Lq := by
    have : labJStmt.length ≤ 32 := by decide
    rw [List.Vector.toList_length]; omega
  have h2 : 48 + labJRoot.length + root.toList.length ≤ Lq := by
    have : labJRoot.length ≤ 32 := by decide
    rw [List.Vector.toList_length]; omega
  unfold jBindOpsFixedProg jBindOps
  rw [PProg.run_andThen, trAbsorbKeyed_run Lq hL20 JTrTag.stage.key t htKey labJStmt _ sd.toList h1 G,
    trAbsorbKeyed_run Lq hL20 JTrTag.stage.key (t.absorb (liftH G) labJStmt sd.toList) htKey labJRoot _ root.toList h2 G]
  rfl

/-- Direct 2-point `SliceSpecJ` for `jBindOpsFixedProg`: `base` is `.absorbJStmt (st .stage).trTip`,
`base + 1` is `.absorbJRoot jRootIdx`, separated internally by disjunct 3 (`isJStmt ∧ isJRoot`) even when
`jRootIdx < base`! -/
theorem jBindOpsSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (t : Tr) (sd root : Dig)
    (base jRootIdx : ℕ) (hrootLt : jRootIdx < base)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true)
    (hge : (st .stage).trTip ≤ jRootIdx) :
    SliceSpecJ Lq depS cs (jBindOpsFixedProg Lq hL20 t sd root)
      base 2 2 0 0 st (trStateUpd st .stage (trChainTip base 2 (by decide)))
      (fun _ => False) (fun j => if j = base then .absorbJStmt (st .stage).trTip else .absorbJRoot jRootIdx)
      (fun _ v => t.state = v (st .stage).trTip ∧ root = v jRootIdx)
      (fun _ v t' => t'.key = some jV2StageTranscript ∧ t'.state = v (base + 1) ∧ t'.counter = t.counter) := by
  have htipLt : (st .stage).trTip < base := (st .stage).htip_lt htip
  refine
    { hptLen := PProg.PtLen.andThen (trAbsorbKeyed_ptLen Lq hL20 _ t labJStmt _ sd.toList)
        (fun t1 => trAbsorbKeyed_ptLen Lq hL20 _ t1 labJRoot _ root.toList)
      hdepInD := fun _ => depInD_of_purePt
        ((trAbsorbKeyed_purePt Lq hL20 _ t labJStmt _ sd.toList).andThen fun t1 =>
          trAbsorbKeyed_purePt Lq hL20 _ t1 labJRoot _ root.toList)
      hstep := fun tk' => by
        by_cases htk : tk' = .stage
        · rcases htk with rfl
          rw [trStateUpd_self]
          intro _
          exact ⟨rfl, by simp [trChainTip]; omega, fun _ => Or.inl (by simp [trChainTip])⟩
        · rw [trStateUpd_ne st htk]
          exact fun ht => ⟨ht, le_rfl, fun hp => Or.inr ⟨hp, rfl⟩⟩
      hcntT := by
        have hle := Finset.card_filter_le (Finset.range 2)
          (fun k => (if base + k = base then RawPtSpecJ.absorbJStmt (st .stage).trTip else .absorbJRoot jRootIdx).kind = .tr)
        rwa [Finset.card_range] at hle
      hcntL := by
        have hemp : (Finset.range 2).filter
            (fun k => (if base + k = base then RawPtSpecJ.absorbJStmt (st .stage).trTip else .absorbJRoot jRootIdx).kind = .leaf) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun k _ hk => by split_ifs at hk <;> cases hk
        rw [hemp, Finset.card_empty]
      hcntN := by
        have hemp : (Finset.range 2).filter
            (fun k => (if base + k = base then RawPtSpecJ.absorbJStmt (st .stage).trTip else .absorbJRoot jRootIdx).kind = .node) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun k _ hk => by split_ifs at hk <;> cases hk
        rw [hemp, Finset.card_empty]
      hleaf_tree := fun j _ _ _ hs => by split_ifs at hs
      hleaf_inj := fun i _ _ _ _ _ _ _ hs => by split_ifs at hs
      hnode_bounds := fun j _ _ _ _ _ hs => by split_ifs at hs
      hnode_disj := fun i _ _ _ _ _ _ _ _ _ _ _ hs => by split_ifs at hs
      htr_lt := fun j _ hlo hhi _ => by split_ifs <;> simp only [RawPtSpecJ.trM] <;> omega
      htr_entry := fun j tk' hlo hhi htr _ => by
        have htk : tk' = .stage := by
          split_ifs at htr <;> exact (Option.some.inj htr).symm
        rcases htk with rfl
        split_ifs <;> simp only [RawPtSpecJ.trM, RawPtSpecJ.isAbsorb]
        · exact le_rfl
        · exact hge
        · exact Or.inl ⟨le_rfl, trivial⟩
        · exact Or.inl ⟨hge, trivial⟩
      htr_exit := fun i tk' hlo hhi htr => by
        have htk : tk' = .stage := by
          split_ifs at htr <;> exact (Option.some.inj htr).symm
        rcases htk with rfl
        rw [trStateUpd_self]
        simp only [trChainTip, ↓reduceIte]
        exact ⟨trivial, by omega⟩
      htr_internal := fun i j tk' hi1 hij hj2 _ _ => by
        have hi : i = base := by omega
        have hj : j = base + 1 := by omega
        rw [hi, hj, ite_eq_left rfl, ite_eq_right (by omega : base + 1 ≠ base)]
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      hpt_match := fun H v j hp hlo hhi => by
        by_cases hjb : j = base
        · rw [hjb, ite_eq_left rfl]
          unfold jBindOpsFixedProg
          rw [PProg.ptAt_andThen_left H v _ _ 1 base base (trAbsorbKeyed_ptLen Lq hL20 _ t labJStmt _ sd.toList) (by omega)]
          refine ⟨_, trAbsorbKeyed_ptAt Lq hL20 _ t labJStmt _ sd.toList H v base, ?_⟩
          refine ⟨fitBytes Lq labJStmt sd.toList, fitBytes_fit Lq hL20 (v (st .stage).trTip) labJStmt sd.toList (by decide), ?_⟩
          rw [hp.1]
        · have hj1 : j = base + 1 := by omega
          rw [hj1, ite_eq_right (by omega : base + 1 ≠ base)]
          unfold jBindOpsFixedProg
          rw [PProg.ptAt_andThen_right H v _ _ 1 base (base + 1)
            (trAbsorbKeyed_ptLen Lq hL20 _ t labJStmt _ sd.toList) (by omega)]
          refine ⟨_, trAbsorbKeyed_ptAt Lq hL20 _ _ labJRoot _ root.toList H v (base + 1), ?_⟩
          have hfit2 : 48 + labJRoot.length + root.toList.length ≤ Lq := by
            have : labJRoot.length ≤ 32 := by decide
            rw [List.Vector.toList_length]; omega
          have hfb : fitBytes Lq labJRoot root.toList = root.toList := fitBytes_eq Lq labJRoot root.toList hfit2
          refine ⟨v base, fitBytes Lq labJRoot root.toList,
            fitBytes_fit Lq hL20 (v base) labJRoot root.toList (by decide), rfl, ?_⟩
          have hq : ((JTrTag.stage.key, ⟨absorbMsg (v base) labJRoot (fitBytes Lq labJRoot root.toList),
              fitBytes_fit Lq hL20 (v base) labJRoot root.toList (by decide)⟩) : QB Lq) =
            (JTrTag.stage.key, ⟨absorbMsg (v base) labJRoot root.toList,
              by rw [absorbMsg_length_eq]; exact hfit2⟩) :=
            Prod.ext rfl (Subtype.ext (by dsimp only; rw [hfb]))
          dsimp only [trAbsorbKeyed, PProg.res]
          rw [hq, qLastDig_absorb_dig, hp.2]
      hpost := fun H v _ => by
        unfold jBindOpsFixedProg
        rw [PProg.res_andThen H v _ _ 1 base (trAbsorbKeyed_ptLen Lq hL20 _ t labJStmt _ sd.toList)]
        exact ⟨rfl, rfl, rfl⟩ }

end HdrAndBind

/-! ## 5. Tower Tree Commit (`commitTowerTreeFixedProg`) & Pure `packCandidate` Helpers -/

section TowerCommitAndPack

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private def towerColOf (Lq : ℕ) (tid : JTreeId) (s : Shp) (uWords : ℕ) (source : SourceRows) :
    Fin (2 ^ jTreeDepth tid) → List UInt8 :=
  let phys := physicalRows s uWords source
  let enc := phys.map fun r => encodeCoeffRow s r.1 r.2
  fun j =>
    let raw := colBytes (enc.map fun row => vget row j.val)
    if raw.length ≤ Lq - 32 then raw else []

private theorem towerColOf_fit (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (s : Shp) (uWords : ℕ) (source : SourceRows) :
    ∀ j : Fin (2 ^ jTreeDepth tid),
      ((jLeafSalt cs ⟨tid, j⟩).toList ++ towerColOf Lq tid s uWords source j).length ≤ Lq := fun j => by
  unfold towerColOf
  dsimp only
  rw [List.length_append, List.Vector.toList_length]
  split_ifs with h
  · omega
  · simp only [List.length_nil]; omega

/-- Fixed-schedule tower Merkle tree commit (`2^(jTreeDepth tid)` leaves + `2^(jTreeDepth tid) - 1` nodes),
building an `OracleData` literally equal to `commitRowsWithR lrV2` whenever the shape/fit checks hold! -/
def commitTowerTreeFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (s : Shp) (uWords : ℕ) (source : SourceRows) (salts : ℕ → Dig) :
    PProg (QB Lq) Dig OracleData :=
  let d := jTreeDepth tid
  let phys := physicalRows s uWords source
  let enc := phys.map fun r => encodeCoeffRow s r.1 r.2
  (saltedMerkleFixedProg Lq (by omega) (jV2TowerTags s.role) d (towerColOf Lq tid s uWords source)
      (fun j => jLeafSalt cs ⟨tid, j⟩) (towerColOf_fit Lq hL20 cs tid s uWords source)).andThen
    fun tr => .ret ⟨s, tr.getRoot, enc, salts, merkleLevelsToArrays tr⟩

theorem commitTowerTreeFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (s : Shp) (hsd : s.codeLog = jTreeDepth tid) (hslanes : 8 * s.lanes ≤ Lq - 32)
    (uWords : ℕ) (source : SourceRows) (salts : ℕ → Dig)
    (hsalt : ∀ j : Fin (2 ^ jTreeDepth tid), salts j.val = jLeafSalt cs ⟨tid, j⟩)
    (G : QB Lq → Dig) (od : OracleData)
    (hok : commitRowsWithR lrV2 (liftH G) jV2TowerTags s uWords source salts = some od) :
    (commitTowerTreeFixedProg Lq hL20 cs tid s uWords source salts).run G = od := by
  unfold commitRowsWithR at hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hok
  obtain ⟨_, hgd1, _, hgd2, root, hroot, heq⟩ := hok
  have hphys_len : (physicalRows s uWords source).length = s.lanes := by
    unfold guard at hgd2
    split at hgd2
    · rename_i h; exact h.1
    · cases hgd2
  have hcol_fit : ∀ j : Fin (2 ^ jTreeDepth tid),
      (colBytes (((physicalRows s uWords source).map fun r => encodeCoeffRow s r.1 r.2).map fun row => vget row j.val)).length ≤ Lq - 32 := by
    intro j
    rw [colBytes_length, List.length_map, List.length_map, hphys_len]
    exact hslanes
  unfold commitTowerTreeFixedProg
  rw [PProg.run_andThen]
  dsimp only [PProg.run]
  have hdom : s.domain = 2 ^ jTreeDepth tid := by rw [Shp.domain, hsd]
  let tr := (saltedMerkleFixedProg Lq (by omega) (jV2TowerTags s.role) (jTreeDepth tid)
    (towerColOf Lq tid s uWords source) (fun j => jLeafSalt cs ⟨tid, j⟩)
    (towerColOf_fit Lq hL20 cs tid s uWords source)).run G
  have htree : merkleLevelsToArrays tr =
      treeLevels (fun a b => liftH G ((merkleEnc (jV2TowerTags s.role)).nodeQ a b)) (salts 0) s.codeLog
        ((List.range s.domain).map fun i =>
          colLeafR lrV2 (liftH G) (jV2TowerTags s.role)
            (((physicalRows s uWords source).map fun r => encodeCoeffRow s r.1 r.2).map fun row => vget row i)
            (salts i)).toArray := by
    dsimp only [tr]
    rw [merkleLevelsToArrays_saltedMerkle Lq (by omega) (jV2TowerTags s.role) (jTreeDepth tid)
      (towerColOf Lq tid s uWords source) (fun j => jLeafSalt cs ⟨tid, j⟩)
      (towerColOf_fit Lq hL20 cs tid s uWords source) G (salts 0), hsd, hdom]
    congr 1
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hi : i < 2 ^ jTreeDepth tid := by simpa using hi1
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, hi, ↓reduceDIte,
        towerColOf, colLeafR, hcol_fit ⟨i, hi⟩, ↓reduceIte, hsalt ⟨i, hi⟩]
  have hrt : tr.getRoot = root := by
    obtain ⟨a, ha1, ha2⟩ := hroot
    have hgl := merkleLevelsToArrays_getLast tr
    rw [htree, ha1] at hgl
    simp only [Option.bind_some] at hgl
    exact Option.some.inj (hgl.symm.trans ha2)
  have hod := Option.some.inj heq
  rw [← hod, hrt, htree]

theorem commitTowerTreeSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tid : JTreeId) (s : Shp) (uWords : ℕ)
    (source : SourceRows) (salts : ℕ → Dig) (base : ℕ) (st : JTrTag → TrChainState base)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop) :
    let d := jTreeDepth tid
    let len := 2 ^ d + (2 ^ d - 1)
    SliceSpecJ Lq depS cs (commitTowerTreeFixedProg Lq hL20 cs tid s uWords source salts)
      base len 0 (2 ^ d) (2 ^ d - 1) st (trStateKeep len st)
      (fun t => t = tid)
      (spliceSchedJ (base + len) (jMerkleSched tid (jV2TowerTags s.role).node base) (fun _ => .absorb .stage 0))
      pre (fun _ v od => od.root = v (base + len - 1) ∧ od.tree = merkleLevelsToArrays (levelsOfV v d base)) := by
  intro d len
  have h1 := saltedMerkleSliceSpecJ (by omega) depS (jV2TowerTags s.role)
    (jKeyKind_towerLeaf s.role) (jKeyKind_towerNode s.role) cs tid base st
    (towerColOf Lq tid s uWords source) (towerColOf_fit Lq hL20 cs tid s uWords source) pre
  exact h1.seq
    (fun tr => retSliceSpecJ (OracleData.mk s tr.getRoot _ salts (merkleLevelsToArrays tr)) (base + len)
      (trStateKeep len st)
      (fun _ v => tr = levelsOfV v d base ∧ tr.getRoot = v (base + len - 1))
      (fun _ v od => od.root = v (base + len - 1) ∧ od.tree = merkleLevelsToArrays (levelsOfV v d base))
      (fun _ _ hr => ⟨hr.2, congrArg merkleLevelsToArrays hr.1⟩))
    (fun _ _ hf => False.elim hf) (Nat.add_zero len) le_rfl le_rfl le_rfl
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h; exact h; exact False.elim h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)

/-- Whenever `packR` succeeds, its output equals the pure `packCandidate` (zero oracle queries!). -/
theorem packR_eq_packCandidate (lr : LeafRule) (H : HIn → Dig) (tag : MTag)
    (D : RetainedFrontier.Columns) (root : Dig) (native compact : List UInt8)
    (h : packR lr H tag D root native = .ok compact) :
    packCandidate D native = .ok compact := by
  unfold packR at h
  cases hc : packCandidate D native with
  | error e => rw [hc] at h; cases h
  | ok c =>
    rw [hc] at h
    simp only [Bind.bind, Except.bind] at h
    cases he : LeafRuleProver.expandR lr H tag D root c with
    | error e => rw [he] at h; cases h
    | ok rest =>
      rw [he] at h; dsimp only at h
      by_cases hEq : rest = native
      · rw [ite_eq_left hEq] at h; cases h; rfl
      · rw [ite_eq_right hEq] at h; cases h

/-- Pure twin of `firstEncodeR` using `packCandidate` directly (zero oracle queries). -/
def firstEncodePure (G : FirstGeo) (p : FirstRungP) : Option (List UInt8) := do
  guard (G.a.checks = G.h.checks ∧ p.cols.length = G.a.checks ∧ p.fold.rounds.length = G.k)
  guard (canon p.fold.maskSum && p.fold.rounds.all (fun (a, b) => canon a && canon b))
  guard (p.cols.all (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h))
  let a ← (packCandidate (geometry G.a) (p.cols.flatMap fun o => plainRecord o.pos o.a)).toOption
  let h ← (packCandidate (geometry G.h) (p.cols.flatMap fun o => plainRecord o.pos o.h)).toOption
  let extent := G.a.checks * 8
  guard (a.take extent = h.take extent)
  some (BlockFirstWire.magic ++ p.w2Root.toList ++ foldBytes p.fold ++ a ++ h.drop extent)

theorem firstEncodeR_eq_pure (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (p : FirstRungP) (b : List UInt8)
    (h : firstEncodeR lr H tags G aRoot hRoot p = some b) :
    firstEncodePure G p = some b := by
  unfold firstEncodeR at h; unfold firstEncodePure
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨u1, hg1, u2, hg2, u3, hg3, a, ha, bh, hbh, u4, hg4, heq⟩ := h
  have ha' : (packCandidate (geometry G.a) (p.cols.flatMap fun o => plainRecord o.pos o.a)).toOption = some a := by
    cases hpa : packR lr H (tags G.a.role) (geometry G.a) aRoot (p.cols.flatMap fun o => plainRecord o.pos o.a) with
    | error e => rw [hpa] at ha; cases ha
    | ok c =>
      rw [hpa] at ha; cases ha
      rw [packR_eq_packCandidate lr H (tags G.a.role) _ aRoot _ a hpa]; rfl
  have hh' : (packCandidate (geometry G.h) (p.cols.flatMap fun o => plainRecord o.pos o.h)).toOption = some bh := by
    cases hph : packR lr H (tags G.h.role) (geometry G.h) hRoot (p.cols.flatMap fun o => plainRecord o.pos o.h) with
    | error e => rw [hph] at hbh; cases hbh
    | ok c =>
      rw [hph] at hbh; cases hbh
      rw [packR_eq_packCandidate lr H (tags G.h.role) _ hRoot _ bh hph]; rfl
  exact ⟨u1, hg1, u2, hg2, u3, hg3, a, ha', bh, hh', u4, hg4, heq⟩

end TowerCommitAndPack

/-! ## 6. Owned Non-Vacuity Fixture & Discriminating Failure Controls -/

section NonVac

theorem b1TowerOps_fixture :
    (padAbsOps 3 [(labJStmt, [1])]).length = 3
      ∧ (jBindOpsFixedProg (2 ^ 20) le_rfl ⟨zeroDig, 0, JTrTag.stage.key⟩ zeroDig zeroDig).PtLen 2
      ∧ ¬ (jBindOpsFixedProg (2 ^ 20) le_rfl ⟨zeroDig, 0, JTrTag.stage.key⟩ zeroDig zeroDig).PtLen 1 := by
  refine ⟨padAbsOps_length 3 _, ?_, ?_⟩
  · exact PProg.PtLen.andThen (trAbsorbKeyed_ptLen _ le_rfl _ _ labJStmt _ _)
      (fun _ => trAbsorbKeyed_ptLen _ le_rfl _ _ labJRoot _ _)
  · intro h
    obtain ⟨m, hm, hk⟩ := h
    have hm0 : m = 0 := by omega
    subst hm0
    have h1 := hk zeroDig
    obtain ⟨m', hm', _⟩ := h1
    omega

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 3
  honestAccepts n :=
    (padAbsOps n [(labJStmt, [1])]).length = n
      ∧ (jBindOpsFixedProg (2 ^ 20) le_rfl ⟨zeroDig, 0, JTrTag.stage.key⟩ zeroDig zeroDig).PtLen 2
      ∧ ¬ (jBindOpsFixedProg (2 ^ 20) le_rfl ⟨zeroDig, 0, JTrTag.stage.key⟩ zeroDig zeroDig).PtLen 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  obtain ⟨h1, h2, h3⟩ := b1TowerOps_fixture
  exact ⟨(3 : ℕ), rfl, h1, h2, h3⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps
