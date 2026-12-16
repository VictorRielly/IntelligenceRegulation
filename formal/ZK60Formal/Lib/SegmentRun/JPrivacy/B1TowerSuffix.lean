/-
Route (b1), D110: fixed-schedule `PProg` models, exact `_run` agreement theorems, and explicit-schedule
`SliceSpecJ` proofs for all Profile J v2 B6b towers:
1. Explicit-schedule helpers (`sliceSpecJ_congrSched`, `trAbsOpsSpecJ`, `trAbsOpsFromLastSpecJ`,
   `foldRoundsSpecJ`, `drawsSpecJ`).
2. `laterRungFixedProg` (`proveLaterR`), `baseLineFixedProg` (`proveBaseLineR`), `suffixFixedProg`
   (`proveSuffixR`).
3. `blockTowerFixedProg` (`produceBlockTowerR` for block `k : Fin 26`) with `q2, q3, q4, q5` `.dep` anchors
   and `absorbTerminal` on `.stage`.
4. `jointTowerFixedProg` (`produceJointTowerR` in OUT-C) with `q6, q7` `.dep` anchors and `absorbTerminal`
   on `.stage`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerOps
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1BlockTail
import ZK60Formal.Lib.SegmentRun.JHonest.OutWire
import ZK60Formal.Lib.SegmentRun.JHonest.TowerWireR

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ZKHonest ZK60.HonestShield
open ZK60.B6b.TowerExec
open ZK60.J (blocks sites)
open ZK60.J.Blk (shpAV2 shpHV2 laterV2 jCfgV2)
open ZK60.ProtocolClassify (ClsHdrW abLabShape)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData SwitchCoins switchPack)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState maskCubeSum makeRounds proveMaskedFold)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins TowerCoins initialWeights encodeSuffix
  encodeJointTower)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape unionWitness)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 laterColsR replayR verifyBaseR laterChainR
  towerVerifyR jointVerifyR jointVerifyXR srcColsR firstJointR oldColsR firstBlockReplayR firstBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (commitRowsWithR commitRowsR commitSourceR afterSwitchR
  proveLaterR proveBaseLineR proveSuffixR produceJointTowerR produceBlockTowerR firstEncodeR firstDecodeR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (opening_colOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1Enc (firstDecodeOC_enc)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstEncodeOC_run firstDecodeOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlockTail (laterOk_of_replayR baseOk_of_verifyBaseR)
open ZK60.Lib.SegmentRun.JHonest.TowerWire (TailOk decodeJoint_encode)
open ZK60.Lib.SegmentRun.JHonest.TowerWireR (laterOk_of_firstJointR)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockTower (decodeTower_encode)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 1. Explicit-Schedule Helpers & Length Facts -/

section Helpers

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Replace `sched₁` by any schedule `sched₂` agreeing on `[base, base + len)`. -/
theorem sliceSpecJ_congrSched {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {α : Type} {p : PProg (QB Lq) Dig α}
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched₁ sched₂ : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (h : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched₁ pre post)
    (heq : ∀ j, base ≤ j → j < base + len → sched₁ j = sched₂ j) :
    SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched₂ pre post :=
  { hptLen := h.hptLen
    hdepInD := h.hdepInD
    hstep := h.hstep
    hcntT := by
      have hf : (Finset.range len).filter (fun k => (sched₂ (base + k)).kind = .tr) =
          (Finset.range len).filter (fun k => (sched₁ (base + k)).kind = .tr) :=
        Finset.filter_congr fun k hk => by
          have := Finset.mem_range.mp hk; rw [heq (base + k) (by omega) (by omega)]
      rw [hf]; exact h.hcntT
    hcntL := by
      have hf : (Finset.range len).filter (fun k => (sched₂ (base + k)).kind = .leaf) =
          (Finset.range len).filter (fun k => (sched₁ (base + k)).kind = .leaf) :=
        Finset.filter_congr fun k hk => by
          have := Finset.mem_range.mp hk; rw [heq (base + k) (by omega) (by omega)]
      rw [hf]; exact h.hcntL
    hcntN := by
      have hf : (Finset.range len).filter (fun k => (sched₂ (base + k)).kind = .node) =
          (Finset.range len).filter (fun k => (sched₁ (base + k)).kind = .node) :=
        Finset.filter_congr fun k hk => by
          have := Finset.mem_range.mp hk; rw [heq (base + k) (by omega) (by omega)]
      rw [hf]; exact h.hcntN
    hleaf_tree := fun j id hlo hhi hs => h.hleaf_tree j id hlo hhi (by rw [heq j hlo hhi]; exact hs)
    hleaf_inj := fun i j id₁ id₂ hi1 hi2 hj1 hj2 hsi hsj hij =>
      h.hleaf_inj i j id₁ id₂ hi1 hi2 hj1 hj2 (by rw [heq i hi1 hi2]; exact hsi) (by rw [heq j hj1 hj2]; exact hsj) hij
    hnode_bounds := fun j nk L R hlo hhi hs => h.hnode_bounds j nk L R hlo hhi (by rw [heq j hlo hhi]; exact hs)
    hnode_disj := fun i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij =>
      h.hnode_disj i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi2 hj1 hj2
        (by rw [heq i hi1 hi2]; exact hsi) (by rw [heq j hj1 hj2]; exact hsj) hij
    htr_lt := fun j tk hlo hhi htr => by
      rw [← heq j hlo hhi] at htr ⊢; exact h.htr_lt j tk hlo hhi htr
    htr_entry := fun j tk hlo hhi htr ht => by
      rw [← heq j hlo hhi] at htr ⊢; exact h.htr_entry j tk hlo hhi htr ht
    htr_exit := fun i tk hlo hhi htr => by
      rw [← heq i hlo hhi] at htr ⊢; exact h.htr_exit i tk hlo hhi htr
    htr_internal := fun i j tk hi1 hij hj2 hti htj => by
      rw [← heq i hi1 (by omega)] at hti ⊢; rw [← heq j (by omega) hj2] at htj ⊢
      exact h.htr_internal i j tk hi1 hij hj2 hti htj
    hpt_match := fun H v j hp hlo hhi => by
      rw [← heq j hlo hhi]; exact h.hpt_match H v j hp hlo hhi
    hpost := h.hpost }

/-- Explicit-schedule wrapper around `trAbsOpsFixedSliceSpecJ`. -/
theorem trAbsOpsSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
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
  obtain ⟨sc, hsc, hs⟩ := trAbsOpsFixedSliceSpecJ hL20 depS cs tk ops hlab t base st htip
  exact sliceSpecJ_congrSched hs hsc

/-- Explicit-schedule wrapper around `trAbsOpsFromLastSliceSpecJ`. -/
theorem trAbsOpsFromLastSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (t : Tr)
    (l0 d0 : List UInt8) (rest : List (List UInt8 × List UInt8))
    (hlab : ∀ p ∈ (l0, d0) :: rest, p.1.length ≤ 64)
    (base m : ℕ) (hm : m < base) (st : JTrTag → TrChainState base)
    (hge : (st tk).hasTip = true → (st tk).trTip ≤ m)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (hlast : ∀ H v, pre H v →
      qLastDig (tk.key, ⟨absorbMsg t.state l0 (fitBytes Lq l0 d0),
        fitBytes_fit Lq hL20 t.state l0 d0 (hlab _ List.mem_cons_self)⟩) = v m) :
    SliceSpecJ Lq depS cs (trAbsOpsFixedProg Lq hL20 tk t ((l0, d0) :: rest) hlab)
      base (rest.length + 1) (rest.length + 1) 0 0 st
      (trStateUpd st tk (trChainTip base (rest.length + 1) (Nat.succ_pos _)))
      (fun _ => False) (fun j => if j = base then .absorbLast tk m else .absorb tk (j - 1))
      pre (fun _ v t' => t'.key = tk.key ∧ t'.state = v (base + rest.length) ∧ t'.counter = t.counter) := by
  obtain ⟨sc, hsc, hs⟩ := trAbsOpsFromLastSliceSpecJ hL20 depS cs tk t l0 d0 rest hlab base m hm st hge pre hlast
  exact sliceSpecJ_congrSched hs hsc

/-- Explicit-schedule wrapper around `foldRoundsFixedSliceSpecJ`. -/
theorem foldRoundsSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (k : ℕ) (u : List Fp2) (eps : Fp2)
    (n : ℕ) (s : RoundState) (base : ℕ) (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) :
    SliceSpecJ Lq depS cs (foldRoundsFixedProg Lq hL20 tk k u eps n s)
      base (2 * n) (2 * n) 0 0 st
      (trStateUpd st tk (trChainAfterVec base (st tk) (2 * n)))
      (fun _ => False) (foldSchedJ tk base (st tk).trTip)
      (fun _ v => s.tr.state = v (st tk).trTip)
      (fun _ v res => res.2.tr.state = v (trChainAfterVec base (st tk) (2 * n)).trTip) := by
  obtain ⟨sc, hsc, hs⟩ := foldRoundsFixedSliceSpecJ hL20 depS cs tk k u eps n s base st htip
  exact sliceSpecJ_congrSched hs hsc

/-- Explicit schedule for `drawsFixedProg`: 1 absorb at `base`, then `1 + 2 * n` squeezes. -/
def drawsSchedJ (tk : JTrTag) (base tip : ℕ) (j : ℕ) : RawPtSpecJ :=
  if j = base then .absorb tk tip else .squeeze tk (j - 1)

theorem drawsSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (n : ℕ)
    (t : Tr) (label : List UInt8) (hlab : label.length ≤ 64) (target : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) :
    let len := 2 + 2 * n
    SliceSpecJ Lq depS cs (drawsFixedProg Lq hL20 tk n t label hlab target gens)
      base len len 0 0 st (trStateUpd st tk (trChainTip base len (by omega)))
      (fun _ => False) (drawsSchedJ tk base (st tk).trTip)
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
  refine sliceSpecJ_congrSched (h1.seq h2 (fun _ hf => False.elim hf)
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
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)) fun j hlo hhi => ?_
  unfold sc2 drawsSchedJ
  unfold spliceSchedJ
  by_cases hjb : j = base
  · subst hjb; rw [ite_eq_left (Nat.lt_succ_self j), ite_eq_left rfl]
  · rw [ite_eq_right (by omega : ¬ j < base + 1), ite_eq_left (by omega : j < base + 1 + (1 + 2 * n)),
      ite_eq_right hjb]
    simp only [Function.comp, squeezeVecSched]
    by_cases hj1 : j = base + 1
    · subst hj1; simp [rawPtSpecToJ]
    · rw [ite_eq_right hj1]; rfl

private theorem leBytes_len (k n : ℕ) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

theorem shp_bytes_length (s : Shp) : s.bytes.length = 40 := by
  unfold Shp.bytes
  simp [le64, leBytes_len]

theorem fp2_flatMap_toBytes_length (xs : List Fp2) : (xs.flatMap Fp2.toBytes).length = 16 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, Exec.Block.fp2_toBytes_length, List.length_cons, ih]
    omega

/-- `trStateKeep` on `trStateUpd` preserves the updated `tk` slot cleanly. -/
theorem trStateKeep_trStateUpd {base len₁ len₂ : ℕ} (st : JTrTag → TrChainState base) (tk : JTrTag)
    (st1 : TrChainState (base + len₁)) :
    ∀ tk',
      (trStateKeep len₂ (trStateUpd st tk st1) tk').hasTip =
        (trStateUpd st tk ⟨st1.hasTip, st1.trTip, fun h => by have := st1.htip_lt h; omega, st1.afterPosTag, st1.hpos⟩ tk').hasTip ∧
      (trStateKeep len₂ (trStateUpd st tk st1) tk').trTip =
        (trStateUpd st tk ⟨st1.hasTip, st1.trTip, fun h => by have := st1.htip_lt h; omega, st1.afterPosTag, st1.hpos⟩ tk').trTip ∧
      (trStateKeep len₂ (trStateUpd st tk st1) tk').afterPosTag =
        (trStateUpd st tk ⟨st1.hasTip, st1.trTip, fun h => by have := st1.htip_lt h; omega, st1.afterPosTag, st1.hpos⟩ tk').afterPosTag := by
  intro tk'
  by_cases h : tk' = tk
  · subst h; simp only [trStateKeep, trStateUpd_self]; exact ⟨trivial, trivial, trivial⟩
  · simp only [trStateKeep, trStateUpd_ne _ h]; exact ⟨trivial, trivial, trivial⟩

/-- `decodeChIdx` always returns exactly `n` elements when `ds.length = (n + 3) / 4`. -/
theorem decodeChIdx_length (bound n : ℕ) (ds : List Dig) (hd : ds.length = (n + 3) / 4) :
    (decodeChIdx bound n ds).length = n := by
  unfold decodeChIdx
  rw [List.length_take]
  have hflat : ∀ ds : List Dig,
      (ds.flatMap fun d => (chunks8 d).map fun c => leNat c &&& (bound - 1)).length = 4 * ds.length := fun ds => by
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have h4 : ((chunks8 d).map fun c => leNat c &&& (bound - 1)).length = 4 := rfl
      omega
  rw [hflat ds, hd]
  omega

/-- Generic `SliceSpecJ` for an oracle-`.dep`-prefixed program: prepending `.dep q` for `q ∈ depS H` does not change
any `.pt` query, schedule, or count. -/
theorem sliceSpecJ_dep {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {α : Type}
    {q : QB Lq} {k : Dig → PProg (QB Lq) Dig α}
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (hq : ∀ H, q ∈ depS H)
    (hk : ∀ d, SliceSpecJ Lq depS cs (k d) base len nT nL nN stIn stOut trees sched pre post) :
    SliceSpecJ Lq depS cs (.dep q k) base len nT nL nN stIn stOut trees sched pre post :=
  let h0 := hk zeroDig
  { hptLen := fun d => (hk d).hptLen
    hdepInD := fun H => ⟨hq H, (hk (H q)).hdepInD H⟩
    hstep := h0.hstep
    hcntT := h0.hcntT
    hcntL := h0.hcntL
    hcntN := h0.hcntN
    hleaf_tree := h0.hleaf_tree
    hleaf_inj := h0.hleaf_inj
    hnode_bounds := h0.hnode_bounds
    hnode_disj := h0.hnode_disj
    htr_lt := h0.htr_lt
    htr_entry := h0.htr_entry
    htr_exit := h0.htr_exit
    htr_internal := h0.htr_internal
    hpt_match := fun H v j hp hlo hhi => (hk (H q)).hpt_match H v j hp hlo hhi
    hpost := fun H v hp => (hk (H q)).hpost H v hp }

end Helpers

/-! ## 2. Later Rung (`laterRungFixedProg`), BASE Line (`baseLineFixedProg`), and Suffix (`suffixFixedProg`) -/

section LaterAndBase

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The 5 absorb ops of `laterT0`. -/
def laterT0Ops (T : Trans) (root : Dig) (target sum : Fp2) : List (List UInt8 × List UInt8) :=
  [(ascii "b6b-later-fold-source", T.src.bytes),
   (ascii "b6b-later-fold-destination", T.nxt.bytes),
   (ascii "b6b-later-fold-data-and-u-root", root.toList),
   (ascii "b6b-later-fold-batched-target", [target].flatMap Fp2.toBytes),
   (ascii "b6b-later-fold-u-sum", [sum].flatMap Fp2.toBytes)]

theorem laterT0Ops_lab64 (T : Trans) (root : Dig) (target sum : Fp2) :
    ∀ p ∈ laterT0Ops T root target sum, p.1.length ≤ 64 := by
  intro p hp
  simp only [laterT0Ops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide +kernel)

theorem laterT0Ops_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (T : Trans) (root : Dig) (target sum : Fp2) :
    ∀ p ∈ laterT0Ops T root target sum, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [laterT0Ops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · have : (ascii "b6b-later-fold-source").length = 21 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "b6b-later-fold-destination").length = 26 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "b6b-later-fold-data-and-u-root").length = 30 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-later-fold-batched-target").length = 29 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega
  · have : (ascii "b6b-later-fold-u-sum").length = 20 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega

theorem laterT0Ops_foldl_eq (H : HIn → Dig) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    (laterT0Ops T root b.target p.fold.maskSum).foldl (fun t x => t.absorb H x.1 x.2) b.tr =
      laterT0 H T root b p := rfl

/-- The `1 + 2 * gens.length` absorb ops of `laterT3`. -/
def laterT3Ops (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : List (List UInt8 × List UInt8) :=
  (ascii "b6b-later-scalar-target", [ptarget].flatMap Fp2.toBytes) ::
    gens.flatMap fun g =>
      [(ascii "b6b-later-old-index", le64 (UInt64.ofNat g.1)),
       (ascii "b6b-later-old-targets", [g.2.1, g.2.2].flatMap Fp2.toBytes)]

theorem laterT3Ops_length (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (laterT3Ops ptarget gens).length = 1 + 2 * gens.length := by
  unfold laterT3Ops
  rw [List.length_cons, List.length_flatMap]
  have hsum : (gens.map fun g => ([(ascii "b6b-later-old-index", le64 (UInt64.ofNat g.1)),
      (ascii "b6b-later-old-targets", [g.2.1, g.2.2].flatMap Fp2.toBytes)] : List _).length).sum = 2 * gens.length := by
    induction gens with
    | nil => rfl
    | cons _ rest ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  omega

theorem laterT3Ops_lab64 (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ p ∈ laterT3Ops ptarget gens, p.1.length ≤ 64 := by
  intro p hp
  simp only [laterT3Ops, List.mem_cons, List.mem_flatMap] at hp
  rcases hp with rfl | ⟨g, _, hmem⟩
  · dsimp only; decide +kernel
  · simp only [List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> (dsimp only; decide +kernel)

theorem laterT3Ops_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ p ∈ laterT3Ops ptarget gens, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [laterT3Ops, List.mem_cons, List.mem_flatMap] at hp
  rcases hp with rfl | ⟨g, _, hmem⟩
  · have : (ascii "b6b-later-scalar-target").length = 23 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega
  · simp only [List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have : (ascii "b6b-later-old-index").length = 19 := by decide +kernel
      have : (le64 (UInt64.ofNat g.1)).length = 8 := by simp [le64, leBytes_len]
      dsimp only; omega
    · have : (ascii "b6b-later-old-targets").length = 21 := by decide +kernel
      dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega

theorem laterT3Ops_foldl_eq (H : HIn → Dig) (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (laterT3Ops ptarget gens).foldl (fun t x => t.absorb H x.1 x.2) t = laterT3 H t ptarget gens := by
  unfold laterT3Ops laterT3
  rw [List.foldl_cons]
  dsimp only [Tr.absorbFp2]
  generalize t.absorb H (ascii "b6b-later-scalar-target") ([ptarget].flatMap Fp2.toBytes) = t0
  induction gens generalizing t0 with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    exact ih _

/-- Exact `.pt` count and key offsets of `laterRungFixedProg`. -/
def laterRungTreeOff (T : Trans) : ℕ := 5 + 1 + 2 * T.src.rowVars
def treePtLen (tid : JTreeId) : ℕ := 2 ^ jTreeDepth tid + (2 ^ jTreeDepth tid - 1)
def laterRungIdxOff (T : Trans) (tidNxt : JTreeId) : ℕ := laterRungTreeOff T + treePtLen tidNxt + 1
def laterRungTrLen (T : Trans) : ℕ :=
  5 + 1 + 2 * T.src.rowVars + 1 + (T.src.checks + 3) / 4 + (1 + 2 * T.src.checks) + (2 + 2 * T.src.checks)
def laterRungLen (T : Trans) (tidNxt : JTreeId) : ℕ := laterRungTrLen T + treePtLen tidNxt

/-- Fixed-schedule `proveLaterR lrV2`: emits `laterRungTrLen T` transcript queries on `tk` and `treePtLen tidNxt`
Merkle tree queries for `tidNxt`, with zero replay/verify queries! -/
def laterRungFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tidNxt : JTreeId)
    (data : Committed) (batch : Batch) (coins : SwitchCoins) :
    PProg (QB Lq) Dig (LaterP × Committed × Batch) :=
  let uTake := data.source.u.take T.src.maskWords
  let sum := maskCubeSum T.src.rowVars uTake
  (trAbsOpsFixedProg Lq hL20 tk batch.tr (laterT0Ops T data.oracle.root batch.target sum)
      (laterT0Ops_lab64 T data.oracle.root batch.target sum)).andThen fun t0 =>
  (trChallengeFp2Keyed Lq (by omega) tk.key t0).andThen fun rEps =>
  let z := data.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero
  let init : RoundState := ⟨[], sum.add (rEps.1.mul batch.target), rEps.2,
    padded T.src batch.weights, padded T.src data.source.data, z⟩
  (foldRoundsFixedProg Lq hL20 tk T.src.rowVars uTake rEps.1 T.src.rowVars init).andThen fun rFold =>
  let nextSrc : SourceRows := (switchPack T.src T.nxt rFold.2 data.source.u coins).getD ⟨[], [], []⟩
  (commitTowerTreeFixedProg Lq hL20 cs tidNxt T.nxt T.nxt.maskWords nextSrc coins.salts).andThen fun odNxt =>
  let next : Committed := ⟨nextSrc, odNxt⟩
  (trAbsorbKeyed Lq hL20 tk.key rFold.2.tr (ascii "b6b-later-bind-next-before-old-positions")
      (by decide +kernel) odNxt.root.toList).andThen fun tBind =>
  (chIdxFixedProg Lq (by omega) tk T.src.checks T.src.domain tBind).andThen fun rIdx =>
  let cols := (openAt data rIdx.1).getD []
  let gens := ((List.zip rIdx.1 cols).mapM fun x =>
    (genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows x.2.col).map fun fu =>
      (x.1, fu.1, fu.2)).getD []
  let t3Ops := padAbsOps (1 + 2 * T.src.checks) (laterT3Ops rFold.2.sum gens)
  (trAbsOpsFixedProg Lq hL20 tk rIdx.2 t3Ops (padAbsOps_lab64 (laterT3Ops_lab64 rFold.2.sum gens))).andThen fun t3 =>
  (drawsFixedProg Lq hL20 tk T.src.checks t3 (ascii "b6b-later-bat-weights") (by decide +kernel)
      rFold.2.sum gens).andThen fun rDr =>
  let w := (generatorWeights nttLog T.src T.src.maskWords T.nxt rDr.2.2.1).getD []
  let outB : Batch := ⟨T.nxt.rows, T.nxt.width,
    laterWeights T.src w rFold.2.coeff rFold.2.point rDr.1 rEps.1, rDr.2.1, rDr.2.2.2, batch.allowZero⟩
  .ret (⟨odNxt.root, ⟨sum, rFold.1⟩, cols⟩, next, outB)

private theorem laterColsR_eq_pure {lr : LeafRule} (H : HIn → Dig) (tags : Role → MTag) (T : Trans)
    (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2))
    (h : laterColsR lr H tags T root point pos cols = some gens) :
    ((List.zip pos cols).mapM fun x =>
      (genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col).map fun fu => (x.1, fu.1, fu.2)) =
        some gens := by
  unfold laterColsR at h
  generalize List.zip pos cols = pairs at h ⊢
  induction pairs generalizing gens with
  | nil => simpa using h
  | cons x rest ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨_, _, _, _, fu, hfu, rfl⟩ := hy
    exact ⟨(x.1, fu.1, fu.2), by rw [hfu]; rfl, ys, ih ys hys, rfl⟩

theorem mapM_length_eq {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | x :: rest, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, _, yr, hyr, rfl⟩ := h
    simp only [List.length_cons, mapM_length_eq f rest yr hyr]

private theorem foldl_absorb_key (H : HIn → Dig) (ops : List (List UInt8 × List UInt8)) (t : Tr) :
    (ops.foldl (fun t x => t.absorb H x.1 x.2) t).key = t.key := by
  induction ops generalizing t with
  | nil => rfl
  | cons _ rest ih => exact ih _

private theorem challengeFp2_key (H : HIn → Dig) (t : Tr) : (t.challengeFp2 H).2.key = t.key := rfl

private theorem sqDs_len (H : HIn → Dig) : ∀ (n : ℕ) (t : Tr), (sqDs H t n).length = n
  | 0, _ => rfl
  | m + 1, t => by
    change ((t.squeeze H).1 :: sqDs H (t.squeeze H).2 m).length = m + 1
    rw [List.length_cons, sqDs_len H m]

private theorem foldRounds_key (H : HIn → Dig) :
    ∀ (ws : List (Fp2 × Fp2)) (pt : List Fp2) (s0 : Fp2) (t : Tr) (cf : List Fp2)
      (pt' : List Fp2) (s' : Fp2) (t' : Tr) (cf' : List Fp2),
      foldRounds H ws pt s0 t cf = some (pt', s', t', cf') → t'.key = t.key
  | [], _, _, _, _, _, _, _, _, h => by
    simp only [foldRounds, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.2.1 ▸ rfl
  | w :: rest, pt, s0, t, cf, pt', s', t', cf', h => by
    unfold foldRounds at h
    cases hadv : advance H w s0 t with
    | none => rw [hadv] at h; cases h
    | some r =>
      rw [hadv] at h
      have ht1 : r.2.2.key = t.key := by
        unfold advance at hadv
        split at hadv
        · dsimp only at hadv
          split at hadv
          · have heq := Prod.mk.inj (Option.some.inj hadv)
            have heq2 := Prod.mk.inj heq.2
            rw [← heq2.2]; rfl
          · cases hadv
        · cases hadv
      exact (foldRounds_key H rest _ _ _ _ _ _ _ _ h).trans ht1

theorem laterRungFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tidNxt : JTreeId)
    (hNxtD : T.nxt.codeLog = jTreeDepth tidNxt) (hNxtL : 8 * T.nxt.lanes ≤ Lq - 32)
    (hSrcPow : isPow2 T.src.domain = true)
    (data : Committed) (batch : Batch) (coins : SwitchCoins)
    (htKey : batch.tr.key = tk.key) (hAZ : batch.allowZero = true)
    (hsalt : ∀ j : Fin (2 ^ jTreeDepth tidNxt), coins.salts j.val = jLeafSalt cs ⟨tidNxt, j⟩)
    (G : QB Lq → Dig) (proof : LaterP) (next : Committed) (outB : Batch)
    (hok : proveLaterR lrV2 (liftH G) jV2TowerTags nttLog T data batch coins = some (proof, next, outB)) :
    (laterRungFixedProg Lq hL20 cs tk nttLog T tidNxt data batch coins).run G = (proof, next, outB) := by
  unfold proveLaterR at hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hok
  obtain ⟨_, hgd, ⟨fp, fold⟩, hpmf, next', haSw, ⟨pos, tCh⟩, hch, cols, hopen, b, hrep, hres⟩ := hok
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres)
  have hsh : data.oracle.shape = T.src := by
    unfold guard at hgd
    split at hgd
    · rename_i h; exact h.1
    · cases hgd
  -- Unpack `proveMaskedFold`
  unfold proveMaskedFold at hpmf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hpmf
  obtain ⟨_, _, _, _, ⟨eps, tgt0, trEps⟩, hst, ⟨words, written⟩, hmr, fold', hrf, _, _, hfpEq⟩ := hpmf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfpEq)
  obtain ⟨⟨eps', trEps'⟩, hdrawEps, hstEq⟩ := hst
  have hstEq' := Prod.mk.inj (Option.some.inj hstEq)
  have hstEq2 := Prod.mk.inj hstEq'.2
  have heps : eps' = eps := hstEq'.1
  have htgt : tgt0 = (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)).add (eps'.mul batch.target) := hstEq2.1.symm
  have htr : trEps' = trEps := hstEq2.2
  subst eps'; subst tgt0; subst trEps'
  have hdrawEps' : (laterT0 (liftH G) T data.oracle.root batch
      ⟨data.oracle.root, ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), []⟩, []⟩).challengeFp2 (liftH G) =
      (eps, trEps) := by
    unfold drawField at hdrawEps
    rw [hAZ] at hdrawEps
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdrawEps
    exact hdrawEps
  -- By `replayFold_of_makeRounds`, `fold' = written`!
  have hfoldEq : written = fold' := Option.some.inj ((replayFold_of_makeRounds (liftH G) T.src.rowVars
    (data.source.u.take T.src.maskWords) eps T.src.rowVars _ written words hmr).symm.trans hrf)
  subst hfoldEq
  -- Unpack `afterSwitchR`
  unfold afterSwitchR commitSourceR commitRowsR at haSw
  simp only [hsh, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at haSw
  obtain ⟨nextSrc, hswPack, odNxt, hcomNxt, rfl⟩ := haSw
  -- Unpack `replayR`
  unfold replayR at hrep
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrep
  obtain ⟨_, _, _, _, _, _, ⟨epsR, trR⟩, hdrawR, _, _, ⟨ptR, ptgtR, tFoldR, coeffR⟩, hfrR,
    ⟨posR, tIdxR⟩, hchR, _, hposLen, gensR, hlCols, ⟨scR, dtgtR, pairsR, tDrR⟩, hdrR, wR, hgwR, hbEq⟩ := hrep
  have hrepEps : (epsR, trR) = (eps, trEps) := by
    unfold drawField at hdrawR
    rw [hAZ] at hdrawR
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdrawR
    exact hdrawR.symm.trans hdrawEps'
  obtain ⟨hepsR, htrR⟩ := Prod.mk.inj hrepEps
  subst epsR; subst trR
  have hfrEq := Option.some.inj ((makeRounds_replayFold (liftH G) T.src.rowVars
    (data.source.u.take T.src.maskWords) eps T.src.rowVars _ written words hmr).symm.trans hfrR)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj hfrEq
  have hchEq : (posR, tIdxR) = (pos, tCh) := Option.some.inj (hchR.symm.trans hch)
  obtain ⟨hposE, htChE⟩ := Prod.mk.inj hchEq
  subst posR; subst tIdxR
  -- Evaluate `laterRungFixedProg` step by step!
  unfold laterRungFixedProg
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 tk G batch.tr _ _ htKey (laterT0Ops_fit hL20 T _ _ _)]
  rw [laterT0Ops_foldl_eq (liftH G) T data.oracle.root batch
    ⟨data.oracle.root, ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), []⟩, []⟩]
  have ht0Key : (laterT0 (liftH G) T data.oracle.root batch
      ⟨data.oracle.root, ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), []⟩, []⟩).key = tk.key := by
    rw [← laterT0Ops_foldl_eq, foldl_absorb_key]
    exact htKey
  rw [PProg.run_andThen, trChallengeFp2Keyed_run Lq (by omega) tk.key _ ht0Key G, hdrawEps']
  have htrEpsKey : trEps.key = tk.key := by
    have h := congrArg Prod.snd hdrawEps'
    dsimp only at h
    rw [← h, challengeFp2_key]
    exact ht0Key
  rw [PProg.run_andThen, foldRoundsFixedProg_run Lq hL20 tk T.src.rowVars _ eps G T.src.rowVars _ words written
    htrEpsKey hmr]
  dsimp only
  rw [hswPack]; dsimp only [Option.getD]
  rw [PProg.run_andThen, commitTowerTreeFixedProg_run Lq hL20 cs tidNxt T.nxt hNxtD hNxtL T.nxt.maskWords nextSrc
    coins.salts hsalt G odNxt hcomNxt]
  have hfoldKey : written.tr.key = tk.key := by
    have := makeRounds_replayFold (liftH G) T.src.rowVars (data.source.u.take T.src.maskWords) eps T.src.rowVars
      _ written words hmr
    exact (foldRounds_key (liftH G) words _ _ trEps _ _ _ written.tr _ this).trans htrEpsKey
  have hbindFit : 48 + (ascii "b6b-later-bind-next-before-old-positions").length + odNxt.root.toList.length ≤ Lq := by
    have : (ascii "b6b-later-bind-next-before-old-positions").length = 40 := by decide +kernel
    rw [List.Vector.toList_length]; omega
  rw [PProg.run_andThen, trAbsorbKeyed_run Lq hL20 tk.key written.tr hfoldKey _ _ _ hbindFit G]
  have hbindKey : (written.tr.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") odNxt.root.toList).key = tk.key :=
    hfoldKey
  have hchRun : (chIdxFixedProg Lq (by omega) tk T.src.checks T.src.domain
      (written.tr.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions") odNxt.root.toList)).run G =
      (pos, tCh) := Option.some.inj ((chIdxFixedProg_run Lq (by omega) tk T.src.checks T.src.domain _ hbindKey hSrcPow G).trans hch)
  rw [PProg.run_andThen, hchRun]
  dsimp only
  simp only [hopen]
  have hgensPure := laterColsR_eq_pure (liftH G) jV2TowerTags T data.oracle.root written.point pos cols gensR hlCols
  simp only [hgensPure]
  have hposLenEq : pos.length = T.src.checks := by
    have hcr := congrArg Prod.fst hchRun
    unfold chIdxFixedProg at hcr
    rw [PProg.run_andThen, trSqueezeVecKeyed_run Lq (by omega) tk.key G _ _ hbindKey] at hcr
    dsimp only [PProg.run] at hcr
    rw [← hcr]
    exact decodeChIdx_length T.src.domain T.src.checks _ (sqDs_len (liftH G) _ _)
  have hcolsLen : cols.length = pos.length := by
    unfold guard at hposLen
    split at hposLen
    · rename_i h; exact h.symm
    · cases hposLen
  have hgensLen : gensR.length = T.src.checks := by
    have hml := mapM_length_eq _ (List.zip pos cols) gensR hgensPure
    rw [List.length_zip, hcolsLen, min_self, hposLenEq] at hml
    exact hml
  have hpad : padAbsOps (1 + 2 * T.src.checks) (laterT3Ops written.sum gensR) = laterT3Ops written.sum gensR :=
    padAbsOps_eq (by rw [laterT3Ops_length, hgensLen])
  have htChKey : tCh.key = tk.key := by
    have hcr := congrArg Prod.snd hchRun
    unfold chIdxFixedProg at hcr
    rw [PProg.run_andThen, trSqueezeVecKeyed_run Lq (by omega) tk.key G _ _ hbindKey] at hcr
    dsimp only [PProg.run] at hcr
    rw [← hcr]
    have hrunOpsKey : ∀ (ops : List Op) (t : Tr), (runOps (liftH G) t ops).key = t.key := by
      intro ops; induction ops with
      | nil => intro _; rfl
      | cons op rest ih => intro t; cases op <;> exact ih _
    exact (hrunOpsKey _ _).trans hfoldKey
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 tk G tCh _ _ htChKey
    (by rw [hpad]; exact laterT3Ops_fit hL20 written.sum gensR)]
  rw [hpad, laterT3Ops_foldl_eq (liftH G) tCh written.sum gensR]
  have ht3Key : (laterT3 (liftH G) tCh written.sum gensR).key = tk.key := by
    rw [← laterT3Ops_foldl_eq]
    have hfl : ∀ (l : List (List UInt8 × List UInt8)) (t : Tr),
        (l.foldl (fun t x => t.absorb (liftH G) x.1 x.2) t).key = t.key := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons _ rest ih => intro t; exact ih _
    exact (hfl _ _).trans htChKey
  have hdrRun : (drawsFixedProg Lq hL20 tk T.src.checks (laterT3 (liftH G) tCh written.sum gensR)
      (ascii "b6b-later-bat-weights") (by decide +kernel) written.sum gensR).run G = (scR, dtgtR, pairsR, tDrR) := by
    rw [hAZ] at hdrR
    exact Option.some.inj ((drawsFixedProg_run Lq hL20 tk T.src.checks _ _ _ written.sum gensR ht3Key hgensLen G).trans hdrR)
  rw [PProg.run_andThen, hdrRun]
  dsimp only [PProg.run]
  rw [hgwR]; dsimp only [Option.getD]
  rw [← Option.some.inj hbEq]

/-- Explicit schedule of `laterRungFixedProg`. -/
def laterRungSchedJ (tk : JTrTag) (T : Trans) (tidNxt : JTreeId) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 5
  let b2 := b1 + 1
  let b3 := b2 + 2 * T.src.rowVars
  let b4 := b3 + treePtLen tidNxt
  let b5 := b4 + 1
  let b6 := b5 + (T.src.checks + 3) / 4
  let b7 := b6 + (1 + 2 * T.src.checks)
  spliceSchedJ b1 (absVecSchedJ tk base tip) <|
  spliceSchedJ b2 (rawPtSpecToJ tk jV2StageTag.node ∘ spliceSched b2 (fun _ => .squeeze (base + 4)) (fun _ => .absorb 0)) <|
  spliceSchedJ b3 (foldSchedJ tk b2 b1) <|
  spliceSchedJ b4 (spliceSchedJ b4 (jMerkleSched tidNxt (jV2TowerTags T.nxt.role).node b3) (fun _ => .absorb .stage 0)) <|
  spliceSchedJ b5 (fun _ => .absorb tk (b3 - 1)) <|
  spliceSchedJ b6 (spliceSchedJ b6 (rawPtSpecToJ tk jV2StageTag.node ∘ squeezeVecSched b5 b4) (fun _ => .absorb .stage 0)) <|
  spliceSchedJ b7 (absVecSchedJ tk b6 (b6 - 1)) <|
  drawsSchedJ tk b7 (b7 - 1)

theorem laterRungSchedJ_tree (tk : JTrTag) (T : Trans) (tidNxt : JTreeId) (base tip j : ℕ)
    (hlo : base + laterRungTreeOff T ≤ j) (hhi : j < base + laterRungTreeOff T + treePtLen tidNxt) :
    laterRungSchedJ tk T tidNxt base tip j =
      jMerkleSched tidNxt (jV2TowerTags T.nxt.role).node (base + laterRungTreeOff T) j := by
  unfold laterRungTreeOff at hlo hhi ⊢
  unfold laterRungSchedJ spliceSchedJ
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_left (by omega)]
  have hEq : base + 5 + 1 + 2 * T.src.rowVars = base + (5 + 1 + 2 * T.src.rowVars) := by omega
  rw [hEq]

theorem laterRungSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tidNxt : JTreeId)
    (data : Committed) (batch : Batch) (coins : SwitchCoins) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) :
    SliceSpecJ Lq depS cs (laterRungFixedProg Lq hL20 cs tk nttLog T tidNxt data batch coins)
      base (laterRungLen T tidNxt) (laterRungTrLen T) (2 ^ jTreeDepth tidNxt) (2 ^ jTreeDepth tidNxt - 1)
      st (trStateUpd st tk (trChainTip base (laterRungLen T tidNxt) (by unfold laterRungLen laterRungTrLen; omega)))
      (fun t => t = tidNxt) (laterRungSchedJ tk T tidNxt base (st tk).trTip)
      (fun _ v => batch.tr.state = v (st tk).trTip)
      (fun _ v res => res.2.2.tr.state = v (base + laterRungLen T tidNxt - 1)) := by
  let b1 := base + 5
  let b2 := b1 + 1
  let b3 := b2 + 2 * T.src.rowVars
  let b4 := b3 + treePtLen tidNxt
  let b5 := b4 + 1
  let b6 := b5 + (T.src.checks + 3) / 4
  let b7 := b6 + (1 + 2 * T.src.checks)
  let b8 := b7 + (2 + 2 * T.src.checks)
  let st1 : JTrTag → TrChainState b1 := trStateUpd st tk (trChainTip base 5 (by decide))
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 tk (trChainTip b1 1 Nat.zero_lt_one)
  let st3 : JTrTag → TrChainState b3 := trStateUpd st2 tk ((trChainTip b1 (1 + 2 * T.src.rowVars) (by omega)).cast (by omega))
  let st4 : JTrTag → TrChainState b4 := trStateKeep (treePtLen tidNxt) st3
  let st5 : JTrTag → TrChainState b5 := trStateUpd st4 tk (trChainTip b4 1 Nat.zero_lt_one)
  let st6 : JTrTag → TrChainState b6 := trStateUpd st5 tk ((trChainTip b4 (1 + (T.src.checks + 3) / 4) (by omega)).cast (by omega))
  let st7 : JTrTag → TrChainState b7 := trStateUpd st6 tk (trChainTip b6 (1 + 2 * T.src.checks) (by omega))
  let st8 : JTrTag → TrChainState (base + laterRungLen T tidNxt) :=
    trStateUpd st tk (trChainTip base (laterRungLen T tidNxt) (by unfold laterRungLen laterRungTrLen; omega))
  have h1 := trAbsOpsSpecJ hL20 depS cs tk
    (laterT0Ops T data.oracle.root batch.target (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)))
    (laterT0Ops_lab64 T data.oracle.root batch.target _) batch.tr base st htip
  -- Chain the tail after `t0`
  have htip1 : (st1 tk).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 tk).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 tk).trTip = base + 4 := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip2 : (st2 tk).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 tk).trTip = b1 := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip3 : (st3 tk).hasTip = true := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have htip3_val : (st3 tk).trTip = b3 - 1 := by dsimp only [st3]; rw [trStateUpd_self]; simp only [TrChainState.cast, trChainTip]; omega
  have htip4 : (st4 tk).hasTip = true := by dsimp only [st4, trStateKeep]; exact htip3
  have htip4_val : (st4 tk).trTip = b3 - 1 := by dsimp only [st4, trStateKeep]; exact htip3_val
  have htip5 : (st5 tk).hasTip = true := by dsimp only [st5]; rw [trStateUpd_self]; rfl
  have hnoPos5 : (st5 tk).afterPosTag = false := by dsimp only [st5]; rw [trStateUpd_self]; rfl
  have htip5_val : (st5 tk).trTip = b4 := by dsimp only [st5]; rw [trStateUpd_self]; rfl
  have htip6 : (st6 tk).hasTip = true := by dsimp only [st6]; rw [trStateUpd_self]; rfl
  have htip6_val : (st6 tk).trTip = b6 - 1 := by dsimp only [st6]; rw [trStateUpd_self]; simp only [TrChainState.cast, trChainTip]; omega
  have htip7 : (st7 tk).hasTip = true := by dsimp only [st7]; rw [trStateUpd_self]; rfl
  have htip7_val : (st7 tk).trTip = b7 - 1 := by dsimp only [st7]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  -- Helper: unify `st1` with `trStateUpd st tk (trChainAfterVec base (st tk) 5)`
  have h1' : SliceSpecJ Lq depS cs
      (trAbsOpsFixedProg Lq hL20 tk batch.tr
        (laterT0Ops T data.oracle.root batch.target (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)))
        (laterT0Ops_lab64 T data.oracle.root batch.target _))
      base 5 5 0 0 st st1 (fun _ => False) (absVecSchedJ tk base (st tk).trTip)
      (fun _ v => batch.tr.state = v (st tk).trTip)
      (fun _ v t0 => t0.state = v (base + 4)) :=
    h1.congr rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = tk
        · subst htk; dsimp only [st1, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          apply TrChainState.ext <;> simp [TrChainState.cast, trChainAfterVec, trChainTip, laterT0Ops]
        · dsimp only [st1, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ t0 _ ht0 => by simp only [trChainAfterVec, trChainTip] at ht0; exact ht0.1)
  -- Build from the tail backwards!
  have hTail : ∀ t0 : Tr, SliceSpecJ Lq depS cs
      ((trChallengeFp2Keyed Lq (by omega) tk.key t0).andThen fun rEps =>
        let uTake := data.source.u.take T.src.maskWords
        let sum := maskCubeSum T.src.rowVars uTake
        let z := data.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero
        let init : RoundState := ⟨[], sum.add (rEps.1.mul batch.target), rEps.2,
          padded T.src batch.weights, padded T.src data.source.data, z⟩
        (foldRoundsFixedProg Lq hL20 tk T.src.rowVars uTake rEps.1 T.src.rowVars init).andThen fun rFold =>
        let nextSrc : SourceRows := (switchPack T.src T.nxt rFold.2 data.source.u coins).getD ⟨[], [], []⟩
        (commitTowerTreeFixedProg Lq hL20 cs tidNxt T.nxt T.nxt.maskWords nextSrc coins.salts).andThen fun odNxt =>
        let next : Committed := ⟨nextSrc, odNxt⟩
        (trAbsorbKeyed Lq hL20 tk.key rFold.2.tr (ascii "b6b-later-bind-next-before-old-positions")
            (by decide +kernel) odNxt.root.toList).andThen fun tBind =>
        (chIdxFixedProg Lq (by omega) tk T.src.checks T.src.domain tBind).andThen fun rIdx =>
        let cols := (openAt data rIdx.1).getD []
        let gens := ((List.zip rIdx.1 cols).mapM fun x =>
          (genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows x.2.col).map fun fu =>
            (x.1, fu.1, fu.2)).getD []
        let t3Ops := padAbsOps (1 + 2 * T.src.checks) (laterT3Ops rFold.2.sum gens)
        (trAbsOpsFixedProg Lq hL20 tk rIdx.2 t3Ops (padAbsOps_lab64 (laterT3Ops_lab64 rFold.2.sum gens))).andThen fun t3 =>
        (drawsFixedProg Lq hL20 tk T.src.checks t3 (ascii "b6b-later-bat-weights") (by decide +kernel)
            rFold.2.sum gens).andThen fun rDr =>
        let w := (generatorWeights nttLog T.src T.src.maskWords T.nxt rDr.2.2.1).getD []
        let outB : Batch := ⟨T.nxt.rows, T.nxt.width,
          laterWeights T.src w rFold.2.coeff rFold.2.point rDr.1 rEps.1, rDr.2.1, rDr.2.2.2, batch.allowZero⟩
        .ret ((⟨odNxt.root, ⟨sum, rFold.1⟩, cols⟩ : LaterP), (next : Committed), outB))
      b1 (laterRungLen T tidNxt - 5) (laterRungTrLen T - 5) (2 ^ jTreeDepth tidNxt) (2 ^ jTreeDepth tidNxt - 1)
      st1 (trStateCast (by unfold laterRungLen laterRungTrLen; omega) st8)
      (fun t => t = tidNxt)
      (spliceSchedJ b2 (rawPtSpecToJ tk jV2StageTag.node ∘ spliceSched b2 (fun _ => .squeeze (base + 4)) (fun _ => .absorb 0)) <|
       spliceSchedJ b3 (foldSchedJ tk b2 b1) <|
       spliceSchedJ b4 (spliceSchedJ b4 (jMerkleSched tidNxt (jV2TowerTags T.nxt.role).node b3) (fun _ => .absorb .stage 0)) <|
       spliceSchedJ b5 (fun _ => .absorb tk (b3 - 1)) <|
       spliceSchedJ b6 (spliceSchedJ b6 (rawPtSpecToJ tk jV2StageTag.node ∘ squeezeVecSched b5 b4) (fun _ => .absorb .stage 0)) <|
       spliceSchedJ b7 (absVecSchedJ tk b6 (b6 - 1)) <|
       drawsSchedJ tk b7 (b7 - 1))
      (fun _ v => t0.state = v (base + 4))
      (fun _ v res => res.2.2.tr.state = v (base + laterRungLen T tidNxt - 1)) := by
    intro t0
    have hEps := trChallengeFp2SliceSpecJ (by omega) depS cs tk t0 b1 st1 htip1 hnoPos1
    rw [htip1_val] at hEps
    refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold laterRungLen laterRungTrLen; omega) st8)
      hEps (fun rEps => ?_) (fun _ hf => False.elim hf)
      (show 1 + (laterRungLen T tidNxt - 6) = laterRungLen T tidNxt - 5 by unfold laterRungLen laterRungTrLen; omega)
      (show 1 + (laterRungTrLen T - 6) ≤ laterRungTrLen T - 5 by unfold laterRungTrLen; omega)
      (show 0 + 2 ^ jTreeDepth tidNxt ≤ 2 ^ jTreeDepth tidNxt by omega)
      (show 0 + (2 ^ jTreeDepth tidNxt - 1) ≤ 2 ^ jTreeDepth tidNxt - 1 by omega)
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
      (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
    -- Fold rounds at `b2`
    let uTake := data.source.u.take T.src.maskWords
    let sum := maskCubeSum T.src.rowVars uTake
    let z := data.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero
    let init : RoundState := ⟨[], sum.add (rEps.1.mul batch.target), rEps.2,
      padded T.src batch.weights, padded T.src data.source.data, z⟩
    have hFold0 := foldRoundsSpecJ hL20 depS cs tk T.src.rowVars uTake rEps.1 T.src.rowVars init b2 st2 htip2
    rw [htip2_val] at hFold0
    have hFold : SliceSpecJ Lq depS cs (foldRoundsFixedProg Lq hL20 tk T.src.rowVars uTake rEps.1 T.src.rowVars init)
        b2 (2 * T.src.rowVars) (2 * T.src.rowVars) 0 0 st2 st3 (fun _ => False) (foldSchedJ tk b2 b1)
        (fun _ v => rEps.2.state = v b1) (fun _ v res => res.2.tr.state = v (b3 - 1)) :=
      hFold0.congr rfl le_rfl le_rfl le_rfl
        (funext fun tk' => by
          by_cases htk : tk' = tk
          · subst htk; dsimp only [st3, st2, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
            apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, trChainTip]
            · by_cases hn : 2 * T.src.rowVars = 0 <;> simp [hn, trStateUpd_self]
            · by_cases hn : 2 * T.src.rowVars = 0
              · rw [dite_eq_left hn, trStateUpd_self]; dsimp only; omega
              · rw [dite_eq_right hn, trStateUpd_self]; dsimp only; omega
            · by_cases hn : 2 * T.src.rowVars = 0 <;> simp [hn, trStateUpd_self]
          · dsimp only [st3, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
            apply TrChainState.ext <;> simp [TrChainState.cast])
        (fun _ h => h) (fun _ _ hp => hp)
        (fun _ _ res _ hres => by
          have ht : (trChainAfterVec b2 (st2 tk) (2 * T.src.rowVars)).trTip = b3 - 1 := by
            unfold trChainAfterVec
            by_cases hn : 2 * T.src.rowVars = 0
            · rw [dite_eq_left hn, htip2_val]; omega
            · rw [dite_eq_right hn]; simp only [trChainTip]; omega
          rw [ht] at hres; exact hres)
    refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold laterRungLen laterRungTrLen; omega) st8)
      hFold (fun rFold => ?_) (fun _ hf => False.elim hf)
      (show 2 * T.src.rowVars + (treePtLen tidNxt + (laterRungTrLen T - (6 + 2 * T.src.rowVars))) = laterRungLen T tidNxt - 6 by
        unfold laterRungLen laterRungTrLen; omega)
      (show 2 * T.src.rowVars + (laterRungTrLen T - (6 + 2 * T.src.rowVars)) ≤ laterRungTrLen T - 6 by
        unfold laterRungTrLen; omega)
      (show 0 + 2 ^ jTreeDepth tidNxt ≤ 2 ^ jTreeDepth tidNxt by omega)
      (show 0 + (2 ^ jTreeDepth tidNxt - 1) ≤ 2 ^ jTreeDepth tidNxt - 1 by omega)
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
      (fun _ _ hp => hp.2.2) (fun _ _ _ _ hr => hr)
    -- Tree `tidNxt` at `b3`
    let nextSrc : SourceRows := (switchPack T.src T.nxt rFold.2 data.source.u coins).getD ⟨[], [], []⟩
    have hTree0 := commitTowerTreeSliceSpecJ hL20 depS cs tidNxt T.nxt T.nxt.maskWords nextSrc coins.salts
      b3 st3 (fun _ v => rFold.2.tr.state = v (b3 - 1))
    have hTree := hTree0.congr rfl le_rfl le_rfl le_rfl rfl (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ _ hp hr => And.intro hp hr)
    refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold laterRungLen laterRungTrLen treePtLen; omega) st8)
      hTree (fun odNxt => ?_) (fun _ _ hf => False.elim hf)
      (show (2 ^ jTreeDepth tidNxt + (2 ^ jTreeDepth tidNxt - 1)) + (laterRungTrLen T - (6 + 2 * T.src.rowVars)) =
        treePtLen tidNxt + (laterRungTrLen T - (6 + 2 * T.src.rowVars)) by unfold treePtLen; omega)
      (show 0 + (laterRungTrLen T - (6 + 2 * T.src.rowVars)) ≤ laterRungTrLen T - (6 + 2 * T.src.rowVars) by omega)
      (show 2 ^ jTreeDepth tidNxt + 0 ≤ 2 ^ jTreeDepth tidNxt by omega)
      (show (2 ^ jTreeDepth tidNxt - 1) + 0 ≤ 2 ^ jTreeDepth tidNxt - 1 by omega)
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h; exact h; exact False.elim h)
      (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
    -- Bind next root at `b4`
    have hBind := trAbsorbSliceSpecJ hL20 depS cs tk rFold.2.tr
      (ascii "b6b-later-bind-next-before-old-positions") (by decide +kernel) odNxt.root.toList b4 st4 htip4
    rw [htip4_val] at hBind
    refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold laterRungLen laterRungTrLen treePtLen; omega) st8)
      hBind (fun tBind => ?_) (fun _ hf => False.elim hf)
      (show 1 + ((T.src.checks + 3) / 4 + (1 + 2 * T.src.checks) + (2 + 2 * T.src.checks)) =
        laterRungTrLen T - (6 + 2 * T.src.rowVars) by unfold laterRungTrLen; omega)
      (show 1 + ((T.src.checks + 3) / 4 + (1 + 2 * T.src.checks) + (2 + 2 * T.src.checks)) ≤
        laterRungTrLen T - (6 + 2 * T.src.rowVars) by unfold laterRungTrLen; omega)
      (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h <;> exact h)
      (fun _ _ hp => hp.1) (fun _ _ _ _ hr => hr)
    -- `chIdx` at `b5`
    have hIdx0 := chIdxFixedSliceSpecJ (by omega) depS cs tk T.src.checks T.src.domain tBind b5 st5 htip5 hnoPos5
    rw [htip5_val] at hIdx0
    have hIdx : SliceSpecJ Lq depS cs (chIdxFixedProg Lq (by omega) tk T.src.checks T.src.domain tBind)
        b5 ((T.src.checks + 3) / 4) ((T.src.checks + 3) / 4) 0 0 st5 st6 (fun _ => False)
        (spliceSchedJ b6 (rawPtSpecToJ tk jV2StageTag.node ∘ squeezeVecSched b5 b4) (fun _ => .absorb .stage 0))
        (fun _ v => tBind.state = v b4) (fun _ v r => r.2.state = v (b6 - 1)) :=
      hIdx0.congr rfl le_rfl le_rfl le_rfl
        (funext fun tk' => by
          by_cases htk : tk' = tk
          · subst htk; dsimp only [st6, st5, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
            apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, trChainTip]
            · by_cases hn : (T.src.checks + 3) / 4 = 0 <;> simp [hn, trStateUpd_self]
            · by_cases hn : (T.src.checks + 3) / 4 = 0
              · rw [dite_eq_left hn, trStateUpd_self]; dsimp only; omega
              · rw [dite_eq_right hn, trStateUpd_self]; dsimp only; omega
            · by_cases hn : (T.src.checks + 3) / 4 = 0 <;> simp [hn, trStateUpd_self]
          · dsimp only [st6, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
            apply TrChainState.ext <;> simp [TrChainState.cast])
        (fun _ h => h) (fun _ _ hp => hp)
        (fun _ _ r _ hr => by
          have ht : (trChainAfterVec b5 (st5 tk) ((T.src.checks + 3) / 4)).trTip = b6 - 1 := by
            unfold trChainAfterVec
            by_cases hn : (T.src.checks + 3) / 4 = 0
            · rw [dite_eq_left hn, htip5_val]; omega
            · rw [dite_eq_right hn]; simp only [trChainTip]; omega
          rw [ht] at hr; exact hr.2)
    refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold laterRungLen laterRungTrLen treePtLen; omega) st8)
      hIdx (fun rIdx => ?_) (fun _ hf => False.elim hf)
      (show (T.src.checks + 3) / 4 + ((1 + 2 * T.src.checks) + (2 + 2 * T.src.checks)) =
        (T.src.checks + 3) / 4 + (1 + 2 * T.src.checks) + (2 + 2 * T.src.checks) by omega)
      (show (T.src.checks + 3) / 4 + ((1 + 2 * T.src.checks) + (2 + 2 * T.src.checks)) ≤
        (T.src.checks + 3) / 4 + (1 + 2 * T.src.checks) + (2 + 2 * T.src.checks) by omega)
      (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h <;> exact h)
      (fun _ _ hp => hp.2.1) (fun _ _ _ _ hr => hr)
    -- `laterT3` at `b6`
    let cols := (openAt data rIdx.1).getD []
    let gens := ((List.zip rIdx.1 cols).mapM fun x =>
      (genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows x.2.col).map fun fu =>
        (x.1, fu.1, fu.2)).getD []
    let t3Ops := padAbsOps (1 + 2 * T.src.checks) (laterT3Ops rFold.2.sum gens)
    have ht3Len : t3Ops.length = 1 + 2 * T.src.checks := padAbsOps_length _ _
    have hT30 := trAbsOpsSpecJ hL20 depS cs tk t3Ops (padAbsOps_lab64 (laterT3Ops_lab64 rFold.2.sum gens))
      rIdx.2 b6 st6 htip6
    rw [htip6_val] at hT30
    have hT3 : SliceSpecJ Lq depS cs
        (trAbsOpsFixedProg Lq hL20 tk rIdx.2 t3Ops (padAbsOps_lab64 (laterT3Ops_lab64 rFold.2.sum gens)))
        b6 (1 + 2 * T.src.checks) (1 + 2 * T.src.checks) 0 0 st6 st7 (fun _ => False)
        (absVecSchedJ tk b6 (b6 - 1))
        (fun _ v => rIdx.2.state = v (b6 - 1)) (fun _ v t3 => t3.state = v (b7 - 1)) :=
      hT30.congr ht3Len (by rw [ht3Len]) le_rfl le_rfl
        (funext fun tk' => by
          by_cases htk : tk' = tk
          · subst htk; dsimp only [st7, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
            apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, trChainTip]
            · simp [ht3Len]
            · simp [ht3Len]
            · simp [ht3Len]
          · dsimp only [st7, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
            apply TrChainState.ext <;> simp [TrChainState.cast])
        (fun _ h => h) (fun _ _ hp => hp)
        (fun _ _ t3 _ ht3 => by
          have ht : (trChainAfterVec b6 (st6 tk) t3Ops.length).trTip = b7 - 1 := by
            simp only [trChainAfterVec, ht3Len, show 1 + 2 * T.src.checks ≠ 0 by omega, ↓reduceDIte, trChainTip]; omega
          rw [ht] at ht3; exact ht3.1)
    refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold laterRungLen laterRungTrLen treePtLen; omega) st8)
      hT3 (fun t3 => ?_) (fun _ hf => False.elim hf)
      (show (1 + 2 * T.src.checks) + (2 + 2 * T.src.checks) = (1 + 2 * T.src.checks) + (2 + 2 * T.src.checks) by omega)
      (show (1 + 2 * T.src.checks) + (2 + 2 * T.src.checks) ≤ (1 + 2 * T.src.checks) + (2 + 2 * T.src.checks) by omega)
      (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h <;> exact h)
      (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
    -- `draws` + `.ret` at `b7`
    have hDr := drawsSpecJ hL20 depS cs tk T.src.checks t3 (ascii "b6b-later-bat-weights") (by decide +kernel)
      rFold.2.sum gens b7 st7 htip7
    rw [htip7_val] at hDr
    refine sliceSpecJ_congrSched (hDr.seq (fun rDr =>
      retSliceSpecJ
        (let w := (generatorWeights nttLog T.src T.src.maskWords T.nxt rDr.2.2.1).getD []
         let outB : Batch := ⟨T.nxt.rows, T.nxt.width,
           laterWeights T.src w rFold.2.coeff rFold.2.point rDr.1 rEps.1, rDr.2.1, rDr.2.2.2, batch.allowZero⟩
         ((⟨odNxt.root, ⟨sum, rFold.1⟩, cols⟩ : LaterP), (⟨nextSrc, odNxt⟩ : Committed), outB))
        b8 (trStateUpd st7 tk (trChainTip b7 (2 + 2 * T.src.checks) (by omega)))
        (fun _ v => rDr.2.2.2.state = v (b7 + 1 + 2 * T.src.checks))
        (fun _ v res => res.2.2.tr.state = v (base + laterRungLen T tidNxt - 1))
        (fun _ _ hr => by
          have hEq : b7 + 1 + 2 * T.src.checks = base + laterRungLen T tidNxt - 1 := by
            have := @Nat.one_le_two_pow (jTreeDepth tidNxt)
            simp only [b7, b6, b5, b4, b3, b2, b1, laterRungLen, laterRungTrLen, treePtLen]; omega
          rw [← hEq]; exact hr))
      (fun _ hf => False.elim hf) (Nat.add_zero _) (by omega) le_rfl le_rfl
      (fun tk' => by
        by_cases htk : tk' = tk
        · subst htk; dsimp only [st8, trStateKeep, trStateCast, TrChainState.cast]
          rw [trStateUpd_self, trStateUpd_self]
          refine ⟨rfl, ?_, rfl⟩
          have := @Nat.one_le_two_pow (jTreeDepth tidNxt)
          simp only [trChainTip, b7, b6, b5, b4, b3, b2, b1, laterRungLen, laterRungTrLen, treePtLen]; omega
        · simp only [trStateUpd_ne _ htk, st8, st7, st6, st5, st4, st3, st2, st1,
            trStateKeep, trStateCast, TrChainState.cast]
          exact ⟨trivial, trivial, trivial⟩)
      (fun _ h => by rcases h with h | h <;> exact h)
      (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
      (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])
  -- Glue `h1'` and `hTail`!
  exact h1'.seq hTail (fun _ hf => False.elim hf)
    (by unfold laterRungLen laterRungTrLen; omega) (by unfold laterRungTrLen; omega) (by omega) (by omega)
    (fun tk' => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)

/-! ### BASE Line (`baseLineFixedProg`) -/

/-- The 4 header absorbs of `proveBaseLineR` / `verifyBaseR`. -/
def baseHeadOps (s : Shp) (dataRoot maskRoot : Dig) (target maskTarget : Fp2) : List (List UInt8 × List UInt8) :=
  [(ascii "b6b-base-geometry", s.bytes),
   (ascii "b6b-base-data-root", dataRoot.toList),
   (ascii "b6b-base-independent-mask-root", maskRoot.toList),
   (ascii "b6b-base-targets", [target, maskTarget].flatMap Fp2.toBytes)]

theorem baseHeadOps_lab64 (s : Shp) (dataRoot maskRoot : Dig) (target maskTarget : Fp2) :
    ∀ p ∈ baseHeadOps s dataRoot maskRoot target maskTarget, p.1.length ≤ 64 := by
  intro p hp
  simp only [baseHeadOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> (dsimp only; decide +kernel)

theorem baseHeadOps_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (s : Shp) (dataRoot maskRoot : Dig) (target maskTarget : Fp2) :
    ∀ p ∈ baseHeadOps s dataRoot maskRoot target maskTarget, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [baseHeadOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · have : (ascii "b6b-base-geometry").length = 17 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "b6b-base-data-root").length = 18 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-base-independent-mask-root").length = 30 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-base-targets").length = 16 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega

/-- The 2 response absorbs of `proveBaseLineR` / `verifyBaseR`. -/
def baseRespOps (msg pads : List Fp2) : List (List UInt8 × List UInt8) :=
  [(ascii "b6b-base-masked-message", msg.flatMap Fp2.toBytes),
   (ascii "b6b-base-masked-pads", pads.flatMap Fp2.toBytes)]

theorem baseRespOps_lab64 (msg pads : List Fp2) :
    ∀ p ∈ baseRespOps msg pads, p.1.length ≤ 64 := by
  intro p hp
  simp only [baseRespOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> (dsimp only; decide +kernel)

theorem baseRespOps_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (msg pads : List Fp2)
    (hm : msg.length ≤ 4096) (hp0 : pads.length ≤ 4096) :
    ∀ p ∈ baseRespOps msg pads, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [baseRespOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have : (ascii "b6b-base-masked-message").length = 23 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; omega
  · have : (ascii "b6b-base-masked-pads").length = 20 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; omega

def baseLineTrLen (s : Shp) : ℕ := 7 + (s.checks + 3) / 4
def baseLineIdxOff (tidMask : JTreeId) : ℕ := treePtLen tidMask + 7
def baseLineLen (s : Shp) (tidMask : JTreeId) : ℕ := treePtLen tidMask + baseLineTrLen s

/-- Fixed-schedule `proveBaseLineR lrV2`: commits `tidMask`, emits `7 + (s.checks + 3) / 4` transcript queries
on `tk`, and returns `(proof, endTr)` with zero verify queries! -/
def baseLineFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (s : Shp) (tidMask : JTreeId)
    (data : Committed) (batch : Batch) (coins : BaseCoins) :
    PProg (QB Lq) Dig (BaseP × Tr) :=
  let maskSrc : SourceRows := ⟨coins.message, coins.pads, []⟩
  (commitTowerTreeFixedProg Lq hL20 cs tidMask (s.withRole .baseMask) (s.withRole .baseMask).maskWords
      maskSrc coins.salts).andThen fun odMask =>
  let maskedTarget := dot batch.weights coins.message
  (trAbsOpsFixedProg Lq hL20 tk batch.tr (baseHeadOps s data.oracle.root odMask.root batch.target maskedTarget)
      (baseHeadOps_lab64 s data.oracle.root odMask.root batch.target maskedTarget)).andThen fun t0 =>
  (trChallengeFp2Keyed Lq (by omega) tk.key t0).andThen fun rLam =>
  let resp : List Fp2 → List Fp2 → List Fp2 := fun x m => List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) x m
  let msg := resp data.source.data coins.message
  let pads := resp data.source.pads coins.pads
  (trAbsOpsFixedProg Lq hL20 tk rLam.2 (baseRespOps msg pads) (baseRespOps_lab64 msg pads)).andThen fun t1 =>
  (chIdxFixedProg Lq (by omega) tk s.checks s.domain t1).andThen fun rIdx =>
  let cols := (rIdx.1.mapM fun position => do
    let d ← ProverCommit.opening data.oracle position
    let m ← ProverCommit.opening odMask position
    some (⟨position, d, m⟩ : BaseCol)).getD []
  .ret (⟨odMask.root, maskedTarget, msg, pads, cols⟩, rIdx.2)

theorem baseLineFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (s : Shp) (tidMask : JTreeId)
    (hMaskD : s.codeLog = jTreeDepth tidMask) (hMaskL : 8 * (s.withRole .baseMask).lanes ≤ Lq - 32)
    (hPow : isPow2 s.domain = true) (hW : s.width ≤ 4096) (hP : s.pads ≤ 4096)
    (data : Committed) (batch : Batch) (coins : BaseCoins)
    (htKey : batch.tr.key = tk.key) (hAZ : batch.allowZero = true)
    (hsalt : ∀ j : Fin (2 ^ jTreeDepth tidMask), coins.salts j.val = jLeafSalt cs ⟨tidMask, j⟩)
    (G : QB Lq → Dig) (proof : BaseP) (endTr : Tr)
    (hok : proveBaseLineR lrV2 (liftH G) jV2TowerTags s data batch coins = some (proof, endTr)) :
    (baseLineFixedProg Lq hL20 cs tk s tidMask data batch coins).run G = (proof, endTr) := by
  unfold proveBaseLineR at hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hok
  obtain ⟨_, hgd1, _, _, mask, hmask, ⟨lam, tLam⟩, hdrawLam, ⟨pos, tIdx⟩, hch, cols, hcols, endTr', hver, hres⟩ := hok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres)
  have hdl : data.source.data.length = s.width ∧ data.source.pads.length = s.pads := by
    unfold guard at hgd1
    split at hgd1
    · rename_i h; exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · cases hgd1
  unfold commitSourceR commitRowsR at hmask
  simp only [Option.map_eq_some_iff] at hmask
  obtain ⟨odMask, hcomMask, rfl⟩ := hmask
  have hdrawLam' : ((baseHeadOps s data.oracle.root odMask.root batch.target (dot batch.weights coins.message)).foldl
      (fun t x => t.absorb (liftH G) x.1 x.2) batch.tr).challengeFp2 (liftH G) = (lam, tLam) := by
    unfold drawField at hdrawLam
    rw [hAZ] at hdrawLam
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdrawLam
    exact hdrawLam
  -- Unpack `verifyBaseR` to recover `endTr' = tIdx`
  have hendEq : endTr' = tIdx := by
    unfold verifyBaseR at hver
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hver
    obtain ⟨_, _, _, _, ⟨lamV, tLamV⟩, hdv, _, _, _, _, ⟨posV, tIdxV⟩, hchV, _, _, _, _, _, _, rfl⟩ := hver
    have hlv : (lamV, tLamV) = (lam, tLam) := by
      unfold drawField at hdv
      rw [hAZ] at hdv
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdv
      exact hdv.symm.trans hdrawLam'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlv
    exact (Prod.mk.inj (Option.some.inj (hchV.symm.trans hch))).2
  subst endTr'
  -- Evaluate `baseLineFixedProg`
  unfold baseLineFixedProg
  rw [PProg.run_andThen, commitTowerTreeFixedProg_run Lq hL20 cs tidMask (s.withRole .baseMask) hMaskD hMaskL
    (s.withRole .baseMask).maskWords ⟨coins.message, coins.pads, []⟩ coins.salts hsalt G odMask hcomMask]
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 tk G batch.tr _ _ htKey
    (baseHeadOps_fit hL20 s data.oracle.root odMask.root batch.target _)]
  have ht0Key : ((baseHeadOps s data.oracle.root odMask.root batch.target (dot batch.weights coins.message)).foldl
      (fun t x => t.absorb (liftH G) x.1 x.2) batch.tr).key = tk.key := by
    rw [foldl_absorb_key]; exact htKey
  rw [PProg.run_andThen, trChallengeFp2Keyed_run Lq (by omega) tk.key _ ht0Key G, hdrawLam']
  have htLamKey : tLam.key = tk.key := by
    have h2 := congrArg Prod.snd hdrawLam'
    dsimp only at h2
    rw [← h2, challengeFp2_key]; exact ht0Key
  have hml : (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.data coins.message).length ≤ 4096 := by
    rw [List.length_zipWith]; omega
  have hpl : (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.pads coins.pads).length ≤ 4096 := by
    rw [List.length_zipWith]; omega
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 tk G tLam _ _ htLamKey (baseRespOps_fit hL20 _ _ hml hpl)]
  have ht1Key : ((baseRespOps
      (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.data coins.message)
      (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.pads coins.pads)).foldl
      (fun t x => t.absorb (liftH G) x.1 x.2) tLam).key = tk.key := by
    rw [foldl_absorb_key]; exact htLamKey
  have hchRun : (chIdxFixedProg Lq (by omega) tk s.checks s.domain
      ((baseRespOps _ _).foldl (fun t x => t.absorb (liftH G) x.1 x.2) tLam)).run G = (pos, tIdx) :=
    Option.some.inj ((chIdxFixedProg_run Lq (by omega) tk s.checks s.domain _ ht1Key hPow G).trans hch)
  rw [PProg.run_andThen, hchRun]
  dsimp only [PProg.run]
  dsimp only at hcols
  simp only [Option.bind_eq_bind] at hcols ⊢
  rw [hcols]; rfl

/-- Explicit schedule of `baseLineFixedProg`. -/
def baseLineSchedJ (tk : JTrTag) (s : Shp) (tidMask : JTreeId) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + treePtLen tidMask
  let b2 := b1 + 4
  let b3 := b2 + 1
  let b4 := b3 + 2
  let b5 := b4 + (s.checks + 3) / 4
  spliceSchedJ b1 (spliceSchedJ b1 (jMerkleSched tidMask (jV2TowerTags .baseMask).node base) (fun _ => .absorb .stage 0)) <|
  spliceSchedJ b2 (absVecSchedJ tk b1 tip) <|
  spliceSchedJ b3 (rawPtSpecToJ tk jV2StageTag.node ∘ spliceSched b3 (fun _ => .squeeze (b1 + 3)) (fun _ => .absorb 0)) <|
  spliceSchedJ b4 (absVecSchedJ tk b3 b2) <|
  spliceSchedJ b5 (rawPtSpecToJ tk jV2StageTag.node ∘ squeezeVecSched b4 (b3 + 1)) (fun _ => .absorb .stage 0)

theorem baseLineSchedJ_tree (tk : JTrTag) (s : Shp) (tidMask : JTreeId) (base tip j : ℕ)
    (_hlo : base ≤ j) (hhi : j < base + treePtLen tidMask) :
    baseLineSchedJ tk s tidMask base tip j = jMerkleSched tidMask (jV2TowerTags .baseMask).node base j := by
  unfold baseLineSchedJ spliceSchedJ
  rw [ite_eq_left hhi, ite_eq_left hhi]

theorem baseLineSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (s : Shp) (tidMask : JTreeId)
    (data : Committed) (batch : Batch) (coins : BaseCoins) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) :
    SliceSpecJ Lq depS cs (baseLineFixedProg Lq hL20 cs tk s tidMask data batch coins)
      base (baseLineLen s tidMask) (baseLineTrLen s) (2 ^ jTreeDepth tidMask) (2 ^ jTreeDepth tidMask - 1)
      st (trStateUpd st tk (trChainTip base (baseLineLen s tidMask) (by unfold baseLineLen baseLineTrLen; omega)))
      (fun t => t = tidMask) (baseLineSchedJ tk s tidMask base (st tk).trTip)
      (fun _ v => batch.tr.state = v (st tk).trTip)
      (fun _ v res => res.2.state = v (base + baseLineLen s tidMask - 1)) := by
  let b1 := base + treePtLen tidMask
  let b2 := b1 + 4
  let b3 := b2 + 1
  let b4 := b3 + 2
  let b5 := b4 + (s.checks + 3) / 4
  let st1 : JTrTag → TrChainState b1 := trStateKeep (treePtLen tidMask) st
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 tk (trChainTip b1 4 (by decide))
  let st3 : JTrTag → TrChainState b3 := trStateUpd st2 tk (trChainTip b2 1 Nat.zero_lt_one)
  let st4 : JTrTag → TrChainState b4 := trStateUpd st3 tk (trChainTip b3 2 (by decide))
  let stOut : JTrTag → TrChainState (base + baseLineLen s tidMask) :=
    trStateUpd st tk (trChainTip base (baseLineLen s tidMask) (by unfold baseLineLen baseLineTrLen; omega))
  have htip1 : (st1 tk).hasTip = true := htip
  have htip1_val : (st1 tk).trTip = (st tk).trTip := rfl
  have htip2 : (st2 tk).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have hnoPos2 : (st2 tk).afterPosTag = false := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 tk).trTip = b1 + 3 := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip3 : (st3 tk).hasTip = true := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have htip3_val : (st3 tk).trTip = b2 := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have htip4 : (st4 tk).hasTip = true := by dsimp only [st4]; rw [trStateUpd_self]; rfl
  have hnoPos4 : (st4 tk).afterPosTag = false := by dsimp only [st4]; rw [trStateUpd_self]; rfl
  have htip4_val : (st4 tk).trTip = b3 + 1 := by dsimp only [st4]; rw [trStateUpd_self]; rfl
  have hTree0 := commitTowerTreeSliceSpecJ hL20 depS cs tidMask (s.withRole .baseMask) (s.withRole .baseMask).maskWords
    ⟨coins.message, coins.pads, []⟩ coins.salts base st (fun _ v => batch.tr.state = v (st tk).trTip)
  have hTree := hTree0.congr rfl le_rfl le_rfl le_rfl rfl (fun _ h => h) (fun _ _ hp => hp)
    (fun _ _ _ hp hr => And.intro hp hr)
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold baseLineLen treePtLen; omega) stOut)
    hTree (fun odMask => ?_) (fun _ _ hf => False.elim hf)
    (show (2 ^ jTreeDepth tidMask + (2 ^ jTreeDepth tidMask - 1)) + baseLineTrLen s = baseLineLen s tidMask by
      unfold baseLineLen treePtLen; omega)
    (show 0 + baseLineTrLen s ≤ baseLineTrLen s by omega)
    (show 2 ^ jTreeDepth tidMask + 0 ≤ 2 ^ jTreeDepth tidMask by omega)
    (show (2 ^ jTreeDepth tidMask - 1) + 0 ≤ 2 ^ jTreeDepth tidMask - 1 by omega)
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h; exact h; exact False.elim h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have hHead0 := trAbsOpsSpecJ hL20 depS cs tk
    (baseHeadOps s data.oracle.root odMask.root batch.target (dot batch.weights coins.message))
    (baseHeadOps_lab64 s data.oracle.root odMask.root batch.target _) batch.tr b1 st1 htip1
  have hHead : SliceSpecJ Lq depS cs
      (trAbsOpsFixedProg Lq hL20 tk batch.tr
        (baseHeadOps s data.oracle.root odMask.root batch.target (dot batch.weights coins.message))
        (baseHeadOps_lab64 s data.oracle.root odMask.root batch.target _))
      b1 4 4 0 0 st1 st2 (fun _ => False) (absVecSchedJ tk b1 (st tk).trTip)
      (fun _ v => batch.tr.state = v (st tk).trTip) (fun _ v t0 => t0.state = v (b1 + 3)) :=
    hHead0.congr rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = tk
        · subst htk; dsimp only [st2, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          apply TrChainState.ext <;> simp [TrChainState.cast, trChainAfterVec, trChainTip, baseHeadOps]
        · dsimp only [st2, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ t0 _ ht0 => by simp only [trChainAfterVec, trChainTip] at ht0; exact ht0.1)
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold baseLineLen baseLineTrLen; omega) stOut)
    hHead (fun t0 => ?_) (fun _ hf => False.elim hf)
    (show 4 + (3 + (s.checks + 3) / 4) = baseLineTrLen s by unfold baseLineTrLen; omega)
    (show 4 + (3 + (s.checks + 3) / 4) ≤ baseLineTrLen s by unfold baseLineTrLen; omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => hp.1) (fun _ _ _ _ hr => hr)
  have hLam := trChallengeFp2SliceSpecJ (by omega) depS cs tk t0 b2 st2 htip2 hnoPos2
  rw [htip2_val] at hLam
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold baseLineLen baseLineTrLen; omega) stOut)
    hLam (fun rLam => ?_) (fun _ hf => False.elim hf)
    (show 1 + (2 + (s.checks + 3) / 4) = 3 + (s.checks + 3) / 4 by omega)
    (show 1 + (2 + (s.checks + 3) / 4) ≤ 3 + (s.checks + 3) / 4 by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  let resp : List Fp2 → List Fp2 → List Fp2 := fun x m => List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) x m
  have hResp0 := trAbsOpsSpecJ hL20 depS cs tk
    (baseRespOps (resp data.source.data coins.message) (resp data.source.pads coins.pads))
    (baseRespOps_lab64 _ _) rLam.2 b3 st3 htip3
  rw [htip3_val] at hResp0
  have hResp : SliceSpecJ Lq depS cs
      (trAbsOpsFixedProg Lq hL20 tk rLam.2
        (baseRespOps (resp data.source.data coins.message) (resp data.source.pads coins.pads))
        (baseRespOps_lab64 _ _))
      b3 2 2 0 0 st3 st4 (fun _ => False) (absVecSchedJ tk b3 b2)
      (fun _ v => rLam.2.state = v b2) (fun _ v t1 => t1.state = v (b3 + 1)) :=
    hResp0.congr rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = tk
        · subst htk; dsimp only [st4, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          apply TrChainState.ext <;> simp [TrChainState.cast, trChainAfterVec, trChainTip, baseRespOps]
        · dsimp only [st4, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ t1 _ ht1 => by simp only [trChainAfterVec, trChainTip] at ht1; exact ht1.1)
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold baseLineLen baseLineTrLen; omega) stOut)
    hResp (fun t1 => ?_) (fun _ hf => False.elim hf)
    (show 2 + (s.checks + 3) / 4 = 2 + (s.checks + 3) / 4 by omega)
    (show 2 + (s.checks + 3) / 4 ≤ 2 + (s.checks + 3) / 4 by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => hp.2.2) (fun _ _ _ _ hr => hr)
  have hIdx := chIdxFixedSliceSpecJ (by omega) depS cs tk s.checks s.domain t1 b4 st4 htip4 hnoPos4
  rw [htip4_val] at hIdx
  refine sliceSpecJ_congrSched (hIdx.seq (fun rIdx =>
    retSliceSpecJ
      (let cols := (rIdx.1.mapM fun position => do
         let d ← ProverCommit.opening data.oracle position
         let m ← ProverCommit.opening odMask position
         some (⟨position, d, m⟩ : BaseCol)).getD []
       ((⟨odMask.root, dot batch.weights coins.message, resp data.source.data coins.message,
         resp data.source.pads coins.pads, cols⟩ : BaseP), rIdx.2))
      b5 (trStateUpd st4 tk (trChainAfterVec b4 (st4 tk) ((s.checks + 3) / 4)))
      (fun _ v => rIdx.1 = decodeChIdx s.domain s.checks ((List.range ((s.checks + 3) / 4)).map (fun k => v (b4 + k)))
        ∧ rIdx.2.state = v (trChainAfterVec b4 (st4 tk) ((s.checks + 3) / 4)).trTip)
      (fun _ v res => res.2.state = v (base + baseLineLen s tidMask - 1))
      (fun _ _ hr => by
        have ht : (trChainAfterVec b4 (st4 tk) ((s.checks + 3) / 4)).trTip = base + baseLineLen s tidMask - 1 := by
          unfold trChainAfterVec baseLineLen baseLineTrLen
          by_cases hn : (s.checks + 3) / 4 = 0
          · rw [dite_eq_left hn, htip4_val]; omega
          · rw [dite_eq_right hn]; simp only [trChainTip]; omega
        rw [ht] at hr; exact hr.2))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = tk
      · subst htk; dsimp only [stOut, trStateKeep, trStateCast, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        refine ⟨?_, ?_, ?_⟩
        · unfold trChainAfterVec; by_cases hn : (s.checks + 3) / 4 = 0 <;> simp [hn, htip4, trChainTip]
        · unfold trChainAfterVec
          by_cases hn : (s.checks + 3) / 4 = 0
          · rw [dite_eq_left hn, htip4_val]; simp only [trChainTip, b3, b2, b1, baseLineLen, baseLineTrLen]; omega
          · rw [dite_eq_right hn]; simp only [trChainTip, b4, b3, b2, b1, baseLineLen, baseLineTrLen]; omega
        · unfold trChainAfterVec
          by_cases hn : (s.checks + 3) / 4 = 0 <;> simp [hn, st4, trStateUpd_self, trChainTip]
      · simp only [trStateUpd_ne _ htk, stOut, st4, st3, st2, st1, trStateKeep, trStateCast, TrChainState.cast]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

/-! ### Suffix (`suffixFixedProg`: W2 → W3, W3 → W4, BASE) -/

def suffixTrLen (G : LaterGeo) : ℕ :=
  laterRungTrLen ⟨G.w2, G.w3⟩ + laterRungTrLen ⟨G.w3, G.w4⟩ + baseLineTrLen G.w4
def suffixLeafLen (tidW3 tidW4 tidMask : JTreeId) : ℕ :=
  2 ^ jTreeDepth tidW3 + 2 ^ jTreeDepth tidW4 + 2 ^ jTreeDepth tidMask
def suffixNodeLen (tidW3 tidW4 tidMask : JTreeId) : ℕ :=
  (2 ^ jTreeDepth tidW3 - 1) + (2 ^ jTreeDepth tidW4 - 1) + (2 ^ jTreeDepth tidMask - 1)
def suffixLen (G : LaterGeo) (tidW3 tidW4 tidMask : JTreeId) : ℕ :=
  laterRungLen ⟨G.w2, G.w3⟩ tidW3 + laterRungLen ⟨G.w3, G.w4⟩ tidW4 + baseLineLen G.w4 tidMask

def suffixFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (G : LaterGeo) (tidW3 tidW4 tidMask : JTreeId)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) :
    PProg (QB Lq) Dig (LaterTail × Tr) :=
  (laterRungFixedProg Lq hL20 cs tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2 b2 coins.secondSwitch).andThen fun r2 =>
  (laterRungFixedProg Lq hL20 cs tk nttLog ⟨G.w3, G.w4⟩ tidW4 r2.2.1 r2.2.2 coins.thirdSwitch).andThen fun r3 =>
  (baseLineFixedProg Lq hL20 cs tk G.w4 tidMask r3.2.1 r3.2.2 coins.base).andThen fun r4 =>
  .ret (⟨r2.1, r3.1, r4.1⟩, r4.2)

private theorem drawField_key (H : HIn → Dig) (t : Tr) (az : Bool) (x : Fp2) (t' : Tr)
    (h : drawField H t az = some (x, t')) : t'.key = t.key := by
  unfold drawField at h
  dsimp only at h
  split at h
  · cases h
  · have heq := Prod.mk.inj (Option.some.inj h)
    rw [← heq.2]; rfl

private theorem drawStep_foldl_key (H : HIn → Dig) (az : Bool) :
    ∀ (gs : List (ℕ × Fp2 × Fp2)) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t : Tr)
      (tg' : Fp2) (ps' : List (ℕ × Fp2 × Fp2)) (t' : Tr),
      gs.foldl (drawStep H az) (some (tg, ps, t)) = some (tg', ps', t') → t'.key = t.key
  | [], _, _, _, _, _, _, h => by
    have h1 := Prod.mk.inj (Option.some.inj h)
    have h2 := Prod.mk.inj h1.2
    rw [← h2.2]
  | _ :: rest, tg, ps, t, tg', ps', t', h => by
    simp only [List.foldl_cons, drawStep] at h
    have hnone : ∀ l : List (ℕ × Fp2 × Fp2), l.foldl (drawStep H az) none = none := by
      intro l; induction l with | nil => rfl | cons _ r ihr => exact ihr
    cases h1 : drawField H t az with
    | none => rw [h1] at h; dsimp only at h; rw [hnone] at h; cases h
    | some r1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : drawField H r1.2 az with
      | none => rw [h2] at h; dsimp only at h; rw [hnone] at h; cases h
      | some r2 =>
        rw [h2] at h; dsimp only at h
        exact (drawStep_foldl_key H az rest _ _ _ _ _ _ h).trans
          ((drawField_key H r1.2 az r2.1 r2.2 h2).trans (drawField_key H t az r1.1 r1.2 h1))

private theorem idxLoop_key (H : HIn → Dig) (bound : ℕ) :
    ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ), (idxLoop H bound fuel t rem acc).2.key = t.key
  | 0, _, _, _ => rfl
  | fuel + 1, t, rem, acc => by
    unfold idxLoop
    split_ifs
    · rfl
    · rfl
    · exact idxLoop_key H bound fuel (t.squeeze H).2 _ _

private theorem proveLaterR_key_az (H : HIn → Dig) (nttLog : ℕ) (T : Trans) (data : Committed)
    (bIn : Batch) (coins : SwitchCoins) (p : LaterP) (nxt : Committed) (bOut : Batch)
    (h : proveLaterR lrV2 H jV2TowerTags nttLog T data bIn coins = some (p, nxt, bOut)) :
    bOut.tr.key = bIn.tr.key ∧ bOut.allowZero = bIn.allowZero := by
  unfold proveLaterR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bOut', hrep, heq⟩ := h
  obtain ⟨_, h2'⟩ := Prod.mk.inj (Option.some.inj heq)
  obtain ⟨_, hbEq⟩ := Prod.mk.inj h2'
  subst hbEq
  unfold replayR at hrep
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrep
  obtain ⟨_, _, _, _, _, _, ⟨_, t0⟩, hd0, _, _, ⟨_, ptgt1, t1, _⟩, hf, ⟨_, t2⟩, hch, _, _, gens, _,
    ⟨_, _, _, t3⟩, hdr, _, _, rfl⟩ := hrep
  refine ⟨?_, rfl⟩
  have hkey_dr : t3.key = (laterT3 H t2 ptgt1 gens).key := by
    unfold draws at hdr
    cases hda : drawField H
        ((laterT3 H t2 ptgt1 gens).absorb H (ascii "b6b-later-bat-weights") (ascii "scalar,ordered-source-and-u"))
        bIn.allowZero with
    | none => rw [hda] at hdr; cases hdr
    | some ra =>
      rw [hda] at hdr
      simp only [Option.map_eq_some_iff] at hdr
      obtain ⟨⟨tg', ps', tb⟩, hfb, heq'⟩ := hdr
      have htbEq : tb = t3 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq').2).2).2
      subst htbEq
      have hda' := drawField_key H _ bIn.allowZero ra.1 ra.2 hda
      exact (drawStep_foldl_key H bIn.allowZero _ _ _ _ _ _ _ hfb).trans hda'
  have hkey_t3 : (laterT3 H t2 ptgt1 gens).key = t2.key := by
    rw [← laterT3Ops_foldl_eq]; exact foldl_absorb_key H _ _
  have hkey_ch : t2.key = t1.key := by
    unfold Tr.challengeIndices at hch; split at hch
    · have heq' := Prod.mk.inj (Option.some.inj hch)
      rw [← heq'.2]
      exact idxLoop_key H _ _ _ _ _
    · cases hch
  have hkey_f : t1.key = t0.key := foldRounds_key H _ _ _ _ _ _ _ _ _ hf
  have hkey_d0 : t0.key = bIn.tr.key := by
    have h0 := drawField_key H _ _ _ t0 hd0
    rw [← laterT0Ops_foldl_eq, foldl_absorb_key] at h0
    exact h0
  exact hkey_dr.trans (hkey_t3.trans (hkey_ch.trans (hkey_f.trans hkey_d0)))

theorem suffixFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (G : LaterGeo) (tidW3 tidW4 tidMask : JTreeId)
    (hD3 : G.w3.codeLog = jTreeDepth tidW3) (hL3 : 8 * G.w3.lanes ≤ Lq - 32) (hP2 : isPow2 G.w2.domain = true)
    (hD4 : G.w4.codeLog = jTreeDepth tidW4) (hL4 : 8 * G.w4.lanes ≤ Lq - 32) (hP3 : isPow2 G.w3.domain = true)
    (hDM : G.w4.codeLog = jTreeDepth tidMask) (hLM : 8 * (G.w4.withRole .baseMask).lanes ≤ Lq - 32)
    (hP4 : isPow2 G.w4.domain = true) (hW4 : G.w4.width ≤ 4096) (hPd4 : G.w4.pads ≤ 4096)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (htKey : b2.tr.key = tk.key) (hAZ : b2.allowZero = true)
    (hs3 : ∀ j : Fin (2 ^ jTreeDepth tidW3), coins.secondSwitch.salts j.val = jLeafSalt cs ⟨tidW3, j⟩)
    (hs4 : ∀ j : Fin (2 ^ jTreeDepth tidW4), coins.thirdSwitch.salts j.val = jLeafSalt cs ⟨tidW4, j⟩)
    (hsM : ∀ j : Fin (2 ^ jTreeDepth tidMask), coins.base.salts j.val = jLeafSalt cs ⟨tidMask, j⟩)
    (H : QB Lq → Dig) (tail : LaterTail) (ending : Tr)
    (hok : proveSuffixR lrV2 (liftH H) jV2TowerTags nttLog G w2 b2 coins = some (tail, ending)) :
    (suffixFixedProg Lq hL20 cs tk nttLog G tidW3 tidW4 tidMask w2 b2 coins).run H = (tail, ending) := by
  unfold proveSuffixR at hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hok
  obtain ⟨⟨sec, w3, b3⟩, h2, ⟨thd, w4, b4⟩, h3, ⟨bs, end0⟩, h4, hres⟩ := hok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres)
  have hrun2 := laterRungFixedProg_run Lq hL20 cs tk nttLog ⟨G.w2, G.w3⟩ tidW3 hD3 hL3 hP2 w2 b2 coins.secondSwitch
    htKey hAZ hs3 H sec w3 b3 h2
  have hb3Key0 := proveLaterR_key_az (liftH H) nttLog ⟨G.w2, G.w3⟩ w2 b2 coins.secondSwitch sec w3 b3 h2
  have hb3Key : b3.tr.key = tk.key ∧ b3.allowZero = true := ⟨hb3Key0.1.trans htKey, hb3Key0.2.trans hAZ⟩
  have hrun3 := laterRungFixedProg_run Lq hL20 cs tk nttLog ⟨G.w3, G.w4⟩ tidW4 hD4 hL4 hP3 w3 b3 coins.thirdSwitch
    hb3Key.1 hb3Key.2 hs4 H thd w4 b4 h3
  have hb4Key0 := proveLaterR_key_az (liftH H) nttLog ⟨G.w3, G.w4⟩ w3 b3 coins.thirdSwitch thd w4 b4 h3
  have hb4Key : b4.tr.key = tk.key ∧ b4.allowZero = true := ⟨hb4Key0.1.trans hb3Key.1, hb4Key0.2.trans hb3Key.2⟩
  have hrun4 := baseLineFixedProg_run Lq hL20 cs tk G.w4 tidMask hDM hLM hP4 hW4 hPd4 w4 b4 coins.base
    hb4Key.1 hb4Key.2 hsM H bs end0 h4
  unfold suffixFixedProg
  rw [PProg.run_andThen, hrun2, PProg.run_andThen, hrun3, PProg.run_andThen, hrun4]
  rfl

def suffixSchedJ (tk : JTrTag) (G : LaterGeo) (tidW3 tidW4 tidMask : JTreeId) (base tip : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + laterRungLen ⟨G.w2, G.w3⟩ tidW3
  let b2 := b1 + laterRungLen ⟨G.w3, G.w4⟩ tidW4
  spliceSchedJ b1 (laterRungSchedJ tk ⟨G.w2, G.w3⟩ tidW3 base tip) <|
  spliceSchedJ b2 (laterRungSchedJ tk ⟨G.w3, G.w4⟩ tidW4 b1 (b1 - 1)) <|
  baseLineSchedJ tk G.w4 tidMask b2 (b2 - 1)

theorem suffixSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (nttLog : ℕ) (G : LaterGeo)
    (tidW3 tidW4 tidMask : JTreeId) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (hdisj34 : tidW3 ≠ tidW4) (hdisj3M : tidW3 ≠ tidMask) (hdisj4M : tidW4 ≠ tidMask)
    (base : ℕ) (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) :
    SliceSpecJ Lq depS cs (suffixFixedProg Lq hL20 cs tk nttLog G tidW3 tidW4 tidMask w2 b2 coins)
      base (suffixLen G tidW3 tidW4 tidMask) (suffixTrLen G)
      (suffixLeafLen tidW3 tidW4 tidMask) (suffixNodeLen tidW3 tidW4 tidMask)
      st (trStateUpd st tk (trChainTip base (suffixLen G tidW3 tidW4 tidMask) (by unfold suffixLen laterRungLen laterRungTrLen; omega)))
      (fun t => t = tidW3 ∨ t = tidW4 ∨ t = tidMask)
      (suffixSchedJ tk G tidW3 tidW4 tidMask base (st tk).trTip)
      (fun _ v => b2.tr.state = v (st tk).trTip)
      (fun _ v res => res.2.state = v (base + suffixLen G tidW3 tidW4 tidMask - 1)) := by
  let b1 := base + laterRungLen ⟨G.w2, G.w3⟩ tidW3
  let b2' := b1 + laterRungLen ⟨G.w3, G.w4⟩ tidW4
  let st1 : JTrTag → TrChainState b1 :=
    trStateUpd st tk (trChainTip base (laterRungLen ⟨G.w2, G.w3⟩ tidW3) (by unfold laterRungLen laterRungTrLen; omega))
  let st2 : JTrTag → TrChainState b2' :=
    trStateUpd st1 tk (trChainTip b1 (laterRungLen ⟨G.w3, G.w4⟩ tidW4) (by unfold laterRungLen laterRungTrLen; omega))
  have htip1 : (st1 tk).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 tk).trTip = b1 - 1 := by dsimp only [st1]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have htip2 : (st2 tk).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 tk).trTip = b2' - 1 := by dsimp only [st2]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have hL2 := laterRungSliceSpecJ hL20 depS cs tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2 b2 coins.secondSwitch base st htip
  let stOut : JTrTag → TrChainState (base + suffixLen G tidW3 tidW4 tidMask) :=
    trStateUpd st tk (trChainTip base (suffixLen G tidW3 tidW4 tidMask) (by unfold suffixLen laterRungLen laterRungTrLen; omega))
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold suffixLen; omega) stOut)
    (trees₂ := fun t => t = tidW4 ∨ t = tidMask)
    hL2 (fun r2 => ?_)
    (fun t h1 h2 => by rcases h2 with h | h; exact hdisj34 (h1.symm.trans h); exact hdisj3M (h1.symm.trans h))
    (show laterRungLen ⟨G.w2, G.w3⟩ tidW3 + (laterRungLen ⟨G.w3, G.w4⟩ tidW4 + baseLineLen G.w4 tidMask) =
      suffixLen G tidW3 tidW4 tidMask by unfold suffixLen; omega)
    (show laterRungTrLen ⟨G.w2, G.w3⟩ + (laterRungTrLen ⟨G.w3, G.w4⟩ + baseLineTrLen G.w4) ≤
      suffixTrLen G by unfold suffixTrLen; omega)
    (show 2 ^ jTreeDepth tidW3 + (2 ^ jTreeDepth tidW4 + 2 ^ jTreeDepth tidMask) ≤
      suffixLeafLen tidW3 tidW4 tidMask by unfold suffixLeafLen; omega)
    (show (2 ^ jTreeDepth tidW3 - 1) + ((2 ^ jTreeDepth tidW4 - 1) + (2 ^ jTreeDepth tidMask - 1)) ≤
      suffixNodeLen tidW3 tidW4 tidMask by unfold suffixNodeLen; omega)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun t h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have hL3 := laterRungSliceSpecJ hL20 depS cs tk nttLog ⟨G.w3, G.w4⟩ tidW4 r2.2.1 r2.2.2 coins.thirdSwitch b1 st1 htip1
  rw [htip1_val] at hL3
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold suffixLen; omega) stOut)
    (trees₂ := fun t => t = tidMask)
    hL3 (fun r3 => ?_)
    (fun t h1 h2 => hdisj4M (h1.symm.trans h2))
    rfl le_rfl le_rfl le_rfl
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun t h => h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have hB := baseLineSliceSpecJ hL20 depS cs tk G.w4 tidMask r3.2.1 r3.2.2 coins.base b2' st2 htip2
  rw [htip2_val] at hB
  refine sliceSpecJ_congrSched (hB.seq (fun r4 =>
    retSliceSpecJ ((⟨r2.1, r3.1, r4.1⟩ : LaterTail), r4.2) (b2' + baseLineLen G.w4 tidMask)
      (trStateUpd st2 tk (trChainTip b2' (baseLineLen G.w4 tidMask) (by unfold baseLineLen baseLineTrLen; omega)))
      (fun _ v => r4.2.state = v (b2' + baseLineLen G.w4 tidMask - 1))
      (fun _ v res => res.2.state = v (base + suffixLen G tidW3 tidW4 tidMask - 1))
      (fun _ _ hr => by
        have hEq : b2' + baseLineLen G.w4 tidMask - 1 = base + suffixLen G tidW3 tidW4 tidMask - 1 := by
          simp only [b2', b1, suffixLen]; omega
        rw [← hEq]; exact hr))
    (fun _ _ hf => False.elim hf) (by omega) (by omega) (by omega) (by omega)
    (fun tk' => by
      by_cases htk : tk' = tk
      · subst htk; dsimp only [stOut, trStateKeep, trStateCast, TrChainState.cast]
        rw [trStateUpd_self, trStateUpd_self]
        refine ⟨rfl, ?_, rfl⟩
        simp only [trChainTip, b2', b1, suffixLen, baseLineLen]; omega
      · simp only [trStateUpd_ne _ htk, stOut, st2, st1, trStateKeep, trStateCast, TrChainState.cast]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h; exact h; exact False.elim h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

end LaterAndBase


/-! ## 3. Owned Non-Vacuity Fixture & Discriminating Failure Controls -/

section NonVac

theorem b1TowerSuffix_fixture :
    laterRungTrLen ⟨laterV2.w2, laterV2.w3⟩ = 609 ∧
      baseLineTrLen laterV2.w4 = 37 ∧
      laterRungTrLen ⟨laterV2.w2, laterV2.w3⟩ ≠ baseLineTrLen laterV2.w4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = baseLineTrLen laterV2.w4
  honestAccepts n := n = 37 ∧ n ≠ laterRungTrLen ⟨laterV2.w2, laterV2.w3⟩

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨baseLineTrLen laterV2.w4, rfl, b1TowerSuffix_fixture.2.1, fun h => b1TowerSuffix_fixture.2.2 h.symm⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix
