/-
Route (b1), D110, piece [D], `D2`: the code's slot checks of an ACCEPTED stage, at fixed answer positions.

* `incChPos`, **`incHeadCh tidA tidM u base`**: IN-C's `15` head draws (the `incCtx` input) read from the answers `u`
  for a stage starting at `base` (`jIncAMHeadProg`: the A and M trees, six absorbs, fifteen squeezes);
  `jIncAMHeadProg_res_ch`: they are the program's head draws.
* `incSlotBase tidA tidM tidH base`: the start of IN-C's slot loop (`jIncSlotsSchedGen`'s `b2`).
* **`jIncGen_some`**: an IN-C stage (`B1StageProg.jIncFixedProgGen`) whose fixed-answer result is `some` passed the
  code's `α` guard (`incAlphaBad (incCtx pub (incHeadCh ..)) = false`) and each of its `4` slots passed
  `ZkSD2Acc.SlotChecks` at `jIncP0`'s positions (`incSlotBase .. + slotsFixedLen jIncP0 0 j`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the all-one answers the head reader gives fifteen copies of one
nonzero word; failure control (`nonVacuity_discriminates`): at the all-zero answers its first draw is zero.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Acc

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.HonestClassify (SlotData slotN)
open ZK60.ProtocolClassify (StgSame shdP_U shdP_hbij)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (trAbsOpsFixedProg trAbsOpsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn (jIncAssemble_none jBlkAssemble_none jOutcAssemble_none)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc (SlotChecks ownedSlots_some)
open private jIncFixedProgGen_res_eq jIncOpenEndProg_res_eq commitTableFixedProg_ptLen
  jBlkFixedProgGen_res_eq jBlkEndProg_res_eq jBlkBodyProg_res_eq jOutcFixedProgGen_res_eq jOutcOpenEndProg_res_eq
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-! ## 1. Slot checks transfer across `StgSame` -/

theorem slotChecks_of_stgSame {P₁ P₂ : BlockParams} (hs : StgSame P₁ P₂) {u : ℕ → Dig} {b s : ℕ}
    (h : SlotChecks P₁ u b s) : SlotChecks P₂ u b s := by
  have hd : P₁.draws = P₂.draws := hs.1
  have hsh : slotShape P₁ s = slotShape P₂ s := by unfold slotShape; rw [hs.2]
  obtain ⟨hc, he⟩ := h
  refine ⟨?_, ?_⟩
  · unfold ZkSD2Acc.slotCPos at hc ⊢
    rw [← hd]
    exact hc
  · unfold ZkSD2Acc.slotRhoFull ZkSD2Acc.slotRPos slotN at he ⊢
    rw [← hd, ← hsh]
    exact he

/-! ## 2. IN-C: the head draws and the slot loop -/

/-- Answer position of IN-C's head draw `k` (the stage starts at `base`). -/
def incChPos (tidA tidM : JTreeId) (base k : ℕ) : ℕ := base + 4 + treePtLen tidA + treePtLen tidM + 6 + k

/-- **IN-C's fifteen head draws** read from the answers. -/
def incHeadCh (tidA tidM : JTreeId) (u : ℕ → Dig) (base : ℕ) : List Fp2 :=
  (List.range 15).map fun k => challengeFp2Of (u (incChPos tidA tidM base k))

/-- The start of IN-C's slot loop (the stage starts at `base`). -/
def incSlotBase (tidA tidM tidH : JTreeId) (base : ℕ) : ℕ :=
  base + 4 + jIncAMHeadLen tidA tidM + treePtLen tidH + 3

theorem jIncAMHeadProg_res_ch {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeConfig) (s : NativeSample) (tBind : Tr) (H : QB Lq → Dig) (u : ℕ → Dig)
    (base : ℕ) :
    ((jIncAMHeadProg Lq hL20 cs tidA tidM C s tBind).res H u (base + 4)).2.2.1 = incHeadCh tidA tidM u base := by
  unfold jIncAMHeadProg
  rw [PProg.res_andThen H u _ _ (treePtLen tidA) (base + 4) (commitTableFixedProg_ptLen Lq hL20 cs tidA _),
    PProg.res_andThen H u _ _ (treePtLen tidM) (base + 4 + treePtLen tidA)
      (commitTableFixedProg_ptLen Lq hL20 cs tidM _),
    PProg.res_andThen H u _ _ 6 (base + 4 + treePtLen tidA + treePtLen tidM)
      (trAbsOpsFixedProg_ptLen Lq hL20 .stage tBind _ _),
    PProg.res_andThen H u _ _ 15 (base + 4 + treePtLen tidA + treePtLen tidM + 6)
      (trChallengeFp2VecKeyed_ptLen Lq (by omega) _ 15 _),
    ZK60.HonestShield.trChallengeFp2VecKeyed_res]
  rfl

/-- An accepted IN-C slot program ran its loop actively, and its slots passed the code's checks. -/
theorem jIncSlotsProg_some {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (s : NativeSample)
    (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (tCh : Tr) (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {q : List SlotProof × SlotCursor}
    (h : ((jIncSlotsProg Lq hL20 cs tidH C s before active ar mr ch tCh).res H u b).2.2.1 = some q) :
    active = true ∧ ∀ j, j < 4 →
      SlotChecks (C.input.bp (incCtx C.input.pub ch)) u
        (b + treePtLen tidH + 3 + slotsFixedLen (C.input.bp (incCtx C.input.pub ch)) 0 j) j := by
  have h167 : slotsFixedLen (C.input.bp (incCtx C.input.pub ch)) 0 4 = 167 := by
    rw [slotsFixedLen_of_stgSame (hStg _)]; exact slotsFixedLen_jIncP0
  unfold jIncSlotsProg at h
  rw [PProg.res_andThen H u _ _ (treePtLen tidH) b (commitTableFixedProg_ptLen Lq hL20 cs tidH _),
    PProg.res_andThen H u _ _ 3 (b + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _),
    PProg.res_andThen H u _ _ 167 (b + treePtLen tidH + 3)
      (h167 ▸ B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 4 active 0 _)] at h
  dsimp only [PProg.res] at h
  have := ownedSlots_some hL20 _ _ _ _ _ _ _ _ _ H u 4 active 0 _ _ h
  exact ⟨this.1, fun j hj => by simpa only [Nat.zero_add] using this.2 j hj⟩

/-- **An accepted IN-C stage passed the code's `α` guard and its four slots passed the code's slot checks**, at
`jIncP0`'s positions. -/
theorem jIncGen_some {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12)
    (hdH : jTreeDepth tidH = 14) (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (treeTok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) {p : WireRun.RunState Committed × Frame × Dig}
    (h : ((jIncFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s treeTok active before).res H u base).1 =
      some p) :
    incAlphaBad (incCtx C.input.pub (incHeadCh tidA tidM u base)) = false ∧
      ∀ j, j < 4 → SlotChecks jIncP0 u (incSlotBase tidA tidM tidH base + slotsFixedLen jIncP0 0 j) j := by
  rw [jIncFixedProgGen_res_eq hL20 cs tidA tidM tidH hdA hdM hdH C hStg s treeTok active before H u base
    _ rfl _ rfl _ rfl] at h
  rw [jIncOpenEndProg_res_eq hL20 C s before treeTok _ _ _ _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jIncAMHeadProg Lq hL20 cs tidA tidM C s
    ((jIncBindProg Lq hL20 C before).res H u base).2).res H u (base + 4) = rAM at h
  have hch : rAM.2.2.1 = incHeadCh tidA tidM u base := by rw [← hrAM]; exact jIncAMHeadProg_res_ch hL20 cs _ _ C s _ H u base
  generalize hrSl : (jIncSlotsProg Lq hL20 cs tidH C s before
    (active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub rAM.2.2.1))
    rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).res H u (base + 4 + jIncAMHeadLen tidA tidM) = rSl at h
  rcases hq : rSl.2.2.1 with _ | q
  · rw [hq] at h
    rw [jIncAssemble_none] at h
    cases h
  · rw [← hrSl] at hq
    obtain ⟨hact, hsl⟩ := jIncSlotsProg_some hL20 cs tidH C hStg s before _ _ _ _ _ H u _ hq
    rw [hch] at hact hsl
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hact
      exact hact.2
    · have hj := slotChecks_of_stgSame (hStg _) (hsl j hj)
      rw [slotsFixedLen_of_stgSame (hStg _)] at hj
      exact hj

/-! ## 3. Block `k`: the `(β, γ, α)` draws and the slot loop -/

/-- **Block `k`'s `(β, γ, α)` draws** read from the answers (the block starts at `base`; `jBlkDrawHProg`: seven
absorbs, then three squeezes). -/
def blkBga (tidA tidM : JTreeId) (u : ℕ → Dig) (base : ℕ) : Fp2 × Fp2 × Fp2 :=
  bgaOfList ((List.range 3).map fun i => challengeFp2Of (u (base + jBlkCommitAMLen tidA tidM + 7 + i)))

/-- The start of block `k`'s slot loop (the block starts at `base`). -/
def blkSlotBase (tidA tidM tidH : JTreeId) (base : ℕ) : ℕ :=
  base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH

theorem jBlkDrawHProg_res_bga {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (s : NativeSample) (k : Fin blocks) (ar mr : Dig) (tStage : Tr)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((jBlkDrawHProg Lq hL20 cs tidH s k ar mr tStage).res H u (base + jBlkCommitAMLen tidA tidM)).1 =
      blkBga tidA tidM u base := by
  unfold jBlkDrawHProg
  rw [PProg.res_andThen H u _ _ 7 _ (trAbsOpsFixedProg_ptLen Lq hL20 .stage tStage _ _),
    PProg.res_andThen H u _ _ 3 _ (trChallengeFp2VecKeyed_ptLen Lq (by omega) _ 3 _),
    ZK60.HonestShield.trChallengeFp2VecKeyed_res,
    PProg.res_andThen H u _ _ (treePtLen tidH) _ (B1TowerShape.commitTowerTreeFixedProg_ptLen Lq hL20 cs tidH _ _ _ _),
    PProg.res_andThen H u _ _ 6 _ (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _)]
  rfl

/-- **An accepted block passed the code's table guard (`bad k (β, γ, α) = false`) and its `23` slots passed the
code's slot checks**, at `cBlkP`'s positions. -/
theorem jBlkGen_some {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (s : NativeSample) (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) {p : WireRun.RunState Committed × Frame × Dig}
    (h : ((jBlkFixedProgGen Lq hL20 cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    bad k (blkBga tidA tidM u base) = false ∧
      ∀ j, j < 23 → SlotChecks cBlkP u (blkSlotBase tidA tidM tidH base + slotsFixedLen cBlkP 0 j) j := by
  rw [jBlkFixedProgGen_res_eq hL20 cs tidA tidM tidH hdM C bad hStg s k active before ws H u base
    _ rfl _ rfl _ rfl _ rfl] at h
  rw [jBlkEndProg_res_eq hL20 cs C s k _ before ws _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jBlkCommitAMProg Lq hL20 cs tidA tidM C s k before).res H u base = rAM at h
  generalize hrH : (jBlkDrawHProg Lq hL20 cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen tidA tidM) = rH at h
  have hbga : rH.1 = blkBga tidA tidM u base := by rw [← hrH]; exact jBlkDrawHProg_res_bga hL20 cs _ _ _ s k _ _ _ H u base
  rw [jBlkBodyProg_res_eq hL20 C hStg s k before _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  generalize hoSl : (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN)
    (ZK60.J.Blk.selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k)
    before.owner.sourceSeal.prepared (.block k.val) rH.1.1 rH.1.2.1 rH.1.2.2 23
    (active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
      (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
      (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1) 0
    ⟨[], {}, [], rH.2.2, before.owner.pairs, before.joint.census⟩).res H u
      (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH) = oSl at h
  rcases hq : oSl.1 with _ | q
  · rw [hq] at h
    rw [jBlkAssemble_none] at h
    cases h
  · rw [← hoSl] at hq
    obtain ⟨hact, hsl⟩ := ownedSlots_some hL20 _ _ _ _ _ _ _ _ _ H u 23 _ 0 _ _ hq
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hact
      rw [← hbga]
      exact hact.2
    · have hj := slotChecks_of_stgSame (hStg k) (hsl j hj)
      rw [slotsFixedLen_of_stgSame (hStg k), Nat.zero_add] at hj
      exact hj

/-! ## 4. OUT-C: the head draws and the slot loop -/

/-- **OUT-C's two head draws** read from the answers (the stage starts at `base`). -/
def outcHeadCh (tidA tidM : JTreeId) (u : ℕ → Dig) (base : ℕ) : List Fp2 :=
  (List.range 2).map fun k => challengeFp2Of (u (base + treePtLen tidA + treePtLen tidM + 6 + k))

/-- The start of OUT-C's slot loop (the stage starts at `base`). -/
def outcSlotBase (tidA tidM tidH : JTreeId) (base : ℕ) : ℕ :=
  base + jOutcHeadLen tidA tidM + treePtLen tidH + 3

theorem jOutcHeadProg_res_ch {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((jOutcHeadProg Lq hL20 cs tidA tidM C s before).res H u base).2.2.1 = outcHeadCh tidA tidM u base := by
  unfold jOutcHeadProg
  rw [PProg.res_andThen H u _ _ (treePtLen tidA) base (commitTableFixedProg_ptLen Lq hL20 cs tidA _),
    PProg.res_andThen H u _ _ (treePtLen tidM) (base + treePtLen tidA)
      (commitTableFixedProg_ptLen Lq hL20 cs tidM _),
    PProg.res_andThen H u _ _ 6 (base + treePtLen tidA + treePtLen tidM)
      (trAbsOpsFixedProg_ptLen Lq hL20 .stage before.transcript _ _),
    PProg.res_andThen H u _ _ 2 (base + treePtLen tidA + treePtLen tidM + 6)
      (trChallengeFp2VecKeyed_ptLen Lq (by omega) _ 2 _),
    ZK60.HonestShield.trChallengeFp2VecKeyed_res]
  rfl

/-- An accepted OUT-C slot program ran its loop actively, and its slots passed the code's checks. -/
theorem jOutcSlotsProg_some {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId)
    (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp) (s : NativeSample)
    (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (tCh : Tr) (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {q : List SlotProof × SlotCursor}
    (h : ((jOutcSlotsProg Lq hL20 cs tidH C s before active ar mr ch tCh).res H u b).2.2.1 = some q) :
    active = true ∧ ∀ j, j < 8 →
      SlotChecks C.output.bp u (b + treePtLen tidH + 3 + slotsFixedLen C.output.bp 0 j) j := by
  have h290 : slotsFixedLen C.output.bp 0 8 = 290 := by
    rw [slotsFixedLen_of_stgSame hStg]; exact slotsFixedLen_cOutcP
  unfold jOutcSlotsProg at h
  rw [PProg.res_andThen H u _ _ (treePtLen tidH) b (commitTableFixedProg_ptLen Lq hL20 cs tidH _),
    PProg.res_andThen H u _ _ 3 (b + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _),
    PProg.res_andThen H u _ _ 290 (b + treePtLen tidH + 3)
      (h290 ▸ B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 8 active 0 _)] at h
  dsimp only [PProg.res] at h
  have := ownedSlots_some hL20 _ _ _ _ _ _ _ _ _ H u 8 active 0 _ _ h
  exact ⟨this.1, fun j hj => by simpa only [Nat.zero_add] using this.2 j hj⟩

/-- **An accepted OUT-C stage passed the code's `α` guard and its eight slots passed the code's slot checks**, at
`cCfg.output.bp`'s positions. -/
theorem jOutcGen_some {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12)
    (hdH : jTreeDepth tidH = 14) (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) {p : WireRun.RunState Committed × Frame × Dig}
    (h : ((jOutcFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s active before ws).res H u base).1 =
      some p) :
    outcAlphaBad (outcHeadCh tidA tidM u base) = false ∧
      ∀ j, j < 8 → SlotChecks cCfg.output.bp u (outcSlotBase tidA tidM tidH base + slotsFixedLen cCfg.output.bp 0 j)
        j := by
  rw [jOutcFixedProgGen_res_eq hL20 cs tidA tidM tidH hdA hdM hdH C hStg s active before ws H u base
    _ rfl _ rfl] at h
  rw [jOutcOpenEndProg_res_eq hL20 cs C s before _ _ _ ws _ _ _ _ H u _ _ rfl _ rfl _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jOutcHeadProg Lq hL20 cs tidA tidM C s before).res H u base = rAM at h
  have hch : rAM.2.2.1 = outcHeadCh tidA tidM u base := by
    rw [← hrAM]; exact jOutcHeadProg_res_ch hL20 cs _ _ C s before H u base
  generalize hrSl : (jOutcSlotsProg Lq hL20 cs tidH C s before
    (active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) &&
      !outcAlphaBad rAM.2.2.1)
    rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).res H u (base + jOutcHeadLen tidA tidM) = rSl at h
  rcases hq : rSl.2.2.1 with _ | q
  · rw [hq] at h
    rw [jOutcAssemble_none] at h
    cases h
  · rw [← hrSl] at hq
    obtain ⟨hact, hsl⟩ := jOutcSlotsProg_some hL20 cs tidH C hStg s before _ _ _ _ _ H u _ hq
    rw [hch] at hact
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hact
      exact hact.2
    · have hj := slotChecks_of_stgSame hStg (hsl j hj)
      rw [slotsFixedLen_of_stgSame hStg] at hj
      exact hj

/-! ## 5. Non-vacuity -/

/-- Premise: every answer is the all-one word. Honest: the IN-C head reader gives fifteen nonzero draws. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ → Dig
  premises u := ∀ i, u i = ZkSD2Acc.onesDig
  honestAccepts u := ∀ x ∈ incHeadCh (.inl .inA) (.inl .inH) u 0, x.isZero = false

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => ZkSD2Acc.onesDig, fun _ => rfl, fun x hx => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    show (challengeFp2Of ZkSD2Acc.onesDig).isZero = false
    decide⟩

/-- **Failure control**: at the all-zero answers the first head draw is zero. -/
theorem nonVacuity_discriminates :
    (challengeFp2Of ((fun _ => zeroDig : ℕ → Dig) (incChPos (.inl .inA) (.inl .inH) 0 0))).isZero = true := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg
