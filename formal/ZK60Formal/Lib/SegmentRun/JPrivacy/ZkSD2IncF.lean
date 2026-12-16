/-
Route (b1), D110, piece [D], `D2`: the input half's slot polynomials `f` of segment `0` (IN-C) and their individual
degree and vanishing cube sums (`hf`, `hstd`; IN-C has no host slot, so `hsumH` is vacuous), at J's own IN-C
parameters (rule `lrV2`), at EVERY admissible input and EVERY Level-1 coin.

`f e ω₁ t` is J's installed slot polynomial (`ConcreteSlots.slotPolynomial`) at the configuration's IN-C slot
parameters on the head draws read from the answers, with
* the legacy claim reader `incCsL` at the input `e`, the token coins `jTeCoinsToEpx ω₁.1.1` and the IN-C A/H coins
  `ω₁.1.2.1` (through `jIncCoinsToRand`; its Level-2 slot feeds only the `M` fields, which `incCsL` does not read, and
  is fixed to a parameter `l2₀`);
* the selected lane's plane `scheduledPlane (prepare traj pr) .inC` at the honest trajectory of `e` and the Level-1
  pair coins `pr i = pairToFp2 (ω₁.2.1.2.1 i)`;
* the pair `incPairL1 ω₁ = pairToFp2 (ω₁.2.1.2.1 0)`: the run's IN-C cursor starts at the prepared source's start
  (`Bookends.freshJState`), and the take at `(.inC, .output)` returns the source's first pair (`incPair_take`);
* the slot definition `loopDf` that `define` returns on the slot's answer-read history and draws;
cast to `shdP_L2Spec 0`'s variable count.

Audit check (the plan's): `hf` / `hstd` quantify over every Level-1 coin, so the selected lane's pair must be
canonical at every coin. It is: the Level-1 pair coins are `GF × GF` words and `pairToFp2` maps them to canonical limbs
(`pairsCanon_L1`: `PairsCanon` of the prepared source at EVERY coin). No restriction of the coin space is used.

* `incPairL1`, `incPairL1_canon`, `srcL1`, **`pairsCanon_L1`**, **`incPair_take`**;
* `incTraj`, `incPlaneL1`, `incPlaneL1_emb` (`PlaneIsEmb` and fit at every input and coin);
* `incRndL1`, `incAsgL1`, `incDfU`, `incPolyL1`, **`incPolyL1_facts`** (the slot facts at every input, coin and slot
  from the code-checked guard and `define` success);
* `incN_eq`, `incFL1` (cast), `seg0_kind`, **`incFL1_facts`** (`hf` and `hstd`), **`incFL1_hsumH`** (segment-`0`
  field forms);
* `admOf`, `verdictOf_admOf`, **`inc_premises_of_jAccepts`**: the guard and `define` premises of `incFL1_facts` from
  `jAccepts .. v` at every verdict with an admissible input.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the zero pair coin gives a canonical pair; failure control
(`nonVacuity_discriminates`): the raw word `2^64 - 1` is not canonical, so canonicity is not automatic for `Fp2`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2InC
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Pub

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.HonestShieldU1 ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeConfig)
open ZK60.Lib.SegmentRun.JHonest.IncSlotsJ (incCsL)
open ZK60.Lib.SegmentRun.JHonest.IncSlot1J (PlaneIsEmb)
open ZK60.Lib.SegmentRun.JHonest.IncSelJ (PairsCanon planeIsEmb_prepare)
open ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ (facts_cast)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec jTeCoinsToEpx jIncCoinsToRand)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (pairToFp2 pairToFp2_canon)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic jInBase JAdmInput verdictOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (incHeadCh incSlotBase)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (DefOk loopDf loopDf_spec slotDr)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (v_unsel_facts v_slot1_facts v_slotND jIn_premises)

/-! ## 1. The selected lane's pair and source, at every Level-1 coin -/

section Pair

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The Level-1 pair coins as `Fp2` words, in site order. -/
noncomputable def pairsL1 (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) : Fin sites → Fp2 :=
  fun i => pairToFp2 (ω₁.2.1.2.1 i)

/-- **IN-C slot `1`'s pair**: the site-`0` pair coin. -/
noncomputable def incPairL1 (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) : Fp2 :=
  pairsL1 ω₁ ⟨0, by decide⟩

theorem incPairL1_canon (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) : (incPairL1 ω₁).Canon :=
  pairToFp2_canon _

/-- The prepared source at a trajectory and the Level-1 pair coins. -/
noncomputable abbrev srcL1 (traj : Fin planes → shieldS0.Pos → ℤ) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) :
    PreparedPairSource :=
  ShieldSample.prepare traj (pairsL1 ω₁)

/-- **The audit check: the prepared source's pairs are canonical at EVERY Level-1 coin.** -/
theorem pairsCanon_L1 (traj : Fin planes → shieldS0.Pos → ℤ) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) :
    PairsCanon (srcL1 traj ω₁) := by
  intro q hq
  change q ∈ List.ofFn (fun i => ((pairsL1 ω₁ i).c0, (pairsL1 ω₁ i).c1)) at hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact pairToFp2_canon _

/-- **The first take of a fresh cursor at IN-C's selected lane returns the source's site-`0` pair.** -/
theorem incPair_take (traj : Fin planes → shieldS0.Pos → ℤ) (pr : Fin sites → Fp2) :
    ∃ q, (ShieldSample.prepare traj pr).start.take .inC .output = some (pr ⟨0, by decide⟩, q) := by
  have hs : pairTake 0 .inC .output = some 1 := by decide
  have hp : (ShieldSample.prepare traj pr).pairs =
      ((pr ⟨0, by decide⟩).c0, (pr ⟨0, by decide⟩).c1) ::
        List.ofFn (fun i : Fin 53 => ((pr i.succ).c0, (pr i.succ).c1)) :=
    List.ofFn_succ
  refine ⟨⟨1, List.ofFn (fun i : Fin 53 => ((pr i.succ).c0, (pr i.succ).c1))⟩, ?_⟩
  unfold LivePairs.take PreparedPairSource.start
  simp only [hs, hp, Option.bind_eq_bind, Option.bind_some]

end Pair

/-! ## 2. The input half's objects at J's IN-C parameters -/

section Objects

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (l2₀ : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- J's configuration at the verdict `vd`. -/
noncomputable abbrev incCfg (vd : ℕ) : NativeConfig := shieldConfigR lrV2 (dInstStatic cfg vd)

/-- IN-C's head draws read from the answers. -/
abbrev incChU (u : ℕ → Dig) : List Fp2 := incHeadCh (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) u jInBase

/-- J's IN-C slot parameters at the answers. -/
noncomputable abbrev incBp (vd : ℕ) (u : ℕ → Dig) : BlockParams :=
  (incCfg cfg vd).input.bp (incCtx (incCfg cfg vd).input.pub (incChU u))

/-- J's IN-C slot logs. -/
noncomputable abbrev incEl (vd : ℕ) : ℕ → ℕ := incElog (incCfg cfg vd).input.pub (incCfg cfg vd).input.geo.bLogN

/-- The start of IN-C's slot loop in the answers. -/
abbrev incB0 : ℕ := incSlotBase (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) jInBase

/-- Slot `t`'s definition read from the answers. -/
noncomputable def incDfU (vd : ℕ) (u : ℕ → Dig) (t : ℕ) : SlotDef :=
  loopDf (incBp cfg vd u) (incEl cfg vd) u Fp2.zero Fp2.zero Fp2.zero [] incB0 0 t

/-- The honest trajectory of the admissible input `e`. -/
noncomputable def incTraj (vd : ℕ) (e : AdmissibleFor R vd) : Fin planes → shieldS0.Pos → ℤ :=
  shdU1_blkState R hR hWeights hIn e.1 ⟨vd, e.2⟩

/-- The selected lane's planes at the input and the Level-1 pair coins. -/
noncomputable def incPlaneL1 (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) :
    Lane → List Fp :=
  ConcreteSlots.scheduledPlane (srcL1 (incTraj hR hWeights hIn vd e) ω₁) .inC

/-- IN-C's table randomness from the Level-1 coins (the Level-2 slot is fixed: it feeds only the `M` fields). -/
noncomputable def incRndL1 (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) : IncRand :=
  (jIncCoinsToRand dBase.input ω₁.1.2.1 l2₀).toR13

/-- IN-C's claim reader at the input and the Level-1 coins. -/
noncomputable def incAsgL1 (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (u : ℕ → Dig) : Block.Cm → Block.ZClaim → shdP_K :=
  incCsL (dInstStatic cfg vd).stageTag (dInstStatic cfg vd).statement (dInstStatic cfg vd).embeddingDigest e.1
    (jTeCoinsToEpx ω₁.1.1) (incRndL1 dBase l2₀ ω₁) (incChU u)

/-- **J's installed IN-C slot polynomial** at the input, the Level-1 coins and the answers. -/
noncomputable def incPolyL1 (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (u : ℕ → Dig) (t : ℕ) :=
  ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (incBp cfg vd u) (incEl cfg vd t))
    (incAsgL1 cfg dBase l2₀ vd e ω₁ u) (jIncSel t) (incPlaneL1 hR hWeights hIn vd e ω₁) (incPairL1 ω₁) t
    (incDfU cfg vd u t)

/-- The selected lane's plane holds the input embedding and fits, at every input and coin. -/
theorem incPlaneL1_emb (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) :
    PlaneIsEmb R e.1 (incPlaneL1 hR hWeights hIn vd e ω₁ .output) ∧
      524288 ≤ (incPlaneL1 hR hWeights hIn vd e ω₁ .output).length :=
  planeIsEmb_prepare R e.1 (incTraj hR hWeights hIn vd e) (pairsL1 ω₁)
    (fun t c => shdU1_blkState_zero R hR hWeights hIn e.1 ⟨vd, e.2⟩ t c)

end Objects

/-! ## 3. The slot facts -/

section Facts

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (hPins : JConfigPinsS R cfg)
  (dBase : ShieldSample.Draws) (l2₀ : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem dInst_stmt (vd : ℕ) : (dInstStatic cfg vd).statement = R := cfg.hStmt₀

include hPins in
theorem dInst_emb (vd : ℕ) :
    (dInstStatic cfg vd).embeddingFold = embFoldL (dInstStatic cfg vd).statement.inp := by
  rw [dInst_stmt cfg vd]
  exact hPins.hEmbFold

include hPins in
/-- J's IN-C verifier has the legacy public data, geometry and dimensions at every verdict. -/
theorem inc_premises (vd : ℕ) :
    (incCfg cfg vd).input.pub = (shdVi (dInstStatic cfg vd).stageTag (dInstStatic cfg vd).statement
        (dInstStatic cfg vd).embeddingDigest (dInstStatic cfg vd).inRow).pub ∧
      (incCfg cfg vd).input.geo = (shdVi (dInstStatic cfg vd).stageTag (dInstStatic cfg vd).statement
        (dInstStatic cfg vd).embeddingDigest (dInstStatic cfg vd).inRow).geo ∧
      (incCfg cfg vd).input.blk = (shdVi (dInstStatic cfg vd).stageTag (dInstStatic cfg vd).statement
        (dInstStatic cfg vd).embeddingDigest (dInstStatic cfg vd).inRow).blk :=
  jIn_premises (dInstStatic cfg vd) (dInst_emb cfg hPins vd)

theorem incChU_len (u : ℕ → Dig) : (incChU u).length = 15 := by
  simp [incChU, incHeadCh]

theorem incChU_canon (u : ℕ → Dig) : ∀ a ∈ incChU u, a.Canon := by
  intro a ha
  simp only [incChU, incHeadCh, List.mem_map] at ha
  obtain ⟨k, -, rfl⟩ := ha
  exact challengeFp2Of_canon _

theorem slotDr_len (P : BlockParams) (u : ℕ → Dig) (b s : ℕ) : (slotDr P u b s).length = P.draws s := by
  simp [slotDr]

theorem slotDr_canon (P : BlockParams) (u : ℕ → Dig) (b s : ℕ) : ∀ a ∈ slotDr P u b s, a.Canon := by
  intro a ha
  simp only [slotDr, List.mem_map] at ha
  obtain ⟨k, -, rfl⟩ := ha
  exact challengeFp2Of_canon _

include hPins in
/-- **IN-C's slot facts at every input, Level-1 coin and slot**, from the code-checked `α` guard and `define`
success (both read off an accepted run). -/
theorem incPolyL1_facts (vd : ℕ) (u : ℕ → Dig)
    (hbad : incAlphaBad (incCtx (incCfg cfg vd).input.pub (incChU u)) = false)
    (hdef : ∀ j, j < 4 → DefOk (incBp cfg vd u) (incEl cfg vd) u Fp2.zero Fp2.zero Fp2.zero [] incB0 0 j)
    (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : ℕ) (ht : t < 4) :
    IndDegLE (slotD (incBp cfg vd u) t) (incPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u t) ∧
      cubeSum (incPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u t) = 0 := by
  obtain ⟨hp, hg, hb⟩ := inc_premises cfg hPins vd
  have hd := loopDf_spec (hdef t ht)
  rw [Nat.zero_add] at hd
  have hS := dInst_stmt cfg vd
  by_cases h1 : t = 1
  · subst h1
    have hP : (dInstStatic cfg vd).statement.inp.Valid := by rw [hS]; exact hIn
    have hV : (dInstStatic cfg vd).statement.inp.V = 131072 := by rw [hS]; exact hPins.hV
    have hx : (classifyModelP (dInstStatic cfg vd).statement).admissible e.1 := by rw [hS]; exact ⟨vd, e.2⟩
    have hPl := incPlaneL1_emb hR hWeights hIn vd e ω₁
    have hPl1 : PlaneIsEmb (dInstStatic cfg vd).statement e.1 (incPlaneL1 hR hWeights hIn vd e ω₁ .output) := by
      rw [hS]; exact hPl.1
    exact v_slot1_facts _ _ _ _ (incCfg cfg vd).input hp hg hb e.1 (jTeCoinsToEpx ω₁.1.1) (incRndL1 dBase l2₀ ω₁)
      (incChU u) (incChU_len u) (incChU_canon u) hbad hP hV hx _ _ (slotDr_len _ _ _ _) (slotDr_canon _ _ _ _) _ hd
      _ hPl.2 hPl1 _ (incPairL1_canon ω₁)
  · exact v_unsel_facts _ _ _ _ (incCfg cfg vd).input hp hg hb e.1 (jTeCoinsToEpx ω₁.1.1) (incRndL1 dBase l2₀ ω₁)
      (incChU u) (incChU_len u) (incChU_canon u) hbad t (by omega) _ _ (slotDr_len _ _ _ _) (slotDr_canon _ _ _ _) _
      hd _ _

end Facts

/-! ## 4. Segment `0`'s field forms -/

section Seg

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (hPins : JConfigPinsS R cfg)
  (dBase : ShieldSample.Draws) (l2₀ : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

include hPins in
/-- J's IN-C slot variable counts are `shdP_L2Spec 0`'s. -/
theorem incN_eq (vd : ℕ) (u : ℕ → Dig) (t : Fin (shdSegNS ⟨0, by decide⟩)) :
    slotN (atLog (incBp cfg vd u) (incEl cfg vd t.val)) t.val = (shdP_L2Spec ⟨0, by decide⟩).n t + 1 := by
  obtain ⟨hp, hg, hb⟩ := inc_premises cfg hPins vd
  exact (v_slotND _ _ _ _ (incCfg cfg vd).input hp hg hb (incChU u) t).1

/-- **Segment `0`'s slot polynomial `f e ω₁ t`**: `incPolyL1` cast to `shdP_L2Spec 0`'s variable count. -/
noncomputable def incFL1 (vd : ℕ) (u : ℕ → Dig) (e : AdmissibleFor R vd)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : Fin (shdSegNS ⟨0, by decide⟩)) :
    (Fin ((shdP_L2Spec ⟨0, by decide⟩).n t + 1) → shdP_K) → shdP_K :=
  fun z => incPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u t.val
    (fun i => z (Fin.cast (incN_eq cfg hPins vd u t) i))

/-- IN-C's slots are all standalone. -/
theorem seg0_kind (t : Fin (shdSegNS ⟨0, by decide⟩)) : shdSegKind ⟨0, by decide⟩ t = .standalone := by
  unfold shdSegKind
  rw [dite_eq_left rfl]
  rfl

/-- **`hf` and `hstd` of segment `0`** at every input, Level-1 coin and slot, from the code-checked guard and
`define` success. -/
theorem incFL1_facts (vd : ℕ) (u : ℕ → Dig)
    (hbad : incAlphaBad (incCtx (incCfg cfg vd).input.pub (incChU u)) = false)
    (hdef : ∀ j, j < 4 → DefOk (incBp cfg vd u) (incEl cfg vd) u Fp2.zero Fp2.zero Fp2.zero [] incB0 0 j)
    (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (t : Fin (shdSegNS ⟨0, by decide⟩)) :
    IndDegLE ((shdP_L2Spec ⟨0, by decide⟩).d t) (incFL1 hR hWeights hIn cfg hPins dBase l2₀ vd u e ω₁ t) ∧
      cubeSum (incFL1 hR hWeights hIn cfg hPins dBase l2₀ vd u e ω₁ t) = 0 := by
  obtain ⟨hp, hg, hb⟩ := inc_premises cfg hPins vd
  have hd := (v_slotND _ _ _ _ (incCfg cfg vd).input hp hg hb (incChU u) t).2
  have ht : t.val < 4 := t.isLt
  obtain ⟨h1, h2⟩ := incPolyL1_facts hR hWeights hIn cfg hPins dBase l2₀ vd u hbad hdef e ω₁ t.val ht
  rw [hd] at h1
  exact facts_cast _ _ (incN_eq cfg hPins vd u t).symm _ _ h1 h2

/-- `hsumH` of segment `0`: vacuous (no host slot). -/
theorem incFL1_hsumH (vd : ℕ) (u : ℕ → Dig) (ν : ShdHostCoeffs shdP_K) (e : AdmissibleFor R vd)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : Fin (shdSegNS ⟨0, by decide⟩))
    (h : shdSegKind ⟨0, by decide⟩ t = .host) :
    cubeSum (incFL1 hR hWeights hIn cfg hPins dBase l2₀ vd u e ω₁ t) =
      ((shdSegHosts ν ⟨0, by decide⟩ t).map
        (fun p => p.2 * cubeSum (incFL1 hR hWeights hIn cfg hPins dBase l2₀ vd u e ω₁ p.1))).sum := by
  rw [seg0_kind t] at h
  cases h

end Seg

/-! ## 5. From `jAccepts` -/

section Acc

open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- The admissible input of `e`. -/
def admOf {vd : ℕ} (e : AdmissibleFor R vd) : JAdmInput R := ⟨e.1, by rw [e.2]; rfl⟩

theorem verdictOf_admOf {vd : ℕ} (e : AdmissibleFor R vd) : verdictOf (admOf e) = vd :=
  Option.get_of_mem _ e.2

/-- **The code-checked premises of `incFL1_facts` from `jAccepts .. v`** at every verdict with an admissible input. -/
theorem inc_premises_of_jAccepts (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hR : ShieldU1Run R)
    (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (vd : ℕ) (e : AdmissibleFor R vd) :
    incAlphaBad (incCtx (incCfg cfg vd).input.pub (incChU (extend v))) =
        false ∧
      ∀ j, j < 4 → DefOk (incBp cfg vd (extend v)) (incEl cfg vd)
        (extend v) Fp2.zero Fp2.zero Fp2.zero [] incB0 0 j := by
  have hv := verdictOf_admOf e
  have hc := (ZkSD2Run.jAccepts_checks Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v hacc (admOf e)
    default).1.1
  have hd := (ZkSD2Def.jAccepts_defs Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v hacc (admOf e)
    default).1
  rw [hv] at hc hd
  exact ⟨hc, hd⟩

end Acc

/-! ## 6. Non-vacuity -/

/-- Premise: the pair coin is zero. Honest: its `Fp2` word is canonical. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := GF × GF
  premises m := m = (0, 0)
  honestAccepts m := (pairToFp2 m).Canon

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0, 0), rfl, pairToFp2_canon _⟩

/-- **Failure control**: canonicity is not automatic for `Fp2` words: the raw limb `2^64 - 1` fails it. -/
theorem nonVacuity_discriminates : ¬ (⟨⟨18446744073709551615⟩, Fp.zero⟩ : Fp2).Canon := by
  intro h
  exact absurd h.1 (by decide)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF
