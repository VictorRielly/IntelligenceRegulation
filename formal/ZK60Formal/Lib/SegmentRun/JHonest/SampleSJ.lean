/-
Item 5 of the J8 lane record, S's objects (checklist items 5 and 6): **the deployed Profile J v2 run's statement,
instance, start transcript and sample, and the sample facts at them**.

`DeployedV2.jDeployedShieldProtocolS` (at `lrV2`) publishes the statement `dStmtS` (input root `honestRootS`: the D109
salted leaves), runs the instance `dInstS = cfg.instAt (liftH G) (dStmtS ..)` from the start transcript `dT0R`, and
draws the sample `dSampleS` (`ShieldSample.fromAdmissible` at `jInstallFullSaltedDrawsS dBase cs`: the source RS pads
are coins). `proveS_snd` checks that its receipt is exactly `shieldReceiptRC lrV2` at these objects.

* **`basePadsOk_S`**, **`blockPadsOk_S`**: the joint and block source pads of the v2 draws have the installed lengths
  and canonical words, with NO premise (v1 needed the public facts `BasePadsOk dBase` and `BlockPadsOk dBase`; at v2
  every pad word is the base coordinate of a coin);
* **`dSampleS_jointCoins`**: `JointCoinsOk` at S's sample, no premise;
* **`JConfigPinsS`** (CFG-1, the v2 configuration's pins at `128` / `130`), **`shieldInstanceOk_SS`**,
  **`installedSampleOk_SS`**: the instance and sample facts at S's objects from the pins and the run shape;
* **`tokenRoot_S`**: S's instance token root is the `lrV2` root (`rootOfR lrV2`) of S's sample token table, so the
  statement's salted input root is the root the v2 prover's token opening is checked against.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a `2 × 3` coin array installs `6` canonical pad words (`0`); failure
control: a pad list of the wrong length fails the length clause.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2
import ZK60Formal.Lib.SegmentRun.JHonest.HonestSampleData
import ZK60Formal.Lib.SegmentRun.JHonest.BlockCommitJ
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledRefusalBound

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SampleSJ

open ZK60 ZK60.Exec ZK60.Circuit ZK60.J
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestShield
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk fromAdmissible_jointCoinsOk)
open ZK60.Lib.SegmentRun.JHonest.HonestSampleData (BasePadsOk ofGF_lt dDraws_coins)
open ZK60.Lib.SegmentRun.JHonest.BlockCommitJ (BlockPadsOk)
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound (InstalledSampleOk)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (ShieldInstanceOk)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins jInstallFullSaltedDraws)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 colLeafR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR leafAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldReceiptRC receiptFromAdmissibleRC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private treeRoot_liftH_eq from ZK60Formal.HonestShieldCore

/-! ## 1. S's objects -/

section Objects

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **The statement the v2 prover publishes** (`jDeployedShieldProtocolS.prove`, admissible branch): the salted input
root `honestRootS`. -/
noncomputable def dStmtS (tok : shieldS0.Tok → ℕ) (v : ℕ) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    ClsStmt Hdr :=
  ⟨cfg.hdr, honestRootS (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hr cfg.P₀.stageTag hL20)
    (shdP_hrS cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1), v⟩

/-- **The instance the v2 prover runs.** -/
noncomputable def dInstS (tok : shieldS0.Tok → ℕ) (v : ℕ) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    NativeWiring.ShieldInstance :=
  cfg.instAt (liftH G) (dStmtS Lq hL20 R cfg tok v G cs)

/-- **The v2 run's start transcript**: the entry's (the keyed transcript after the statement header). -/
noncomputable def dT0R (G : QB Lq → Dig) (stmt : ClsStmt Hdr) : Tr :=
  clsStart cfg.domain cfg.key cfg.hw (liftH G) stmt

theorem runDataAtS_transcript (G : QB Lq → Dig) (stmt : ClsStmt Hdr) :
    (cfg.runDataAt (liftH G) stmt).entry.transcript = some (dT0R Lq R cfg G stmt) := rfl

theorem dT0R_key (G : QB Lq → Dig) (stmt : ClsStmt Hdr) : (dT0R Lq R cfg G stmt).key = cfg.key :=
  CommitTotal.runOps_key _ _ _

/-- **The sample the v2 prover draws**: `fromAdmissible` at the v2 draws (source pads from the coins). -/
noncomputable def dSampleS (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) : NativeWiring.NativeSample :=
  let P := dInstS Lq hL20 R cfg tok v G cs
  let hStmt : P.statement = R := cfg.hStmt₀
  ShieldSample.fromAdmissible P (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights)
    (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv) (jInstallFullSaltedDrawsS dBase cs)

/-- **The v2 prover's receipt is `shieldReceiptRC lrV2` at S's objects.** -/
theorem proveS_snd (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs).2 =
      shieldReceiptRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
        (cfg.runDataAt (liftH G) (dStmtS Lq hL20 R cfg tok v G cs))
        (cfg.localReadyAt (liftH G) (dStmtS Lq hL20 R cfg tok v G cs))
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  dsimp only [jDeployedShieldProtocolS]
  split
  · rename_i hnone
    rw [hv] at hnone
    cases hnone
  · rename_i v' hv'
    have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
    subst hvv
    dsimp only [receiptFromAdmissibleRC, dSampleS, dInstS, dStmtS]

/-- **The v2 prover's statement is `dStmtS`.** -/
theorem proveS_fst (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs).1 =
      some (dStmtS Lq hL20 R cfg tok v G cs) := by
  dsimp only [jDeployedShieldProtocolS]
  split
  · rename_i hnone
    rw [hv] at hnone
    cases hnone
  · rename_i v' hv'
    have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
    subst hvv
    rfl

end Objects

/-! ## 2. The v2 source pads: lengths and canonical words, no premise -/

section Pads

/-- The installed pad words of a coin array: `r · Q` words. -/
theorem idealBaseWords_length {r Q : ℕ} (p : Fin r → Fin Q → shdP_K) : (idealBaseWords p).length = r * Q := by
  simp [idealBaseWords, List.length_flatten, Function.comp_def]

/-- Every installed pad word is canonical (the base coordinate of `ofK`). -/
theorem idealBaseWords_canon {r Q : ℕ} (p : Fin r → Fin Q → shdP_K) : ∀ w ∈ idealBaseWords p, w.v < P64 := by
  intro w hw
  unfold idealBaseWords at hw
  rw [List.mem_flatten] at hw
  obtain ⟨l, hl, hwl⟩ := hw
  rw [List.mem_ofFn] at hl
  obtain ⟨i, rfl⟩ := hl
  rw [List.mem_ofFn] at hwl
  obtain ⟨j, rfl⟩ := hwl
  exact ofGF_lt _

variable (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem jointRows_eq : sourceRung.foldShape.r * sourceRung.foldShape.Q =
    shield3bOutJointGeo.src.rows * shield3bOutJointGeo.src.pads := rfl

theorem blkRows_eq : ZK60.B6b.firstRungV2.foldShape.r * ZK60.B6b.firstRungV2.foldShape.Q =
    ZK60.J.Blk.shpAV2.rows * ZK60.J.Blk.shpAV2.pads + ZK60.J.Blk.shpHV2.rows * ZK60.J.Blk.shpHV2.pads := by
  decide

/-- **The joint source pads of the v2 draws** have the installed length and canonical words: `BasePadsOk` of the v2
draws holds with no premise. -/
theorem basePadsOk_S (cs : JFullSaltedCoins rJ tJ rB tB) : BasePadsOk (jInstallFullSaltedDrawsS dBase cs) := by
  refine ⟨?_, ?_⟩
  · rw [jInstallFullSaltedDrawsS_jointPads, idealBaseWords_length]
    exact jointRows_eq
  · rw [jInstallFullSaltedDrawsS_jointPads]
    exact idealBaseWords_canon _

/-- A word list of length `a + b` with canonical words splits into canonical parts of lengths `a` and `b`. -/
theorem take_drop_facts (W : List Fp) (a b : ℕ) (hlen : W.length = a + b) (hc : ∀ w ∈ W, w.v < P64) :
    (W.take a).length = a ∧ (∀ w ∈ W.take a, w.v < P64) ∧ (W.drop a).length = b ∧ (∀ w ∈ W.drop a, w.v < P64) := by
  refine ⟨?_, fun w hw => hc w (List.mem_of_mem_take hw), ?_, fun w hw => hc w (List.mem_of_mem_drop hw)⟩
  · rw [List.length_take, hlen]
    exact Nat.min_eq_left (Nat.le_add_right a b)
  · rw [List.length_drop, hlen, Nat.add_sub_cancel_left]

/-- **Every block's A and H source pads of the v2 draws** have the installed lengths and canonical words:
`BlockPadsOk` of the v2 draws holds with no premise. -/
theorem blockPadsOk_S (cs : JFullSaltedCoins rJ tJ rB tB) : BlockPadsOk (jInstallFullSaltedDrawsS dBase cs) := by
  have h : ∀ k : Fin blocks, _ := fun k => take_drop_facts (idealBaseWords (cs.1.1.2.2 k).2.2.1.1.1)
    (ZK60.J.Blk.shpAV2.rows * ZK60.J.Blk.shpAV2.pads) (ZK60.J.Blk.shpHV2.rows * ZK60.J.Blk.shpHV2.pads)
    ((idealBaseWords_length _).trans blkRows_eq) (idealBaseWords_canon _)
  have hA : ∀ k : Fin blocks, ((jInstallFullSaltedDrawsS dBase cs).compact k).aPads =
      (idealBaseWords (cs.1.1.2.2 k).2.2.1.1.1).take (ZK60.J.Blk.shpAV2.rows * ZK60.J.Blk.shpAV2.pads) :=
    fun _ => rfl
  have hH : ∀ k : Fin blocks, ((jInstallFullSaltedDrawsS dBase cs).compact k).hPads =
      (idealBaseWords (cs.1.1.2.2 k).2.2.1.1.1).drop (ZK60.J.Blk.shpAV2.rows * ZK60.J.Blk.shpAV2.pads) := by
    intro k
    dsimp only [jInstallFullSaltedDrawsS, jInstallSourcePads]
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [hA k]; exact (h k).1
  · rw [hA k]; exact (h k).2.1
  · rw [hH k]; exact (h k).2.2.1
  · rw [hH k]; exact (h k).2.2.2

end Pads

/-! ## 3. The sample facts at S's objects -/

section Facts

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **`JointCoinsOk` at S's sample**, with no premise (the source pads are coins). -/
theorem dSampleS_jointCoins (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    JointCoinsOk (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  obtain ⟨hPair, hUnused, -, hULen, hUCanon⟩ := dDraws_coins dBase cs
  have hP := basePadsOk_S dBase cs
  let P := dInstS Lq hL20 R cfg tok v G cs
  have hStmt : P.statement = R := cfg.hStmt₀
  exact fromAdmissible_jointCoinsOk P (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn)
    (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv) (jInstallFullSaltedDrawsS dBase cs) hPair hUnused hP.padsLen
    hP.padsCanon hULen hUCanon

/-- **The public configuration pins of the v2 configuration** (CFG-1: `inRow = ioOut = 128`, `ioIn = outRow = 130`),
the twin of `SealedFreshS.JConfigPins` on `JDeployedConfigS`. -/
structure JConfigPinsS (cfg : JDeployedConfigS Hdr PB Θ R) : Prop where
  entryFlags : EntryFlags cfg.baseEntry
  keySome : cfg.key.isSome = true
  inLayout : cfg.R₀.inputLayoutOk = true
  outLayout : cfg.R₀.outputLayoutOk = true
  load : ∀ k < blocks, ∃ pub, cfg.R₀.load k = some pub ∧ cfg.R₀.stageOk k pub = true
  layout : ∀ k < blocks, cfg.R₀.layoutOk k = true
  hV : R.inp.V = 131072
  hInRow : cfg.P₀.inRow = 128 ∧ cfg.P₀.ioIn = 130
  hIoOut : cfg.P₀.ioOut = 128 ∧ cfg.P₀.ioIn = 130
  hOutRow : cfg.P₀.ioOut = 128 ∧ cfg.P₀.outRow = 130
  hEmbFold : cfg.P₀.embeddingFold = embFoldL R.inp

include hR hWeights hIn hOut in
/-- **`ShieldInstanceOk` of S's instance** from the pins and the run shape. -/
theorem shieldInstanceOk_SS (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) : ShieldInstanceOk (dInstS Lq hL20 R cfg tok v G cs) := by
  have hS : (dInstS Lq hL20 R cfg tok v G cs).statement = R := cfg.hStmt₀
  exact ⟨by rw [hS]; exact hR, by rw [hS]; exact hWeights, by rw [hS]; exact hIn, by rw [hS]; exact hOut,
    by rw [hS]; exact hPins.hV, hPins.hInRow, hPins.hIoOut, hPins.hOutRow, by rw [hS]; exact hPins.hEmbFold⟩

/-- **`InstalledSampleOk` at S's objects** (run data, start transcript, sample) from the pins alone. -/
theorem installedSampleOk_SS (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    InstalledSampleOk (cfg.runDataAt (liftH G) (dStmtS Lq hL20 R cfg tok v G cs))
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs))
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  let P := dInstS Lq hL20 R cfg tok v G cs
  have hStmt : P.statement = R := cfg.hStmt₀
  obtain ⟨hA, hH, hT, hOA, hOH⟩ := InstalledPremises.fromAdmissible_tables P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDrawsS dBase cs)
  refine ⟨dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs, hA, hH, hT, hOA, hOH,
    hPins.entryFlags, runDataAtS_transcript Lq R cfg G _, ?_, hPins.inLayout, hPins.outLayout, hPins.load,
    hPins.layout⟩
  rw [dT0R_key]
  exact hPins.keySome

/-- **S's token root**: the instance's token root (the statement's salted input root) is the `lrV2` root of S's sample
token table. -/
theorem tokenRoot_S (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    (dInstS Lq hL20 R cfg tok v G cs).tokenRoot =
      rootOfR lrV2 (dInstS Lq hL20 R cfg tok v G cs).H (dInstS Lq hL20 R cfg tok v G cs).stageTag 11
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).token := by
  change honestRootS (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hr cfg.P₀.stageTag hL20)
      (shdP_hrS cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1) =
    rootOfR lrV2 (liftH G) cfg.P₀.stageTag 11
      (shdP_epTable (Hdr := Unit) cfg.P₀.stageTag tok (jInstallFullSaltedDrawsS dBase cs).token)
  rw [HonestSampleData.epTable_hdr (Hdr := Hdr)]
  unfold rootOfR honestRootS
  symm
  refine treeRoot_liftH_eq cfg.P₀.stageTag Lq 6 (le64_of_le20S hL20) (shdP_hr (Hdr := Hdr) cfg.P₀.stageTag hL20) G
    11 _ _ (fun i hi => ?_)
  have hi' : i < (shdP_cin Hdr cfg.P₀.stageTag).N := hi
  unfold leafAtR colLeafR planeLeavesS SaltedMerkleEnc.leafDigest lrV2
  simp only [shdP_epTable, hi, hi', ↓reduceDIte]
  exact liftH_eq G cfg.P₀.stageTag.leaf _ (by
    rw [saltColBytes_length, ((shdP_cin Hdr cfg.P₀.stageTag).column tok _ ⟨i, hi'⟩).2]
    exact shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)

end Facts

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the all-zero `2 × 3` coin array installs `6` canonical pad words. Failure control: a
claimed length of `5` is refused. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 2 → Fin 3 → shdP_K
  premises p := p = fun _ _ => 0
  honestAccepts p := (idealBaseWords p).length = 2 * 3 ∧ (∀ w ∈ idealBaseWords p, w.v < P64) ∧
    (idealBaseWords p).length ≠ 5

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ _ => 0, rfl, idealBaseWords_length _, idealBaseWords_canon _, by rw [idealBaseWords_length]; decide⟩

end ZK60.Lib.SegmentRun.JHonest.SampleSJ
