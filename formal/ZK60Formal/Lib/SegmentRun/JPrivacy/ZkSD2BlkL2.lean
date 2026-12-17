/-
Route (b1), D110, piece [D], `D2`: **the block slot polynomials do not depend on the Level-2 coins**.

Block `k`'s slot polynomial `blkPolyL1` reads the draws `drL1 dBase l2₀ ω₁` only through J's block reader
`blkRdJ w ((drL1 ..).block k) ((drL1 ..).compact k)`, i.e. `readBlock` of `blockOfWitness`, which reads the sample's
`a` and `h` source words alone (never its `mask` table). These read:
* from the block randomness: the `TA` data rows (`blkU1TAData`, rows `< 2280`: witness data; the mask and proximity
  rows read `aMask`, `aProx`) and the `TH` data rows (`blkU1THData`: `blkU1HValK`, whose plane `43` reads `hURaw`;
  mask and proximity rows read `hMask`, `hProx`);
* from the compact coins: `aPairs`, `hPairs`, `aUnused`, `hUnused`.
The Level-2 coins `l2₀` are installed by `jBlkL2ToRand` into `mA`, `mBRe`, `mBIm`, `mURe`, `mUIm`, `mSalts` only (the
`M` table), and into no compact coin. Every read field is therefore the base draw's, at every `l2₀`.

* (reused: `ZkSDBRaw.taData_congr`, `ZkSDBRaw.thData_congr`: the table data read only the named randomness fields);
* `readBlock_congr`, `blkOfW_a`, `blkOfW_h`, `blkRdJ_congr`: J's block reader reads only the `a` / `h` source words;
* `drL1_block_aMask` .. `drL1_block_hURaw`, `drL1_compact`: one-sided normal forms of the read fields of `drL1`;
* `blkRdJ_drL1`: the block reader at `drL1 dBase l2₀ ω₁` is the one at `dBase`'s block draw and `drL1`'s compact
  coins at the base, for every `l2₀`;
* **`blkPolyL1_l2`**: `blkPolyL1` at any two Level-2 coins is the same polynomial (every evaluation point);
* **`blkFL1_l2`**: the same for the segment form `blkFL1`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a block coin record and its copy with only the `M`-table salts changed
give the same block reader; failure control (`nonVacuity_discriminates`): the two records differ.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2BlkH
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDBRaw

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkL2

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Block (BlockPublic)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (CompactBlockCoins NativeBlockSample blockOfWitness)
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (blkRdJ)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec jBlkL2ToRand)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jInstallFullL1Draws)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg drL1 blkPolyL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (blkFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBRaw (taData_congr thData_congr nvSwapSalts nvRand)

/-! ## 1. J's block reader reads only the `a` / `h` source words -/

section Reader

theorem readBlock_congr {K : Type} [Field K] [Algebra GF K] (U : K) (s₁ s₂ : NativeBlockSample)
    (ha : s₁.a = s₂.a) (hh : s₁.h = s₂.h) : readBlock U s₁ = readBlock U s₂ := by
  funext hist c z
  unfold readBlock
  rw [ha, hh]

variable {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
  (w : BlkU1Witness Ly Pb xIn xOut)

theorem blkOfW_a (r₁ r₂ : BlkU1Rand) (c : CompactBlockCoins) (hM : r₁.aMask = r₂.aMask)
    (hP : r₁.aProx = r₂.aProx) : (blockOfWitness w r₁ c).a = (blockOfWitness w r₂ c).a := by
  dsimp only [blockOfWitness]
  rw [taData_congr w hM hP]

theorem blkOfW_h (r₁ r₂ : BlkU1Rand) (c : CompactBlockCoins) (hU : r₁.hURaw = r₂.hURaw)
    (hM : r₁.hMask = r₂.hMask) (hP : r₁.hProx = r₂.hProx) :
    (blockOfWitness w r₁ c).h = (blockOfWitness w r₂ c).h := by
  dsimp only [blockOfWitness]
  rw [thData_congr w hM hP hU]

/-- J's block reader at two block draws agreeing on the five read fields, at the same compact coins. -/
theorem blkRdJ_congr (r₁ r₂ : BlkU1Rand) (c : CompactBlockCoins) (haM : r₁.aMask = r₂.aMask)
    (haP : r₁.aProx = r₂.aProx) (hU : r₁.hURaw = r₂.hURaw) (hhM : r₁.hMask = r₂.hMask)
    (hhP : r₁.hProx = r₂.hProx) : blkRdJ w r₁ c = blkRdJ w r₂ c :=
  readBlock_congr shdP_U _ _ (blkOfW_a w r₁ r₂ c haM haP) (blkOfW_h w r₁ r₂ c hU hhM hhP)

end Reader

/-! ## 2. One-sided normal forms of the read fields of `drL1` -/

section Draws

variable (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (k : Fin blocks)

theorem drL1_block_aMask : ((drL1 dBase l2₀ ω₁).block k).aMask = (dBase.block k).aMask := rfl
theorem drL1_block_aProx : ((drL1 dBase l2₀ ω₁).block k).aProx = (dBase.block k).aProx := rfl
theorem drL1_block_hURaw : ((drL1 dBase l2₀ ω₁).block k).hURaw = (dBase.block k).hURaw := rfl
theorem drL1_block_hMask : ((drL1 dBase l2₀ ω₁).block k).hMask = (dBase.block k).hMask := rfl
theorem drL1_block_hProx : ((drL1 dBase l2₀ ω₁).block k).hProx = (dBase.block k).hProx := rfl

/-- The compact coins of `drL1` are the Level-1 installation's over the base draws. -/
theorem drL1_compact : (drL1 dBase l2₀ ω₁).compact k = (jInstallFullL1Draws dBase ω₁).compact k := rfl

/-- **The block reader at `drL1` is the base block draw's**, at every Level-2 coin `l2₀`. -/
theorem blkRdJ_drL1 {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) :
    blkRdJ w ((drL1 dBase l2₀ ω₁).block k) ((drL1 dBase l2₀ ω₁).compact k) =
      blkRdJ w (dBase.block k) ((jInstallFullL1Draws dBase ω₁).compact k) := by
  rw [drL1_compact]
  exact blkRdJ_congr w _ _ _ (drL1_block_aMask dBase l2₀ ω₁ k) (drL1_block_aProx dBase l2₀ ω₁ k)
    (drL1_block_hURaw dBase l2₀ ω₁ k) (drL1_block_hMask dBase l2₀ ω₁ k) (drL1_block_hProx dBase l2₀ ω₁ k)

end Draws

/-! ## 3. The laws -/

section Laws

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **BLK-L2 (uncast)**: J's installed block slot polynomial is the same at any two Level-2 coins. -/
theorem blkPolyL1_l2 (l2a l2b : ShdL2Coins GF shdP_K shdP_L2Spec) (vd : ℕ) (e : AdmissibleFor R vd)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (u : ℕ → Dig) (k : Fin blocks) (t : ℕ) :
    blkPolyL1 hR hWeights hIn cfg dBase l2a vd e ω₁ u k t = blkPolyL1 hR hWeights hIn cfg dBase l2b vd e ω₁ u k t := by
  unfold blkPolyL1
  rw [blkRdJ_drL1 dBase l2a ω₁ k, blkRdJ_drL1 dBase l2b ω₁ k]

/-- **BLK-L2**: block `k`'s segment slot polynomial is the same at any two Level-2 coins. -/
theorem blkFL1_l2 (l2a l2b : ShdL2Coins GF shdP_K shdP_L2Spec) (vd : ℕ) (u : ℕ → Dig) (y : AdmissibleFor R vd)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) :
    blkFL1 hR hWeights hIn cfg dBase l2a vd u y ω₁ k t = blkFL1 hR hWeights hIn cfg dBase l2b vd u y ω₁ k t := by
  funext z
  unfold blkFL1
  rw [blkPolyL1_l2 hR hWeights hIn cfg dBase l2a l2b]

end Laws

/-! ## 4. Non-vacuity -/

/-- Premise: a block coin record and its copy with only the `M`-table salts changed (an `M`-only change, as a Level-2
install is) agree on the five fields the block reader reads. Honest: J's block reader is the same at both, at every
witness and compact coins. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BlkU1Rand
  premises r := (nvSwapSalts r).aMask = r.aMask ∧ (nvSwapSalts r).aProx = r.aProx ∧
    (nvSwapSalts r).hURaw = r.hURaw ∧ (nvSwapSalts r).hMask = r.hMask ∧ (nvSwapSalts r).hProx = r.hProx
  honestAccepts r := ∀ {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (c : CompactBlockCoins), blkRdJ w (nvSwapSalts r) c = blkRdJ w r c

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨nvRand, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun w c => blkRdJ_congr w _ _ c rfl rfl rfl rfl rfl⟩

/-- **Failure control**: the two records are different (their `M`-table salts differ at `0`). -/
theorem nonVacuity_discriminates : nvSwapSalts nvRand ≠ nvRand :=
  ZK60.Lib.SegmentRun.JPrivacy.ZkSDBRaw.nonVacuity_discriminates

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkL2
