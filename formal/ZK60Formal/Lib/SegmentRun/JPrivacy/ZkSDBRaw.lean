/-
Route (b1), piece [D], the raw block data of the deployed sample at every coin tuple (the first tower-side fact the
assembler's `hdecomp_some` consumes).

The block coin installer (`CompleteNativeCoinsBridge.jBlkL2ToRand`) replaces only the block's `M`-table coins
(`mA`, `mB*`, `mU*`, `mSalts`); the source and the Level-1 installers never touch the block coins. The block's `A`
data rows read only the witness (its PCS-mask rows sit past the data rows), and the `H` data rows read the witness,
the draws and the `u` column `hURaw`. So the data are the same at every coin tuple:

* `taData_congr`, `hValK_congr`, `thData_congr`: the table data read only `aMask` / `aProx` (`A`) and `hMask` /
  `hProx` / `hURaw` (`H`) of the block coins;
* `bow_a_data`, `bow_h_data` (`NativeWiring.blockOfWitness`), `fromAdm_a_data`, `fromAdm_h_data`
  (`ShieldSample.fromAdmissible`): the data at two draw records whose block coins agree on those fields;
* `instS_block_*`: the deployed installer's block coins keep the base record's `aMask` .. `hURaw` (single-sided `rfl`);
* `dss_a_data` / `dss_h_data`: the deployed sample's data at two coin tuples (any rungs) are equal;
* **`raw_a`**, **`raw_h`**: for `y : AdmissibleFor R verdict` and `x := admOf y`, at EVERY coin tuple `cs` (any
  rungs), block `k` and draws `bga`, `((dSampleStatic .. x cs).middle k).a.data = dAOf .. k verdict y` and
  `(((dSampleStatic .. x cs).middle k).h bga).data = dHOf .. k bga verdict y`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): two block coin records that differ in their `M`-table coins (`mSalts`)
but share the data fields give the same `A` table data; failure control: the records are different.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDBDat

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDBRaw

open ZK60 ZK60.Exec ZK60.J
open ZK60.Circuit (GF)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand blkU1TAData blkU1THData blkU1HValK blkU1HUVal)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeSample CompactBlockCoins blockOfWitness ShieldInstance)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBDat (admOf dAOf dHOf smpOf refCoins)

/-! ## 1. The block tables' data fields -/

section Tables

variable {Ly : ShieldLayer} {Pb : ZK60.Block.BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
  (w : BlkU1Witness Ly Pb xIn xOut)

/-- The `A` table data read only `aMask` and `aProx` of the block coins. -/
theorem taData_congr {r r' : BlkU1Rand} (ha : r.aMask = r'.aMask) (hp : r.aProx = r'.aProx) :
    blkU1TAData w r = blkU1TAData w r' := by
  unfold blkU1TAData
  rw [ha, hp]

/-- The `H` plane values read only `hURaw` of the block coins. -/
theorem hValK_congr {r r' : BlkU1Rand} (hu : r.hURaw = r'.hURaw) : blkU1HValK w r = blkU1HValK w r' := by
  unfold blkU1HValK blkU1HUVal
  rw [hu]

/-- The `H` table data read only `hMask`, `hProx` and `hURaw` of the block coins. -/
theorem thData_congr {r r' : BlkU1Rand} (hm : r.hMask = r'.hMask) (hp : r.hProx = r'.hProx)
    (hu : r.hURaw = r'.hURaw) : blkU1THData w r = blkU1THData w r' := by
  unfold blkU1THData
  rw [hValK_congr w hu, hm, hp]

/-- **`A` data of a block sample** at two coin records agreeing on `aMask`, `aProx` (any compact coins). -/
theorem bow_a_data {r r' : BlkU1Rand} (c c' : CompactBlockCoins) (ha : r.aMask = r'.aMask)
    (hp : r.aProx = r'.aProx) : (blockOfWitness w r c).a.data = (blockOfWitness w r' c').a.data := by
  unfold blockOfWitness
  dsimp only
  rw [taData_congr w ha hp]

/-- **`H` data of a block sample** at two coin records agreeing on `hMask`, `hProx`, `hURaw`. -/
theorem bow_h_data {r r' : BlkU1Rand} (c c' : CompactBlockCoins) (hm : r.hMask = r'.hMask)
    (hp : r.hProx = r'.hProx) (hu : r.hURaw = r'.hURaw) (bga : Fp2 × Fp2 × Fp2) :
    ((blockOfWitness w r c).h bga).data = ((blockOfWitness w r' c').h bga).data := by
  unfold blockOfWitness
  dsimp only
  rw [thData_congr w hm hp hu]

end Tables

/-! ## 2. The sample's block data at two draw records -/

/-- The data fields of block `k`'s coins agree in two draw records. -/
structure BlkDataEq (d d' : ShieldSample.Draws) (k : Fin blocks) : Prop where
  aMask : (d.block k).aMask = (d'.block k).aMask
  aProx : (d.block k).aProx = (d'.block k).aProx
  hMask : (d.block k).hMask = (d'.block k).hMask
  hProx : (d.block k).hProx = (d'.block k).hProx
  hURaw : (d.block k).hURaw = (d'.block k).hURaw

section Adm

variable (P : ShieldInstance) (hR : ShieldU1Run P.statement) (hw : ∀ b ∈ P.statement.blks, b.pub.Valid)
  (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid) (tok : shieldS0.Tok → ℕ)
  (hv : classifySpecP P.statement tok = some P.verdict)

theorem fromAdm_middle (d : ShieldSample.Draws) (k : Fin blocks) :
    (ShieldSample.fromAdmissible P hR hw hi ho tok hv d).middle k =
      blockOfWitness (ZK60.HonestShieldU1.shdU1_blkWitnessAt P.statement hR hw hi (fun b hb => (hw b hb).act0) tok
        ⟨P.verdict, hv⟩ k.val k.isLt) (d.block k) (d.compact k) := rfl

theorem fromAdm_a_data {d d' : ShieldSample.Draws} {k : Fin blocks} (h : BlkDataEq d d' k) :
    ((ShieldSample.fromAdmissible P hR hw hi ho tok hv d).middle k).a.data =
      ((ShieldSample.fromAdmissible P hR hw hi ho tok hv d').middle k).a.data := by
  rw [fromAdm_middle, fromAdm_middle]
  exact bow_a_data _ _ _ h.aMask h.aProx

theorem fromAdm_h_data {d d' : ShieldSample.Draws} {k : Fin blocks} (h : BlkDataEq d d' k)
    (bga : Fp2 × Fp2 × Fp2) :
    (((ShieldSample.fromAdmissible P hR hw hi ho tok hv d).middle k).h bga).data =
      (((ShieldSample.fromAdmissible P hR hw hi ho tok hv d').middle k).h bga).data := by
  rw [fromAdm_middle, fromAdm_middle]
  exact bow_h_data _ _ _ h.hMask h.hProx h.hURaw bga

end Adm

/-! ## 3. The deployed installer keeps the block data fields -/

section Inst

variable (d : ShieldSample.Draws) {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain} (cs : JFullSaltedCoins rJ tJ rB tB)
  (k : Fin blocks)

theorem instS_block_aMask : ((jInstallFullSaltedDrawsS d cs).block k).aMask = (d.block k).aMask := rfl
theorem instS_block_aProx : ((jInstallFullSaltedDrawsS d cs).block k).aProx = (d.block k).aProx := rfl
theorem instS_block_hMask : ((jInstallFullSaltedDrawsS d cs).block k).hMask = (d.block k).hMask := rfl
theorem instS_block_hProx : ((jInstallFullSaltedDrawsS d cs).block k).hProx = (d.block k).hProx := rfl
theorem instS_block_hURaw : ((jInstallFullSaltedDrawsS d cs).block k).hURaw = (d.block k).hURaw := rfl

/-- The deployed installer at two coin tuples (any rungs) gives block coins with equal data fields. -/
theorem instS_dataEq {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain} (cs' : JFullSaltedCoins rJ' tJ' rB' tB') :
    BlkDataEq (jInstallFullSaltedDrawsS d cs) (jInstallFullSaltedDrawsS d cs') k :=
  ⟨(instS_block_aMask d cs k).trans (instS_block_aMask d cs' k).symm,
    (instS_block_aProx d cs k).trans (instS_block_aProx d cs' k).symm,
    (instS_block_hMask d cs k).trans (instS_block_hMask d cs' k).symm,
    (instS_block_hProx d cs k).trans (instS_block_hProx d cs' k).symm,
    (instS_block_hURaw d cs k).trans (instS_block_hURaw d cs' k).symm⟩

end Inst

/-! ## 4. The deployed sample's block data at every coin tuple -/

section Dss

variable {Hdr PB Θ : Type} (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)

/-- The deployed sample's `A` data of block `k` are the same at two coin tuples (any rungs). -/
theorem dss_a_data (x : JAdmInput R) {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain} (cs : JFullSaltedCoins rJ tJ rB tB)
    {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain} (cs' : JFullSaltedCoins rJ' tJ' rB' tB')
    (k : Fin blocks) :
    ((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k).a.data =
      ((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs').middle k).a.data := by
  unfold dSampleStatic
  dsimp only
  exact fromAdm_a_data _ _ _ _ _ _ _ (instS_dataEq dBase cs k cs')

/-- The deployed sample's `H` data of block `k` at draws `bga` are the same at two coin tuples (any rungs). -/
theorem dss_h_data (x : JAdmInput R) {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain} (cs : JFullSaltedCoins rJ tJ rB tB)
    {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain} (cs' : JFullSaltedCoins rJ' tJ' rB' tB')
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) :
    (((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k).h bga).data =
      (((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs').middle k).h bga).data := by
  unfold dSampleStatic
  dsimp only
  exact fromAdm_h_data _ _ _ _ _ _ _ (instS_dataEq dBase cs k cs') bga

/-- **Raw block `A` data at every coin tuple**: for `y : AdmissibleFor R verdict` and `x := admOf y`, at every coin
tuple `cs` (any rungs) and block `k`, the run's sample's block `A` data are `dAOf .. k verdict y`. -/
theorem raw_a {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain}
    (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (verdict : ℕ) (y : AdmissibleFor R verdict) (cs : JFullSaltedCoins rJ' tJ' rB' tB') (k : Fin blocks) :
    ((dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).middle k).a.data =
      dAOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k verdict y :=
  dss_a_data R hR hWeights hIn hOut cfg dBase (admOf y) cs (refCoins rJ tJ rB tB) k

/-- **Raw block `H` data at every coin tuple and draws**: `(((dSampleStatic .. (admOf y) cs).middle k).h bga).data =
dHOf .. k bga verdict y`. -/
theorem raw_h {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain}
    (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (verdict : ℕ) (y : AdmissibleFor R verdict) (cs : JFullSaltedCoins rJ' tJ' rB' tB') (k : Fin blocks)
    (bga : Fp2 × Fp2 × Fp2) :
    (((dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).middle k).h bga).data =
      dHOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k bga verdict y :=
  dss_h_data R hR hWeights hIn hOut cfg dBase (admOf y) cs (refCoins rJ tJ rB tB) k bga

end Dss

/-! ## 5. Non-vacuity -/

/-- Two block coin records: `r` and `r` with its `M`-table salts replaced. -/
def nvSwapSalts (r : BlkU1Rand) : BlkU1Rand := { r with mSalts := fun i => if i = 0 then r.mSalts 1 else r.mSalts 0 }

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BlkU1Rand
  premises r := (nvSwapSalts r).aMask = r.aMask ∧ (nvSwapSalts r).aProx = r.aProx
  honestAccepts r := ∀ {Ly : ShieldLayer} {Pb : ZK60.Block.BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut), blkU1TAData w (nvSwapSalts r) = blkU1TAData w r

/-- A block coin record (all-zero coins and salts). -/
noncomputable def nvRand : BlkU1Rand :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => Fp.zero, fun _ => zeroDig, fun _ _ => 0, fun _ _ => 0, fun _ => (0, 0),
    fun _ _ => Fp.zero, fun _ => zeroDig, fun _ _ => Fp2.zero, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun i => if i = 0 then zeroDig else List.Vector.replicate 32 1,
    ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => Fp.zero, fun _ => zeroDig⟩⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨nvRand, ⟨rfl, rfl⟩, fun w => taData_congr w rfl rfl⟩

/-- **Failure control**: the two records are different (their `M`-table salts differ at `0`). -/
theorem nonVacuity_discriminates : nvSwapSalts nvRand ≠ nvRand := by
  intro h
  have h0 := congrFun (congrArg BlkU1Rand.mSalts h) 0
  change (List.Vector.replicate 32 1 : Dig) = zeroDig at h0
  exact absurd h0 (by decide)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDBRaw
