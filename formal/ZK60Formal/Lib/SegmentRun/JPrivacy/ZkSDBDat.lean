/-
Route (b1), piece [D], the block census's data readers and its balance premise `hBal` at the deployed run.

* `admOf d`: an input of verdict `verdict` as an admissible input; `refCoins`: the reference coin tuple (the one
  `jAccepts` runs on);
* **`smpOf .. d`**: the deployed sample of input `d` at the reference coins (`B1RunProg.dSampleStatic`, the run's sample);
  **`dAOf .. k verdict d`**, **`dHOf .. k bga verdict d`**: block `k`'s `A` data and `H` data (at draws `bga`) of
  input `d`;
* `blkBgaAt u k`: block `k`'s `(β, γ, α)` draws in the whole run (as `ZkSDBSel.blkSelC` reads them);
* `wAt_dataC`, **`balSum_dataC`**: a point-free balance reads the canonical data words `dataC` as it reads the source
  (through `toGF`, any data length);
* `bal_lsc` (the selection's balance is the block configuration's), **`lsc_R`**: at rule `lrV2` the block balance is
  the closed claim `logupSumW16 c0` (`ClaimsRJ.jPkR_logupJ`, rule-lr side);
* **`hBal_at`**: at every answer vector, block, verdict, input and draws, the balance of `blkSelOf ..` reads `0` on the
  input's `H` data: `BlkBalTrueJ.hBal_fromAdmissible` (any `(β, γ, α)`) with the v1 side brought to the same closed
  claim by `BlkBalJ.blk_sum_eq` (one-sided bridges; no v1 / rule-lr definitional check).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a non-canonical word and its canonical form read the same field
element; failure control: they are different words.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDBSel

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDBDat

open ZK60 ZK60.Exec ZK60.J
open ZK60.ProtocolClassify (shdP_K shdP_U abLabShape)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeSample)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout SourceWords shieldH legacyWord)
open ZK60.Lib.SegmentRun.JHonest.BlkReadJ (wAt)
open ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ (balSum)
open ZK60.Lib.SegmentRun.JHonest.BlkBalTrueJ (hBal_fromAdmissible)
open ZK60.Lib.SegmentRun.JTowerSound.DySplit (dataPart_ok)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic verdictOf jBlkBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkLen)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (blkBga)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSite (dataC canonW)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSel (blkSelOf)
open private dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

/-! ## 1. The data readers -/

/-- An input of verdict `verdict` as an admissible input. -/
def admOf {R : ClassifyRunPublicP shieldS0} {verdict : ℕ} (d : AdmissibleFor R verdict) : JAdmInput R :=
  ⟨d.1, by rw [d.2]; rfl⟩

/-- The reference coin tuple (`jAccepts`'s). -/
noncomputable def refCoins (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung)
    (tB : Fin blocks → JBlkTailChain) : JFullSaltedCoins rJ tJ rB tB :=
  Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))

section Readers

variable {Hdr PB Θ : Type} (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **The deployed sample of input `d`** at the reference coins. -/
noncomputable def smpOf (verdict : ℕ) (d : AdmissibleFor R verdict) : NativeSample :=
  dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf d) (refCoins rJ tJ rB tB)

/-- **Block `k`'s `A` data of input `d`.** -/
noncomputable def dAOf (k : Fin blocks) (verdict : ℕ) (d : AdmissibleFor R verdict) : List Fp :=
  ((smpOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB verdict d).middle k).a.data

/-- **Block `k`'s `H` data of input `d`** at draws `bga`. -/
noncomputable def dHOf (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) (verdict : ℕ) (d : AdmissibleFor R verdict) :
    List Fp :=
  (((smpOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB verdict d).middle k).h bga).data

end Readers

/-- **Block `k`'s `(β, γ, α)` draws in the whole run.** -/
def blkBgaAt (u : ℕ → Dig) (k : Fin blocks) : Fp2 × Fp2 × Fp2 :=
  blkBga (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) u
    (jBlkBase + jBlkLen * k.val)

/-! ## 2. The balance reads the canonical data words as it reads the source -/

theorem canonW_toGF (w : Fp) : (canonW w).toGF = w.toGF := Fp.toGF_ofGF _

theorem wAt_dataC (g : SourceLayout) (v : SourceWords) {i : ℕ} (hi : i < g.messageWords) :
    (wAt g ⟨dataC g v.data, [], []⟩ i).toGF = (wAt g v i).toGF := by
  unfold wAt legacyWord
  rw [ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_left_of_eq_true _ _ (eq_true hi)]
  unfold dataC
  rw [List.getElem?_ofFn]
  simp only [hi, ↓reduceDIte, Option.getD_some]
  rw [canonW_toGF, ← List.getD_eq_getElem?_getD]

/-- **A point-free balance reads the canonical data words as it reads the source.** -/
theorem balSum_dataC (g : SourceLayout) (v : SourceWords) (ps : List Block.ZPart)
    (terms : List (List ZK60.B6b.TowerExec.TermJ)) (hmap : ps.mapM (fun p => dataPart g p false) = some terms) :
    balSum shdP_U g ⟨dataC g v.data, [], []⟩ ps = balSum shdP_U g v ps := by
  unfold balSum
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨t, ht⟩ := ZkSDBSite.mapM_isSome _ ps terms hmap p hp
  have hb := (dataPart_ok ht).1
  refine congrArg _ (Finset.sum_congr rfl fun d hdm => ?_)
  have := Finset.mem_range.mp hdm
  rw [wAt_dataC g v (by omega)]

/-! ## 3. The block balance at the deployed run -/

/-- The selection's balance is the block configuration's. -/
theorem bal_lsc {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig) (k : Fin blocks) :
    (blkSelOf cfg hx0 v k).bal =
      ((shieldConfigR lrV2 (dInstStatic cfg (verdictOf (Classical.choice hx0)))).middle k).logupSumClaim := rfl

/-- **At rule `lrV2` the block balance is the closed claim `logupSumW16 c0`** (rule-lr side). -/
theorem lsc_R (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((shieldConfigR lrV2 P).middle k).logupSumClaim = Exec.Block.DefW16.logupSumW16 Exec.Block.Join.W16U1.c0 :=
  ClaimsRJ.jPkR_logupJ lrV2 _ _ _ _ _ _

/-- **`hBal` at the deployed run**: block `k`'s balance read on the `H` data of every input, at every draws `bga`,
is `0`. -/
theorem hBal_at {Hdr PB Θ : Type} (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
    (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig) (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2)
    (verdict : ℕ) (d : AdmissibleFor R verdict) :
    balSum shdP_U shieldH ⟨dataC shieldH (dHOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k bga verdict d), [], []⟩
      (blkSelOf cfg hx0 v k).bal.parts = 0 := by
  rw [bal_lsc, lsc_R]
  obtain ⟨terms, hterms⟩ := Option.isSome_iff_exists.mp BlkBalJ.bal_terms
  unfold dHOf
  rw [balSum_dataC shieldH _ _ terms hterms]
  let P := dInstStatic cfg (verdictOf (admOf d))
  have hR' : ShieldU1Run P.statement := cfg.hStmt₀.symm ▸ hR
  have h1 := hBal_fromAdmissible P hR' (cfg.hStmt₀.symm ▸ hWeights) (cfg.hStmt₀.symm ▸ hIn)
    (cfg.hStmt₀.symm ▸ hOut) d.1 (cfg.hStmt₀.symm ▸ B1RunProg.hvOf (admOf d))
    (DeployedV2.jInstallFullSaltedDrawsS dBase (refCoins rJ tJ rB tB)) k bga.1 bga.2.1 bga.2.2
  rw [BlkBalJ.blk_sum_eq P hR' k] at h1
  exact h1

/-! ## 4. Non-vacuity -/

/-- A non-canonical word (`2^64 - 1`, above the field size) and its canonical form. -/
def nvW : Fp := ⟨0xFFFFFFFFFFFFFFFF⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ nvW.v < P64
  honestAccepts _ := (canonW nvW).toGF = nvW.toGF

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), show ¬ nvW.v < P64 by decide, canonW_toGF nvW⟩

/-- **Failure control**: the canonical form is a different word. -/
theorem nonVacuity_discriminates : canonW nvW ≠ nvW := by
  intro h
  have h1 : (canonW nvW).v < P64 := ZkSDBSite.ofGF_lt _
  rw [h] at h1
  exact absurd h1 (by decide)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDBDat
