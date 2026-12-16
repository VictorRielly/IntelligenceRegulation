/-
Route (b1), D110, piece [D], `D2`: the block segments' input-half objects at every admissible input and every Level-1
coin, and their unselected slot facts in segment form.

Block `k` is segment `blkSeg k = k + 1`. Its slot polynomial at slot `t` is J's installed slot polynomial at J's own
block parameters `(shieldConfigR lrV2 P).middle k` and log, on J's block reader `blkRdJ w rnd c hist` at
* the honest block witness `shdU1_blkWitnessAt .. e k` of the input `e`;
* the block randomness and compact coins of `drL1 ω₁`, the draws with the Level-1 coins `ω₁` installed
  (`jInstallFullL1Draws (jInstallEpAndL2Draws dBase ω₁.1 l2₀) ω₁`; the Level-2 coins `l2₀` feed only the `M` fields);
* the slot's answer-read history `loopHist .. (blkBga ..) ..` and definition `loopDf`;
the selected lane's plane at the block's stage and the pair at the selected lane's site.

* `blkSeg`, `segOf_ns`, `drL1`, `pairAt`, `blkW`, `blkBgaU`, `blkB0`, `blkHistU`, `blkDfU`, `blkPlaneL1`, `blkPolyL1`;
* `blkN_eq`, `blkD_eq`: J's block slot variable counts and degrees are `shdP_L2Spec (k + 1)`'s;
* **`blkPolyL1_unsel`**: at every unselected slot, individual degree, and at the standalone slots `3`, `19`, `20` a
  vanishing cube sum, from the code's block guard and `define` success (both read off an accepted run).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): block `0` is segment `1`; failure control (`nonVacuity_discriminates`):
segment `1` is not IN-C's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2BlkF
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Rd

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand shdU1_layer shdU1_blkPub shdU1_blkWitnessAt)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (blkRdJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec jInstallEpAndL2Draws)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jInstallFullL1Draws)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic jBlkBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn (shieldConfigR_blk_stgSame)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (blkBga blkSlotBase)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (DefOk loopDf loopDf_spec loopHist)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segP segP_slotN)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (pairsL1 srcL1 incTraj incCfg dInst_stmt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkF (blk_lt jMid_endpointLogN jBlk_unsel_facts)

/-! ## 1. Segments and the installed draws -/

/-- Block `k`'s segment. -/
def blkSeg (k : Fin blocks) : Fin 28 := ⟨k.val + 1, by have := blk_lt k; omega⟩

theorem segOf_ns (k : Fin blocks) : shdSegNS (blkSeg k) = 23 := by
  have := blk_lt k
  unfold shdSegNS blkSeg
  rw [ite_eq_right (by simp), ite_eq_right (by simp; omega)]

theorem segP_segOf (k : Fin blocks) : segP (blkSeg k) = cBlkP := by
  have := blk_lt k
  unfold segP blkSeg
  rw [ite_eq_right (by simp), ite_eq_right (by simp; omega)]

/-- Every segment's slot degrees at the fixed schedule are `shdP_L2Spec`'s. -/
theorem segP_slotD : ∀ (s : Fin 28) (t : Fin (shdSegNS s)), slotD (segP s) t.val = (shdP_L2Spec s).d t := by
  decide

section Objects

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The draws with the Level-1 coins `ω₁` installed over `dBase` (the Level-2 coins `l2₀` feed only `M` fields). -/
noncomputable def drL1 (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) : ShieldSample.Draws :=
  jInstallFullL1Draws (jInstallEpAndL2Draws dBase ω₁.1 l2₀) ω₁

/-- The pair at a stage's lane: the Level-1 pair coin at the lane's site. -/
noncomputable def pairAt (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (st : Stage) (ln : Option Lane) : Fp2 :=
  match ln with
  | none => Fp2.zero
  | some l =>
    match st.site l with
    | none => Fp2.zero
    | some i => if h : i < sites then pairsL1 ω₁ ⟨i, h⟩ else Fp2.zero

end Objects

section Blocks

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The honest block `k` witness of the input `e`. -/
noncomputable def blkW (vd : ℕ) (e : AdmissibleFor R vd) (k : Fin blocks) :=
  shdU1_blkWitnessAt R hR hWeights hIn (fun b hb => (hWeights b hb).act0) e.1 ⟨vd, e.2⟩ k.val (blk_lt k)

/-- Block `k`'s `(β, γ, α)` read from the answers. -/
abbrev blkBgaU (u : ℕ → Dig) (k : Fin blocks) : Fp2 × Fp2 × Fp2 :=
  blkBga (.inr (.blkA k)) (.inl (.segM (blkSeg k))) u (jBlkBase + jBlkLen * k.val)

/-- The start of block `k`'s slot loop in the answers. -/
abbrev blkB0 (k : Fin blocks) : ℕ :=
  blkSlotBase (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) (jBlkBase + jBlkLen * k.val)

/-- Block `k`'s slot `t` history read from the answers. -/
noncomputable def blkHistU (vd : ℕ) (u : ℕ → Dig) (k : Fin blocks) (t : ℕ) : Hist :=
  loopHist ((incCfg cfg vd).middle k) u (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 t

/-- Block `k`'s slot `t` definition read from the answers. -/
noncomputable def blkDfU (vd : ℕ) (u : ℕ → Dig) (k : Fin blocks) (t : ℕ) : SlotDef :=
  loopDf ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u (blkBgaU u k).1
    (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 t

/-- The selected lanes' planes of block `k` at the input and the Level-1 pair coins. -/
noncomputable def blkPlaneL1 (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (k : Fin blocks) : Lane → List Fp :=
  ConcreteSlots.scheduledPlane (srcL1 (incTraj hR hWeights hIn vd e) ω₁) (.block k.val)

/-- **J's installed block slot polynomial** at the input, the Level-1 coins and the answers. -/
noncomputable def blkPolyL1 (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (u : ℕ → Dig) (k : Fin blocks) (t : ℕ) :=
  ConcreteSlots.slotPolynomial shdP_U shdP_hbij
    (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN)
    (blkRdJ (blkW hR hWeights hIn vd e k) ((drL1 dBase l2₀ ω₁).block k) ((drL1 dBase l2₀ ω₁).compact k)
      (blkHistU cfg vd u k t))
    (ZK60.J.Blk.selected k.val t) (blkPlaneL1 hR hWeights hIn vd e ω₁ k)
    (pairAt ω₁ (.block k.val) (ZK60.J.Blk.selected k.val t)) t (blkDfU cfg vd u k t)

/-- J's block slot variable counts are `shdP_L2Spec (k + 1)`'s. -/
theorem blkN_eq (P0 : ShieldInstance) (k : Fin blocks) (e : ℕ) (t : Fin (shdSegNS (blkSeg k))) :
    slotN (atLog ((shieldConfigR lrV2 P0).middle k) e) t.val = (shdP_L2Spec (blkSeg k)).n t + 1 := by
  have h := segP_slotN (blkSeg k) t
  rw [segP_segOf] at h
  rw [← h]
  show (slotShape ((shieldConfigR lrV2 P0).middle k) t.val).1 + (slotShape ((shieldConfigR lrV2 P0).middle k) t.val).2.1
    = (slotShape cBlkP t.val).1 + (slotShape cBlkP t.val).2.1
  rw [stg_slotShape (shieldConfigR_blk_stgSame P0 k)]

/-- J's block slot degrees are `shdP_L2Spec (k + 1)`'s. -/
theorem blkD_eq (P0 : ShieldInstance) (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) :
    slotD ((shieldConfigR lrV2 P0).middle k) t.val = (shdP_L2Spec (blkSeg k)).d t := by
  have h := segP_slotD (blkSeg k) t
  rw [segP_segOf] at h
  rw [← h]
  show (slotShape ((shieldConfigR lrV2 P0).middle k) t.val).2.2 = (slotShape cBlkP t.val).2.2
  rw [stg_slotShape (shieldConfigR_blk_stgSame P0 k)]

theorem blkBga_canon (tidA tidM : ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge.JTreeId) (u : ℕ → Dig)
    (base : ℕ) : (blkBga tidA tidM u base).2.2.Canon := by
  simp only [blkBga, ZK60.Lib.SegmentRun.JPrivacy.B1StageProg.bgaOfList]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  exact challengeFp2Of_canon _

/-- **Block `k`'s unselected slot facts at every input and Level-1 coin**: individual degree, and at the standalone
slots `3`, `19`, `20` a vanishing cube sum, from the code's block guard and `define` success. -/
theorem blkPolyL1_unsel (vd : ℕ) (u : ℕ → Dig) (k : Fin blocks)
    (hbad : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC.shieldBad (dInstStatic cfg vd) k (blkBgaU u k) = false)
    (hdef : ∀ j, j < 23 → DefOk ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 j)
    (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : ℕ) (ht : t < 23)
    (hsel : ZK60.J.Blk.selected k.val t = none) :
    IndDegLE (slotD ((incCfg cfg vd).middle k) t) (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k t) ∧
      ((t = 3 ∨ t = 19 ∨ t = 20) → cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k t) = 0) := by
  have hd := loopDf_spec (hdef t ht)
  rw [Nat.zero_add] at hd
  have hb : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC.jBlkTabBad R k.val (blkBgaU u k) = false := by
    rw [← dInst_stmt cfg vd]
    exact hbad
  unfold blkPolyL1
  rw [hsel]
  obtain ⟨h1, h2⟩ := jBlk_unsel_facts (dInstStatic cfg vd) (dInst_stmt cfg vd) hR k (blkW hR hWeights hIn vd e k)
    ((drL1 dBase l2₀ ω₁).block k) ((drL1 dBase l2₀ ω₁).compact k) t ht (blkHistU cfg vd u k t) _
    (blkDfU cfg vd u k t) hd (blkPlaneL1 hR hWeights hIn vd e ω₁ k) (pairAt ω₁ (.block k.val) none)
  exact ⟨h1, fun h3 => h2 h3 (blkBga_canon _ _ u _) hb⟩

end Blocks

/-! ## 3. Non-vacuity -/

/-- Premise: the block index is `0`. Honest: its segment is `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin blocks
  premises k := k.val = 0
  honestAccepts k := (blkSeg k).val = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0, by decide⟩, rfl, rfl⟩

/-- **Failure control**: segment `1` is not IN-C's segment `0`. -/
theorem nonVacuity_discriminates : (blkSeg ⟨0, by decide⟩).val ≠ 0 := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG
