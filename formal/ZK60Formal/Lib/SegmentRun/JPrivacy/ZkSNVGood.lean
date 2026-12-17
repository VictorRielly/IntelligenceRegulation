/-
Route (b1), piece [D]: **the good branches are taken at the admitted deployed run** (corollaries of
`ZkSNVAcc.exists_jAccepts_adm`).

* `vJ_castV`: an answer vector read over `B`'s `Fin k` (`castV (B.hk W).symm`) reads back as itself through `vJ`;
* `goodAt_castV`: an accepted answer vector gives `ZkSD2Asm.goodAt` at its cast, for every piece-[B] input `B`;
* `GoodBranches B .. W v h`: the three `_pos` equations at `v` (`ZkSDTowAt.towSideAt_J_pos`,
  `ZkSDTowAt.towSideAt_Bk_pos`, `ZkSD2Asm.d2At_pos`); `goodBranches` proves them at every accepted `v`;
* **`exists_goodBranches_adm`**: at `Lq = 2^20`, `R := admRunS`, `cfg := jDeployedConfigS admRunS`, every public draw,
  every rung choice, every piece-[B] input `B` and every `W`, there is an answer vector `v` with `goodAt B .. W v`, at
  which the joint census, every block census and every segment's `D2` data are the actual (non-idle) ones;
* **`exists_goodBranches_bPartAdm`**: the same at the constructed piece-[B] input `ZkSAInst.bPartAdm` (`jB1FM`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the admitted input, the good branches are taken at `bPartAdm`.
Failure controls (`nonVacuity_discriminates`): the out-of-vocabulary input is no admissible input (the premise fails
there), and `castV` along `rfl` does not commute with a swap of a two-point vector with distinct entries.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSNVAcc
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Asm

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSNVGood

open ZK60 ZK60.Exec ZK60.J
open ZK60.ProtocolClassify (abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA bPartAdm)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (castV vJ towSideAt jReadersAt towSideAt_J_pos towSideAt_Bk_pos)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt d2At d2At_pos pubOfV inpAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admFit admSh exists_jAccepts_adm)

/-! ## 1. Generic: an accepted vector gives the good branches -/

section Gen

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg)

/-- An answer vector read over `B`'s `Fin k` reads back as itself through `vJ`. -/
theorem vJ_castV (W : Unit) (v0 : Fin jZKShape.pts → Dig) : vJ B W (castV (B.hk W).symm v0) = v0 :=
  funext fun _ => rfl

/-- **An accepted answer vector gives the branch condition** at its cast. -/
theorem goodAt_castV (W : Unit) (v0 : Fin jZKShape.pts → Dig)
    (h : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v0) :
    goodAt B hdom hsh hx0 W (castV (B.hk W).symm v0) := by
  show jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W (castV (B.hk W).symm v0))
  rw [vJ_castV B W v0]
  exact h

/-- **The good branches at `v`**: the joint census, every block census and every segment's `D2` data are the actual
ones (the `_pos` equations of `towSideAt` and `d2At`). -/
def GoodBranches (W : Unit) (v : Fin (B.FM W).k → Dig) (h : goodAt B hdom hsh hx0 W v) : Prop :=
  (∀ verdict : ℕ, (towSideAt B hdom hsh hx0).J W v verdict =
      ZkSDJCen.jointCensusOf ((jReadersAt B hdom hsh hx0).u W v) ZkSDRead.jointBase
        ((jReadersAt B hdom hsh hx0).Sel W v) ((jReadersAt B hdom hsh hx0).hsel W v h)
        ((jReadersAt B hdom hsh hx0).msg verdict) ((jReadersAt B hdom hsh hx0).hmsg verdict)) ∧
  (∀ (verdict : ℕ) (k : Fin blocks), (towSideAt B hdom hsh hx0).Bk W v verdict k =
      ZkSDBCen.blkCensusOf k (extend (vJ B W v)) (ZkSDRead.blkBase k) (ZkSDBSel.blkSelOf cfg hx0 (vJ B W v) k)
        (ZkSDBSel.blkSelOf_ok Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) h k)
        (ZkSDBDat.dAOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k verdict)
        (ZkSDBDat.dHOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)
          verdict)
        (ZkSDBDat.hBal_at R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hx0 (vJ B W v) k
          (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) verdict)) ∧
  (∀ (verdict : ℕ) (s : Fin 28), d2At B hdom hsh hx0 hPins W v verdict s =
      ZkSD2Pub.segL2 (pubOfV B hdom hsh hx0 W v h s) (inpAt B hdom hsh hx0 hPins W v h verdict s))

/-- The good branches hold at every accepted `v`. -/
theorem goodBranches (W : Unit) (v : Fin (B.FM W).k → Dig) (h : goodAt B hdom hsh hx0 W v) :
    GoodBranches B hdom hsh hx0 hPins W v h :=
  ⟨fun verdict => towSideAt_J_pos B hdom hsh hx0 W v verdict h,
    fun verdict k => towSideAt_Bk_pos B hdom hsh hx0 W v verdict k h,
    fun verdict s => d2At_pos B hdom hsh hx0 hPins W v verdict s h⟩

/-- **An accepted answer vector gives the good branches** for every piece-[B] input. -/
theorem exists_goodBranches_of (W : Unit)
    (hacc : ∃ v0, jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v0) :
    ∃ (v : Fin (B.FM W).k → Dig) (h : goodAt B hdom hsh hx0 W v), GoodBranches B hdom hsh hx0 hPins W v h := by
  obtain ⟨v0, h0⟩ := hacc
  have hg := goodAt_castV B hdom hsh hx0 W v0 h0
  exact ⟨_, hg, goodBranches B hdom hsh hx0 hPins W _ hg⟩

end Gen

/-! ## 2. At the admitted deployed run -/

/-- **THE GOOD BRANCHES ARE TAKEN AT THE ADMITTED DEPLOYED RUN**: at `Lq = 2^20`, `R := admRunS`,
`cfg := jDeployedConfigS admRunS`, for every public draw, rung choice, piece-[B] input `B` and `W`. -/
theorem exists_goodBranches_adm (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr := Unit) (PB := Dig) (Θ := Unit) (2 ^ 20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (hx0 : Nonempty (JAdmInput admRunS)) (W : Unit) :
    ∃ (v : Fin (B.FM W).k → Dig) (h : goodAt B admDom admSh hx0 W v),
      GoodBranches B admDom admSh hx0 CompleteSVJ.jConfigPinsS_adm W v h :=
  exists_goodBranches_of B admDom admSh hx0 CompleteSVJ.jConfigPinsS_adm W
    (exists_jAccepts_adm dBase rJ tJ rB tB hx0)

/-- **The same at the constructed piece-[B] input** `bPartAdm` (`jB1FM` at the admitted run). -/
theorem exists_goodBranches_bPartAdm (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (W : Unit) :
    ∃ (v : Fin ((bPartAdm (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
        admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit
        ⟨admX⟩).FM W).k → Dig)
      (h : goodAt (bPartAdm (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
        admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit
        ⟨admX⟩) admDom admSh ⟨admX⟩ W v),
      GoodBranches (bPartAdm (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
        admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit
        ⟨admX⟩) admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v h :=
  exists_goodBranches_adm dBase rJ tJ rB tB _ ⟨admX⟩ W

/-! ## Non-vacuity -/

/-- Premise: the admitted input `admTokS` of `admRunS`. Honest: at every public draw and rung choice, the good
branches are taken at the constructed piece-[B] input. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (W : Unit),
    ∃ (v : Fin ((bPartAdm (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
        admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit
        ⟨x⟩).FM W).k → Dig)
      (h : goodAt (bPartAdm (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
        admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit
        ⟨x⟩) admDom admSh ⟨x⟩ W v),
      GoodBranches (bPartAdm (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
        admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit
        ⟨x⟩) admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v h

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨admX, rfl, fun dBase rJ tJ rB tB W => exists_goodBranches_bPartAdm dBase rJ tJ rB tB W⟩

/-- **Failure controls**: no admissible input of `admRunS` is the out-of-vocabulary input (the premise fails there),
and the cast `castV` along `rfl` is a reindexing: a two-point vector with distinct entries differs from its swap. -/
theorem nonVacuity_discriminates :
    (∀ x : JAdmInput admRunS, x.1 ≠ oobTokS) ∧
    castV (rfl : (2 : ℕ) = 2) ZkSDTowAt.nvV ≠ fun i => ZkSDTowAt.nvV (Fin.rev i) :=
  ⟨ZkSNVAcc.nonVacuity_discriminates.1, ZkSDTowAt.nonVacuity_discriminates⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSNVGood
