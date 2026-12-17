/-
Profile J v2 (D109), the reduction lane: **the dry run with the block D data at S (`dry6_badSUV`), the final theorem at
SUV (`soundSUV`) and the satisfiability of its public premises at `jZeroRun`**.

* **`dry6_badSUV`**: the J7c route `SWRepB.dry5_badSUV` (O at the pass's own anchor and plan listings) with this lane's
  items: `hs := hs_of_domS hdom`, `hL := hL_of_domS hdom hL20`, `kc := KcS.kcS … (XsS …) (RpS …) (BpS …)` (the
  continuation NoTraceC at S is proved for, `RedDcI.noTraceC_S`), `ff := FarDepSJ.farFactsS_pin … (HcanS.hcanS …)`,
  `O' := RedOq.J7OthQ.toP O hU bVE2S hvS (aProj_bounded s0 hA0) RedFin.hVS`, and the block D data at S's actual
  objects: `RD := RedPn.rdS (cfg.pubAt sJ0).tags Lq h64` (PIN `kr = 7`), `Rm := SBPo3.RmS U cfg.P₀.stageTag Lq h64`,
  `msX := SBFm.msXS U cfg.P₀.stageTag Lq h64` (the salted mask extraction), `hlin := SBPo3.hlinS …`,
  `hL2 := RedPn.hL2S hL20`, `e2 := RedPn.e2S` (W2's accounting radius). A definition whose type is the theorem; its
  binder list is the punch list.
* **`soundSUV`**: the same statement as a theorem.
* **`kSatS`**: a field `K = GF[u]/(u² − 7)` with `hU`, `hbij`, `hK`; **`pubSatSUV`**: every public premise of
  `soundSUV` holds together at `Lq = 2^20`, `R := jZeroRun`, `cfg := jDeployedConfigS jZeroRun`, `qa = 1` and the
  adversary that returns at once.

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the public premises hold at `jZeroRun` (`pubSatSUV`); failure control:
at `Lq = 2^19` the size premise `2^20 ≤ Lq` fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRepB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedFin
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedPn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPo3
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFm
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDry
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Inst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedFx

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)

/-! ## 1. The dry run with the block D data at S -/

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (A : AdvS Hdr Lq) (nI : ℕ) (hR : ShieldU1Run R) (qa : ℕ)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE DRY RUN WITH THE BLOCK D DATA AT S**: `SWRepB.dry5_badSUV` with `hs`, `hL`, `kc`, `ff`, O's seven reduction
fields, `RD := rdS` (PIN `kr = 7`), `Rm := RmS`, `msX := msXS`, `hlin := hlinS`, `hL2`, `e2 := e2S` supplied. A
definition whose type is the theorem; its binder list is the punch list. -/
noncomputable def dry6_badSUV :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB h1 hqa (hA0 : A.Bounded qa) hd0 hPV hVV hEF hPv hnI gS gB hgI hgL hgO hgK O hcR hcT hcA hcP hS hSi
    hB hBi hBT hposN hFn co hcLaterF hcMF hcScF hcRelF hcLkF h0 hio o Zh sH eI sk εmax hoff hWr hw hok =>
  SWRepB.dry5_badSUV Lq hL20 R cfg hp (FarDepSJ.hs_of_domS hdom) (FarDepSJ.hL_of_domS hdom hL20) hL64 h64 U hU hbij
    hK sJ0 d0 o0 s0 A nI (KcS.kcS Lq cfg (XsS.XsS Lq cfg) (KcS.RpS Lq hL20 cfg) (KcS.BpS Lq cfg)) hR
    (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
    (SBFm.msXS U cfg.P₀.stageTag Lq h64) (RedPn.hL2S hL20) RedPn.e2S qa
    hWeights hIn hOut dBase rJ tJ rB tB h1 hdom
    (FarDepSJ.farFactsS_pin Lq hL20 hL64 R cfg hdom hp (HcanS.hcanS Lq cfg)) hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB
    hgI hgL hgO hgK
    (RedOq.J7OthQ.toP O hU RDLn.bVE2S
      (fun b => RDLn.vOCSE2S_bounded Lq cfg sJ0 (DecOutS.decOutS Lq cfg) d0 o0 cfg.P₀.blockKey ForestJT.towerDom
        ForestJT.anchorDom ForestJT.planDom (fun b' r x y => DecOutS.decOutS_bounded Lq cfg b' r x y) b)
      (AdaptDeployedJ.aProj_bounded s0 hA0) RedFin.hVS)
    hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn co hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    (SBPo3.hlinS U cfg.P₀.stageTag Lq h64) o Zh sH eI sk εmax hoff hWr hw hok

end Final

/-- **THE FINAL THEOREM AT SUV** (the statement of `dry6_badSUV`): every remaining binder is a public premise, an
adversary budget, or another lane's named item (classified in the lane record). -/
theorem soundSUV : type_of% @dry6_badSUV := @dry6_badSUV

/-! ## 2. The public premises are satisfiable together -/

open Polynomial in
/-- **A field for `K`**: `GF[u]/(u² − 7)` with its root `U` meets `hU`, `hbij` and `hK`. -/
theorem kSatS : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra GF K) (U : K),
    U ^ 2 = algebraMap GF K 7 ∧ Function.Bijective (ZK60.Hiding.fp2 (F := GF) U) ∧ Fintype.card K = gP ^ 2 := by
  have : Fact (Irreducible (X ^ 2 - C 7 : GF[X])) :=
    ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun b hb => seven_not_square b (by rw [← hb]; ring))⟩
  obtain ⟨hfin, hroot⟩ := ZK60.Hiding.adjoinRoot_finrank (F := GF) (κ := 7) seven_not_square
  have hb := ZK60.Hiding.fp2_bijective hfin hroot seven_not_square
  classical
  let _ : Fintype (AdjoinRoot (X ^ 2 - C 7 : GF[X])) := Fintype.ofEquiv (GF × GF) (Equiv.ofBijective _ hb)
  exact ⟨AdjoinRoot (X ^ 2 - C 7 : GF[X]), inferInstance, inferInstance, inferInstance, inferInstance,
    AdjoinRoot.root _, hroot, hb, card_of_pairs gP (Equiv.ofBijective _ hb)⟩

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jZeroRun jZeroRun_shieldU1 jZeroRun_inValid
  jZeroRun_outValid jZeroRun_weightsValid jDeployedConfigS_dom) in
/-- **EVERY PUBLIC PREMISE OF `soundSUV` HOLDS TOGETHER** at `Lq = 2^20`, `R := jZeroRun`,
`cfg := jDeployedConfigS jZeroRun`: the sizes, the run, the configuration pins (`hp`, `hdom`, `hPV`, `hVV`, `hEF`,
`hPv`, `hio`), the replay defaults (`hd0` at every source, `h0` at every core), `hnI`, the budget (`qa = 1`, `h1`, `hqa`,
`hA0` at the adversary that returns at once) and the field (`kSatS`). -/
theorem pubSatSUV :
    (2 ^ 20 ≤ 2 ^ 20 ∧ (2 ^ 20 : ℕ) < 2 ^ 64 ∧ 64 ≤ 2 ^ 20)
      ∧ ShieldU1Run jZeroRun ∧ (∀ b ∈ jZeroRun.blks, b.pub.Valid) ∧ jZeroRun.inp.Valid ∧ jZeroRun.out.Valid
      ∧ JHdrPinS (jDeployedConfigS jZeroRun).hw
      ∧ (jDeployedConfigS jZeroRun).domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes
      ∧ ((jDeployedConfigS jZeroRun).P₀.statement.inp.Valid
        ∧ (jDeployedConfigS jZeroRun).P₀.statement.inp.V = 131072
        ∧ (jDeployedConfigS jZeroRun).P₀.embeddingFold = embFoldL (jDeployedConfigS jZeroRun).P₀.statement.inp
        ∧ (jDeployedConfigS jZeroRun).P₀.statement.out.Valid)
      ∧ (32 ≤ (jDeployedConfigS jZeroRun).P₀.ioIn ∧ 32 ≤ (jDeployedConfigS jZeroRun).P₀.ioOut)
      ∧ (∀ b : BlockSrc, ∃ d0 : BlockSrc × List Fp2 × List Fp2, d0.1 = b ∧ d0.2.1.length = 111 ∧ d0.2.2.length = 45)
      ∧ (∀ c : ZK60.Exec.Block.Core, ∃ o0 : JOut, o0.2 = c ∧ o0.1.1 = [])
      ∧ (∃ nI : ℕ, nI ≤ 32)
      ∧ (∃ (qa : ℕ) (A : AdvS Unit (2 ^ 20)), 1 ≤ qa ∧ qa < 2 ^ 100 ∧ A.Bounded qa)
      ∧ (∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra GF K) (U : K),
          U ^ 2 = algebraMap GF K 7 ∧ Function.Bijective (ZK60.Hiding.fp2 (F := GF) U) ∧ Fintype.card K = gP ^ 2) :=
  ⟨⟨le_rfl, by norm_num, by norm_num⟩, jZeroRun_shieldU1, jZeroRun_weightsValid, jZeroRun_inValid,
    jZeroRun_outValid, (SWSdP.hpS_deployed jZeroRun (2 ^ 20) le_rfl).1, (jDeployedConfigS_dom (R := jZeroRun)).1,
    SWDry.pubSatS, SBIc.ioSatS jZeroRun, SWSdP.d0S_len, fun c => ⟨(([], none), c), rfl, rfl⟩, ⟨0, by norm_num⟩,
    ⟨1, OC.ret (none, Except.error ()), le_rfl, by norm_num, trivial⟩, kSatS⟩

/-! ## Non-vacuity -/

/-- Premise: a query size `Lq` with `2^20 ≤ Lq < 2^64`; honest: `2^20` (with every other public premise,
`pubSatSUV`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L ∧ L < 2 ^ 64
  honestAccepts L := L = 2 ^ 20 ∧ JHdrPinS (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jDeployedConfigS
    ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jZeroRun).hw

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), ⟨le_rfl, by norm_num⟩, rfl, pubSatSUV.2.2.2.2.2.1⟩

theorem nonVacuity_fail : ¬ ((2 : ℕ) ^ 20 ≤ 2 ^ 19) := by norm_num

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedFx
