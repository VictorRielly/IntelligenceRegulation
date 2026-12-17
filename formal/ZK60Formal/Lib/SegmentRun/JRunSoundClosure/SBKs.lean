/-
Profile J v2 (D109), lane J7b, the block side of the later-window work at the SUV seal, item 2 at S: **the block
`.later` windows' state `csL` and skeleton `skL` at S's actual objects, and `hskL`, `hpotL`, `hTl` in the exact form
`BatOVF.ksJ7W` takes them** (every `(qa, A)`).

* **`bAS A k`**: block `k`'s prover at the final instance's objects (`SBLs.b4SSw` at `aProj s0 A`, `d0 := SBHs2.d0F
  b0`, `BatHcO`'s block instances);
* the block chain's offsets **`b2aB`**, **`a3B`**, **`b3aB`**, **`aBB`**, **`aPB`** (the census closed forms of
  `SBZo` from the entry `a2 = 1203` at `laterV2`'s shapes) and their order **`ordB`**;
* **`csLS A k`**: `SBKw.csB` at S's objects: prover `bAS A k`, the salted cut readers `CenXSJ.xLatS` / `xLatUS` /
  `xPair0S` at S's tags and `laterV2`'s shapes (exactly the readers `SolLatCoverG.hcLater_prefixG`'s window takes),
  BASE's labels under the block key, zero defaults; generic in the first-rung reader `xF`, rung `J0`, its BAT data
  `a₃F`, `labF`, `nttLog`, `s`, `mw` and the claim terms `tsL` (the labelled block reader, chosen with the facts
  provider); **`skLS A k`**: its skeleton at the empty log;
* **`hskL_S`** (`SBKw.csB_sk`), **`hpotL_S`** (`SBKw.csB_pot`), **`hTl_S`** (`SBKw.hTl_G` at `rfl`, `ordB`), for every
  `(qa, A)` with `1 ≤ qa < 2^100`, `A.Bounded qa`. `hTl_S`'s one remaining input is the claim terms' freezing `hts`
  at a header length `a₁ ≤ 1202` (for a labelled reader `SBLb.tsFrozenG_oRdL`).

No premise carries a conclusion. No probability bound; the cap is `ConstJ.capB .later`, the budget `ConstJ.budB
.later`; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the offsets at `laterV2` are ordered (`ordB`); failure control: the
entry `a2` is not below itself plus W2's head (`b2aB ≤ a2` fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBKw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHcO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBZo
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBKs

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc keyBytes WTerm Shp)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS hLwS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S hW64_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (xLatS xLatUS xPair0S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ budB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXj (TsFrozenG)
open scoped ENNReal

/-! ## 1. The block chain's offsets -/

/-- W2's BAT-tail position: the entry plus W2's head. -/
def b2aB : ℕ := SolLatHeadsS.a2 + (2 + 2 * laterV2.w2.rowVars + (1 + idxCnt laterV2.w2.checks laterV2.w2.checks)
  + (1 + 2 * laterV2.w2.checks))

/-- W3's entry: the entry plus one later rung at W2's shape. -/
def a3B : ℕ := SolLatHeadsS.a2 + SBZo.lN laterV2.w2

def b3aB : ℕ := a3B + (2 + 2 * laterV2.w3.rowVars + (1 + idxCnt laterV2.w3.checks laterV2.w3.checks)
  + (1 + 2 * laterV2.w3.checks))

def aBB : ℕ := a3B + SBZo.lN laterV2.w3 - 1

def aPB : ℕ := aBB + 3

/-- **The offsets are ordered.** -/
theorem ordB : SolLatHeadsS.a2 ≤ b2aB ∧ b2aB ≤ a3B ∧ a3B ≤ b3aB ∧ b3aB ≤ aBB ∧ aBB ≤ aPB := by
  unfold aPB aBB b3aB a3B b2aB SBZo.lN
  omega

/-! ## 2. The state, the skeleton and the three facts at S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (hR : ShieldU1Run R)
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
  (xF : Fin blocks → List (TItem × Dig) → Option (SxF × (Qc → K)))
  (J0 : AdvS Hdr Lq → Fin blocks → JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : Fin blocks → ℕ)
  (labF : Fin blocks → List UInt8) (nttLog : Fin blocks → ℕ) (s : Fin blocks → Shp) (mw : Fin blocks → ℕ)
  (tsL : AdvS Hdr Lq → Fin blocks → List (QB Lq × Dig) → SxF × (Qc → K) → List WTerm)

/-- **Block `k`'s prover at the final instance's objects** (`BatHcO`'s block instances at `aProj s0 A`). -/
noncomputable abbrev bAS (A : AdvS Hdr Lq) (k : Fin blocks) : OC (QB Lq) Dig JOut :=
  (b4SSw Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U jcsEv
    (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
    (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
    (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
    (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
    (RedPn.hL2S hL20) RedPn.e2S k.1).A

/-- **Block `k`'s `.later` state at S** (module header). -/
noncomputable def csLS (A : AdvS Hdr Lq) (k : Fin blocks) (P : List (QB Lq × Dig)) : List (CSub Dig) :=
  SBKw.csB U hbij (xF k) (J0 A k) (a₃F k) (labF k) (nttLog k) (s k) (mw k) (tsL A k) (SBKw.WfL cfg) b2aB a3B b3aB
    (some cfg.P₀.blockKey) aBB aPB (fun _ => true) (fun _ => keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-base-targets")
    (fun _ => True) (fun _ => true) (fun _ => keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-base-masked-pads")
    (bAS Lq hL20 cfg h64 U sJ0 b0 o0 s0 hR A k)
    (xLatS (cfg.pubAt sJ0).tags Lq h64 U laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows
      laterV2.w2.lanes (hLwS Lq hL20).1) (fun _ _ => 0)
    (xLatUS (cfg.pubAt sJ0).tags Lq h64 U laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rows laterV2.w2.lanes
      (hLwS Lq hL20).1) (fun _ => 0)
    (xLatS (cfg.pubAt sJ0).tags Lq h64 U laterV2.w3.role laterV2.w3.codeLog laterV2.w3.rowVars laterV2.w3.rows
      laterV2.w3.lanes (hLwS Lq hL20).2.1) (fun _ _ => 0)
    (xLatUS (cfg.pubAt sJ0).tags Lq h64 U laterV2.w3.role laterV2.w3.codeLog laterV2.w3.rows laterV2.w3.lanes
      (hLwS Lq hL20).2.1) (fun _ => 0)
    (xPair0S (cfg.pubAt sJ0).tags Lq h64 U laterV2.w4.role laterV2.w4.codeLog laterV2.w4.lanes (hLwS Lq hL20).2.2.1)
      (fun _ => 0)
    (xPair0S (cfg.pubAt sJ0).tags Lq h64 U .baseMask laterV2.w4.codeLog (laterV2.w4.withRole .baseMask).lanes
      (hLwS Lq hL20).2.2.2) (fun _ => 0) P

/-- **Block `k`'s `.later` skeleton at S**: the state's skeleton at the empty log. -/
noncomputable def skLS (A : AdvS Hdr Lq) (k : Fin blocks) : List CSk :=
  (csLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A k []).map CSub.sk

/-- **`hskL` AT S**: one skeleton for every block. -/
theorem hskL_S (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa) (k : Fin blocks) :
    skLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A k
      = skLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A ⟨0, by decide⟩ := by
  unfold skLS csLS
  apply SBKw.csB_sk

include hK in
/-- **`hpotL` AT S**: the skeleton's potential is within `budB .later · uJ`. -/
theorem hpotL_S (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa) :
    ((skLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A ⟨0, by decide⟩).map
      (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum ≤ (budB .later : ℝ≥0∞) * uJ := by
  unfold skLS csLS
  exact SBKw.csB_pot (hK := hK) ..

include hK in
/-- **`hTl` AT S** (module header): given the claim terms' freezing at a header length `a₁ ≤ 1202`. -/
theorem hTl_S (a₁ : ℕ) (ha1 : a₁ ≤ SolLatHeadsS.a2 - 1)
    (hts : ∀ (A : AdvS Hdr Lq) (k : Fin blocks), TsFrozenG (xF := xF k) (tsL A k) (SBKw.WfL cfg) (fun _ => false)
      (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
      (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) a₁)
    (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa) (k : Fin blocks) :
    WinOK (BatOkS.fSF Lq hL20 R cfg hdom h64 sJ0) (BatOkS.stpSF Lq R cfg)
      (BatGTL.wLS Lq R cfg sJ0 o0 (csLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A)
        (skLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A) k)
      ((ConstJ.capB .later : ℝ≥0∞) * uJ) SolLatHeadsS.itemCap () :=
  SBKw.hTl_G Lq hL20 R cfg hdom h64 U hbij hK sJ0 o0 (xF k) (J0 A k) (a₃F k) (labF k) (nttLog k) (s k) (mw k)
    (tsL A k) b2aB a3B b3aB (some cfg.P₀.blockKey) aBB aPB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k rfl rfl
    ordB.1 ordB.2.1 ordB.2.2.1 ordB.2.2.2.1 ordB.2.2.2.2 rfl a₁ (hts A k) ha1

end AtS

/-! ## Non-vacuity -/

/-- The offsets at `laterV2` are ordered; failure control: `b2aB ≤ a2` fails (W2's head is not empty). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = b2aB
  honestAccepts n := SolLatHeadsS.a2 ≤ n ∧ ¬ (n ≤ SolLatHeadsS.a2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨b2aB, rfl, show SolLatHeadsS.a2 ≤ b2aB ∧ ¬ (b2aB ≤ SolLatHeadsS.a2) from by
    refine ⟨ordB.1, ?_⟩
    unfold b2aB
    omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBKs
