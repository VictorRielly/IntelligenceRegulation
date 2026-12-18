/-
Profile J v2 (D109), the S bundle's item 8: **`hSide_SE2`'s public premises discharged** (the satisfiability of the
field's public inputs at S, the coordinator's order after J7-io1).

`SWSdS.hSide_SE2` takes, beyond the per-block data, the public premises `hv`, `hp`, `hcan`, `hkey`, `hkO`, `hd0`,
`hcIn`, `hgO`, `h64c`, `hM`, `M ≤ NI`, `6 < nO`, `hlS + |OUT-C part| ≤ NO` and the query bounds `hqI`, `hqO`. Here they
are taken at S's own values:
* `cInS := |IN-C part|.sq`, `gOS := |OUT-C part|.sq` (`708`), `MS := 10 + |IN-C part|.len` (`612`), `NI := MS`,
  `nO := 7`, `NOS := hlS + |OUT-C part|.len`, `kO := cfg.P₀.blockKey` (S's first-opening key, as `OpnOutE2.kO_offS`);
* `h64cS` (`cIn + 28,366 + 708 < 2^64`, from `|IN-C part| = 602`), `hqIS` (`qRIS = 14,695`), `hqOS`
  (`qROS = 1,353,577`), both from `qa < 2^100`;
* **`hSide_SE2P`**: `hSide_SE2` at these values with `hv := PfVS.hvIS`, `hcan := HcanS.hcanS`, `hkey := BatWX.hkeyS`,
  `hkO := OpnOutE2.kO_offS`, `hhf := FarDepSJ.hhf_of_pinS hp`; remaining public inputs: the header pin `hp`, the domain
  facts `hs`, `hL`, the field facts, `hd0`;
* satisfiability of those: **`hpS_deployed`** (`hp`, `hs`, `hL` at the concrete deployed configuration
  `DeployedV2Inst.jDeployedConfigS R`, for every `R`), **`d0S_len`** (a default block source with the lengths
  `111` / `45` exists over any source).

* the per-block pins at ONE `T := BatPin.TS qa = qa + 2^63`: the first rung's (`BatPin`: `absOfS`, `GfS`'s lanes,
  `AfS`, `rAS`, `rHS`, `VfS`, bound `BatPin.pinF_bounded`) and the later rungs' (`SBVl`: `AfS`, `rWB`, `r3fB`, `rBfB`,
  `rMfB`, `VB laterV2` at `laterV2`'s shapes `hLwS`, bound **`pinL_bounded`**: `qa + qPreS + nVL ≤ qa + 2^63`), tags
  `(cfg.pubAt sJ0).tags`; **`hSide_SE2B`**: `hSide_SE2P` at these pins (`hCF`, `hCL`, `hT` discharged).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `qa = 2^100 - 1` both query bounds hold; failure control: at
`qa = 2^102` the IN-C bound fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWSdS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PfVS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HcanS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOutE2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutPadS
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Inst
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPin
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVl
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS JHdrPinS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (qRIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (qROS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsI (opsIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnI (XinSdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnW (XoutSdFVG)
open ZK60.B6b.TowerExec (Role Shp)
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWXw (XwS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SideFitS3 (sQ3 sF3)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FixNXS2 (fixNX2_qRIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdS (xFS xLS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (fOutT)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (vOCS_decOutS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (qPreS qPreS_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPin (GfS hLaS hLhS absOfS AfS rAS rHS VfS TS TS_le pinF_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl (VB rWB r3fB rBfB rMfB nVL blockT_bounded nVL_V2_le)

/-! ## 1. S's public values and their facts -/

section Vals

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- IN-C's squeeze count at S (`hcIn` by `rfl`). -/
abbrev cInS : ℕ := (jIncPart (pDS cfg)).sq

/-- OUT-C's squeeze count at S (`hgO` by `le_rfl`; `708`, `PfVS.pOS_sq`). -/
noncomputable abbrev gOS : ℕ := (jIncPart (pOS cfg)).sq

/-- IN-C's operation bound at S (`hM` by `rfl`; `612`). -/
abbrev MS : ℕ := 10 + (jIncPart (pDS cfg)).len

/-- OUT-C's operation bound at S (`hNO` by `le_rfl`). -/
noncomputable abbrev NOS (sJ0 : ClsStmt Hdr) : ℕ := hlS cfg sJ0 + (jIncPart (pOS cfg)).len

/-- **`h64c` at S**: `cIn + 28,366 + gO < 2^64` (`cIn ≤ 602`, `gO = 708`). -/
theorem h64cS : cInS cfg + 28366 + gOS cfg < 2 ^ 64 := by
  have h1 := OutPadS.part_sq_le (jIncPart (pDS cfg)) (OutPadS.hpsDS cfg)
  rw [SBHs2.pDS_len] at h1
  have h2 : gOS cfg = 708 := PfVS.pOS_sq cfg
  have e : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  show (jIncPart (pDS cfg)).sq + 28366 + gOS cfg < 2 ^ 64
  omega

/-- **`hqI` at S from `qa < 2^100`** (`qRIS = 14,695`). -/
theorem hqIS (qa : ℕ) (hqa : qa < 2 ^ 100) : qa + qRIS cfg + 1 ≤ 2 ^ 102 := by
  rw [fixNX2_qRIS]
  have e : (2 : ℕ) ^ 102 = 4 * 2 ^ 100 := by norm_num
  have e2 : 14696 ≤ 2 ^ 100 := by norm_num
  omega

/-- **`hqO` at S from `qa < 2^100`** (`qROS = 1,353,577`). -/
theorem hqOS (qa : ℕ) (hqa : qa < 2 ^ 100) : qa + qROS + 1 ≤ 2 ^ 102 := by
  unfold qROS
  have e : (2 : ℕ) ^ 102 = 4 * 2 ^ 100 := by norm_num
  have e2 : 1353578 ≤ 2 ^ 100 := by norm_num
  omega

end Vals

/-! ## 2. `hSide_SE2` with the public premises discharged -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (nT : ℕ)
  (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
variable (kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS (cInS cfg) (gOS cfg) kr m2 wB lat k)
  (hW64 : ∀ k, WfS (cInS cfg) (gOS cfg) kr m2 wB lat k ≤ 2 ^ 64) (nI : ℕ)
variable (tags : Role → MTag) (h64 : 64 ≤ Lq) (absOf : QB Lq → Option Dig) {α β α' β' : Type}

include hU hL64 hbij hK in
/-- **`hSide_SE2` AT S'S PUBLIC VALUES** (`kO := cfg.P₀.blockKey`, `cIn := cInS`, `gO := gOS`, `M = NI := MS`,
`nO := 7`, `NO := NOS`): `hv`, `hcan`, `hkey`, `hkO`, `hcIn`, `hgO`, `h64c`, `hM`, `hNI`, `h6`, `hNO`, `hqI`, `hqO` and
`hhf` discharged; the public inputs left are the header pin `hp`, the domain facts `hs`, `hL` and `hd0`
(satisfiable: `hpS_deployed`, `d0S_len`). -/
theorem hSide_SE2P (hp : JHdrPinS cfg.hw) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (nA nH : Fin blocks → ℕ) (hA : ∀ k, 32 + 8 * nA k ≤ Lq) (hH : ∀ k, 32 + 8 * nH k ≤ Lq)
    (Af : Fin blocks → OC (QB Lq) Dig α) (rA rH : Fin blocks → α → Dig) (Vf : Fin blocks → α → OC (QB Lq) Dig β)
    (s2 s3 sB : Fin blocks → Shp) (h2 : ∀ k, 32 + 8 * (s2 k).lanes ≤ Lq)
    (h3 : ∀ k, 32 + 8 * (s3 k).lanes ≤ Lq) (hB : ∀ k, 32 + 8 * (sB k).lanes ≤ Lq)
    (hMk : ∀ k, 32 + 8 * ((sB k).withRole .baseMask).lanes ≤ Lq)
    (Al : Fin blocks → OC (QB Lq) Dig α') (rW r3f rBf rMf : Fin blocks → α' → Dig)
    (Vl : Fin blocks → α' → OC (QB Lq) Dig β') (qa T : ℕ)
    (hCF : ∀ k, ((Af k).bind (Vf k)).Bounded T) (hCL : ∀ k, ((Al k).bind (Vl k)).Bounded T)
    (hqa : qa < 2 ^ 100) (hT : T ≤ qa + 2 ^ 63) (hA0 : A.Bounded qa) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwS
        (XinSdG Lq hL20 R cfg (hhf_of_pinS cfg.hw hp hL20) hs hL U s0 A
          (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP s0 A) nI
          (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S id
          (gOps (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
            (WfS (cInS cfg) (gOS cfg) kr m2 wB lat) hW hW64 cfg.key (Or.inl rfl) (MS cfg)
            (opsIS (MS cfg) (cInS cfg))))
        (XoutSdFVG Lq hL20 R cfg (hhf_of_pinS cfg.hw hp hL20) hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat
          hW hW64 U sJ0 s0 A (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP s0 A) 7
          (NOS cfg sJ0))
        (xFS tags Lq h64 absOf nA nH hA hH Af rA rH Vf) (xLS tags Lq h64 s2 s3 sB h2 h3 hB hMk Al rW r3f rBf rMf Vl) w))
      ≤ (sideN : ℝ≥0∞) * uJ + ((sQ3 * qa + sF3 : ℕ) : ℝ≥0∞) * uJ :=
  SWSdS.hSide_SE2 (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hhf := hhf_of_pinS cfg.hw hp hL20) (hs := hs)
    (hL := hL) (hL64 := hL64) (U := U) (hU := hU) (hbij := hbij) (hK := hK) (sJ0 := sJ0) (d0 := d0) (o0 := o0)
    (nE := nE) (kO := cfg.P₀.blockKey) (nT := nT) (dT := dT) (dA := dA) (dP := dP) (s0 := s0) (A := A)
    (cIn := cInS cfg) (gO := gOS cfg) (kr := kr) (m2 := m2) (wB := wB) (lat := lat) (hW := hW) (hW64 := hW64)
    (NI := MS cfg) (M := MS cfg) (NO := NOS cfg sJ0) (nI := nI) (nO := 7) (tags := tags) (h64 := h64)
    (absOf := absOf)
    (hv := PfVS.hvIS cfg) (hp := hp) (hcan := HcanS.hcanS Lq cfg) (hkey := BatWX.hkeyS cfg sJ0)
    (hkO := OpnOutE2.kO_offS cfg) (hd0 := hd0) (hcIn := rfl) (hgO := le_rfl) (h64c := h64cS cfg) (hM := rfl)
    (hNI := le_rfl) (h6 := by norm_num) (hNO := le_rfl)
    (nA := nA) (nH := nH) (hA := hA) (hH := hH) (Af := Af) (rA := rA) (rH := rH) (Vf := Vf) (s2 := s2) (s3 := s3)
    (sB := sB) (h2 := h2) (h3 := h3) (hB := hB) (hMk := hMk) (Al := Al) (rW := rW) (r3f := r3f) (rBf := rBf)
    (rMf := rMf) (Vl := Vl) (qa := qa) (T := T) (hCF := hCF) (hCL := hCL) (hqa := hqa) (hT := hT) (hA0 := hA0)
    (hqI := hqIS cfg qa hqa) (hqO := hqOS qa hqa)

end AtS

/-! ## 3. Satisfiability of the public inputs left -/

section Sat

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_hdr jDeployedConfigS_dom)

/-- **The header pin and the domain facts hold at the concrete deployed configuration** (every run statement `R`,
every `Lq ≥ 2^20`): `JHdrPinS`, `decodeLink (startMsg domain) = none`, `|startMsg domain| = 86 ≤ Lq`. -/
theorem hpS_deployed (R : ClassifyRunPublicP shieldS0) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) :
    JHdrPinS (jDeployedConfigS R).hw ∧ decodeLink (startMsg (jDeployedConfigS R).domain) = none
      ∧ (startMsg (jDeployedConfigS R).domain).length ≤ Lq := by
  obtain ⟨-, hs, hl⟩ := jDeployedConfigS_dom R
  refine ⟨FarDepSJ.pinS_of_exported _ fun h => ?_, hs, ?_⟩
  · obtain ⟨a, b, c, -⟩ := jDeployedConfigS_hdr R hL20 h
    exact ⟨a, b, c⟩
  · rw [hl]
    have : (86 : ℕ) ≤ 2 ^ 20 := by norm_num
    omega

/-- **`hd0` is satisfiable over any block source**: the default with `111` and `45` zero entries. -/
theorem d0S_len (b : BlockSrc) :
    ∃ d0 : BlockSrc × List Fp2 × List Fp2, d0.1 = b ∧ d0.2.1.length = 111 ∧ d0.2.2.length = 45 :=
  ⟨(b, List.replicate 111 Fp2.zero, List.replicate 45 Fp2.zero), rfl, List.length_replicate, List.length_replicate⟩

end Sat

/-! ## 4. The per-block pins (the first-rung and later-rung objects) at the shared `T := qa + 2^63` -/

section Pins

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (nT : ℕ)
  (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
variable (kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS (cInS cfg) (gOS cfg) kr m2 wB lat k)
  (hW64 : ∀ k, WfS (cInS cfg) (gOS cfg) kr m2 wB lat k ≤ 2 ^ 64) (nI : ℕ)
variable (h64 : 64 ≤ Lq) (P0 : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))

include hL20 in
/-- The later shapes' room (`laterV2`'s W2, W3, BASE data and mask lanes) from `2^20 ≤ Lq`. -/
theorem hLwS : 32 + 8 * laterV2.w2.lanes ≤ Lq ∧ 32 + 8 * laterV2.w3.lanes ≤ Lq ∧ 32 + 8 * laterV2.w4.lanes ≤ Lq
    ∧ 32 + 8 * (laterV2.w4.withRole .baseMask).lanes ≤ Lq := by
  have h2 : 32 + 8 * laterV2.w2.lanes ≤ 2 ^ 20 := by decide
  have h3 : 32 + 8 * laterV2.w3.lanes ≤ 2 ^ 20 := by decide
  have h4 : 32 + 8 * laterV2.w4.lanes ≤ 2 ^ 20 := by decide
  have hm : 32 + 8 * (laterV2.w4.withRole .baseMask).lanes ≤ 2 ^ 20 := by decide
  exact ⟨le_trans h2 hL20, le_trans h3 hL20, le_trans h4 hL20, le_trans hm hL20⟩

/-- **THE PER-BLOCK LATER PINS AT S ARE BOUNDED BY THE SHARED `TS qa`** (block `k`'s prover `AfS … k`, then the later
side verifier `VB laterV2 …` at `laterV2`'s shapes; `qa + qPreS + nVL ≤ qa + 2^63`). -/
theorem pinL_bounded (qa : ℕ) (hP : P0.Bounded qa) (k : Fin blocks) :
    ((AfS Lq cfg sJ0 d0 o0 P0 k).bind (VB laterV2 (cfg.pubAt sJ0).tags Lq h64 laterV2.w2 laterV2.w3 laterV2.w4
      (hLwS Lq hL20).1 (hLwS Lq hL20).2.1 (hLwS Lq hL20).2.2.1 (hLwS Lq hL20).2.2.2)).Bounded (TS qa) := by
  refine (blockT_bounded laterV2 (cfg.pubAt sJ0).tags Lq h64 laterV2.w2 laterV2.w3 laterV2.w4
    (hLwS Lq hL20).1 (hLwS Lq hL20).2.1 (hLwS Lq hL20).2.2.1 (hLwS Lq hL20).2.2.2 P0
    (vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0) (fOutT o0) qa qPreS hP
    (fun b => (vOCS_decOutS_bounded Lq cfg sJ0 d0 o0 b).1) k.1).mono ?_
  have h1 := qPreS_le
  have h2 := nVL_V2_le
  unfold TS
  have e : (2 : ℕ) ^ 25 + 2 ^ 20 ≤ 2 ^ 63 := by norm_num
  omega

include hU hL64 hbij hK in
/-- **`hSide` AT S WITH EVERY PER-BLOCK OBJECT PINNED** (`hSide_SE2P` at the first-rung pins `BatPin` — `absOfS`,
`GfS`'s lanes, `AfS`, `rAS`, `rHS`, `VfS` — and the later pins `SBVl` — `AfS`, `rWB`, `r3fB`, `rBfB`, `rMfB`,
`VB laterV2` at `laterV2`'s shapes — with the tags `(cfg.pubAt sJ0).tags` and ONE `T := TS qa = qa + 2^63`):
`hCF := pinF_bounded`, `hCL := pinL_bounded`, `hT := TS_le`. Public inputs left: `hp`, `hs`, `hL`, `hd0` (satisfiable,
§3), the window widths `hW`, `hW64`, the field facts, and the adversary's budget `P0.Bounded qa`, `A.Bounded qa`,
`qa < 2^100`. -/
theorem hSide_SE2B (hp : JHdrPinS cfg.hw) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (qa : ℕ)
    (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa) (hP0 : P0.Bounded qa) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwS
        (XinSdG Lq hL20 R cfg (hhf_of_pinS cfg.hw hp hL20) hs hL U s0 A
          (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP s0 A) nI
          (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S id
          (gOps (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
            (WfS (cInS cfg) (gOS cfg) kr m2 wB lat) hW hW64 cfg.key (Or.inl rfl) (MS cfg)
            (opsIS (MS cfg) (cInS cfg))))
        (XoutSdFVG Lq hL20 R cfg (hhf_of_pinS cfg.hw hp hL20) hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat
          hW hW64 U sJ0 s0 A (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP s0 A) 7
          (NOS cfg sJ0))
        (xFS (cfg.pubAt sJ0).tags Lq h64 (absOfS Lq cfg hs hL)
          (fun _ => (GfS (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog).a.lanes)
          (fun _ => (GfS (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog).h.lanes)
          (fun _ => hLaS Lq hL20 _ _) (fun _ => hLhS Lq hL20 _ _)
          (AfS Lq cfg sJ0 d0 o0 P0) rAS rHS (VfS Lq cfg sJ0 h64 hL20))
        (xLS (cfg.pubAt sJ0).tags Lq h64 (fun _ => laterV2.w2) (fun _ => laterV2.w3) (fun _ => laterV2.w4)
          (fun _ => (hLwS Lq hL20).1) (fun _ => (hLwS Lq hL20).2.1) (fun _ => (hLwS Lq hL20).2.2.1)
          (fun _ => (hLwS Lq hL20).2.2.2) (AfS Lq cfg sJ0 d0 o0 P0) (fun _ => rWB laterV2) (fun _ => r3fB laterV2)
          (fun _ => rBfB laterV2) (fun _ => rMfB laterV2)
          (fun _ => VB laterV2 (cfg.pubAt sJ0).tags Lq h64 laterV2.w2 laterV2.w3 laterV2.w4
            (hLwS Lq hL20).1 (hLwS Lq hL20).2.1 (hLwS Lq hL20).2.2.1 (hLwS Lq hL20).2.2.2)) w))
      ≤ (sideN : ℝ≥0∞) * uJ + ((sQ3 * qa + sF3 : ℕ) : ℝ≥0∞) * uJ :=
  hSide_SE2P (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hs := hs) (hL := hL) (hL64 := hL64) (U := U)
    (hU := hU) (hbij := hbij) (hK := hK) (sJ0 := sJ0) (d0 := d0) (o0 := o0) (nE := nE) (nT := nT) (dT := dT)
    (dA := dA) (dP := dP) (s0 := s0) (A := A) (kr := kr) (m2 := m2) (wB := wB) (lat := lat) (hW := hW)
    (hW64 := hW64) (nI := nI) (tags := (cfg.pubAt sJ0).tags) (h64 := h64) (absOf := absOfS Lq cfg hs hL)
    (hp := hp) (hd0 := hd0)
    (nA := fun _ => (GfS (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog).a.lanes)
    (nH := fun _ => (GfS (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog).h.lanes)
    (hA := fun _ => hLaS Lq hL20 _ _) (hH := fun _ => hLhS Lq hL20 _ _)
    (Af := AfS Lq cfg sJ0 d0 o0 P0) (rA := rAS) (rH := rHS) (Vf := VfS Lq cfg sJ0 h64 hL20)
    (s2 := fun _ => laterV2.w2) (s3 := fun _ => laterV2.w3) (sB := fun _ => laterV2.w4)
    (h2 := fun _ => (hLwS Lq hL20).1) (h3 := fun _ => (hLwS Lq hL20).2.1) (hB := fun _ => (hLwS Lq hL20).2.2.1)
    (hMk := fun _ => (hLwS Lq hL20).2.2.2) (Al := AfS Lq cfg sJ0 d0 o0 P0) (rW := fun _ => rWB laterV2)
    (r3f := fun _ => r3fB laterV2) (rBf := fun _ => rBfB laterV2) (rMf := fun _ => rMfB laterV2)
    (Vl := fun _ => VB laterV2 (cfg.pubAt sJ0).tags Lq h64 laterV2.w2 laterV2.w3 laterV2.w4
      (hLwS Lq hL20).1 (hLwS Lq hL20).2.1 (hLwS Lq hL20).2.2.1 (hLwS Lq hL20).2.2.2)
    (qa := qa) (T := TS qa) (hCF := pinF_bounded Lq cfg sJ0 d0 o0 h64 hL20 P0 qa hP0)
    (hCL := pinL_bounded (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (sJ0 := sJ0) (d0 := d0) (o0 := o0)
      (h64 := h64) (P0 := P0) (qa := qa) (hP := hP0)) (hqa := hqa) (hT := TS_le qa) (hA0 := hA0)

end Pins

/-! ## Non-vacuity -/

/-- Premises: `qa < 2^100`. Holds: both query bounds at S (`qa + 14,695 + 1 ≤ 2^102`, `qa + 1,353,577 + 1 ≤ 2^102`).
Failure control: at `qa = 2^102` the IN-C bound fails. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises qa := qa < 2 ^ 100
  honestAccepts qa := (qa + 14695 + 1 ≤ 2 ^ 102 ∧ qa + 1353577 + 1 ≤ 2 ^ 102) ∧ ¬ (2 ^ 102 + 14695 + 1 ≤ 2 ^ 102)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨2 ^ 100 - 1, by dsimp only [nonVacuitySpec]; decide, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP
