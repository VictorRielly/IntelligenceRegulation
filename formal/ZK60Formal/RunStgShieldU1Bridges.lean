/-
D63 Item 6, Wave 3B (part 1 — `RunStgShieldU1Bridges.lean`): **W16R2 stage `A`/`H`/`M`, IO, define, and LogUp-sum
run bridges (`ValidW` + `rxDblkG ogW16` + `BadEvW16` + `bxUxVW16`).**

Twins of the R13 stage run bridges (`RunStgShieldClaims`, `RunStgShieldClaimsRun`, `RunStgShieldInAHRun`,
`RunStgShieldTrue`, `RunStgShieldTrueRun`, `RunStgShieldTrIIO`, `RunStgShieldTrOIO`, `RunStgShieldRd`,
`RunStgShieldDefC`, `RunStgShieldInst`, `RunStgShieldIncRun`, `RunStgShieldIncJoin`, `RunStgShieldIncSum`,
`RunStgShieldIncZSRun`, `RunStgShieldOutSum`, `RunStgShieldOutZS`, `RunStgShieldOutZSRun`, `RunStgShieldOutNum`,
`RunStgShieldOutAtN`) lifted from `D.Valid` / `rxDblk` / `ogR13` / `bxUxV` / `EvXR 256...` to W16R2's
`D.ValidW` / `rxDblkG ogW16` / `ogW16` / `bxUxVW16` / `BadEvW16`:

* `bxUxVW16_view`, `wrOSem_rkW16`;
* `ssh_run_AHOW`, `ssh_AHAtOW`, `ssh_run_AHIW`, `ssh_AHAtIW`, `ssh_run_MW`, `ssh_MAtIOW`;
* `ssh_trIIO_runW`, `ssh_trOIO_runW`;
* `ssh_slotStartW`, `ssh_hDICW`, `ssh_hDOW`, `ssh_hDIC_allW`, `ssh_hDO_allW`;
* `stg_r0Dm_of_defW`, `stg_defAlive_of_notR0W`, `stg_inc_def_zeroW`, `stg_outc_def_zeroW`, `stg_outc_def_zero_tauNW`;
* `ssh_run_lscIW`, `shd_incSum_runW`, `shd_zs_runW`, `shd_inc_qt_runW`, `shd_hLI_runW`;
* `ssh_run_lscOW`, `shd_outcSum_runW`, `shd_zsO_runW`, `shd_outc_slots_runNW`, `shd_hLO_runW`.

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/
import ZK60Formal.RunW16ExtractClose
import ZK60Formal.RunStgShieldU1InAlg
import ZK60Formal.RunStgShieldTrOIO
import ZK60Formal.RunStgShieldInAHRun
import ZK60Formal.RunStgShieldTrueRun
import ZK60Formal.RunStgShieldIncSum
import ZK60Formal.RunStgShieldIncZSRun
import ZK60Formal.RunStgShieldOutSum
import ZK60Formal.RunStgShieldOutZSRun
import ZK60Formal.RunStgShieldOutAtN
import ZK60Formal.RunStgShieldInst

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun ZK60.Assembly
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)

/-! ## 1. View & Opening Semantics at W16R2 (`bxUxVW16_view`, `wrOSem_rkW16`) -/

section ViewW16

variable {K : Type} [Field K] [Algebra GF K] (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`bxUxVW16` on the view of a log at a header is the decoded W16R2 extracted matrix of that log at that header.** -/
theorem bxUxVW16_view (R ipos : ℕ) (Lg : List (QB L × Dig)) (hdr : List (TItem × Dig)) :
    bxUxVW16 (K := K) tag L h64 R ipos (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg hdr)
      = decodeRows (encGL (K := K) 14 15 280) 8052
          (Link.UxW tag L h64 key domain hs hL 15 ipos R (N := 2 ^ 15) Lg hdr) := by
  rw [UxW_eq_cut]
  rfl

/-- **A W16R2 closing opening: its claims' semantics (`wrOSem`) in `bxUxVW16`'s form.** -/
theorem wrOSem_rkW16 (U : K) (g : RkGeo) (R ipos : ℕ) (hg : g = rkAt ogW16 R ipos) (nC : ℕ)
    (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ) (lg : List (QB L × Dig)) (hdr : List (TItem × Dig))
    (z : Block.ZClaim) :
    wrOSem U (rkOpen U tag L h64 key domain hs hL g nC clr vpos) lg hdr z
      = claimSem U R 14 280 (decodeRows (encGL (K := K) 14 15 280) 8052
          (Link.UxW tag L h64 key domain hs hL 15 ipos R (N := 2 ^ 15) lg hdr)) z := by
  subst hg
  rfl

end ViewW16

/-! ## 2. Stage `A`/`H` and `M` Run Bridges at W16R2 (`ssh_AHAtOW`, `ssh_AHAtIW`, `ssh_MAtIOW`) -/

section StageAHMW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag)
  {Hdr : Type} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (hL64 : Lq < 2 ^ 64)
  (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
  (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **Stage OUT-C's `A`/`H` claims are true of the run's extracted matrices (W16R2)** at their opening windows,
on an accepted run outside W16R2's `EvXR` with no doomed `rtKAW` entrant. -/
theorem ssh_run_AHOW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (gS : OGeo) (hgS : gS.Ok) (hgSQ : gS.Q ≤ 280)
    (hIA : RkPcsAt U tag gS I.pA) (hIH : RkPcsAt U tag gS I.pH) (hOA : RkPcsAt U tag gS O.pA)
    (hOH : RkPcsAt U tag gS O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD).Dm n (A.runLog G).2 (R.tr G (A.run G))) :
    (∀ z ∈ (rxAcc Win Wout Pk R.pf Lb (Lb + 1)
        ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oA))).claims.a,
      claimSem U O.pA.rows gS.lc gS.Q (decodeRows (encGL (K := K) gS.lc gS.h gS.Q) gS.e (UxC tag Lq h64 gS.h O.pA.rows
        (Block.cutO (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
          (Block.absAt ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oA)) (R.pf.off (Lb + 1) + 2))
          (A.runLog G).2)
        (Block.absAt ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oA)) (R.pf.off (Lb + 1) + 2))))
        z = z.value.toK U)
    ∧ (∀ z ∈ (rxAcc Win Wout Pk R.pf Lb (Lb + 1)
        ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oH))).claims.h,
      claimSem U O.pH.rows gS.lc gS.Q (decodeRows (encGL (K := K) gS.lc gS.h gS.Q) gS.e (UxC tag Lq h64 gS.h O.pH.rows
        (Block.cutO (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
          (Block.absAt ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oH))
            (R.pf.off (Lb + 1) + (2 + (4 + 2)))) (A.runLog G).2)
        (Block.absAt ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oH))
          (R.pf.off (Lb + 1) + (2 + (4 + 2)))))) z = z.value.toK U) := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have hi : Lb + 1 < R.pf.parts.length := by omega
  have hlen : ∀ (a : ℕ), ((R.tr G (A.run G)).take a).length = a → a ≤ (R.tr G (A.run G)).length := by
    intro a h
    rw [List.length_take] at h
    omega
  obtain ⟨⟨oA⟩, ⟨oH⟩⟩ := rx_parts_AHGW (U := U) (gS := gS) (hgS := hgS) (hgSQ := hgSQ) (tag := tag) (h64 := h64)
    (hs := hs) (hL := hL) (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG)
    (outc := outc) (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
    (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
    (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
    (hLb := hLb) (hgeo := hgeo) (Win := Win) (Wout := Wout) (mIn := mIn) (kIn := kIn) (kOut := kOut)
    (base := base) (acc := _) (hacc := rfl) (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout)
    (hX := hX) (i := Lb + 1) (hi := hi) (hIA := hIA) (hIH := hIH) (hOA := hOA) (hOH := hOH) (hBA := hBA) (hBH := hBH)
    (hfIA := hfIA) (hfIH := hfIH) (hfOA := hfOA) (hfOH := hfOH) (hfBA := hfBA) (hfBH := hfBH) (lscIn := lscIn)
    (lscOut := lscOut) (hlscIn := hlscIn) (hlscOut := hlscOut) (hmIn := hmIn) (ps := _) (hps := rfl) (lsc := _)
    (hlsc := rfl)
  have ndA := wr_ndAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD n (A.runLog G).2 (R.tr G (A.run G)) hA (Lb + 1)
    hi hn
  have sA := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) (Lb + 1)).gA
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) (Lb + 1)).nA
    (fun hdr => (rxAcc Win Wout Pk R.pf Lb (Lb + 1) hdr).claims.a) _ (rtW R.pf.sqs) _ (A.runLog G).2 (R.tr G (A.run G))
    (ndA _ List.mem_cons_self) (hlen _ oA.hpl) oA.hpre (by have h := oA.hcnt; rw [← oA.hrd] at h; exact h)
  have sH := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) (Lb + 1)).gH
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) (Lb + 1)).nH
    (fun hdr => (rxAcc Win Wout Pk R.pf Lb (Lb + 1) hdr).claims.h ++ [rxLsc lscIn lscOut Pk Lb (Lb + 1)]) _
    (rtW R.pf.sqs) _ (A.runLog G).2 (R.tr G (A.run G))
    (ndA _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hlen _ oH.hpl) oH.hpre
    (by have h := oH.hcnt; rw [← oH.hrd] at h; exact h)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hv := sA z hz
    simp only [wrOSem, rkOpen, UxW_eq_cut] at hv
    rw [rxPs_out] at hv
    exact hv
  · have hv := sH z (List.mem_append_left _ hz)
    simp only [wrOSem, rkOpen, UxW_eq_cut] at hv
    rw [rxPs_out] at hv
    exact hv

/-- **Stage OUT-C's `A`/`H` claims part on an accepted run (W16R2)** outside W16R2's `EvXR`, no doomed `rtKAW` entrant. -/
theorem ssh_AHAtOW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (gS : OGeo) (hgS : gS.Ok) (hgSQ : gS.Q ≤ 280)
    (hIA : RkPcsAt U tag gS I.pA) (hIH : RkPcsAt U tag gS I.pH) (hOA : RkPcsAt U tag gS O.pA)
    (hOH : RkPcsAt U tag gS O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) :
    StgClaimsAH U key domain (fun _ => (outc (A.run G).1.hdr (A.run G).1.verdict).bp) 2 (R.pf.off (Lb + 1) + 2)
      OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgCsv U tag h64 gS.lc gS.h gS.Q gS.e O.pA.rows O.pH.rows (R.pf.off (Lb + 1) + 2) (R.pf.off (Lb + 1) + 2 + 4 + 2)
        csIO) G (A.runLog G).2 (R.tr G (A.run G)) := by
  obtain ⟨hA', hH'⟩ := ssh_run_AHOW (U := U) (hbij := hbij) (tag := tag) (h64 := h64) (hs := hs) (hL := hL)
    (hL64 := hL64) (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG)
    (outc := outc) (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
    (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
    (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
    (hLb := hLb) (hgeo := hgeo) (gS := gS) (hgS := hgS) (hgSQ := hgSQ) (hIA := hIA) (hIH := hIH) (hOA := hOA)
    (hOH := hOH) (hBA := hBA) (hBH := hBH) (hfIA := hfIA) (hfIH := hfIH) (hfOA := hfOA) (hfOH := hfOH)
    (hfBA := hfBA) (hfBH := hfBH) (Win := Win) (Wout := Wout) (lscIn := lscIn) (lscOut := lscOut) (mIn := mIn)
    (kIn := kIn) (kOut := kOut) (hlscIn := hlscIn) (hlscOut := hlscOut) (hmIn := hmIn) (base := base) (rdx := rdx)
    (eL := eL) (hD := hD) (n := n) (hn := hn) (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout)
    (hX := hX) (hA := hA)
  have hσo : R.σs[Lb + 1]? = some (rtOutcSeg outc outcG pout) := by
    rw [hσ]
    exact rx_getOut _ _ _ _
  have hpo : R.pf.part (Lb + 1) = pout := rx_part_of R (Lb + 1) _ hσo
  have hg : (outc (A.run G).1.hdr (A.run G).1.verdict).bp.geom = (outc (A.run G).1.hdr (A.run G).1.verdict).geom := rfl
  have hpre := O.hpre (A.run G).1.hdr (A.run G).1.verdict
  have hkey : ∀ a, R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre ≤ a →
      ∀ hdr core ch rs, StgRd key domain Lq (fun _ => (outc (A.run G).1.hdr (A.run G).1.verdict).bp) 2
        (R.pf.off (Lb + 1) + 2) OutcV.bga G (R.tr G (A.run G)) hdr core ch rs →
      ∀ acc t', StageFS.stageSlots (liftH G) (outc (A.run G).1.hdr (A.run G).1.verdict).bp 2 OutcV.bga core
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) = .ok (ch, rs, acc, t') →
        rxAcc Win Wout Pk R.pf Lb (Lb + 1) ((R.tr G (A.run G)).take a) = acc := by
    intro a ha hdr core ch rs hrd acc t' hacc
    rw [rxAcc_out]
    show rsAccS (Wout (((R.tr G (A.run G)).take a).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre))).bp 2 OutcV.bga
      (R.pf.off (Lb + 1) + 2) (((R.tr G (A.run G)).take a).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre)) = acc
    rw [List.take_take, min_eq_left ha, hpo, hWout]
    exact ssh_outc_link key domain _ (R.pf.off (Lb + 1) + 2) _ G _ hdr core ch rs hrd (O.hgt _ _)
      (fun k hk => (O.hgeomL _ _ k hk).1) (by rw [← hpre, hg]; omega) acc t' hacc
  have wA : R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre ≤ R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oA := by
    simp only [RtPart.oA]
    omega
  have wH : R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre ≤ R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oH := by
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  refine ssh_AHAt U tag h64 key domain hs hL _ 2 (R.pf.off (Lb + 1) + 2) OutcV.bga gS.lc gS.h gS.Q gS.e O.pA.rows
    O.pH.rows (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oA) (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oH) csIO
    (rxAcc Win Wout Pk R.pf Lb (Lb + 1)) G (A.runLog G).2 (R.tr G (A.run G)) (fun _ => O.hgt _ _) ?_ ?_ hA' ?_ ?_
  · simp only [RtPart.oA]
    omega
  · simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  · rw [show R.pf.off (Lb + 1) + 2 + 4 + 2 = R.pf.off (Lb + 1) + (2 + (4 + 2)) by omega]
    exact hH'
  · intro hdr core ch rs hrd acc t' hacc
    rw [hkey _ wA hdr core ch rs hrd acc t' hacc, hkey _ wH hdr core ch rs hrd acc t' hacc]
    exact ⟨rfl, rfl⟩

/-- **Stage IN-C's `A`/`H` claims are true of the run's extracted matrices (W16R2)** at their opening windows,
on an accepted run outside W16R2's `EvXR` with no doomed `rtKAW` entrant. -/
theorem ssh_run_AHIW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (gS : OGeo) (hgS : gS.Ok) (hgSQ : gS.Q ≤ 280)
    (hIA : RkPcsAt U tag gS I.pA) (hIH : RkPcsAt U tag gS I.pH) (hOA : RkPcsAt U tag gS O.pA)
    (hOH : RkPcsAt U tag gS O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD).Dm n (A.runLog G).2 (R.tr G (A.run G))) :
    (∀ z ∈ (rxAcc Win Wout Pk R.pf Lb 0
        ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oA))).claims.a,
      claimSem U I.pA.rows gS.lc gS.Q (decodeRows (encGL (K := K) gS.lc gS.h gS.Q) gS.e (UxC tag Lq h64 gS.h I.pA.rows
        (Block.cutO (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
          (Block.absAt ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oA)) (R.pf.off 0 + 5))
          (A.runLog G).2)
        (Block.absAt ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oA)) (R.pf.off 0 + 5))))
        z = z.value.toK U)
    ∧ (∀ z ∈ (rxAcc Win Wout Pk R.pf Lb 0
        ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oH))).claims.h,
      claimSem U I.pH.rows gS.lc gS.Q (decodeRows (encGL (K := K) gS.lc gS.h gS.Q) gS.e (UxC tag Lq h64 gS.h I.pH.rows
        (Block.cutO (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
          (Block.absAt ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oH))
            (R.pf.off 0 + (5 + (4 + mIn)))) (A.runLog G).2)
        (Block.absAt ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oH))
          (R.pf.off 0 + (5 + (4 + mIn)))))) z = z.value.toK U) := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have hi : 0 < R.pf.parts.length := by omega
  have hlen : ∀ (a : ℕ), ((R.tr G (A.run G)).take a).length = a → a ≤ (R.tr G (A.run G)).length := by
    intro a h
    rw [List.length_take] at h
    omega
  obtain ⟨⟨oA⟩, ⟨oH⟩⟩ := rx_parts_AHGW (U := U) (gS := gS) (hgS := hgS) (hgSQ := hgSQ) (tag := tag) (h64 := h64)
    (hs := hs) (hL := hL) (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG)
    (outc := outc) (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
    (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
    (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
    (hLb := hLb) (hgeo := hgeo) (Win := Win) (Wout := Wout) (mIn := mIn) (kIn := kIn) (kOut := kOut)
    (base := base) (acc := _) (hacc := rfl) (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout)
    (hX := hX) (i := 0) (hi := hi) (hIA := hIA) (hIH := hIH) (hOA := hOA) (hOH := hOH) (hBA := hBA) (hBH := hBH)
    (hfIA := hfIA) (hfIH := hfIH) (hfOA := hfOA) (hfOH := hfOH) (hfBA := hfBA) (hfBH := hfBH) (lscIn := lscIn)
    (lscOut := lscOut) (hlscIn := hlscIn) (hlscOut := hlscOut) (hmIn := hmIn) (ps := _) (hps := rfl) (lsc := _)
    (hlsc := rfl)
  have ndA := wr_ndAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD n (A.runLog G).2 (R.tr G (A.run G)) hA 0
    hi hn
  have sA := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) 0).gA
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) 0).nA
    (fun hdr => (rxAcc Win Wout Pk R.pf Lb 0 hdr).claims.a) _ (rtW R.pf.sqs) _ (A.runLog G).2 (R.tr G (A.run G))
    (ndA _ List.mem_cons_self) (hlen _ oA.hpl) oA.hpre (by have h := oA.hcnt; rw [← oA.hrd] at h; exact h)
  have sH := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) 0).gH
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) 0).nH
    (fun hdr => (rxAcc Win Wout Pk R.pf Lb 0 hdr).claims.h ++ [rxLsc lscIn lscOut Pk Lb 0]) _
    (rtW R.pf.sqs) _ (A.runLog G).2 (R.tr G (A.run G))
    (ndA _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hlen _ oH.hpl) oH.hpre
    (by have h := oH.hcnt; rw [← oH.hrd] at h; exact h)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hv := sA z hz
    simp only [wrOSem, rkOpen, UxW_eq_cut] at hv
    exact hv
  · have hv := sH z (List.mem_append_left _ hz)
    simp only [wrOSem, rkOpen, UxW_eq_cut] at hv
    exact hv

/-- **Stage IN-C's `A`/`H` claims part on an accepted run (W16R2)** outside W16R2's `EvXR`, no doomed `rtKAW` entrant. -/
theorem ssh_AHAtIW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (gS : OGeo) (hgS : gS.Ok) (hgSQ : gS.Q ≤ 280)
    (hIA : RkPcsAt U tag gS I.pA) (hIH : RkPcsAt U tag gS I.pH) (hOA : RkPcsAt U tag gS O.pA)
    (hOH : RkPcsAt U tag gS O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) :
    StgClaimsAH U key domain (fun ch => (inc (A.run G).1.hdr).bp (incCtx (inc (A.run G).1.hdr).pub ch)) mIn
      (R.pf.off 0 + 5) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgCsv U tag h64 gS.lc gS.h gS.Q gS.e I.pA.rows I.pH.rows (R.pf.off 0 + 5) (R.pf.off 0 + 5 + 4 + mIn) csIO) G
      (A.runLog G).2 (R.tr G (A.run G)) := by
  obtain ⟨hA', hH'⟩ := ssh_run_AHIW (U := U) (hbij := hbij) (tag := tag) (h64 := h64) (hs := hs) (hL := hL)
    (hL64 := hL64) (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG)
    (outc := outc) (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
    (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
    (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
    (hLb := hLb) (hgeo := hgeo) (gS := gS) (hgS := hgS) (hgSQ := hgSQ) (hIA := hIA) (hIH := hIH) (hOA := hOA)
    (hOH := hOH) (hBA := hBA) (hBH := hBH) (hfIA := hfIA) (hfIH := hfIH) (hfOA := hfOA) (hfOH := hfOH)
    (hfBA := hfBA) (hfBH := hfBH) (Win := Win) (Wout := Wout) (lscIn := lscIn) (lscOut := lscOut) (mIn := mIn)
    (kIn := kIn) (kOut := kOut) (hlscIn := hlscIn) (hlscOut := hlscOut) (hmIn := hmIn) (base := base) (rdx := rdx)
    (eL := eL) (hD := hD) (n := n) (hn := hn) (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout)
    (hX := hX) (hA := hA)
  have hσ0 : R.σs[0]? = some (rtIncSeg inc incG cx0 pin) := by rw [hσ]; rfl
  have hp0 : R.pf.part 0 = pin := rx_part_of R 0 _ hσ0
  have hkey : ∀ a, R.pf.off 0 + (R.pf.part 0).pre ≤ a →
      ∀ hdr core ch rs, StgRd key domain Lq (fun ch => (inc (A.run G).1.hdr).bp (incCtx (inc (A.run G).1.hdr).pub ch))
        mIn (R.pf.off 0 + 5) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G (R.tr G (A.run G)) hdr core ch rs →
      ∀ acc t', StageFS.stageSlots (liftH G) ((inc (A.run G).1.hdr).bp (incCtx (inc (A.run G).1.hdr).pub ch)) mIn
          (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) core
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) = .ok (ch, rs, acc, t') →
        (rxAcc Win Wout Pk R.pf Lb 0 ((R.tr G (A.run G)).take a)).claims.a = acc.claims.a
          ∧ (rxAcc Win Wout Pk R.pf Lb 0 ((R.tr G (A.run G)).take a)).claims.h = acc.claims.h := by
    intro a ha hdr core ch rs hrd acc t' hacc
    have e1 : rxAcc Win Wout Pk R.pf Lb 0 ((R.tr G (A.run G)).take a)
        = rsAccInc (inc (A.run G).1.hdr) (R.pf.off 0 + 5) ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).pre)) := by
      show rsAccInc (Win (((R.tr G (A.run G)).take a).take (R.pf.off 0 + (R.pf.part 0).pre))) (R.pf.off 0 + 5)
          (((R.tr G (A.run G)).take a).take (R.pf.off 0 + (R.pf.part 0).pre)) = _
      rw [List.take_take, min_eq_left ha, hp0, hWin]
    rw [e1]
    exact ssh_inc_link_ah key domain (inc (A.run G).1.hdr) mIn (R.pf.off 0 + 5) _ (hmIn _) G _ hdr core ch rs hrd
      (I.hgt _) (fun cx k hk => (I.hgeomL _ cx k hk).1)
      (fun cx => by rw [hp0, ← I.hpre (A.run G).1.hdr cx, hmIn]; omega) acc t' hacc
  have wA : R.pf.off 0 + (R.pf.part 0).pre ≤ R.pf.off 0 + (R.pf.part 0).oA := by
    simp only [RtPart.oA]
    omega
  have wH : R.pf.off 0 + (R.pf.part 0).pre ≤ R.pf.off 0 + (R.pf.part 0).oH := by
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  refine ssh_AHAt U tag h64 key domain hs hL _ mIn (R.pf.off 0 + 5) _ gS.lc gS.h gS.Q gS.e I.pA.rows
    I.pH.rows (R.pf.off 0 + (R.pf.part 0).oA) (R.pf.off 0 + (R.pf.part 0).oH) csIO
    (rxAcc Win Wout Pk R.pf Lb 0) G (A.runLog G).2 (R.tr G (A.run G)) (fun _ => I.hgt _) ?_ ?_ hA' ?_ ?_
  · simp only [RtPart.oA]
    omega
  · have hpre0 := I.hpre (A.run G).1.hdr cx0
    rw [hmIn] at hpre0
    rw [hp0]
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  · rw [show R.pf.off 0 + 5 + 4 + mIn = R.pf.off 0 + (5 + (4 + mIn)) by omega]
    exact hH'
  · intro hdr core ch rs hrd acc t' hacc
    exact ⟨(hkey _ wA hdr core ch rs hrd acc t' hacc).1, (hkey _ wH hdr core ch rs hrd acc t' hacc).2⟩

/-- **The stages' `M` functionals are true of the run's extracted mask tables (W16R2)** on an accepted run
outside W16R2's `EvXR`, with no doomed `rtKMW` entrant. -/
theorem ssh_run_MW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom) (gS : OGeo)
    (htI : I.tag = tag) (htO : O.tag = tag) (htB : ∀ k, (bp k).tag = tag)
    (hfIM : 8 * (2 * pin.S + 4) ≤ Lq) (hfOM : 8 * (2 * pout.S + 4) ≤ Lq) (hfBM : ∀ k, 8 * (2 * (bp k).S + 4) ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hkIn : ∀ hd, (inc hd).lay.nFunctionals = kIn)
    (hkOut : ∀ hd v, (outc hd v).lay.nFunctionals = kOut)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hM : ¬ (rtKMW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD).Dm n (A.runLog G).2 (R.tr G (A.run G))) :
    (∀ mf ∈ (rxAcc Win Wout Pk R.pf Lb 0 ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).pre))).fs
        ++ (rxAcc Win Wout Pk R.pf Lb 0 ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).pre))).hostFs,
      msOfTab U pin.S (rkColsM tag Lq h64 key domain hs hL (R.pf.off 0 + (5 + 3)) (A.runLog G).2
        ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).pre))) mf.terms = mf.value.toK U)
    ∧ (∀ mf ∈ (rxAcc Win Wout Pk R.pf Lb (Lb + 1)
          ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre))).fs
        ++ (rxAcc Win Wout Pk R.pf Lb (Lb + 1)
          ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre))).hostFs,
      msOfTab U pout.S (rkColsM tag Lq h64 key domain hs hL (R.pf.off (Lb + 1) + (2 + 3)) (A.runLog G).2
        ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre))) mf.terms = mf.value.toK U) := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have hlen : ∀ (a : ℕ), ((R.tr G (A.run G)).take a).length = a → a ≤ (R.tr G (A.run G)).length := by
    intro a h
    rw [List.length_take] at h
    omega
  have one : ∀ i, i < R.pf.parts.length →
      ∀ mf ∈ (rxAcc Win Wout Pk R.pf Lb i ((R.tr G (A.run G)).take (R.pf.off i + (R.pf.part i).pre))).fs
        ++ (rxAcc Win Wout Pk R.pf Lb i ((R.tr G (A.run G)).take (R.pf.off i + (R.pf.part i).pre))).hostFs,
      msOfTab U ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
          (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
          (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) i).S
        (rkColsM tag Lq h64 key domain hs hL ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
          (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
          (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) i).mpos (A.runLog G).2
          ((R.tr G (A.run G)).take (R.pf.off i + (R.pf.part i).pre))) mf.terms = mf.value.toK U := by
    intro i hi
    obtain ⟨oM⟩ := rx_parts_MGW (tag := tag) (gS := gS) (h64 := h64) (hs := hs) (hL := hL) (Lb := Lb) (preA := preA)
      (preB := preB) (start := start) (inc := inc) (incG := incG) (outc := outc) (outcG := outcG) (Pk := Pk)
      (sgeom := sgeom) (check := check) (paths := paths) (digest := digest) (bRows := bRows) (bLogN := bLogN)
      (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0) (pin := pin) (pout := pout)
      (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ) (hLb := hLb) (hgeo := hgeo)
      (Win := Win) (Wout := Wout) (mIn := mIn) (kIn := kIn) (kOut := kOut) (base := base) (acc := _) (hacc := rfl)
      (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout) (hX := hX) (i := i) (hi := hi) (htI := htI)
      (htO := htO) (htB := htB) (hfIM := hfIM) (hfOM := hfOM) (hfBM := hfBM) (hkIn := hkIn) (hkOut := hkOut)
      (ps := _) (rIA := I.pA.rows) (rIH := I.pH.rows) (rOA := O.pA.rows) (rOH := O.pH.rows)
      (rBA := fun k => (bp k).pA.rows) (rBH := fun k => (bp k).pH.rows) (hps := rfl)
    have ndM := wr_ndMW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD n (A.runLog G).2 (R.tr G (A.run G)) hM i hi hn
    exact wr_rkMask_sem U hbij tag Lq h64 key domain hs hL _ _ _
      (fun hdr => (rxAcc Win Wout Pk R.pf Lb i hdr).fs ++ (rxAcc Win Wout Pk R.pf Lb i hdr).hostFs)
      (rtW R.pf.sqs) _ (A.runLog G).2 (R.tr G (A.run G)) ndM (hlen _ oM.hpl) oM.hpre
      (by have h := oM.hk; rw [← oM.hrd] at h; exact h)
  refine ⟨one 0 (by omega), ?_⟩
  have h1 := one (Lb + 1) (by omega)
  rw [rxPs_out] at h1
  exact h1

/-- **The corrected `M` part at both stages on an accepted run (W16R2)** outside W16R2's `EvXR`, no doomed `rtKMW`
entrant. -/
theorem ssh_MAtIOW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom) (gS : OGeo)
    (htI : I.tag = tag) (htO : O.tag = tag) (htB : ∀ k, (bp k).tag = tag)
    (hfIM : 8 * (2 * pin.S + 4) ≤ Lq) (hfOM : 8 * (2 * pout.S + 4) ≤ Lq) (hfBM : ∀ k, 8 * (2 * (bp k).S + 4) ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn) (hkIn : ∀ hd, (inc hd).lay.nFunctionals = kIn)
    (hkOut : ∀ hd v, (outc hd v).lay.nFunctionals = kOut)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hM : ¬ (rtKMW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD).Dm n (A.runLog G).2 (R.tr G (A.run G))) :
    StgMAt U key domain (fun ch => (inc (A.run G).1.hdr).bp (incCtx (inc (A.run G).1.hdr).pub ch)) mIn
        (R.pf.off 0 + 5) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (stgMsv U tag h64 pin.S (R.pf.off 0 + 5 + 3)) G (A.runLog G).2 (R.tr G (A.run G))
      ∧ StgMAt U key domain (fun _ => (outc (A.run G).1.hdr (A.run G).1.verdict).bp) 2 (R.pf.off (Lb + 1) + 2)
        OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (stgMsv U tag h64 pout.S (R.pf.off (Lb + 1) + 2 + 3)) G (A.runLog G).2 (R.tr G (A.run G)) := by
  obtain ⟨h0, h1⟩ := ssh_run_MW (U := U) (hbij := hbij) (tag := tag) (h64 := h64) (hs := hs) (hL := hL)
    (hL64 := hL64) (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG)
    (outc := outc) (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
    (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
    (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
    (hLb := hLb) (hgeo := hgeo) (gS := gS) (htI := htI) (htO := htO) (htB := htB) (hfIM := hfIM) (hfOM := hfOM)
    (hfBM := hfBM) (Win := Win) (Wout := Wout) (lscIn := lscIn) (lscOut := lscOut) (mIn := mIn) (kIn := kIn)
    (kOut := kOut) (hkIn := hkIn) (hkOut := hkOut) (base := base) (rdx := rdx) (eL := eL) (hD := hD) (n := n)
    (hn := hn) (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout) (hX := hX) (hM := hM)
  have hσ0 : R.σs[0]? = some (rtIncSeg inc incG cx0 pin) := by rw [hσ]; rfl
  have hp0 : R.pf.part 0 = pin := rx_part_of R 0 _ hσ0
  have hσo : R.σs[Lb + 1]? = some (rtOutcSeg outc outcG pout) := by
    rw [hσ]
    exact rx_getOut _ _ _ _
  have hpo : R.pf.part (Lb + 1) = pout := rx_part_of R (Lb + 1) _ hσo
  refine ⟨?_, ?_⟩
  · refine ssh_MAt U tag h64 key domain hs hL _ mIn (R.pf.off 0 + 5) _ pin.S (R.pf.off 0 + (5 + 3))
      (R.pf.off 0 + (R.pf.part 0).pre) (rxAcc Win Wout Pk R.pf Lb 0) G (A.runLog G).2 (R.tr G (A.run G))
      (fun _ => I.hgt _) (by omega) ?_ h0 ?_
    · rw [hp0, ← I.hpre (A.run G).1.hdr cx0]
      omega
    · intro hdr core ch rs hrd acc t' hacc
      have e1 : rxAcc Win Wout Pk R.pf Lb 0 ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).pre))
          = rsAccInc (inc (A.run G).1.hdr) (R.pf.off 0 + 5)
            ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).pre)) := by
        show rsAccInc (Win (((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).pre)).take
            (R.pf.off 0 + (R.pf.part 0).pre))) (R.pf.off 0 + 5)
            (((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).pre)).take (R.pf.off 0 + (R.pf.part 0).pre)) = _
        rw [List.take_take, min_self, hp0, hWin]
      rw [e1]
      exact ssh_inc_link key domain (inc (A.run G).1.hdr) mIn (R.pf.off 0 + 5) _ (hmIn _) G _ hdr core ch rs hrd
        (I.hgt _) (fun cx k hk => (I.hgeomL _ cx k hk).1)
        (fun cx => by rw [hp0, ← I.hpre (A.run G).1.hdr cx, hmIn]; omega) acc t' hacc
  · refine ssh_MAt U tag h64 key domain hs hL _ 2 (R.pf.off (Lb + 1) + 2) _ pout.S (R.pf.off (Lb + 1) + (2 + 3))
      (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre) (rxAcc Win Wout Pk R.pf Lb (Lb + 1)) G (A.runLog G).2
      (R.tr G (A.run G)) (fun _ => O.hgt _ _) (by omega) ?_ h1 ?_
    · rw [hpo, ← O.hpre (A.run G).1.hdr (A.run G).1.verdict]
      omega
    · intro hdr core ch rs hrd acc t' hacc
      have hg : (outc (A.run G).1.hdr (A.run G).1.verdict).bp.geom = (outc (A.run G).1.hdr (A.run G).1.verdict).geom :=
        rfl
      have e1 : rxAcc Win Wout Pk R.pf Lb (Lb + 1)
            ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre))
          = rsAccS (outc (A.run G).1.hdr (A.run G).1.verdict).bp 2 OutcV.bga (R.pf.off (Lb + 1) + 2)
            ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre)) := by
        rw [rxAcc_out]
        show rsAccS (Wout (((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre)).take
            (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre))).bp 2 OutcV.bga (R.pf.off (Lb + 1) + 2)
            (((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre)).take
              (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre)) = _
        rw [List.take_take, min_self, hpo, hWout]
      rw [e1, ssh_outc_link key domain _ (R.pf.off (Lb + 1) + 2) _ G _ hdr core ch rs hrd (O.hgt _ _)
        (fun k hk => (O.hgeomL _ _ k hk).1)
        (by rw [hpo, ← O.hpre (A.run G).1.hdr (A.run G).1.verdict, hg]; omega) acc t' hacc]
      exact ⟨rfl, rfl⟩

/-! ## 3. Stage IO Run Bridges at W16R2 (`ssh_trIIO_runW`, `ssh_trOIO_runW`) -/

/-- **`hTrIIO` on an accepted run (W16R2)** outside `BadEvW16` with no doomed `rtKAW` entrant: every IO claim of
stage IN-C's code accumulator is true of `epUxV` + `bxUxVW16` at every slot window of every reading. -/
theorem ssh_trIIO_runW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (hw : Hdr → ClsHdrW) (hR : ∀ s, R.hdr s = clsHdrOf hw s)
    (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (hXep : RkPcsAt U tag ogEp I.pX) (hfitX : 8 * I.pX.rows ≤ Lq)
    (pXk : ∀ k, RtPcs (fun (s : ClsStmt Hdr) H root cl o t => bndOpen H s k root cl o t))
    (hXk : ∀ k, RkPcsAt U tag ogW16 (pXk k))
    (hwX0 : wXk 0 = I.nOut + (bp 0).nIn + (pXk 0).rows) (hmX0 : mXk 0 = (pXk 0).m)
    (hfitXk : ∀ k, 8 * (pXk k).rows ≤ Lq) (hLb1 : 0 < Lb)
    (Vi : IncV) (hinc : ∀ hd, inc hd = Vi) (Wout : List (TItem × Dig) → OutcV)
    (base : ℕ → RkPart K Lq) (din : RxMAH) (dblk : ℕ → RxMAH) (dout : RxMAH) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hgX0 : (base 0).gX = rkAt ogEp I.pX.rows 1) (hnX0 : (base 0).nX = I.nIn)
    (hgX1 : (base 1).gX = rkAt ogW16 (pXk 0).rows (R.pf.off 0 + 2)) (hnX1 : (base 1).nX = I.nOut + (bp 0).nIn)
    (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (hDe : D = ebData U tag Lq h64 key domain hs hL abRdIn R.pf (rxPs base Lb din dblk dout)
      (rxAcc (vdWin Vi) Wout Pk R.pf Lb) lsc eL)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hX : ¬ BadEvW16 tag Lq h64 key domain hs hL incG outcG sgeom Lb A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (Rr mIn : ℕ) (hRr : I.pX.rows = Rr) (lc h Q e rA rH iH : ℕ) :
    StgClaimsIOC U key domain (inc (A.run G).1.hdr) mIn (R.pf.off 0 + 5) (R.pf.off 0 + pin.pre)
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgCsv U tag h64 lc h Q e rA rH (R.pf.off 0 + 5) iH
        (stgCsIOm U Rr 8 256 (pXk 0).rows 14 280 (epUxV tag Lq h64 key domain hs hL Rr)
          (bxUxVW16 tag Lq h64 (pXk 0).rows (R.pf.off 0 + 2))))
      G (A.runLog G).2 (R.tr G (A.run G)) := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have hi0 : 0 < R.pf.parts.length := by omega
  have hi1 : 1 < R.pf.parts.length := by omega
  have hσ0 : R.σs[0]? = some (rtIncSeg inc incG cx0 pin) := by rw [hσ]; rfl
  have hσb : ∀ k, k < Lb → R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck
      bndOpen k (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows)
        (bp k).pH.m (wXk k) (gXk k) (mXk k))) := by
    intro k hk
    rw [hσ]
    exact rx_getBlk _ _ _ _ k hk
  have hp0 : R.pf.part 0 = pin := rx_part_of R 0 _ hσ0
  have hWin : vdWin Vi ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr := (hinc _).symm
  have hXM : ¬ EvXM tag Lq h64 key domain hs hL abRdIn 256 256 256 16 16 12 26 (rxCoreOf sgeom)
      (rxVx tag Lq h64 incG outcG sgeom Lb) ebInRoots A G :=
    fun h' => hX (Or.inr (evXC_of_xm tag Lq h64 key domain hs hL abRdIn 256 256 256 16 16 12 26 (rxCoreOf sgeom)
      (rxVx tag Lq h64 incG outcG sgeom Lb) ebInRoots A G h'))
  obtain ⟨w0⟩ := eb_hopX0 U tag h64 hs hL hw R hR hv G (A.run G).1 (A.run G).2 hE pin inc incG cx0 I hσ0 (vdWin Vi)
    Wout Pk Lb base din dblk dout hWin ogEp ogEp_ok (by decide) hXep hgX0 hnX0 outcG sgeom A rfl hXM hfitX
  obtain ⟨w1⟩ := cb_hopX1_oneW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G
    (A.run G).1 (A.run G).2 hE Lb hLb1 pin inc incG cx0 I hσ0 (vdWin Vi) hWin bp
    (fun k => rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows)
      (bp k).pH.m (wXk k) (gXk k) (mXk k))
    hσb (fun s k => hgeo k s) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) pXk hXk
    hwX0 hmX0 hfitXk base din dblk dout hgX1 hnX1 Wout abRdIn outcG A rfl (fun h' => hX (Or.inl h'))
  have ndA0 := wr_ndAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD n (A.runLog G).2 (R.tr G (A.run G)) hA 0
    hi0 hn
  have ndA1 := wr_ndAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD n (A.runLog G).2 (R.tr G (A.run G)) hA 1
    hi1 hn
  have nd0 := ndA0 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nd1 := ndA1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  subst hDe
  have hlen : ∀ (a : ℕ), ((R.tr G (A.run G)).take a).length = a → a ≤ (R.tr G (A.run G)).length := by
    intro a h'
    rw [List.length_take] at h'
    omega
  have s0 := ssh_ebOpen_sem U hbij tag Lq h64 key domain hs hL abRdIn (rxPs base Lb din dblk dout 0).gX
    (rxPs base Lb din dblk dout 0).nX
    (fun hdr => rkPend (rxAcc (vdWin Vi) Wout Pk R.pf Lb) 0 hdr ++ (rxAcc (vdWin Vi) Wout Pk R.pf Lb 0 hdr).claims.inp)
    _ (rtW R.pf.sqs) _ (A.runLog G).2 (R.tr G (A.run G)) nd0 (hlen _ w0.hpl) w0.hpre
    (by have h' := w0.hcnt; rw [← w0.hrd] at h'; exact h')
  have s1 := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL (rxPs base Lb din dblk dout 1).gX
    (rxPs base Lb din dblk dout 1).nX
    (fun hdr => rkPend (rxAcc (vdWin Vi) Wout Pk R.pf Lb) 1 hdr ++ (rxAcc (vdWin Vi) Wout Pk R.pf Lb 1 hdr).claims.inp)
    _ (rtW R.pf.sqs) _ (A.runLog G).2 (R.tr G (A.run G)) nd1 (hlen _ w1.hpl) w1.hpre
    (by have h' := w1.hcnt; rw [← w1.hrd] at h'; exact h')
  have hg0 : (rxPs base Lb din dblk dout 0).gX = rkAt ogEp Rr 1 := by
    show (base 0).gX = _
    rw [hgX0, hRr]
  have hP1 : rxPs base Lb din dblk dout 1 = rxSet (base 1) (dblk 0) := rxPs_blk _ _ _ _ _ 0 hLb1
  have hg1 : (rxPs base Lb din dblk dout 1).gX = rkAt ogW16 (pXk 0).rows (R.pf.off 0 + 2) := by
    rw [hP1]
    exact hgX1
  have h01 : R.pf.off 1 = R.pf.off 0 + (R.pf.part 0).len := R.pf.off_succ 0 hi0
  have hle0 : R.pf.off 0 + (R.pf.part 0).pre ≤ R.pf.off 0 + (R.pf.part 0).oX := by
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hle1 : R.pf.off 0 + (R.pf.part 0).pre ≤ R.pf.off 1 + (R.pf.part 1).oX := by
    rw [h01]
    simp only [RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hlt0 : 1 < R.pf.off 0 + (R.pf.part 0).oX := by
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hlt1 : R.pf.off 0 + 2 < R.pf.off 1 + (R.pf.part 1).oX := by
    rw [h01]
    simp only [RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  intro hdr core ch rs hrd k q hq
  have habs0 := (ssh_rd_absAt key domain _ mIn (R.pf.off 0 + 5) _ G _ hdr core ch rs hrd (I.hgt _) k q hq 1
    (by omega)).trans (ssh_absAt_take (R.tr G (A.run G)) _ 1 hlt0).symm
  have habs1 := (ssh_rd_absAt key domain _ mIn (R.pf.off 0 + 5) _ G _ hdr core ch rs hrd (I.hgt _) k q hq
    (R.pf.off 0 + 2) (by omega)).trans (ssh_absAt_take (R.tr G (A.run G)) _ (R.pf.off 0 + 2) hlt1).symm
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [hinc] at hz
    have hz0 : z ∈ rkPend (rxAcc (vdWin Vi) Wout Pk R.pf Lb) 0 ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oX))
        ++ (rxAcc (vdWin Vi) Wout Pk R.pf Lb 0
          ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oX))).claims.inp := by
      show z ∈ [] ++ (rsAccInc (vdWin Vi (((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oX)).take
          (R.pf.off 0 + (R.pf.part 0).pre))) (R.pf.off 0 + 5)
        (((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oX)).take (R.pf.off 0 + (R.pf.part 0).pre))).claims.inp
      rw [List.take_take, min_eq_left hle0, hp0]
      exact List.mem_append_right _ hz
    have hv := s0 z hz0
    rw [wrOSem_ebEp tag Lq h64 key domain hs hL U _ Rr hg0] at hv
    show claimSem U Rr 8 256 (epUxV tag Lq h64 key domain hs hL Rr
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 _)) z = _
    rw [epUxV_view, ebUxW_hdr tag Lq h64 key domain hs hL abRdIn 11 1 Rr (2 ^ 11) _ _ _ habs0]
    exact hv
  · rw [hinc] at hz
    have hz1 : z ∈ rkPend (rxAcc (vdWin Vi) Wout Pk R.pf Lb) 1 ((R.tr G (A.run G)).take (R.pf.off 1 + (R.pf.part 1).oX))
        ++ (rxAcc (vdWin Vi) Wout Pk R.pf Lb 1
          ((R.tr G (A.run G)).take (R.pf.off 1 + (R.pf.part 1).oX))).claims.inp := by
      apply List.mem_append_left
      show z ∈ (rsAccInc (vdWin Vi (((R.tr G (A.run G)).take (R.pf.off 1 + (R.pf.part 1).oX)).take
          (R.pf.off 0 + (R.pf.part 0).pre))) (R.pf.off 0 + 5)
        (((R.tr G (A.run G)).take (R.pf.off 1 + (R.pf.part 1).oX)).take (R.pf.off 0 + (R.pf.part 0).pre))).claims.out
      rw [List.take_take, min_eq_left hle1, hp0]
      exact hz
    have hv := s1 z hz1
    rw [wrOSem_rkW16 tag Lq h64 key domain hs hL U _ (pXk 0).rows (R.pf.off 0 + 2) hg1] at hv
    show claimSem U (pXk 0).rows 14 280 (bxUxVW16 tag Lq h64 (pXk 0).rows (R.pf.off 0 + 2)
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 _)) z = _
    rw [bxUxVW16_view tag Lq h64 key domain hs hL, UxW_hdr (K := K) tag Lq h64 key domain hs hL 15 (R.pf.off 0 + 2)
      (pXk 0).rows (2 ^ 15) _ _ _ habs1]
    exact hv

/-- **`hTrOIO` on an accepted run (W16R2)** outside `BadEvW16` with no doomed `rtKAW` entrant, `B_out`'s W16R2
matrix pinned (`bxUxVW16`), any `XE`. -/
theorem ssh_trOIO_runW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (hOX : RkPcsAt U tag ogW16 O.pX) (hwXo : ∀ k, k + 1 = Lb → pout.wX = (bp k).nOut + O.nIn + O.pX.rows)
    (hfitXo : 8 * O.pX.rows ≤ Lq) (hLb1 : 0 < Lb) (hLb26 : Lb ≤ 26)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV)
    (base : ℕ → RkPart K Lq) (din : RxMAH) (dblk : ℕ → RxMAH) (dout : RxMAH) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hgXo : ∀ k, k + 1 = Lb → (base (k + 1 + 1)).gX = rkAt ogW16 O.pX.rows (R.pf.off (k + 1) + 2))
    (hnXo : ∀ k, k + 1 = Lb → (base (k + 1 + 1)).nX = (bp k).nOut + O.nIn)
    (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (hDe : D = ebData U tag Lq h64 key domain hs hL abRdIn R.pf (rxPs base Lb din dblk dout)
      (rxAcc Win Wout Pk R.pf Lb) lsc eL)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ BadEvW16 tag Lq h64 key domain hs hL incG outcG sgeom Lb A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (rE lcE Qe : ℕ) (XE : StgVw Lq → Fin rE → Fin (2 ^ lcE + Qe) → K) (lc h Q e rA rH iH : ℕ) :
    StgClaimsIOCO U key domain (outc (A.run G).1.hdr (A.run G).1.verdict).bp (R.pf.off (Lb + 1) + 2)
      (R.pf.off (Lb + 1) + pout.pre) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgCsv U tag h64 lc h Q e rA rH (R.pf.off (Lb + 1) + 2) iH
        (stgCsIOm U O.pX.rows 14 280 rE lcE Qe (bxUxVW16 tag Lq h64 O.pX.rows (R.pf.off Lb + 2)) XE))
      G (A.runLog G).2 (R.tr G (A.run G)) := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have hiL : Lb + 1 < R.pf.parts.length := by omega
  have hσo : R.σs[Lb + 1]? = some (rtOutcSeg outc outcG pout) := by
    rw [hσ]
    exact rx_getOut _ _ _ _
  have hσb : ∀ k, k < Lb → R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck
      bndOpen k (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows)
        (bp k).pH.m (wXk k) (gXk k) (mXk k))) := by
    intro k hk
    rw [hσ]
    exact rx_getBlk _ _ _ _ k hk
  have hpo : R.pf.part (Lb + 1) = pout := rx_part_of R (Lb + 1) _ hσo
  obtain ⟨wo⟩ := cb_hopX1_lastW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G
    (A.run G).1 (A.run G).2 hE Lb hLb1 hLb26 bp
    (fun k => rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows)
      (bp k).pH.m (wXk k) (gXk k) (mXk k))
    hσb (fun s k => hgeo k s) pout outc outcG O hσo Wout hWout hOX hwXo hfitXo base din dblk dout hgXo hnXo Win abRdIn
    incG A rfl (fun h' => hX (Or.inl h'))
  have hnil := ssh_outc_out_nil R hv G (A.run G).1 (A.run G).2 hE (Lb + 1) pout outc outcG hσo (O.hgeo _ _)
    (O.hgt _ _) (fun k hk => (O.hgeomL _ _ k hk).1)
  have ndAo := wr_ndAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD n (A.runLog G).2 (R.tr G (A.run G)) hA
    (Lb + 1) hiL hn
  have ndo := ndAo _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  subst hDe
  have hlen : ∀ (a : ℕ), ((R.tr G (A.run G)).take a).length = a → a ≤ (R.tr G (A.run G)).length := by
    intro a h'
    rw [List.length_take] at h'
    omega
  have so := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL (rxPs base Lb din dblk dout (Lb + 1)).gX
    (rxPs base Lb din dblk dout (Lb + 1)).nX
    (fun hdr => rkPend (rxAcc Win Wout Pk R.pf Lb) (Lb + 1) hdr ++ (rxAcc Win Wout Pk R.pf Lb (Lb + 1) hdr).claims.inp)
    _ (rtW R.pf.sqs) _ (A.runLog G).2 (R.tr G (A.run G)) ndo (hlen _ wo.hpl) wo.hpre
    (by have h' := wo.hcnt; rw [← wo.hrd] at h'; exact h')
  have hgo' : (base (Lb + 1)).gX = rkAt ogW16 O.pX.rows (R.pf.off Lb + 2) := by
    obtain ⟨k, hk⟩ : ∃ k, k + 1 = Lb := ⟨Lb - 1, by omega⟩
    have h' := hgXo k hk
    rw [hk] at h'
    exact h'
  have hgo : (rxPs base Lb din dblk dout (Lb + 1)).gX = rkAt ogW16 O.pX.rows (R.pf.off Lb + 2) := by
    rw [rxPs_out]
    exact hgo'
  have hoff : R.pf.off (Lb + 1) = R.pf.off Lb + (R.pf.part Lb).len := R.pf.off_succ Lb (by omega)
  have hleo : R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre ≤ R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oX := by
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hlto : R.pf.off Lb + 2 < R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oX := by
    rw [hoff]
    simp only [RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hlth : R.pf.off Lb + 2 < R.pf.off (Lb + 1) + 2 := by
    rw [hoff]
    simp only [RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  intro hdr core ch rs hrd k q hq
  have habs := (ssh_rd_absAt key domain _ 2 (R.pf.off (Lb + 1) + 2) _ G _ hdr core ch rs hrd (O.hgt _ _) k q hq
    (R.pf.off Lb + 2) hlth).trans (ssh_absAt_take (R.tr G (A.run G)) _ (R.pf.off Lb + 2) hlto).symm
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hz' : z ∈ rkPend (rxAcc Win Wout Pk R.pf Lb) (Lb + 1)
          ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oX))
        ++ (rxAcc Win Wout Pk R.pf Lb (Lb + 1)
          ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oX))).claims.inp := by
      apply List.mem_append_right
      rw [rxAcc_out]
      show z ∈ (rsAccS (Wout (((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oX)).take
          (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre))).bp 2 OutcV.bga (R.pf.off (Lb + 1) + 2)
        (((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oX)).take
          (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre))).claims.inp
      rw [List.take_take, min_eq_left hleo, hpo, hWout]
      exact hz
    have hv := so z hz'
    rw [wrOSem_rkW16 tag Lq h64 key domain hs hL U _ O.pX.rows (R.pf.off Lb + 2) hgo] at hv
    show claimSem U O.pX.rows 14 280 (bxUxVW16 tag Lq h64 O.pX.rows (R.pf.off Lb + 2)
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 _)) z = _
    rw [bxUxVW16_view tag Lq h64 key domain hs hL, UxW_hdr (K := K) tag Lq h64 key domain hs hL 15 (R.pf.off Lb + 2)
      O.pX.rows (2 ^ 15) _ _ _ habs]
    exact hv
  · exfalso
    rw [hnil] at hz
    simp at hz

end StageAHMW

/-! ## 4. Stage Slot-Start and Define-Zero Bridges for `ValidW` (`rtKslW`, `rtKR0W`) -/

section StageSlotDefW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **No doomed `rtKslW` entrant: every stage slot starts from a true claim** (`ValidW` twin of `ssh_slotStart`). -/
theorem ssh_slotStartW (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n) (P0 : Block.BlockParams)
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hostOf : ℕ → List (ℕ × ℕ)) (absOf : QB Lq → Option (List UInt8))
    (F : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hS : D.sls i = stgSchedV P0 m hdrLen hostOf absOf F)
    (hns : ¬ (rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) :
    StgSlotStartAt U key domain P0 Pof m hdrLen bgaOf hostOf absOf F G lg τ := by
  intro hdr core ch rs hrd k q hq
  by_contra hn
  apply hns
  have hslen : core.slots.length = (Pof ch).geom.slots.length := hrd.2.2.2.1.1
  have hkl : k < core.slots.length := (List.getElem?_eq_some_iff.mp hq).1
  have hk0 : k < P0.geom.slots.length := by rw [(hP ch).2, ← hslen]; exact hkl
  obtain ⟨h1, h2⟩ := stg_rd_slot key domain Pof m hdrLen bgaOf G τ hdr core ch rs hrd (hgt ch) k q hq
  have hsl : (D.sls i)[k]? = some (stgSlotV P0 m hdrLen hostOf absOf F k) := by
    rw [hS]
    exact (stgSchedV_get P0 m hdrLen hostOf absOf F k _).mpr ⟨hk0, rfl⟩
  have hwin : slotsLenX ((D.sls i).take k) + (stgSlotV P0 m hdrLen hostOf absOf F k).s
      = stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by
    rw [hS, stgV_win P0 m hdrLen hostOf absOf F k hk0.le, stg_stgDefPos (hP ch), (hP ch).1]
  have hwin0 : stgDefPos P0 m hdrLen k + (P0.draws k + 3)
      = stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by
    rw [stg_stgDefPos (hP ch), (hP ch).1]
  refine ⟨i, hin, slotSub U ((stgSlotV P0 m hdrLen hostOf absOf F k).at lg)
    (slotsLenX ((D.sls i).take k) + (stgSlotV P0 m hdrLen hostOf absOf F k).s), ?_, ?_, tRem_W1 _, ?_⟩
  · rw [ra_kslW_cs key domain hs Lq hL pf rd hL64 hv U hbij D hD i hi]
    exact List.mem_of_getElem? (by rw [rt_slotSubs_getElem?, hsl]; rfl)
  · show slotsLenX ((D.sls i).take k) + (stgSlotV P0 m hdrLen hostOf absOf F k).s ≤ τ.length
    rw [hwin]
    exact h2
  · rw [hwin, slotSub_a, h1, ← hwin0]
    exact hn

/-- **`hDI_stg` at the real `ΦI` (W16R2)** (`ValidW` twin of `ssh_hDIC`). -/
theorem ssh_hDICW (tag : MTag) (h64 : 64 ≤ Lq) (hU : U ^ 2 = algebraMap GF K 7)
    (n : ℕ) (hi : 0 < pf.parts.length) (hin : 0 < n)
    (Pof : List Fp2 → Block.BlockParams) (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen m lc h Q e rA rH S : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K)
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hd : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (stgHostIn k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hIOl : VwLoc (hdrLen + (7 + m)) csIO)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hS : D.sls 0 = stgSchedV P0 m hdrLen stgHostIn (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 hdrLen m lc h Q e rA rH S csIO))
    (hns : ¬ (rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (htrue : StgTrueAtC U key domain Pof m hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => StageV.incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO) (stgMsv U tag h64 S (hdrLen + 3)) G lg τ) :
    StgDefAtV U key domain P0 Pof m hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen m lc h Q e rA rH csIO)
      G lg τ := by
  have hslot := ssh_slotStartW key domain hs Lq hL pf rd hL64 hv U hbij D hD n 0 hi hin P0 Pof m hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 hdrLen m lc h Q e rA rH S csIO) G lg τ hP hgt hS hns
  exact ssh_defAtVC U hbij hU key domain P0 Pof m hdrLen _ stgHostIn _ _ _ _ (stgRv U tag h64 S (hdrLen + 3))
    (stgMsv U tag h64 S (hdrLen + 3)) 512 G lg τ hP hgt hd hhost (fun _ _ _ => rfl)
    (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsv_mlin U tag h64 S (hdrLen + 3))
    (hdrLen + (7 + m)) le_rfl (vwLoc_vdWin Vi n0 _) (fun _ _ _ _ => rfl)
    (vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) _ (by omega) (by omega) csIO hIOl)
    (vwLoc_stgRv U tag h64 S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsv U tag h64 S (hdrLen + 3) _ (by omega))
    hslot htrue (Or.inl (fun _ => rfl))

/-- **`hDO_stg` at the real `ΦO` (W16R2)** (`ValidW` twin of `ssh_hDO`). -/
theorem ssh_hDOW (tag : MTag) (h64 : 64 ≤ Lq) (hU : U ^ 2 = algebraMap GF K 7)
    (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n)
    (Pof : List Fp2 → Block.BlockParams) (P0 : Block.BlockParams) (F : ℕ → OutcV) (n0 hdrLen lc h Q e rA rH S : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K)
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hd : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (stgHostOut P0 k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hS : D.sls i = stgSchedV P0 2 hdrLen (stgHostOut P0) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgFstO U hbij tag h64 P0 (vdWout F) n0 hdrLen lc h Q e rA rH S csIO))
    (hns : ¬ (rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (htrue : StgTrueAt U key domain Pof 2 hdrLen OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (fun v _ => ((vdWout F) (v.2.take n0)).bp)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsv U tag h64 S (hdrLen + 3)) G lg τ)
    (hhf : StgHostTrueAt U key domain Pof 2 hdrLen OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgMsv U tag h64 S (hdrLen + 3)) G lg τ) :
    StgDefAtV U key domain P0 Pof 2 hdrLen OutcV.bga
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH csIO)
      G lg τ := by
  have hslot := ssh_slotStartW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin P0 Pof 2 hdrLen
    OutcV.bga (stgHostOut P0) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (stgFstO U hbij tag h64 P0 (vdWout F) n0 hdrLen lc h Q e rA rH S csIO) G lg τ hP hgt hS hns
  exact ssh_defAtV U hbij hU key domain P0 Pof 2 hdrLen _ (stgHostOut P0) _ _ _ (stgRv U tag h64 S (hdrLen + 3))
    (stgMsv U tag h64 S (hdrLen + 3)) 512 G lg τ hP hgt hd hhost (ssh_hostOut2 P0)
    (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsv_mlin U tag h64 S (hdrLen + 3))
    (hdrLen + (7 + 2)) le_rfl (vwLoc_vdWout F n0 _ (by omega))
    (vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) _ (by omega) (by omega) csIO hIOl)
    (vwLoc_stgRv U tag h64 S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsv U tag h64 S (hdrLen + 3) _ (by omega))
    hslot htrue (Or.inr hhf)

/-- **`ssh_hDICW` at every slot** (`ValidW` twin of `ssh_hDIC_all`). -/
theorem ssh_hDIC_allW (tag : MTag) (h64 : 64 ≤ Lq) (hU : U ^ 2 = algebraMap GF K 7)
    (n : ℕ) (hi : 0 < pf.parts.length) (hin : 0 < n)
    (Pof : List Fp2 → Block.BlockParams) (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen m lc h Q e rA rH S : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K)
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hd : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (stgHostIn k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hIOl : VwLoc (hdrLen + (7 + m)) csIO)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hS : D.sls 0 = stgSchedV P0 m hdrLen stgHostIn (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 hdrLen m lc h Q e rA rH S csIO))
    (hns : ¬ (rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (htrue : StgTrueAtC U key domain Pof m hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => StageV.incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO) (stgMsv U tag h64 S (hdrLen + 3)) G lg τ) :
    ∀ hdr core ch rs, StgRd key domain Lq Pof m hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ∀ k, k < P0.geom.slots.length → ∃ r, rs[k]? = some r ∧ r.draws.length = P0.draws k ∧
        stgΦBC U hbij P0 (Pof ch)
          (StageV.incElog ((vdWin Vi) (τ.take n0)).pub ((vdWin Vi) (τ.take n0)).geo.bLogN)
          (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO
            (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ))
          (Fp2.zero, Fp2.zero, Fp2.zero) ((rs.take k).map Block.SlotRec.draws) k r.draws = 0 := by
  have hslot := ssh_slotStartW key domain hs Lq hL pf rd hL64 hv U hbij D hD n 0 hi hin P0 Pof m hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 hdrLen m lc h Q e rA rH S csIO) G lg τ hP hgt hS hns
  exact ssh_defAll U hbij hU key domain P0 Pof m hdrLen _ stgHostIn _ _ _ _ (stgRv U tag h64 S (hdrLen + 3))
    (stgMsv U tag h64 S (hdrLen + 3)) 512 G lg τ hP hgt hd hhost (fun _ _ _ => rfl)
    (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsv_mlin U tag h64 S (hdrLen + 3))
    (hdrLen + (7 + m)) le_rfl (vwLoc_vdWin Vi n0 _) (fun _ _ _ _ => rfl)
    (vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) _ (by omega) (by omega) csIO hIOl)
    (vwLoc_stgRv U tag h64 S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsv U tag h64 S (hdrLen + 3) _ (by omega))
    hslot htrue (Or.inl (fun _ => rfl))

/-- **`ssh_hDOW` at every slot** (`ValidW` twin of `ssh_hDO_all`). -/
theorem ssh_hDO_allW (tag : MTag) (h64 : 64 ≤ Lq) (hU : U ^ 2 = algebraMap GF K 7)
    (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n)
    (Pof : List Fp2 → Block.BlockParams) (P0 : Block.BlockParams) (F : ℕ → OutcV) (n0 hdrLen lc h Q e rA rH S : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K)
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hd : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (stgHostOut P0 k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hS : D.sls i = stgSchedV P0 2 hdrLen (stgHostOut P0) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgFstO U hbij tag h64 P0 (vdWout F) n0 hdrLen lc h Q e rA rH S csIO))
    (hns : ¬ (rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (htrue : StgTrueAt U key domain Pof 2 hdrLen OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (fun v _ => ((vdWout F) (v.2.take n0)).bp)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsv U tag h64 S (hdrLen + 3)) G lg τ)
    (hhf : StgHostTrueAt U key domain Pof 2 hdrLen OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgMsv U tag h64 S (hdrLen + 3)) G lg τ) :
    ∀ hdr core ch rs, StgRd key domain Lq Pof 2 hdrLen OutcV.bga G τ hdr core ch rs →
      ∀ k, k < P0.geom.slots.length → ∃ r, rs[k]? = some r ∧ r.draws.length = P0.draws k ∧
        stgΦB U hbij P0 (Pof ch)
          (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO
            (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ))
          (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k r.draws = 0 := by
  have hslot := ssh_slotStartW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin P0 Pof 2 hdrLen
    OutcV.bga (stgHostOut P0) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (stgFstO U hbij tag h64 P0 (vdWout F) n0 hdrLen lc h Q e rA rH S csIO) G lg τ hP hgt hS hns
  exact ssh_defAllB U hbij hU key domain P0 Pof 2 hdrLen _ (stgHostOut P0) _ _ _ (stgRv U tag h64 S (hdrLen + 3))
    (stgMsv U tag h64 S (hdrLen + 3)) 512 G lg τ hP hgt hd hhost (ssh_hostOut2 P0)
    (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsv_mlin U tag h64 S (hdrLen + 3))
    (hdrLen + (7 + 2)) le_rfl (vwLoc_vdWout F n0 _ (by omega))
    (vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) _ (by omega) (by omega) csIO hIOl)
    (vwLoc_stgRv U tag h64 S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsv U tag h64 S (hdrLen + 3) _ (by omega))
    hslot htrue (Or.inr hhf)

/-- **A false define state at a reading is a doomed entrant of `rtKR0W`** (`ValidW` twin of `stg_r0Dm_of_def`). -/
theorem stg_r0Dm_of_defW (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n) (P0 : Block.BlockParams)
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB Lq → Option (List UInt8))
    (Φ : StgVw Lq → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core)
    (ch : List Fp2) (rs : List Block.SlotRec) (hrd : StgRd key domain Lq Pof m hdrLen bgaOf G τ hdr core ch rs)
    (hP : StgSame P0 (Pof ch)) (hgt : (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hR : D.r0 i = stgDefsV P0 m hdrLen absOf Φ dg) (k : ℕ) (hk : k ∈ stgDrawing P0)
    (hn : ¬ (stgDefSqV P0 m hdrLen absOf Φ dg k).St lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k))) []) :
    (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ := by
  have hslen : core.slots.length = (Pof ch).geom.slots.length := hrd.2.2.2.1.1
  have hkl : k < core.slots.length := by
    rw [hslen, ← hP.2]
    exact List.mem_range.mp (List.mem_filter.mp hk).1
  obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
  obtain ⟨h1, h2⟩ := stg_rd_def key domain Pof m hdrLen bgaOf G τ hdr core ch rs hrd hgt k q hq
  have ha : (stgDefSqV P0 m hdrLen absOf Φ dg k).a = stgDefPos (Pof ch) m hdrLen k := stg_stgDefPos hP m hdrLen k
  refine ⟨i, hin, sqSub U (stgDefSqV P0 m hdrLen absOf Φ dg k) lg, ?_,
    rd_entD_sq Lq U _ lg τ (by rw [ha]; exact h2) (by rw [ha, h1]; exact hn)⟩
  show sqSub U (stgDefSqV P0 m hdrLen absOf Φ dg k) lg
    ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r0 hD.r0).cs i lg
  rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
  refine List.mem_map_of_mem ?_
  rw [hR]
  exact List.mem_map_of_mem hk

/-- **No doomed `rtKR0W` entrant: every drawing slot's define state is alive at the reading.** -/
theorem stg_defAlive_of_notR0W (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n) (P0 : Block.BlockParams)
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (absOf : QB Lq → Option (List UInt8))
    (Φ : StgVw Lq → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core)
    (ch : List Fp2) (rs : List Block.SlotRec) (hrd : StgRd key domain Lq Pof m hdrLen bgaOf G τ hdr core ch rs)
    (hP : StgSame P0 (Pof ch)) (hgt : (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hR : D.r0 i = stgDefsV P0 m hdrLen absOf Φ dg)
    (hno : ¬ (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) (k : ℕ) (hk : k ∈ stgDrawing P0) :
    (stgDefSqV P0 m hdrLen absOf Φ dg k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k))) [] := by
  by_contra hn
  exact hno (stg_r0Dm_of_defW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin P0 Pof m hdrLen bgaOf absOf Φ dg
    G lg τ hdr core ch rs hrd hP hgt hR k hk hn)

/-- **No doomed `rtKR0W` entrant: stage IN-C's define polynomial at a drawing slot vanishes at every draw.** -/
theorem stg_inc_def_zeroW (n : ℕ) (hi : 0 < pf.parts.length) (hin : 0 < n) (tag : MTag) (h64 : 64 ≤ Lq)
    (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (hR : D.r0 0 = stgDefsV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO) sshDgI)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hno : ¬ (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      G τ hdr core ch rs)
    (hP : StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (k : ℕ) (hk : k ∈ stgDrawing P0) :
    ∀ y : Fin (P0.draws k) → K, stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ))
      (Fp2.zero, Fp2.zero, Fp2.zero) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := by
  have hal := stg_defAlive_of_notR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD n 0 hi hin P0
    (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) _ sshDgI G lg τ hdr core ch rs hrd hP hgt hR hno k hk
  have hslen : core.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.slots.length := hrd.2.2.2.1.1
  have hkl : k < core.slots.length := by
    rw [hslen, ← hP.2]
    exact List.mem_range.mp (List.mem_filter.mp hk).1
  have hz := stg_def_zero_of_alive key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) _ sshDgI G lg τ
    hdr core ch rs hrd hP hgeom hgt k hkl.le hal
  obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
  obtain ⟨h1, -⟩ := stg_rd_def key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs hrd hgt k q hq
  have hcsv : stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
            ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))))
      = stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) := by
    rw [← h1]
    exact vw_take _ lg (hdrLen + (7 + 15)) _ (by unfold stgDefPos; omega) _
      (vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) _ (by omega) (by omega) csIO hIOl) τ
  intro y
  rw [← hcsv]
  exact hz y

/-- **No doomed `rtKR0W` entrant: stage OUT-C's define polynomial at a drawing slot vanishes at every draw.** -/
theorem stg_outc_def_zeroW (n Lb : ℕ) (hi : Lb + 1 < pf.parts.length) (hin : Lb + 1 < n) (tag : MTag)
    (h64 : 64 ≤ Lq) (P0 : Block.BlockParams) (F : ℕ → OutcV) (b n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K)
    (hR : D.r0 (Lb + 1) = stgDefsV P0 2 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH csIO) sshDgO)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hno : ¬ (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs)
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (k : ℕ) (hk : k ∈ stgDrawing P0) :
    ∀ y, sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH csIO
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            (hdr ++ StageFS.stageRootOps (F b).bp core 2 ++ Block.fullOps (F b).bp 0 (core.slots.take k)))) k
        (ch, (rs.take k).map Block.SlotRec.draws) y = 0 := by
  have hal := stg_defAlive_of_notR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD n (Lb + 1) hi hin P0
    (fun _ => (F b).bp) 2 hdrLen OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH csIO) sshDgO G lg τ hdr core ch rs hrd hP hgt hR hno k hk
  have hslen : core.slots.length = (F b).bp.geom.slots.length := hrd.2.2.2.1.1
  have hkl : k < core.slots.length := by
    rw [hslen, ← hP.2]
    exact List.mem_range.mp (List.mem_filter.mp hk).1
  exact stg_def_zero_of_alive key domain P0 (fun _ => (F b).bp) 2 hdrLen OutcV.bga
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH csIO)
    sshDgO G lg τ hdr core ch rs hrd hP hgeom hgt k hkl.le hal

/-- **`stg_outc_def_zeroW` transported to `τ`'s view** (`ValidW` twin of `stg_outc_def_zero_tauN`). -/
theorem stg_outc_def_zero_tauNW (n Lb : ℕ) (hi : Lb + 1 < pf.parts.length) (hin : Lb + 1 < n) (tag : MTag)
    (h64 : 64 ≤ Lq) (P0 : Block.BlockParams) (F : ℕ → OutcV) (b n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (hR : D.r0 (Lb + 1) = stgDefsV P0 2 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH csIO) sshDgO)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hno : ¬ (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs)
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (k : ℕ) (hk : k ∈ stgDrawing P0) :
    ∀ y, sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH csIO
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) k
        (ch, (rs.take k).map Block.SlotRec.draws) y = 0 := by
  intro y
  have hz := stg_outc_def_zeroW key domain hs Lq hL pf rd hL64 hv U hbij D hD n Lb hi hin tag h64 P0 F b n0 hdrLen
    lc h Q e rA rH csIO hR G lg τ hno hdr core ch rs hrd hP hgt hgeom k hk y
  have hslen : core.slots.length = (F b).bp.geom.slots.length := hrd.2.2.2.1.1
  have hkl : k < core.slots.length := by
    rw [hslen, ← hP.2]
    exact List.mem_range.mp (List.mem_filter.mp hk).1
  obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
  obtain ⟨h1, -⟩ := stg_rd_def key domain (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs hrd hgt k q hq
  have hmv := vw_take (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg (hdrLen + (7 + 2))
    (stgDefPos (F b).bp 2 hdrLen k) (by unfold stgDefPos; omega) _
    (vwLoc_sshΦO_any U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH csIO hIOl k
      (ch, (rs.take k).map Block.SlotRec.draws) y) τ
  rw [← hmv, h1]
  exact hz

end StageSlotDefW

/-! ## 5. Stage IN-C LogUp Sum, Zero-Sum, and `StgLkAtV` Run Bridges at W16R2 -/

section IncSumRunW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag)
  {Hdr : Type} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (hL64 : Lq < 2 ^ 64)
  (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
  (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **Part `0`'s `H` opening makes its LogUp sum claim true (W16R2)** on an accepted run outside W16R2's `EvXR`
with no doomed `rtKAW` entrant. -/
theorem ssh_run_lscIW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (gS : OGeo) (hgS : gS.Ok) (hgSQ : gS.Q ≤ 280)
    (hIA : RkPcsAt U tag gS I.pA) (hIH : RkPcsAt U tag gS I.pH) (hOA : RkPcsAt U tag gS O.pA)
    (hOH : RkPcsAt U tag gS O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD).Dm n (A.runLog G).2 (R.tr G (A.run G))) :
    claimSem U I.pH.rows gS.lc gS.Q (decodeRows (encGL (K := K) gS.lc gS.h gS.Q) gS.e (UxC tag Lq h64 gS.h I.pH.rows
        (Block.cutO (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
          (Block.absAt ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oH))
            (R.pf.off 0 + (5 + (4 + mIn)))) (A.runLog G).2)
        (Block.absAt ((R.tr G (A.run G)).take (R.pf.off 0 + (R.pf.part 0).oH))
          (R.pf.off 0 + (5 + (4 + mIn)))))) lscIn = lscIn.value.toK U := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have hi : 0 < R.pf.parts.length := by omega
  have hlen : ∀ (a : ℕ), ((R.tr G (A.run G)).take a).length = a → a ≤ (R.tr G (A.run G)).length := by
    intro a h
    rw [List.length_take] at h
    omega
  obtain ⟨-, ⟨oH⟩⟩ := rx_parts_AHGW (U := U) (gS := gS) (hgS := hgS) (hgSQ := hgSQ) (tag := tag) (h64 := h64)
    (hs := hs) (hL := hL) (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG)
    (outc := outc) (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
    (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
    (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
    (hLb := hLb) (hgeo := hgeo) (Win := Win) (Wout := Wout) (mIn := mIn) (kIn := kIn) (kOut := kOut)
    (base := base) (acc := _) (hacc := rfl) (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout)
    (hX := hX) (i := 0) (hi := hi) (hIA := hIA) (hIH := hIH) (hOA := hOA) (hOH := hOH) (hBA := hBA) (hBH := hBH)
    (hfIA := hfIA) (hfIH := hfIH) (hfOA := hfOA) (hfOH := hfOH) (hfBA := hfBA) (hfBH := hfBH) (lscIn := lscIn)
    (lscOut := lscOut) (hlscIn := hlscIn) (hlscOut := hlscOut) (hmIn := hmIn) (ps := _) (hps := rfl) (lsc := _)
    (hlsc := rfl)
  have ndA := wr_ndAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD n (A.runLog G).2 (R.tr G (A.run G)) hA 0
    hi hn
  have sH := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) 0).gH
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) 0).nH
    (fun hdr => (rxAcc Win Wout Pk R.pf Lb 0 hdr).claims.h ++ [rxLsc lscIn lscOut Pk Lb 0]) _
    (rtW R.pf.sqs) _ (A.runLog G).2 (R.tr G (A.run G))
    (ndA _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hlen _ oH.hpl) oH.hpre
    (by have h := oH.hcnt; rw [← oH.hrd] at h; exact h)
  have hv := sH (rxLsc lscIn lscOut Pk Lb 0) (List.mem_append_right _ List.mem_cons_self)
  simp only [wrOSem, rkOpen, UxW_eq_cut] at hv
  exact hv

/-- **`IncSum` at the run's whole view (W16R2)** (`ValidW` twin of `shd_incSum_run`). -/
theorem shd_incSum_runW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (hIA : RkPcsAt U tag ogStage I.pA) (hIH : RkPcsAt U tag ogStage I.pH) (hOA : RkPcsAt U tag ogStage O.pA)
    (hOH : RkPcsAt U tag ogStage O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (D : RtKData K Lq)
    (hDe : D = ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG ogStage R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG ogStage R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (hU : U ^ 2 = algebraMap GF K 7) (hbL : (inc (A.run G).1.hdr).geo.bLogN = 14)
    (hti : (inc (A.run G).1.hdr).pub.tiLog = 12) (hvoc : (inc (A.run G).1.hdr).pub.vocLog = 17)
    (hlt : (inc (A.run G).1.hdr).pub.lt = 12) :
    IncSum (shdIncHd U tag h64 (inc (A.run G).1.hdr).pub ogStage.lc ogStage.h ogStage.Q ogStage.e I.pH.rows
      (R.pf.off 0 + 5 + 4 + mIn) (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2
        (R.tr G (A.run G)))) := by
  subst hDe
  have h := ssh_run_lscIW U hbij tag h64 hs hL hL64 Lb preA preB start inc incG outc outcG Pk sgeom check paths digest
    bRows bLogN bndCheck bndOpen R hv cx0 pin pout I O bp wXk gXk mXk hσ hLb hgeo ogStage ogStage_ok (by decide)
    hIA hIH hOA hOH hBA hBH hfIA hfIH hfOA hfOH hfBA hfBH Win Wout lscIn lscOut mIn kIn kOut hlscIn hlscOut hmIn
    base rdx eL hD n hn A G hE hWin hWout hX hA
  have hσ0 : R.σs[0]? = some (rtIncSeg inc incG cx0 pin) := by rw [hσ]; rfl
  have hp0 : R.pf.part 0 = pin := rx_part_of R 0 _ hσ0
  have hH : R.pf.off 0 + (5 + (4 + mIn)) < R.pf.off 0 + (R.pf.part 0).oH := by
    have hpre0 := I.hpre (A.run G).1.hdr cx0
    rw [hmIn] at hpre0
    rw [hp0]
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  rw [ssh_absAt_take _ _ _ hH] at h
  have hlsc : lscIn = (incLay (inc (A.run G).1.hdr).pub 14).logupSumClaim := by
    rw [← hlscIn (A.run G).1.hdr]
    show (incLay (inc (A.run G).1.hdr).pub (inc (A.run G).1.hdr).geo.bLogN).logupSumClaim = _
    rw [hbL]
  have hz : lscIn.value.toK U = 0 := by rw [hlsc]; exact Fp2.toK_zero U
  rw [hz, hlsc] at h
  refine shd_incSum_of_lsc U tag h64 hU (inc (A.run G).1.hdr).pub hti hvoc hlt I.pH.rows (R.pf.off 0 + 5 + 4 + mIn) _ ?_
  rw [show R.pf.off 0 + 5 + 4 + mIn = R.pf.off 0 + (5 + (4 + mIn)) by omega]
  exact h

/-- **SIC_ZS at every reading of an accepted run (W16R2)** (`ValidW` twin of `shd_zs_run`). -/
theorem shd_zs_runW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (hIA : RkPcsAt U tag ogStage I.pA) (hIH : RkPcsAt U tag ogStage I.pH) (hOA : RkPcsAt U tag ogStage O.pA)
    (hOH : RkPcsAt U tag ogStage O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (htI : I.tag = tag) (htO : O.tag = tag) (htB : ∀ k, (bp k).tag = tag)
    (hfIM : 8 * (2 * pin.S + 4) ≤ Lq) (hfOM : 8 * (2 * pout.S + 4) ≤ Lq) (hfBM : ∀ k, 8 * (2 * (bp k).S + 4) ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (hkIn : ∀ hd, (inc hd).lay.nFunctionals = kIn) (hkOut : ∀ hd v, (outc hd v).lay.nFunctionals = kOut)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (D : RtKData K Lq)
    (hDe : D = ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG ogStage R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG ogStage R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (hMk : ¬ (rtKMW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (hns : ¬ (rtKslW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (hU : U ^ 2 = algebraMap GF K 7)
    (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (hinc : ∀ hd, inc hd = shdP_incV tag Rp embDigest embFold bInRow)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (R.pf.off 0 + 5 + (7 + mIn)) csIO)
    (hS : D.sls 0 = stgSchedV (shdP_P0in tag Rp embDigest embFold bInRow) mIn (R.pf.off 0 + 5) stgHostIn
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgFstIC U hbij tag h64 (shdP_P0in tag Rp embDigest embFold bInRow)
        (vdWin (shdP_incV tag Rp embDigest embFold bInRow)) (R.pf.off 0 + pin.pre) (R.pf.off 0 + 5) mIn
        ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows pin.S csIO))
    (hIOC : StgClaimsIOC U key domain (inc (A.run G).1.hdr) mIn (R.pf.off 0 + 5) (R.pf.off 0 + pin.pre)
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows (R.pf.off 0 + 5)
        (R.pf.off 0 + 5 + 4 + mIn) csIO) G (A.runLog G).2 (R.tr G (A.run G))) :
    ∀ hdr core ch rs, StgRd key domain Lq
        (fun ch => (shdP_incV tag Rp embDigest embFold bInRow).bp
          (incCtx (shdP_incV tag Rp embDigest embFold bInRow).pub ch)) mIn (R.pf.off 0 + 5)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G (R.tr G (A.run G)) hdr core ch rs →
      ∑ j, (shdIncHd U tag h64 (shdP_incV tag Rp embDigest embFold bInRow).pub ogStage.lc ogStage.h ogStage.Q
        ogStage.e I.pH.rows (R.pf.off 0 + 5 + 4 + mIn)
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (R.tr G (A.run G)))).2.2 j = 0 := by
  intro hdr core ch rs hrd
  subst hDe
  have hAH := ssh_AHAtIW U hbij tag h64 hs hL hL64 Lb preA preB start inc incG outc outcG Pk sgeom check paths digest
    bRows bLogN bndCheck bndOpen R hv cx0 pin pout I O bp wXk gXk mXk hσ hLb hgeo ogStage ogStage_ok (by decide)
    hIA hIH hOA hOH hBA hBH hfIA hfIH hfOA hfOH hfBA hfBH Win Wout lscIn lscOut mIn kIn kOut hlscIn hlscOut hmIn
    base rdx eL hD n hn A G hE hWin hWout hX hA csIO
  have hIO := ssh_iosOfIOC U key domain (inc (A.run G).1.hdr) mIn (R.pf.off 0 + 5)
    (R.pf.off 0 + pin.pre) (hmIn _) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (fun v k => StageV.incElog ((vdWin (shdP_incV tag Rp embDigest embFold bInRow))
        (v.2.take (R.pf.off 0 + pin.pre))).pub
      ((vdWin (shdP_incV tag Rp embDigest embFold bInRow)) (v.2.take (R.pf.off 0 + pin.pre))).geo.bLogN k)
    (fun v k => (congrArg (fun W : IncV => StageV.incElog W.pub W.geo.bLogN k) (hinc (A.run G).1.hdr)).symm)
    _ G _ _ (I.hgt _) (fun cx k hk => (I.hgeomL _ cx k hk).1)
    (fun cx => by rw [← I.hpre (A.run G).1.hdr cx, hmIn]; omega) hIOC
  have hM := ssh_MAtIOW (U := U) (hbij := hbij) (tag := tag) (h64 := h64) (hs := hs) (hL := hL) (hL64 := hL64)
    (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG) (outc := outc)
    (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
    (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
    (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
    (hLb := hLb) (hgeo := hgeo) (gS := ogStage) (htI := htI) (htO := htO) (htB := htB) (hfIM := hfIM)
    (hfOM := hfOM) (hfBM := hfBM) (Win := Win) (Wout := Wout) (lscIn := lscIn) (lscOut := lscOut) (mIn := mIn)
    (kIn := kIn) (kOut := kOut) (hmIn := hmIn) (hkIn := hkIn) (hkOut := hkOut) (base := base) (rdx := rdx)
    (eL := eL) (hD := hD) (n := n) (hn := hn) (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout)
    (hX := hX) (hM := hMk)
  have htrue := ssh_trueAtC_of_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (ssh_readI key domain inc (shdP_incV tag Rp embDigest embFold bInRow) hinc (A.run G).1.hdr _ _
      (R.pf.off 0 + pin.pre) _ _ _ _ _) hAH hIO hM.1
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have hall := ssh_hDIC_allW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD tag h64 hU n (by omega) (by omega)
    (fun ch => (inc (A.run G).1.hdr).bp (incCtx (inc (A.run G).1.hdr).pub ch))
    (shdP_P0in tag Rp embDigest embFold bInRow) (shdP_incV tag Rp embDigest embFold bInRow)
    (R.pf.off 0 + pin.pre) (R.pf.off 0 + 5) mIn ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows pin.S
    csIO (fun ch => by rw [hinc]; exact shdP_hPin tag Rp embDigest embFold bInRow (A.run G).1.hdr _)
    (fun _ => I.hgt _) (fun _ k hk => (I.hgeomL _ _ k hk).1) (fun _ => stg_hhIn inc _ _)
    (shdP_hNin tag Rp embDigest embFold bInRow) (shdP_hN64I tag Rp embDigest embFold bInRow)
    hIOl
    G (A.runLog G).2 (R.tr G (A.run G)) hS hns htrue
  have hrd' : StgRd key domain Lq (fun ch => (inc (A.run G).1.hdr).bp (incCtx (inc (A.run G).1.hdr).pub ch)) mIn
      (R.pf.off 0 + 5) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G (R.tr G (A.run G)) hdr core ch rs := by
    rw [hinc]; exact hrd
  have h3 : 3 < (shdP_P0in tag Rp embDigest embFold bInRow).geom.slots.length := by
    rw [shdP_P0in_slots tag Rp embDigest embFold bInRow]; decide
  obtain ⟨r, hr, _, hΦ⟩ := hall hdr core ch rs hrd' 3 h3
  rw [hinc] at hΦ
  have hrl : 3 < rs.length := (List.getElem?_eq_some_iff.mp hr).1
  exact shd_zs_of_phi U hbij tag h64 hU Rp embDigest embFold bInRow _ _ I.pA.rows I.pH.rows (R.pf.off 0 + 5)
    (R.pf.off 0 + 5 + 4 + mIn) csIO _ _ ((rs.take 3).map Block.SlotRec.draws)
    (by rw [List.length_map, List.length_take]; omega) r.draws hΦ

end IncSumRunW

section IncLkRunW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **No doomed `rtKR0W` entrant: SIC_QZC's and SIC_TZC's conclusions at every reading (W16R2 boundary)**
(`ValidW` twin of `shd_inc_qt_run_w16`). -/
theorem shd_inc_qt_runW (hU : U ^ 2 = algebraMap GF K 7) (n : ℕ) (hi : 0 < pf.parts.length) (hin : 0 < n)
    (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (n0 hdrLen iB rA rH rX : ℕ) (hrA : rA = 41) (hrX : rX = 38)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (hcsO : ∀ w z, csIO w .out z = claimSem U rX 14 280 (bxUxVW16 tag Lq h64 rX iB w) z)
    (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIO)
    (hR : D.r0 0 = stgDefsV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH csIO) sshDgI)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hno : ¬ (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) :
    ∀ hdr core ch rs, StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ch.length = 15
      ∧ QzcHolds (incQ (shdIncLayW16 U tag h64 P Vi.pub Epad iB hdrLen
            (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hvP hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH (hdrLen + 4 + 15)
            (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ)))
        (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
        ((shdIncLayW16 U tag h64 P Vi.pub Epad iB hdrLen
          (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hvP hV htok hcq).g (incChalOf U ch))
        (shdIncLayW16 U tag h64 P Vi.pub Epad iB hdrLen
          (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hvP hV htok hcq).bos
      ∧ TzcHolds (incT (shdIncLayW16 U tag h64 P Vi.pub Epad iB hdrLen
            (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ) hvP hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH (hdrLen + 4 + 15)
            (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ)))
        (incChalOf U ch).1.2 := by
  intro hdr core ch rs hrd
  obtain ⟨hch, hl⟩ := stg_rd_chal key domain _ 15 hdrLen _ G τ hdr core ch rs hrd
  have hmem : ∀ k, k < 3 → 0 < P0.draws k → k ∈ stgDrawing P0 := fun k hk hdk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hdk⟩
  have hslen : core.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.slots.length := hrd.2.2.2.1.1
  obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
  have hrsl : rs.length = core.slots.length :=
    (ssh_rd_facts key domain _ 15 hdrLen _ G τ hdr core ch rs hrd (hgt ch) (hgeom ch) acc t' hacc).1
  have hcore3 : 3 ≤ rs.length := by rw [hrsl, hslen, ← (hP ch).2]; exact hsl
  have hz1 := stg_inc_def_zeroW key domain hs Lq hL pf rd hL64 hv U hbij D hD n hi hin tag h64 P0 Vi n0 hdrLen
    ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH csIO hIOl hR G lg τ hno hdr core ch rs hrd (hP ch) (hgt ch)
    (hgeom ch) 1 (hmem 1 (by norm_num) hd1)
  have hz2 := stg_inc_def_zeroW key domain hs Lq hL pf rd hL64 hv U hbij D hD n hi hin tag h64 P0 Vi n0 hdrLen
    ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH csIO hIOl hR G lg τ hno hdr core ch rs hrd (hP ch) (hgt ch)
    (hgeom ch) 2 (hmem 2 (by norm_num) hd2)
  refine ⟨hl, shd_inc_qt_w16 U hbij tag h64 hU P P0 Vi Epad iB hdrLen rA rH (hdrLen + 4 + 15) rX hrA hrX csIO _
    (hcsO _) hIO1 ch hl hch (hP ch) hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq
    ((rs.take 1).map Block.SlotRec.draws) ((rs.take 2).map Block.SlotRec.draws)
    (by rw [List.length_map, List.length_take]; omega) (by rw [List.length_map, List.length_take]; omega) hz1 hz2⟩

/-- **Stage IN-C `StgLkAtV` at `shd_ΛIW16` on a run with no doomed `rtKR0W` entrant, given the two sum facts at
the readings** (`ValidW` twin of `shd_hLI_runR_w16`). -/
theorem shd_hLI_runW (hU : U ^ 2 = algebraMap GF K 7) (n : ℕ) (hi : 0 < pf.parts.length) (hin : 0 < n)
    (tag : MTag) (h64 : 64 ≤ Lq) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (n0 hdrLen iB rA rH rX : ℕ) (hB : iB < hdrLen + 4)
    (hrA : rA = 41) (hrX : rX = 38)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (hcsO : ∀ w z, csIO w .out z = claimSem U rX 14 280 (bxUxVW16 tag Lq h64 rX iB w) z)
    (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIO)
    (hR : D.r0 0 = stgDefsV P0 15 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH csIO) sshDgI)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hno : ¬ (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (hsum : ∀ hdr core ch rs, StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ShdIncSumAt U tag h64 Vi.pub rH (hdrLen + 4 + 15)
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ)) :
    StgLkAtV U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (shd_ΛIW16 U tag h64 P Vi.pub Epad iB hdrLen) G lg τ :=
  shd_hLI_of_rd_w16 U tag h64 P Vi.pub Epad iB hdrLen rH (hdrLen + 4 + 15) hB hvP hV htok hcq key domain
    (fun ch => Vi.bp (incCtx Vi.pub ch)) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G lg τ
    (shd_inc_qt_runW key domain hs Lq hL pf rd hL64 hv U hbij D hD hU n hi hin tag h64 P P0 Vi Epad n0 hdrLen iB rA
      rH rX hrA hrX csIO hIOl hcsO hIO1 hR hP hgt hgeom hsl hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb
      hvP hV htok hcq G lg τ hno) hsum

end IncLkRunW

/-! ## 6. Stage OUT-C LogUp Sum, Zero-Sum, and `StgLkAtV` Run Bridges at W16R2 -/

section OutSumRunW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag)
  {Hdr : Type} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (hL64 : Lq < 2 ^ 64)
  (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
  (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **Part `Lb + 1`'s `H` opening makes its LogUp sum claim true (W16R2)** on an accepted run outside W16R2's `EvXR`
with no doomed `rtKAW` entrant. -/
theorem ssh_run_lscOW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (gS : OGeo) (hgS : gS.Ok) (hgSQ : gS.Q ≤ 280)
    (hIA : RkPcsAt U tag gS I.pA) (hIH : RkPcsAt U tag gS I.pH) (hOA : RkPcsAt U tag gS O.pA)
    (hOH : RkPcsAt U tag gS O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD).Dm n (A.runLog G).2 (R.tr G (A.run G))) :
    claimSem U O.pH.rows gS.lc gS.Q (decodeRows (encGL (K := K) gS.lc gS.h gS.Q) gS.e (UxC tag Lq h64 gS.h O.pH.rows
        (Block.cutO (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
          (Block.absAt ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oH))
            (R.pf.off (Lb + 1) + (2 + (4 + 2)))) (A.runLog G).2)
        (Block.absAt ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oH))
          (R.pf.off (Lb + 1) + (2 + (4 + 2)))))) lscOut = lscOut.value.toK U := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have hi : Lb + 1 < R.pf.parts.length := by omega
  have hlen : ∀ (a : ℕ), ((R.tr G (A.run G)).take a).length = a → a ≤ (R.tr G (A.run G)).length := by
    intro a h
    rw [List.length_take] at h
    omega
  obtain ⟨-, ⟨oH⟩⟩ := rx_parts_AHGW (U := U) (gS := gS) (hgS := hgS) (hgSQ := hgSQ) (tag := tag) (h64 := h64)
    (hs := hs) (hL := hL) (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG)
    (outc := outc) (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
    (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
    (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
    (hLb := hLb) (hgeo := hgeo) (Win := Win) (Wout := Wout) (mIn := mIn) (kIn := kIn) (kOut := kOut)
    (base := base) (acc := _) (hacc := rfl) (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout)
    (hX := hX) (i := Lb + 1) (hi := hi) (hIA := hIA) (hIH := hIH) (hOA := hOA) (hOH := hOH) (hBA := hBA) (hBH := hBH)
    (hfIA := hfIA) (hfIH := hfIH) (hfOA := hfOA) (hfOH := hfOH) (hfBA := hfBA) (hfBH := hfBH) (lscIn := lscIn)
    (lscOut := lscOut) (hlscIn := hlscIn) (hlscOut := hlscOut) (hmIn := hmIn) (ps := _) (hps := rfl) (lsc := _)
    (hlsc := rfl)
  have ndA := wr_ndAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD n (A.runLog G).2 (R.tr G (A.run G)) hA (Lb + 1)
    hi hn
  have sH := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) (Lb + 1)).gH
    ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) (Lb + 1)).nH
    (fun hdr => (rxAcc Win Wout Pk R.pf Lb (Lb + 1) hdr).claims.h ++ [rxLsc lscIn lscOut Pk Lb (Lb + 1)]) _
    (rtW R.pf.sqs) _ (A.runLog G).2 (R.tr G (A.run G))
    (ndA _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hlen _ oH.hpl) oH.hpre
    (by have h := oH.hcnt; rw [← oH.hrd] at h; exact h)
  have hv := sH (rxLsc lscIn lscOut Pk Lb (Lb + 1)) (List.mem_append_right _ List.mem_cons_self)
  simp only [wrOSem, rkOpen, UxW_eq_cut] at hv
  rw [rxPs_out, rxLsc_out] at hv
  exact hv

/-- **`OutCSum` at the run's whole view (W16R2)** (`ValidW` twin of `shd_outcSum_run`). -/
theorem shd_outcSum_runW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (hIA : RkPcsAt U tag ogStage I.pA) (hIH : RkPcsAt U tag ogStage I.pH) (hOA : RkPcsAt U tag ogStage O.pA)
    (hOH : RkPcsAt U tag ogStage O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (D : RtKData K Lq)
    (hDe : D = ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG ogStage R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG ogStage R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (hU : U ^ 2 = algebraMap GF K 7) (Op : OutcPub) (hlscO : lscOut = (outcLay Op 14).logupSumClaim)
    (hllo : Op.llo = 12) (hldo : Op.ldo = 12) (hltab : Op.ltab = 12) (hlt : Op.lt = 12) :
    OutCSum (shdOutcHd U tag h64 Op O.pH.rows (R.pf.off (Lb + 1) + 2 + 4 + 2)
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (R.tr G (A.run G)))) := by
  subst hDe
  have h := ssh_run_lscOW U hbij tag h64 hs hL hL64 Lb preA preB start inc incG outc outcG Pk sgeom check paths digest
    bRows bLogN bndCheck bndOpen R hv cx0 pin pout I O bp wXk gXk mXk hσ hLb hgeo ogStage ogStage_ok (by decide)
    hIA hIH hOA hOH hBA hBH hfIA hfIH hfOA hfOH hfBA hfBH Win Wout lscIn lscOut mIn kIn kOut hlscIn hlscOut hmIn
    base rdx eL hD n hn A G hE hWin hWout hX hA
  have hσo : R.σs[Lb + 1]? = some (rtOutcSeg outc outcG pout) := by
    rw [hσ]
    exact rx_getOut _ _ _ _
  have hpo : R.pf.part (Lb + 1) = pout := rx_part_of R (Lb + 1) _ hσo
  have hH : R.pf.off (Lb + 1) + (2 + (4 + 2)) < R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oH := by
    have hpre0 := O.hpre (A.run G).1.hdr (A.run G).1.verdict
    rw [hpo]
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  rw [ssh_absAt_take _ _ _ hH] at h
  have hz : (lscOut.value).toK U = 0 := by rw [hlscO]; exact Fp2.toK_zero U
  rw [hz, hlscO] at h
  refine shd_outcSum_of_lsc U tag h64 hU Op hllo hldo hltab hlt O.pH.rows (R.pf.off (Lb + 1) + 2 + 4 + 2) _ ?_
  rw [show R.pf.off (Lb + 1) + 2 + 4 + 2 = R.pf.off (Lb + 1) + (2 + (4 + 2)) by omega]
  exact h

/-- **OUTC-07 ZS at every reading of an accepted run (W16R2)** (`ValidW` twin of `shd_zsO_run`). -/
theorem shd_zsO_runW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (hIA : RkPcsAt U tag ogStage I.pA) (hIH : RkPcsAt U tag ogStage I.pH) (hOA : RkPcsAt U tag ogStage O.pA)
    (hOH : RkPcsAt U tag ogStage O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (htI : I.tag = tag) (htO : O.tag = tag) (htB : ∀ k, (bp k).tag = tag)
    (hfIM : 8 * (2 * pin.S + 4) ≤ Lq) (hfOM : 8 * (2 * pout.S + 4) ≤ Lq) (hfBM : ∀ k, 8 * (2 * (bp k).S + 4) ≤ Lq)
    (F : ℕ → OutcV) (Win : List (TItem × Dig) → IncV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (hkIn : ∀ hd, (inc hd).lay.nFunctionals = kIn) (hkOut : ∀ hd v, (outc hd v).lay.nFunctionals = kOut)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (D : RtKData K Lq)
    (hDe : D = ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG ogStage R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG ogStage R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win (vdWout F) Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : vdWout F ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre))
      = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (hMk : ¬ (rtKMW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (hns : ¬ (rtKslW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (hU : U ^ 2 = algebraMap GF K 7)
    (P0 : Block.BlockParams) (hPout : ∀ hd v, StgSame P0 (outc hd v).bp)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64) (h7 : 7 < P0.geom.slots.length)
    (Op : OutcPub) (hGb : (outc (A.run G).1.hdr (A.run G).1.verdict).geo.bLogN = 14)
    (hOL : outcLay (outc (A.run G).1.hdr (A.run G).1.verdict).pub 14 = outcLay Op 14)
    (hlt : (outc (A.run G).1.hdr (A.run G).1.verdict).pub.lt = 12)
    (hlc : 0 < (outc (A.run G).1.hdr (A.run G).1.verdict).bp.logCols)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (R.pf.off (Lb + 1) + 2 + (7 + 2)) csIO)
    (hS : D.sls (Lb + 1) = stgSchedV P0 2 (R.pf.off (Lb + 1) + 2) (stgHostOut P0)
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgFstO U hbij tag h64 P0 (vdWout F) (R.pf.off (Lb + 1) + pout.pre) (R.pf.off (Lb + 1) + 2)
        ogStage.lc ogStage.h ogStage.Q ogStage.e O.pA.rows O.pH.rows pout.S csIO))
    (hIOC : StgClaimsIOCO U key domain (outc (A.run G).1.hdr (A.run G).1.verdict).bp (R.pf.off (Lb + 1) + 2)
      (R.pf.off (Lb + 1) + pout.pre) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e O.pA.rows O.pH.rows (R.pf.off (Lb + 1) + 2)
        (R.pf.off (Lb + 1) + 2 + 4 + 2) csIO) G (A.runLog G).2 (R.tr G (A.run G))) :
    ∀ hdr core ch rs, StgRd key domain Lq (fun _ => (outc (A.run G).1.hdr (A.run G).1.verdict).bp) 2
        (R.pf.off (Lb + 1) + 2) OutcV.bga G (R.tr G (A.run G)) hdr core ch rs →
      ∑ j, (shdOutcHd U tag h64 Op O.pH.rows (R.pf.off (Lb + 1) + 2 + 4 + 2)
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (R.tr G (A.run G)))).2.2.2 j = 0 := by
  intro hdr core ch rs hrd
  subst hDe
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have hAH := ssh_AHAtOW (U := U) (hbij := hbij) (tag := tag) (h64 := h64) (hs := hs) (hL := hL) (hL64 := hL64)
    (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG) (outc := outc)
    (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
    (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
    (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
    (hLb := hLb) (hgeo := hgeo) (gS := ogStage) (hgS := ogStage_ok) (hgSQ := by decide) (hIA := hIA) (hIH := hIH)
    (hOA := hOA) (hOH := hOH) (hBA := hBA) (hBH := hBH) (hfIA := hfIA) (hfIH := hfIH) (hfOA := hfOA)
    (hfOH := hfOH) (hfBA := hfBA) (hfBH := hfBH) (Win := Win) (Wout := vdWout F) (lscIn := lscIn)
    (lscOut := lscOut) (mIn := mIn) (kIn := kIn) (kOut := kOut) (hlscIn := hlscIn) (hlscOut := hlscOut)
    (hmIn := hmIn) (base := base) (rdx := rdx) (eL := eL) (hD := hD) (n := n) (hn := hn) (A := A) (G := G)
    (hE := hE) (hWin := hWin) (hWout := hWout) (hX := hX) (hA := hA) (csIO := csIO)
  have hM := ssh_MAtIOW (U := U) (hbij := hbij) (tag := tag) (h64 := h64) (hs := hs) (hL := hL) (hL64 := hL64)
    (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG) (outc := outc)
    (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
    (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
    (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
    (hLb := hLb) (hgeo := hgeo) (gS := ogStage) (htI := htI) (htO := htO) (htB := htB) (hfIM := hfIM)
    (hfOM := hfOM) (hfBM := hfBM) (Win := Win) (Wout := vdWout F) (lscIn := lscIn) (lscOut := lscOut) (mIn := mIn)
    (kIn := kIn) (kOut := kOut) (hmIn := hmIn) (hkIn := hkIn) (hkOut := hkOut) (base := base) (rdx := rdx)
    (eL := eL) (hD := hD) (n := n) (hn := hn) (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout)
    (hX := hX) (hM := hMk)
  have hIO := ssh_ioOfIOCO U key domain (outc (A.run G).1.hdr (A.run G).1.verdict).bp (R.pf.off (Lb + 1) + 2)
    (R.pf.off (Lb + 1) + pout.pre) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e O.pA.rows O.pH.rows (R.pf.off (Lb + 1) + 2)
      (R.pf.off (Lb + 1) + 2 + 4 + 2) csIO) G (A.runLog G).2 (R.tr G (A.run G))
    (O.hgt _ _) (fun k hk => (O.hgeomL _ _ k hk).1)
    (by rw [← O.hpre (A.run G).1.hdr (A.run G).1.verdict]
        exact (fun a b => by omega : ∀ a b : ℕ, a + (11 + b) = a + 2 + (7 + 2) + b) _ _)
    hIOC
  have htrue := ssh_trueAt_of_split U key domain (fun _ => (outc (A.run G).1.hdr (A.run G).1.verdict).bp) 2
    (R.pf.off (Lb + 1) + 2) OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (fun v _ => ((vdWout F) (v.2.take (R.pf.off (Lb + 1) + pout.pre))).bp)
    (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e O.pA.rows O.pH.rows (R.pf.off (Lb + 1) + 2)
      (R.pf.off (Lb + 1) + 2 + 4 + 2) csIO)
    (stgMsv U tag h64 pout.S (R.pf.off (Lb + 1) + 2 + 3)) G (A.runLog G).2 (R.tr G (A.run G))
    (ssh_readO key domain F _ _ _ _ _ _ _ (congrArg OutcV.bp hWout) (O.hgt _ _))
    (ssh_claimsAt_of_split U key domain _ _ _ _ _ _ G _ _ hAH hIO) hM.2
  have hhf := ssh_hostAt_of_M U key domain (fun _ => (outc (A.run G).1.hdr (A.run G).1.verdict).bp) 2
    (R.pf.off (Lb + 1) + 2) OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (stgMsv U tag h64 pout.S (R.pf.off (Lb + 1) + 2 + 3)) G (A.runLog G).2 (R.tr G (A.run G)) hM.2
  have hall := ssh_hDO_allW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD tag h64 hU n (Lb + 1) (by omega)
    (by omega) (fun _ => (outc (A.run G).1.hdr (A.run G).1.verdict).bp) P0 F (R.pf.off (Lb + 1) + pout.pre)
    (R.pf.off (Lb + 1) + 2) ogStage.lc ogStage.h ogStage.Q ogStage.e O.pA.rows O.pH.rows pout.S csIO
    (fun _ => hPout _ _) (fun _ => O.hgt _ _) (fun _ k hk => (O.hgeomL _ _ k hk).1)
    (fun _ => stg_hhOut outc P0 hPout (A.run G).1.hdr (A.run G).1.verdict) hN hN64 hIOl
    G (A.runLog G).2 (R.tr G (A.run G)) hS hns htrue hhf
  obtain ⟨r, -, -, hΦ⟩ := hall hdr core ch rs hrd 7 h7
  have hrl : 7 ≤ rs.length := by
    have hslen : core.slots.length = (outc (A.run G).1.hdr (A.run G).1.verdict).bp.geom.slots.length :=
      hrd.2.2.2.1.1
    obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
    have hrsl : rs.length = core.slots.length :=
      (ssh_rd_facts key domain _ 2 (R.pf.off (Lb + 1) + 2) _ G _ hdr core ch rs hrd (O.hgt _ _)
        (fun k hk => (O.hgeomL _ _ k hk).1) acc t' hacc).1
    rw [hrsl, hslen, ← (hPout (A.run G).1.hdr (A.run G).1.verdict).2]
    omega
  exact shd_zsO_of_phi U hbij tag h64 hU P0 (outc (A.run G).1.hdr (A.run G).1.verdict) (hPout _ _) Op hGb hOL hlt
    hlc O.pA.rows O.pH.rows (R.pf.off (Lb + 1) + 2) (R.pf.off (Lb + 1) + 2 + 4 + 2) csIO _ _
    ((rs.take 7).map Block.SlotRec.draws) (by rw [List.length_map, List.length_take]; omega) r.draws hΦ

end OutSumRunW

section OutLkRunW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **OUT-C byte slots at every reading from no doomed `rtKR0W` entrant** (`ValidW` twin of `shd_outc_slots_runN`). -/
theorem shd_outc_slots_runNW (hU : U ^ 2 = algebraMap GF K 7) (n Lb : ℕ) (hi : Lb + 1 < pf.parts.length)
    (hin : Lb + 1 < n) (tag : MTag) (h64 : 64 ≤ Lq) (O : OutcPub) (P0 : Block.BlockParams) (F : ℕ → OutcV)
    (b n0 hdrLen rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (hR : D.r0 (Lb + 1) = stgDefsV P0 2 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦO U hbij tag h64 P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO) sshDgO)
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length)
    (hGb : (F b).geo.bLogN = 14) (hOL : outcLay (F b).pub 14 = outcLay O 14)
    (hllo : (F b).pub.llo = 12) (hldo : (F b).pub.ldo = 12) (hltab : (F b).pub.ltab = 12)
    (hlt : (F b).pub.lt ≤ ogStage.lc) (hlc : 0 < (F b).bp.logCols)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hW : vdWout F (τ.take n0) = F b)
    (hno : ¬ (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) :
    ShdOutcSlotsT U key domain (fun _ => (F b).bp) hdrLen OutcV.bga tag h64 O 76 hdrLen
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ)
      (shdOutcHd U tag h64 O rH (hdrLen + 4 + 2) (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ))
      G τ := by
  intro hdr core ch rs hrd
  obtain ⟨hch, hl⟩ := stg_rd_chal key domain _ 2 hdrLen _ G τ hdr core ch rs hrd
  have hslen : core.slots.length = (F b).bp.geom.slots.length := hrd.2.2.2.1.1
  obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
  have hrsl : rs.length = core.slots.length :=
    (ssh_rd_facts key domain _ 2 hdrLen _ G τ hdr core ch rs hrd hgt hgeom acc t' hacc).1
  have hrs7 : 7 ≤ rs.length := by rw [hrsl, hslen, ← hP.2]; exact hsl
  have hmem : ∀ k, k < 7 → 0 < P0.draws k → k ∈ stgDrawing P0 := fun k hk hdk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hdk⟩
  have hd4 : 0 < P0.draws 4 := by rw [hP.1]; show 0 < (F b).pub.llo + 2 + 1; omega
  have hd5 : 0 < P0.draws 5 := by rw [hP.1]; show 0 < (F b).pub.ldo + 10 + 1; omega
  have hd6 : 0 < P0.draws 6 := by rw [hP.1]; show 0 < (F b).pub.ltab + 2 + 1; omega
  have hN4 : stgN P0 4 = 13 := by unfold stgN; rw [stg_slotShape hP]; show (F b).pub.llo + 1 = 13; omega
  have hN5 : stgN P0 5 = 13 := by unfold stgN; rw [stg_slotShape hP]; show (F b).pub.ldo + 1 = 13; omega
  have hN6 : stgN P0 6 = 13 := by unfold stgN; rw [stg_slotShape hP]; show (F b).pub.ltab + 1 = 13; omega
  set w := stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ with hw
  have hzk : ∀ k, k ∈ stgDrawing P0 → ∀ y : Fin (P0.draws k) → K,
      stgΦB U hbij P0 (F b).bp
        (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
        (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := by
    intro k hk y
    have h := stg_outc_def_zero_tauNW key domain hs Lq hL pf rd hL64 hv U hbij D hD n Lb hi hin tag h64 P0 F b n0
      hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO hIOl hR G lg τ hno hdr core ch rs hrd hP hgt hgeom
      k hk y
    have h' : stgΦB U hbij P0 (vdWout F (τ.take n0)).bp
        (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
        (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := h
    rw [hW] at h'
    exact h'
  have hlen : ∀ k, k ≤ 7 → ((rs.take k).map Block.SlotRec.draws).length = k := fun k hk => by
    rw [List.length_map, List.length_take]; omega
  refine ⟨hl, fun z => ?_, fun k c => ?_, fun c => ?_, fun c => ?_⟩
  · obtain ⟨e1, -⟩ := outc_lzc_clauses U hbij hU tag h64 P0 (F b) hP ch hch ogStage.lc ogStage.h ogStage.Q ogStage.e
      76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 4).map Block.SlotRec.draws) (hlen 4 (by norm_num))
      (hzk 4 (hmem 4 (by norm_num) hd4)) 12 hllo z
    obtain ⟨v3, v4⟩ := outc_lzc_vals U hbij tag h64 hU O (F b) 76 rH hdrLen (hdrLen + 4 + 2) csIO w hGb hOL hllo hlc
      (N := stgN P0 4) hN4 z
    have e1' : shdLzcR U hbij (F b)
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 4) z 4
        * ((ch.getD 1 Fp2.zero).toK U - (shdLzcR U hbij (F b)
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 4) z 3 + (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF))) - 1 = 0 := e1
    rw [v3, v4] at e1'
    exact e1'
  · have e := outc_dzc_pairs U hbij hU tag h64 P0 (F b) hP ch hch ogStage.lc ogStage.h ogStage.Q ogStage.e
      76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 5).map Block.SlotRec.draws) (hlen 5 (by norm_num))
      (hzk 5 (hmem 5 (by norm_num) hd5)) 12 hldo c k.val k.isLt
    rw [outc_dzc_vals U hbij tag h64 hU O (F b) 76 rH hdrLen (hdrLen + 4 + 2) csIO w ch hGb hOL hldo hlc
      (N := stgN P0 5) hN5 c k] at e
    exact e
  · obtain ⟨t1, -, -⟩ := outc_tab_clauses U hbij hU tag h64 P0 (F b) hP ch hch ogStage.lc ogStage.h ogStage.Q
      ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 6).map Block.SlotRec.draws) (hlen 6 (by norm_num))
      (hzk 6 (hmem 6 (by norm_num) hd6)) 12 hltab c
    obtain ⟨-, v1, v2, v3⟩ := outc_tab_vals U hbij tag h64 hU O (F b) 76 rH hdrLen (hdrLen + 4 + 2) csIO w ch hGb hOL
      hltab hlc (N := stgN P0 6) hN6 c
    have t1' : shdTabR U hbij (F b) ch
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 3
        * ((ch.getD 1 Fp2.zero).toK U - shdTabR U hbij (F b) ch
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 1)
        - shdTabR U hbij (F b) ch
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 2 = 0 := t1
    rw [v1, v2, v3] at t1'
    exact t1'
  · obtain ⟨-, -, t3⟩ := outc_tab_clauses U hbij hU tag h64 P0 (F b) hP ch hch ogStage.lc ogStage.h ogStage.Q
      ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 6).map Block.SlotRec.draws) (hlen 6 (by norm_num))
      (hzk 6 (hmem 6 (by norm_num) hd6)) 12 hltab c
    obtain ⟨v0, -, -, v3⟩ := outc_tab_vals U hbij tag h64 hU O (F b) 76 rH hdrLen (hdrLen + 4 + 2) csIO w ch hGb hOL
      hltab hlc (N := stgN P0 6) hN6 c
    have t3' : (1 - shdTabR U hbij (F b) ch
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 0)
        * shdTabR U hbij (F b) ch
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 3 = 0 := t3
    rw [v0, v3] at t3'
    exact t3'

/-- **Stage OUT-C `StgLkAtV` at `shd_ΛO` on a run with no doomed `rtKR0W` entrant, given the two sum facts at
the readings** (`ValidW` twin of `shd_hLO_runRN`). -/
theorem shd_hLO_runW (hU : U ^ 2 = algebraMap GF K 7) (n Lb : ℕ) (hi : Lb + 1 < pf.parts.length)
    (hin : Lb + 1 < n) (tag : MTag) (h64 : 64 ≤ Lq) (O : OutcPub) (P0 : Block.BlockParams) (F : ℕ → OutcV)
    (b n0 hdrLen rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (hR : D.r0 (Lb + 1) = stgDefsV P0 2 hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (sshΦO U hbij tag h64 P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO) sshDgO)
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length)
    (hGb : (F b).geo.bLogN = 14) (hOL : outcLay (F b).pub 14 = outcLay O 14)
    (hllo : (F b).pub.llo = 12) (hldo : (F b).pub.ldo = 12) (hltab : (F b).pub.ltab = 12)
    (hlt : (F b).pub.lt ≤ ogStage.lc) (hlc : 0 < (F b).bp.logCols)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hW : vdWout F (τ.take n0) = F b)
    (hno : ¬ (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ)
    (hsum : ∀ hdr core ch rs, StgRd key domain Lq (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs →
      OutCSum (shdOutcHd U tag h64 O rH (hdrLen + 4 + 2)
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ))
      ∧ ∑ j, (shdOutcHd U tag h64 O rH (hdrLen + 4 + 2)
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg τ)).2.2.2 j = 0) :
    StgLkAtV U key domain (fun _ => (F b).bp) 2 hdrLen OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (shd_ΛO U tag h64 O hdrLen) G lg τ :=
  shd_hLO_of_slotsT U tag h64 O hdrLen hdrLen (by omega) rH (hdrLen + 4 + 2) key domain (fun _ => (F b).bp) OutcV.bga
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G lg τ
    (shd_outc_slots_runNW key domain hs Lq hL pf rd hL64 hv U hbij D hD hU n Lb hi hin tag h64 O P0 F b n0 hdrLen rH
      csIO hIOl hR hP hgt hgeom hsl hGb hOL hllo hldo hltab hlt hlc G lg τ hW hno) hsum

end OutLkRunW

end ZK60.ProtocolClassify
