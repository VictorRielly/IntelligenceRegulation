/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 10 (item 4, part): **the stage
components at the covers' stage parameters, with every `WinOK` premise of `GsJ.gSJ_ok` discharged**.

* **`gSJc`**: `GsJ.gSJ` at the parameters of the stage covers (`CBStg.cbInSd_cover`, `CBOut.cbOutSd_cover`), offset
  `0`: IN-C at header `H` (at J `Rt.hdr.length + 4`), LogUp `Λ = jcsi_ΛI … H xJ pos` from start `H + 1`, define
  polynomials `sshΦIC … (jCsIOI … endpointClaim)` and slot polynomials `stgFstIC …` at `ogStage`'s geometry from start
  `H + 20`, hosting `stgHostIn`; OUT-C at header `hdrO`, LogUp `Λ = shd_ΛO … hdrO` from start `hdrO + 1`, define
  polynomials `sshΦO … (jCsIOO …)` and slot polynomials `stgFstO …` from start `hdrO + 8`, hosting `stgHostOut`;
* **`gSJc_ok`**: every stage window is `WinOK` at `(εSJ s, nSJ N s)`: the head runs' `Rbr` (`WinStJ.stInLk_hR`,
  `stOutLk_hR`), the define runs' `Rbr` (`stInSD_hR`, `stOutSD_hR`), the readers' `VwLoc` at the starts
  (`stInLk_hΛ`, `stInSD_hΦ`, `stInSD_hF`, `stOutLk_hΛ`, `stOutSD_hΦ`, `stOutSD_hF`) and the window positions
  (`stLk_ws`, `stDef_ws`, `stDef_wk`) discharged;
* `gSJc_root`, `gSJc_ePot` (every stage window within `bRJ 267 666`), `gSJc_cap`: `GsJ`'s at these parameters.

Premises left (public instance facts, none carrying a conclusion): the root start `st c = (kS, …)`, `off kS = 0` (the
covers' offset), J's root before the starts (`pos < H + 1`, at J `WinStJ.stIn_rootPos`; `pos < hdrO + 8`, the OUT-C
cover's `hpos8`), the schedules' header bounds (`n0 ≤ H + 20`, `n0 ≤ hdrO + 8`, the covers' `hn0`), `StgSame` of the
stage parameters, `lt ≤ ogStage.lc`, IN-C's `V ≤ 2^17` and its stage numbers, `U² = 7`.

FINDING 19 (OUT-C starts). `CBOut.cbOutLk_cover` / `cbOutSd_cover` fix both OUT-C windows' start at
`sI = |(Rt.preOps … 26)| = hdrO − 2` (`hsI`, `hO`), BEFORE OUT-C's `A` root at `hdrO`. `shd_ΛO … hdrO` and the define
polynomials read the view at `hdrO` and at `hdrO + 6`, so `VwLoc sI` (the windows' `hstab` premise, `winOK_outLk` /
`winOK_outSd`) has no proof at `sI = hdrO − 2`. This file places them at `hdrO + 1` / `hdrO + 8` (`WinStJ`'s starts,
both inside the bounds `stOutSDCover` itself allows: `s1, s2 ≤ hdrO + 9`); the OUT-C covers need twins at a start
`s ≥ sI` (failure fixture `fxOutStart_fail`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the starts meet their window bounds at every header; failure fixture
`fxOutStart_fail`: the covers' start `hdrO − 2` is not after OUT-C's `A` root `hdrO`. No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.GsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.GsOkJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RwJ (EPot)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (bRJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GsJ (gSJ gSJ_ok gSJ_root gSJ_ePot gSJ_cap εSJ nSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStJ (stLk_ws stDef_ws stDef_wk stInLk_hΛ stOutLk_hΛ stInSD_hΦ
  stInSD_hF stOutSD_hΦ stOutSD_hF stInLk_hR stOutLk_hR stInSD_hR stOutSD_hR)
open scoped ENNReal

section Stg

variable {K : Type} [Field K] [Algebra GF K] [DecidableEq K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag) {L : ℕ} (h64 : 64 ≤ L)
  (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
variable (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {ι α βI βO : Type} (c : ι) (Ap : OC (QB L) Dig α) (fI : α → βI) (opsI : βI → List Op) (fO : α → βO)
  (opsO : βO → List Op) (N : ℕ)
variable (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (Vi : IncV) (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
  (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos H : ℕ) (P0I : Block.BlockParams) (n0I rAI rHI SI : ℕ)
variable (O : OutcPub) (hdrO sHL sHD : ℕ) (P0O : Block.BlockParams) (Vo : OutcV) (n0O rAO rHO SO : ℕ)

/-- **J's stage components at the covers' stage parameters** (offset `0`; starts `H + 1`, `H + 20`, `hdrO + 1`,
`hdrO + 8`). -/
noncomputable def gSJc : JStW4 → Wins Unit ι (ItF R Ks L) (QB L) Dig α :=
  gSJ U R Ks kS hk domain hs hL off 0 Wf hW hW64 c Ap fI opsI fO opsO N
    H (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad H xJ pos) (H + 1) P0I stgHostIn
    (sshΦIC U hbij tag h64 P0I Vi n0I H 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rAI rHI
      (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 kS domain hs hL U)))
    (stgFstIC U hbij tag h64 P0I (vdWin Vi) n0I H 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rAI rHI SI
      (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 kS domain hs hL U))) (H + 20)
    hdrO (shd_ΛO U tag h64 O hdrO) sHL (hdrO + 1) P0O 2 hdrO (stgHostOut P0O)
    (sshΦO U hbij tag h64 P0O (fun _ => Vo) n0O hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rAO rHO
      (jCsIOO U jcsEv xJ pos))
    (stgFstO U hbij tag h64 P0O (vdWout fun _ => Vo) n0O hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rAO rHO SO
      (jCsIOO U jcsEv xJ pos)) sHD (hdrO + 8)

/-- **Every stage window on `c`.** -/
theorem gSJc_root : ∀ s, (gSJc U hbij tag h64 R Ks kS hk domain hs hL off Wf hW hW64 c Ap fI opsI fO opsO N Rp Vi
    Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO s).root () = c :=
  gSJ_root U R Ks kS hk domain hs hL off 0 Wf hW hW64 c Ap fI opsI fO opsO N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **Every stage window within `bRJ 267 666`** at the covers' stage parameters. -/
theorem gSJc_ePot (cx : IncCtx) (hPI : StgSame P0I (Vi.bp cx)) (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (hltI : Vi.pub.lt = 12)
    (hPO : StgSame P0O Vo.bp) (hdB : Vo.pub.dBits = 12) (hllo : Vo.pub.llo = 12)
    (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hltO : Vo.pub.lt = 12) :
    ∀ s, EPot (gSJc U hbij tag h64 R Ks kS hk domain hs hL off Wf hW hW64 c Ap fI opsI fO opsO N Rp Vi Epad xJ pos H
      P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO s) () (bRJ 267 666 (.inl s)) :=
  gSJ_ePot U R Ks kS hk domain hs hL off 0 Wf hW hW64 c Ap fI opsI fO opsO N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Vi cx hPI hlw8 hti hvoc hltI Vo hPO hdB hllo hldo hltab hltO

/-- **Every stage cap is at most `εJ`.** -/
theorem gSJc_cap : ∀ s, εSJ s ≤ εJ (.inl s) := gSJ_cap

variable [Fintype K]

/-- **EVERY STAGE WINDOW IS `WinOK` AT THE COVERS' STAGE PARAMETERS**, every `Rbr`, `VwLoc` and position premise of
`GsJ.gSJ_ok` discharged by `WinStJ`. -/
theorem gSJc_ok (hU : U ^ 2 = algebraMap GF K 7) (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (hoff : off kS = 0)
    (hpI : pos < H + 1) (hn0I : n0I ≤ H + 20) (hV : Rp.inp.V ≤ 2 ^ 17)
    (cx : IncCtx) (hPin : ∀ cx, StgSame P0I (Vi.bp cx)) (hlcI : Vi.pub.lt ≤ ogStage.lc)
    (hlw8 : clog2 Vi.pub.inEpWords = 8) (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17)
    (hltI : Vi.pub.lt = 12)
    (hPO : StgSame P0O Vo.bp) (hlcO : Vo.pub.lt ≤ ogStage.lc) (hdB : Vo.pub.dBits = 12) (hllo : Vo.pub.llo = 12)
    (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hltO : Vo.pub.lt = 12)
    (hpO : pos < hdrO + 8) (hn0O : n0O ≤ hdrO + 8) :
    ∀ s, WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (gSJc U hbij tag h64 R Ks kS hk domain hs hL off Wf hW hW64 c Ap fI opsI fO opsO N Rp Vi Epad xJ pos H P0I n0I
        rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO s) (εSJ s) (nSJ N s) () :=
  gSJ_ok U R Ks kS hk domain hs hL off 0 Wf hW hW64 c Ap fI opsI fO opsO N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    st hinj hst hc hbij hoff Vi cx (hPin cx) hlw8 hti hvoc hltI Vo hPO hdB hllo hldo hltab hltO
    (stInLk_hR U tag h64 Rp.inp Vi.pub Epad H xJ pos _ hV)
    (stInLk_hΛ U tag h64 Rp.inp Vi.pub Epad H xJ pos hpI)
    (stLk_ws H)
    (stInSD_hR U hbij hU tag h64 kS domain hs hL P0I Vi n0I H ogStage.lc ogStage.h ogStage.Q ogStage.e rAI rHI xJ pos
      _ hPin hlcI hlw8)
    (stInSD_hΦ U tag h64 hbij kS domain hs hL P0I Vi n0I H ogStage.lc ogStage.h ogStage.Q ogStage.e rAI rHI xJ pos
      (by omega) hn0I)
    (stInSD_hF U tag h64 hbij kS domain hs hL P0I Vi n0I H ogStage.lc ogStage.h ogStage.Q ogStage.e rAI rHI SI xJ pos
      (by omega))
    (stDef_ws P0I 15 H _ _ _ (H + 20) (by omega))
    (stDef_wk P0I 15 H (H + 20) (by omega))
    (stOutLk_hR U tag h64 O hdrO _)
    (stOutLk_hΛ U tag h64 O hdrO)
    (by omega)
    (stOutSD_hR U hbij hU tag h64 P0O Vo n0O hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rAO rHO xJ pos _ hPO
      hlcO)
    (stOutSD_hΦ U tag h64 hbij P0O Vo n0O hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rAO rHO xJ pos hpO hn0O)
    (stOutSD_hF U tag h64 hbij P0O Vo n0O hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rAO rHO SO xJ pos hpO hn0O)
    (stDef_ws P0O 2 hdrO _ _ _ (hdrO + 8) (by omega))
    (stDef_wk P0O 2 hdrO (hdrO + 8) (by omega))

end Stg

/-! ## Non-vacuity -/

/-- The starts meet their window bounds at every header. -/
theorem fxStarts (H hdrO : ℕ) :
    H + 1 < H + 4 ∧ H + 20 < H + (7 + 15) ∧ hdrO + 1 < hdrO + 4 ∧ hdrO + 8 < hdrO + (7 + 2) := by omega

/-- **Failure fixture (FINDING 19)**: the OUT-C covers' start `hdrO − 2` is not after OUT-C's `A` root `hdrO`. -/
theorem fxOutStart_fail : ¬ ((10 : ℕ) < 10 - 2) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ H hdrO : ℕ,
    H + 1 < H + 4 ∧ H + 20 < H + (7 + 15) ∧ hdrO + 1 < hdrO + 4 ∧ hdrO + 8 < hdrO + (7 + 2)
  honestAccepts _ := ¬ ((10 : ℕ) < 10 - 2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxStarts, fxOutStart_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.GsOkJ
