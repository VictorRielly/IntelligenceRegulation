/-
Profile J v2 (D109), the J7 bundle at S, ruling J7b-3 (a), the `M` window, part 2: **`M`'s window plug at the column
extractor and `hcM` at a block** (twins of `CBKind.cbMJF_mv`, `CBKind.cbM_ev`, `CBKindJ.cbM_cover` and
`WdRunJ.wM`, `wM_is`, `wM_ok`).

* **`cbMJFG_mv`**: `SBMv.EvMJFG` reads its prover only through its run and its log at `G`, so it moves between provers
  with the same run and log;
* **`cbM_evG`**: `EvMJFG` at the run prover is `BindEvJ.evWin` of `M`'s bounded run-rule window at `SBMw.mCsG`
  (`CBBRB.bRB_ev`, as `CBKind.cbM_ev`);
* **`cbM_coverG`** (`hcM` AT A BLOCK at any later chain `LC`, leaf rule `lr` and extractor `cx`): `SBVer.evMG LC` at
  the oracle-indexed instance `jcAtH bi fH G` gives `M`'s window event on the run prover, or the extraction failure
  `Xm` (S: `SBMs.EvXJS`, given `SBMs.mExtL_S`);
* **`wMG`**, **`wMG_is`**, **`wMG_ok`** (the window `cbM_coverG` reads, its data equations and `WinOK` at cap
  `maskEps nFunctionals S`; for the window-system owner).

Named premises (none carries a conclusion): `SBMv.mCoverG`'s (`hPm` at `maskFieldR lr`, `hgt`, `hgeomL`, `hms` at
`SWExt.colsG cx`, the link `hext`, `hdec`, `hsq` at `JBlockAccG LC`, `hlab`), the plug's (window data `hw`, `hoff`,
`hWr`, the guard `hok`) and at `G` the block prover's run and log `hrun`, `hlog`. No probability bound; the constant is
untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CBKind`'s (the run prover `ret`-bound to the identity runs to its
output; failure fixture: bound to a constant it does not, so the move needs `hrun`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdRunJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBKindJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMp

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (rekeyShaped FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mW_proverLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB bRB_ev)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind (cbRet_run cbRet_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK winOK_bRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFix (bWd bWd_is)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM (jcPrH)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx colsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG evMG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMj (EvMJG GMJG DmJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMc (MExtL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMv (EvMJFG mCoverG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw (mCsG mSkG mW_winG mW_endG evMJG_good mFactsG mStab0G)
open scoped ENNReal

/-! ## 1. The move and the plug -/

section Plug

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (cx : ColEx L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`M`'s window event at the extractor moves** between provers with the same run and log at `G` (twin of
`CBKind.cbMJF_mv`). -/
theorem cbMJFG_mv (R : List UInt8 → Bool) (A A' : OC (QB L) Dig JOut) (G : QB L → Dig) (h1 : A.run G = A'.run G)
    (h2 : (A.runLog G).2 = (A'.runLog G).2) (h : EvMJFG U hbij pr L cx key domain hs hL R A G) :
    EvMJFG U hbij pr L cx key domain hs hL R A' G := by
  unfold EvMJFG EvMJG GMJG at h ⊢
  rw [h1, h2] at h
  exact h

/-- **`hEv` at `M`'s bounded run-rule window at the extractor** (twin of `CBKind.cbM_ev`). -/
theorem cbM_evG (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hL64 : L < 2 ^ 64)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → JOut} {w : W} (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI st domain hL
      (mCsG U hbij pr L cx key domain hs hL (Ap.bind (fun a => OC.ret (f a))))
      (mSkG U hbij pr L cx key domain hs hL) (maskEps (K := K) J.P.nFunctionals pr.S) Wd f w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hok : GoodOJ pr L (f (Ap.run G)) → Link.fullSq J.P 0 (f (Ap.run G)).2.slots = Link.shapeSq J.P 0 J.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI (f (Ap.run G)))
    (hev : EvMJFG U hbij pr L cx key domain hs hL R (Ap.bind (fun a => OC.ret (f a))) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  obtain ⟨hM, hsh, hnr⟩ := hev
  have hgood := evMJG_good U hbij pr L cx key domain hs hL _ G hM
  have hP := mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hE := mW_endG U hbij pr L cx key domain hs hL _ G _ hP hM
  rw [cbRet_run] at hgood hsh hnr hE
  exact bRB_ev hL64 hoff hWr (mW_winG U hbij pr L cx key domain hs hL _) (by omega) hw Ap chs G (hok hgood hsh hnr)
    hsh hnr hE

end Plug

/-! ## 2. `hcM` at a block -/

section Cov

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw]
  [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg]
  [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hcM` AT A BLOCK at the later chains `LC`, the leaf rule `lr` and the extractor `cx`** (twin of
`CBKindJ.cbM_cover`): `evMG LC` at the oracle-indexed instance gives `M`'s bounded run-rule window event on the run
prover, or the extraction failure `Xm` (`Xw` of `M`'s window). -/
theorem cbM_coverG (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (LC : (HIn → Dig) → LaterCh) (lr : LeafRule) (cx : ColEx L)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen)
    (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hms : ∀ cu rt ts, bi.msX cu rt ts = Link.msOfTab U pr.S (colsG cx pr.S cu.2.1 rt.2.1) ts)
    (Xm : (QB L → Dig) → Prop) (hext : MExtL lr cx pr.tag pr.S key domain hs hL bi.A Xm)
    (hdec : ∀ G₀ G' : QB L → Dig, JBlockAccG LC key domain (jcJpH bi.jp fH G₀) k bi.hdrLen G' (bi.A.run G') →
      CoreCanon (bi.A.run G').2 ∧ CoreShape bi.jp.P.geom (bi.A.run G').2)
    (hsq : ∀ G₀ G' : QB L → Dig, JBlockAccG LC key domain (jcJpH bi.jp fH G₀) k bi.hdrLen G' (bi.A.run G') →
      Link.sqN (bi.A.run G').1.1 = pr.hdrSq)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → JOut} {w : W} (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI st domain hL
      (mCsG U hbij pr L cx key domain hs hL (Ap.bind (fun a => OC.ret (f a))))
      (mSkG U hbij pr L cx key domain hs hL) (maskEps (K := K) bi.jp.P.nFunctionals pr.S) Wd f w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (hrun : bi.A.run G = f (Ap.run G)) (hlog : (bi.A.runLog G).2 = (Ap.runLog G).2)
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI (f (Ap.run G)))
    (hev : evMG LC U key domain hs hL k (jcAtH bi fH G) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G ∨ Xm G := by
  have hev' : ∃ bga rs acc, JAccWG LC key domain (jcJpH bi.jp fH G) k (jcPrH pr fH G).hdrLen G (bi.A.run G) bga rs acc
      ∧ ¬ MTrue U (bi.msX (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) (acc.fs ++ acc.hostFs) := by
    obtain ⟨bga, rs, acc, hw', hnm⟩ := hev
    refine ⟨bga, rs, acc, ?_, hnm⟩
    show JAccWG LC key domain (jcJpH bi.jp fH G) k pr.hdrLen G (bi.A.run G) bga rs acc
    rw [hpr]
    exact hw'
  rcases mCoverG U hbij (jcPrH pr fH G) L cx key domain hs hL hU LC lr hL20 hL64 k hPm hgt hgeomL bi.msX hms bi.A Xm
    hext (fun G' h => hdec G G' (by rw [← hpr]; exact h)) (fun G' h => hsq G G' (by rw [← hpr]; exact h)) R G hlab
    hev' with h | h
  · left
    have h' : EvMJFG U hbij pr L cx key domain hs hL R bi.A G := h
    exact cbM_evG U hbij pr L cx key domain hs hL R Ks hL64 hoff hWr hw chs G hok
      (cbMJFG_mv U hbij pr L cx key domain hs hL R bi.A _ G (hrun.trans (cbRet_run Ap f G).symm)
        (hlog.trans (cbRet_log Ap f G).symm) h')
  · exact Or.inr h

end Cov

/-! ## 3. The window `cbM_coverG` reads -/

section Win

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (cx : ColEx L)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH eI : ℕ)
variable {ι α : Type} (c : ι) (f : α → JOut) (Ap : OC (QB L) Dig α)
variable (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **Block `k`'s `M` window at the extractor `cx`** (twin of `WdRunJ.wM`): `cbM_coverG`'s window. -/
noncomputable def wMG : Wins Unit ι (ItF R Ks L) (QB L) Dig α :=
  bWd R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI c (maskEps (K := K) J.P.nFunctionals pr.S) f
    (mCsG U hbij pr L cx kB domain hs hL (Ap.bind (fun a => OC.ret (f a)))) (mSkG U hbij pr L cx kB domain hs hL)

theorem wMG_is (st : ι → QB L) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI st domain hL
      (mCsG U hbij pr L cx kB domain hs hL (Ap.bind (fun a => OC.ret (f a)))) (mSkG U hbij pr L cx kB domain hs hL)
      (maskEps (K := K) J.P.nFunctionals pr.S)
      (wMG U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL) f () :=
  bWd_is R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI c _ f st domain hL hc _ _

/-- **`M`'s window at the extractor is `WinOK`** at cap `maskEps nFunctionals S`, heads of at most `eI` items (twin
of `WdRunJ.wM_ok`). -/
theorem wMG_ok (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (hkF : 0 < J.P.nFunctionals) (hoff : off kB = o) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wMG U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL)
      (maskEps (K := K) J.P.nFunctionals pr.S) eI () := by
  obtain ⟨hsk, hR, hε, hrel⟩ := mFactsG U hbij pr L cx kB domain hs hL hkF (Ap.bind (fun a => OC.ret (f a)))
  exact winOK_bRB (hs := hs) hinj hst hsk hR hε hrel hoff (mW_winG U hbij pr L cx kB domain hs hL _)
    (mStab0G U hbij pr L cx kB domain hs hL (fun x => Wf (x + o)) _)
    (wMG_is U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL st hc)

end Win

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CBKind.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CBKind.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMp
