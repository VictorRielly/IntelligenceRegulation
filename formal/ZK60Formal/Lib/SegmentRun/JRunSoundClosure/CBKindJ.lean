/-
D102 step 7, J7 closure B (item 2): **the block kinds' covers in the shape `FinJ.jrun_J` names** (`hcM`, `hcRel`,
`hcLk`, `hcIO`; `hcSc` at the four-cut instance): J6's event at the oracle-indexed block instance `jcAtH bi fH G`
gives `BindEvJ.evWin` of the kind's bounded run-rule window on the run prover, or the kind's side event.

Each cover is the window cores' cover (`WinCv.mCover`, `WinCvH.relHCover`, `WinCvH.lkLCover`, `WinCvR.ioCover`,
`WinCvS.scCover`) at `jcAtH bi fH G` with `M`'s profile transported (`BridgeH.BlkM.jcPrH`; the events read `J.P`,
`srcA`, `srcH` and the profile's fields only, so they are the original profile's by `rfl`), then the move of the event
from the block prover `bi.A` to the run prover `Ap.bind (ret ∘ f)` (`CBKind.cbMJF_mv` …, at one oracle `G`, from
`hrun : bi.A.run G = f (Ap.run G)` and `hlog`: the two logs at `G` agree), then the kind's plug-in (`CBKind.cbM_ev`,
`cbDef_ev`, `cbLk_ev`, `cbSc_ev`).

* **`cbM_cover`**: `evM` gives the `M` window's event or `JBlockM.EvXJ` (`Xw` of `M`'s window);
* **`cbRel_cover`**: `¬ (¬ evRel ∧ ¬ EvHlpJ)` gives the `rel` union window's event over the `nR + nH` layers;
* **`cbLk_cover`**: `evLk` and `¬ EvHlpJ` give LogUp's window event;
* **`cbIO_cover`**: `evIO` at `Xb` (with the IO reading's stability `hXs` at `G`) gives the `io` window's event (a
  union of one schedule);
* **`cbSc_cover4`**: `evSc` at the FOUR-CUT instance `(jcAt4H b4 fH G).atG …` gives the slots' window event.

Named premises (none carries a conclusion): the window cores' (`hPm`, `hgt`, `hgeomL`, `hrowsM`, `hms`, `hdec`,
`hsq`, `hlab`, `hpr`; J6's per-outcome facts `hvR`, `hgdR`, `hvH`, `hgdH`, `hbr`, `hhr`, `hvIO`, `hA`, `hB`, `hXs`;
`hpolyC`, `hEvalN`, `hdeg`), the plug-ins' (window data `hw`, `hoff`, `hWr`, the guard `hok`, `hks`, `hdr1`, `hΦ`,
`hgeom`, `hjpos`), and at `G` the block prover's run and log `hrun`, `hlog`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the case split `cbRel_cover` uses (`fxRelOr`: `¬ (¬ a ∧ ¬ b)` gives
`a ∨ b`, at `a := False`, `b := True`), and the failure fixture `fxRelOr_fail`: at `a := False`, `b := False` the
premise fails, so the `rel` window is not charged when neither event holds. No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBKind
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBKindJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (rekeyShaped FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mCs mSk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (mCover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvR (EvDefF EvLkF ioCover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvH (EvHlpJ relHCover lkLCover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvS (EvScF scCover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM (jcPrH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open scoped ENNReal

section Cov

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw]
  [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg]
  [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hcM` AT A BLOCK**: `evM` at the oracle-indexed instance gives `M`'s bounded run-rule window event on the run
prover, or the extraction failure `EvXJ` at `M`'s columns (`Xw` of `M`'s window). -/
theorem cbM_cover (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen)
    (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hrowsM : 8 * (2 * pr.S + 4) ≤ L)
    (hms : ∀ cu rt ts, bi.msX cu rt ts = Link.msOfTab U pr.S (Link.colsC pr.tag L (by omega) cu.2.1 rt.2.1) ts)
    (hdec : ∀ G₀ G' : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G₀) k bi.hdrLen G' (bi.A.run G') →
      CoreCanon (bi.A.run G').2 ∧ CoreShape bi.jp.P.geom (bi.A.run G').2)
    (hsq : ∀ G₀ G' : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G₀) k bi.hdrLen G' (bi.A.run G') →
      Link.sqN (bi.A.run G').1.1 = pr.hdrSq)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → JOut} {w : W} (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI st domain hL
      (mCs U hbij pr L (by omega) key domain hs hL (Ap.bind (fun a => OC.ret (f a))))
      (mSk U hbij pr L (by omega) key domain hs hL) (maskEps (K := K) bi.jp.P.nFunctionals pr.S) Wd f w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (hrun : bi.A.run G = f (Ap.run G)) (hlog : (bi.A.runLog G).2 = (Ap.runLog G).2)
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI (f (Ap.run G)))
    (hev : evM U key domain hs hL k (jcAtH bi fH G) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G
      ∨ EvXJ pr.tag L (by omega) key domain hs hL 256 12 bi.A G := by
  have hev' : ∃ bga rs acc, JAccW key domain (jcJpH bi.jp fH G) k (jcPrH pr fH G).hdrLen G (bi.A.run G) bga rs acc
      ∧ ¬ MTrue U (bi.msX (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) (acc.fs ++ acc.hostFs) := by
    obtain ⟨bga, rs, acc, hw', hnm⟩ := hev
    refine ⟨bga, rs, acc, ?_, hnm⟩
    show JAccW key domain (jcJpH bi.jp fH G) k pr.hdrLen G (bi.A.run G) bga rs acc
    rw [hpr]
    exact hw'
  rcases mCover U hU hbij (jcPrH pr fH G) L hL20 hL64 key domain hs hL k hPm hgt hgeomL hrowsM bi.msX hms bi.A
    (fun G' h => hdec G G' (by rw [← hpr]; exact h)) (fun G' h => hsq G G' (by rw [← hpr]; exact h)) R G hlab hev'
    with h | h
  · left
    have h' : EvMJF U hbij pr L (by omega) key domain hs hL R bi.A G := h
    exact cbM_ev U hbij pr L (by omega) key domain hs hL R Ks hL64 hoff hWr hw chs G hok
      (cbMJF_mv U hbij pr L (by omega) key domain hs hL R bi.A _ G (hrun.trans (cbRet_run Ap f G).symm)
        (hlog.trans (cbRet_log Ap f G).symm) h')
  · exact Or.inr h

/-- **`hcRel` AT A BLOCK**: `¬ (¬ evRel ∧ ¬ EvHlpJ)` at the oracle-indexed instance gives the `rel` union window's
event (relation layers `DR`, then helper layers `DH`) on the run prover. -/
theorem cbRel_cover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen)
    (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (G : QB L → Dig)
    (hdec : JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (nR : ℕ) (DR : ℕ → DefSched K L bi.jp.P)
    (hvR : ∀ bga rs acc, AccTJ U key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ∀ i, i < nR → (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        SchedVan U bi.jp.P (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdR : ∀ bga rs acc, AccTJ U key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs
      acc → (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)))
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (nH : ℕ) (DH : ℕ → DefSched K L bi.jp.P)
    (hvH : ∀ bga rs acc, AccTJ U key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ∀ i, i < nH → (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdH : ∀ bga rs acc, AccTJ U key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs
      acc → (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga)
    (hL81 : 81 ≤ L)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → JOut} {w : W}
    {sk : ℕ → List CSk} {εmax : ℝ≥0∞} (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBUWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr bi.jp.srcA bi.jp.srcH).posH + 1) eI
      st domain hL (nR + nH)
      (fun i => sqAt U (((fun i => if i < nR then DR i else DH (i - nR)) i).ks.map
        (defSqR (jRootHdr bi.jp.srcA bi.jp.srcH) bi.jp.P pr.hdrLen (absOfC (chainEncB key domain hs L hL))
          ((fun i => if i < nR then DR i else DH (i - nR)) i).Φ ((fun i => if i < nR then DR i else DH (i - nR)) i).dg))
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (hks : ∀ i < nR + nH, ∀ j ∈ ((fun i => if i < nR then DR i else DH (i - nR)) i).ks, j < bi.jp.P.geom.slots.length)
    (hdr1 : ∀ i < nR + nH, ∀ j ∈ ((fun i => if i < nR then DR i else DH (i - nR)) i).ks, 0 < bi.jp.P.draws j)
    (hΦ : ∀ i < nR + nH, ∀ cu rt j h, j ∈ ((fun i => if i < nR then DR i else DH (i - nR)) i).ks →
      (∀ x, ((fun i => if i < nR then DR i else DH (i - nR)) i).Φ cu rt j h x = 0) →
      ((fun i => if i < nR then DR i else DH (i - nR)) i).Gd cu rt j h)
    (chs : α → List (ι × List (ItF R Ks L)))
    (hrun : bi.A.run G = f (Ap.run G)) (hlog : (bi.A.runLog G).2 = (Ap.runLog G).2)
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr bi.jp.srcA bi.jp.srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : ¬ (¬ evRel U key domain hs hL k (jcAtH bi fH G) G
      ∧ ¬ EvHlpJ U key domain hs hL k (jcAtH bi fH G) HGd G)) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  have hor : evRel U key domain hs hL k (jcAtH bi fH G) G ∨ EvHlpJ U key domain hs hL k (jcAtH bi fH G) HGd G := by
    by_contra hc
    exact hev ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
  have h := relHCover U key domain hs hL k (jcAtH bi fH G) (jcPrH pr fH G) hpr hL20 hL64 hPm hgt hgeomL R G hdec hsq
    hlab nR DR hvR hgdR HGd nH DH hvH hgdH hor
  have h' : EvDefF U pr key domain hs hL R (nR + nH) (fun i => if i < nR then DR i else DH (i - nR)) bi.A G := h
  exact cbDef_ev U pr key domain hs hL R Ks hL64 hL81 hoff hWr hw hks hdr1 hΦ hgeomL hgt chs G hok
    (cbDefF_mv U pr key domain hs hL R _ _ bi.A _ G (hrun.trans (cbRet_run Ap f G).symm)
      (hlog.trans (cbRet_log Ap f G).symm) h')

/-- **`hcLk` AT A BLOCK**: `evLk` and `¬ EvHlpJ` at the oracle-indexed instance give LogUp's bounded run-rule window
event on the run prover. -/
theorem cbLk_cover {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL] (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (fams : List (ℕ × ℕ)) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S) (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (G : QB L → Dig)
    (hdec : JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop)
    (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K) (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K)
    (hbr : ∀ bga rs acc, AccTJ U key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
        fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l)
    (hhr : ∀ bga rs acc, AccTJ U key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL bi.A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL bi.A G).1)
          (bga.2.2.toK U) Hh)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → JOut} {w : W}
    {sk : List CSk} {εmax : ℝ≥0∞} (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr bi.jp.srcA bi.jp.srcH).posA + 1) eI
      st domain hL
      (sqAt U [lkSqR (jRootHdr bi.jp.srcA bi.jp.srcH) pr.hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk]
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (chs : α → List (ι × List (ItF R Ks L)))
    (hrun : bi.A.run G = f (Ap.run G)) (hlog : (bi.A.runLog G).2 = (Ap.runLog G).2)
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr bi.jp.srcA bi.jp.srcH).posA + 1) eI
        (f (Ap.run G)))
    (hev : evLk U key domain hs hL fams k (jcAtH bi fH G) G)
    (hnh : ¬ EvHlpJ U key domain hs hL k (jcAtH bi fH G) HGd G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  have h := lkLCover U key domain hs hL fams k (jcAtH bi fH G) (jcPrH pr fH G) hpr hL20 hL64 hPm hgt hgeomL R G hdec
    hsq hlab HGd Alk T mlk hbr hhr ⟨hev, hnh⟩
  have h' : EvLkF U pr key domain hs hL R Alk T mlk bi.A G := h
  exact cbLk_ev U pr key domain hs hL R Ks hL64 hL81 Alk T mlk hoff hWr hw chs G hok
    (cbLkF_mv U pr key domain hs hL R Alk T mlk bi.A _ G (hrun.trans (cbRet_run Ap f G).symm)
      (hlog.trans (cbRet_log Ap f G).symm) h')

/-- **`hcIO` AT A BLOCK**: `evIO` at `Xb` (the IO reading `Xc` at the block's cuts is `Xb`, `hXs`) gives the `io`
window's event (a union window of the ONE IO schedule) on the run prover. -/
theorem cbIO_cover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen)
    (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (G : QB L → Dig)
    (hdec : JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (m : ℕ) (h21 : m ≤ bi.jp.P.draws 21) (h22 : m ≤ bi.jp.P.draws 22)
    (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin m → Bool) → K)
    (π : K → GF) (ix : Ct × Cw → ℕ) (pos : Ct × Cw → (Fin m → Bool)) (Xc : Cuts3 L → RootsO → ℕ → K)
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = π (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = π (aOut cu rt (pos c)))
    (hB : ∀ cu rt c, bIn cu rt (pos c) = Xc cu rt (k * width + ix c)
      ∧ bOut cu rt (pos c) = Xc cu rt ((k + 1) * width + ix c))
    (hvIO : ∀ bga rs acc, AccTJ U key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs
      acc → SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs)
    (Xb : ℕ → K) (hXs : Xc (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) = Xb)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → JOut} {w : W}
    {sk : ℕ → List CSk} {εmax : ℝ≥0∞} (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBUWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr bi.jp.srcA bi.jp.srcH).posH + 1) eI
      st domain hL 1
      (fun i => sqAt U (((fun _ : ℕ => ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut) i).ks.map
        (defSqR (jRootHdr bi.jp.srcA bi.jp.srcH) bi.jp.P pr.hdrLen (absOfC (chainEncB key domain hs L hL))
          ((fun _ : ℕ => ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut) i).Φ
          ((fun _ : ℕ => ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut) i).dg))
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (hks : ∀ j ∈ (ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut).ks, j < bi.jp.P.geom.slots.length)
    (hdr1 : ∀ j ∈ (ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut).ks, 0 < bi.jp.P.draws j)
    (hΦ : ∀ cu rt j h, j ∈ (ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut).ks →
      (∀ x, (ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut).Φ cu rt j h x = 0) →
      (ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut).Gd cu rt j h)
    (chs : α → List (ι × List (ItF R Ks L)))
    (hrun : bi.A.run G = f (Ap.run G)) (hlog : (bi.A.runLog G).2 = (Ap.runLog G).2)
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr bi.jp.srcA bi.jp.srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : evIO U key domain hs hL π ix k (jcAtH bi fH G) Xb G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  have h := ioCover U key domain hs hL k (jcAtH bi fH G) (jcPrH pr fH G) hpr hL20 hL64 hPm hgt hgeomL R G hdec hsq
    hlab m h21 h22 aIn aOut bIn bOut π ix pos Xc hA hB hvIO Xb hXs hev
  have h' : EvDefF U pr key domain hs hL R 1 (fun _ => ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut) bi.A G := h
  exact cbDef_ev U pr key domain hs hL R Ks hL64 hL81 hoff hWr hw (fun _ _ => hks) (fun _ _ => hdr1)
    (fun _ _ => hΦ) hgeomL hgt chs G hok
    (cbDefF_mv U pr key domain hs hL R _ _ bi.A _ G (hrun.trans (cbRet_run Ap f G).symm)
      (hlog.trans (cbRet_log Ap f G).symm) h')

/-- **`hcSc` AT A BLOCK OF THE FOUR-CUT FAMILY**: `evSc` at the oracle-indexed four-cut instance at `G`
(`(jcAt4H b4 fH G).atG …`) gives the slots' bounded run-rule window event on the run prover. -/
theorem cbSc_cover4 (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (b4 : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (pr : JMProf b4.jp)
    (hpr : pr.hdrLen = b4.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (hPm : b4.jp.P.maskVerify = maskField pr.tag pr.S) (hgt : b4.jp.P.geom.slots.length = b4.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < b4.jp.P.geom.slots.length → 1 ≤ (slotShape b4.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape b4.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms b4.jp.P j ≤ L)
    (hgeom : ∀ j, j < b4.jp.P.geom.slots.length → 1 ≤ (slotShape b4.jp.P j).2.2 ∧ (slotShape b4.jp.P j).2.2 < gP
      ∧ 56 + 16 * ((slotShape b4.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms b4.jp.P j ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (G : QB L → Dig)
    (hdec : JBlockAcc key domain (jcJpH b4.jp fH G) k b4.hdrLen G (b4.A.run G) →
      CoreCanon (b4.A.run G).2 ∧ CoreShape b4.jp.P.geom (b4.A.run G).2)
    (hsq : JBlockAcc key domain (jcJpH b4.jp fH G) k b4.hdrLen G (b4.A.run G) →
      Link.sqN (b4.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (b4.A.run G)) → R l = false)
    (hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), b4.jp.P.define j hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEvalN : ∀ cu c4 jr rt, SlotEvalN U b4.jp.P (b4.csX4 cu c4 jr rt) (b4.msX cu rt) (b4.F4 cu c4 jr rt))
    (hdeg : ∀ cu c4 jr rt j sn, IndDegLE (slotShape b4.jp.P j).2.2 (b4.F4 cu c4 jr rt j sn))
    (hjpos : b4.jpos < pr.hdrLen)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → JOut} {w : W}
    {sk : List CSk} {εmax : ℝ≥0∞} (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr b4.jp.srcA b4.jp.srcH).posH + 1) eI
      st domain hL
      (csAt U (blockSchedXR4 (jRootHdr b4.jp.srcA b4.jp.srcH) b4.jp.P pr.hdrLen b4.jpos
        (absOfC (chainEncB key domain hs L hL)) b4.F4) (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (chs : α → List (ι × List (ItF R Ks L)))
    (hrun : b4.A.run G = f (Ap.run G)) (hlog : (b4.A.runLog G).2 = (Ap.runLog G).2)
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq b4.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq b4.jp.P 0 b4.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr b4.jp.srcA b4.jp.srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : evSc U key domain hs hL k ((jcAt4H b4 fH G).atG key domain hs hL G) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  have h := scCover U hU key domain hs hL k (jcAt4H b4 fH G) (jcPrH pr fH G) hpr hL20 hL64 hPm hgt hgeomL R G hdec hsq
    hlab hpolyC hEvalN hdeg hev
  have h' : EvScF U pr key domain hs hL R b4.jpos b4.F4 b4.A G := h
  exact cbSc_ev U pr hU key domain hs hL R Ks hL64 hL81 b4.jpos hjpos b4.F4 hoff hWr hw hgeom hgt chs G hok
    (cbScF_mv U pr key domain hs hL R b4.jpos b4.F4 b4.A _ G (hrun.trans (cbRet_run Ap f G).symm)
      (hlog.trans (cbRet_log Ap f G).symm) h')

end Cov

/-! ## Non-vacuity -/

section NonVac

/-- **The `rel` window's case split**: `¬ (¬ a ∧ ¬ b)` gives `a ∨ b`; at `a := False`, `b := True`. -/
theorem fxRelOr : ¬ (¬ False ∧ ¬ True) ∧ (False ∨ True) := ⟨fun h => h.2 trivial, Or.inr trivial⟩

/-- **Failure fixture**: when neither event holds (`a := False`, `b := False`) the premise fails. -/
theorem fxRelOr_fail : ¬ ¬ (¬ False ∧ ¬ False) := fun h => h ⟨id, id⟩

/-- The component's non-vacuity (gate convention): the case split at `(False, True)`, and its premise failing at
`(False, False)`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Prop × Prop
  premises x := ¬ (¬ x.1 ∧ ¬ x.2)
  honestAccepts x := (x.1 ∨ x.2) ∧ ¬ ¬ (¬ False ∧ ¬ False)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(False, True), fxRelOr.1, Or.inr trivial, fxRelOr_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBKindJ
