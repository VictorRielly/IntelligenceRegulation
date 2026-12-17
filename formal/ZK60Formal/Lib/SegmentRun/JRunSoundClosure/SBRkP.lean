/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, item 3 (ruling (a) on FINDING
J7b-blk1), `Sc`, `Rel`, `Lk`, part 1: **the prefix twins of `SBRk.cbRel_coverG`, `cbLk_coverG`, `cbSc_cover4G`**,
with each event shown STABLE when the window run's log extends the block prover's.

At the final instance the window run adds the replays' queries after the block prover's log (`BatPfx.b4SSw_pfx`), so
the covers' log EQUALITY `hlog` has no instance there. The three window events read the log only through cuts at
roots the block prover's log absorbs:

* `Rel`'s event `WinCvR.EvDefF` reads `cutsOf` (the cuts at the core's three roots): **`SWIoP.evDefF_ext`**;
* `Lk`'s event `WinCvR.EvLkF` reads `cutsOf`'s first cut: **`evLkF_ext`** (same argument, `SWIoP.cuts3_ext`);
* `Sc`'s event `WinCvS.EvScF` reads `cutsOf`, and the fourth cut `cut4` at J's root `jr4` (read from the run's header,
  not the log): **`evScF_ext`** (`SWIoP.cutO_ext` at `jr4`, given that root is absorbed in the prefix, `hJr`).

Each event moves from the block prover to a computation with the same run whose log EXTENDS its log, given the
absorption facts `hRt` (the core's roots; at S `SWRtS.hRt_S`) and, for `Sc`, `hJr` (J's root; at S `SWRtS.hJr_S`).
The windows' bounds read no log, so they are the same. Then **`cbRel_coverGP`**, **`cbLk_coverGP`**,
**`cbSc_cover4GP`**: the three covers with `hlog` replaced by the PREFIX premise (`∃ V`-free form: a tail `V` and
`Ap log = bi.A log ++ V`) and the absorption facts.

Named inputs, none a conclusion: the absorption facts (facts of the block prover's own accepted run), the rest are the
originals'. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWIoP`'s (a log absorbing the root keeps its cut under an extension;
failure control: with no absorption the cut moves).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWIoP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRkP

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (rekeyShaped FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvR (EvDefF EvLkF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvS (EvScF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4 cut4 jr4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM (jcPrH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG evRelG evLkG evIOG evScG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (AccTJG EvHlpJG relHCoverG lkLCoverG ioCoverG scCoverG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP (RtAbs cuts3_ext cutO_ext evDefF_ext)
open scoped ENNReal

/-! ## 1. The events' stability under log extension -/

section Ext

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- The three cuts at absorbed roots do not move under extension. -/
theorem cutsOf_ext (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (A A' : OC (QB L) Dig JOut) (G : QB L → Dig) (h1 : A.run G = A'.run G)
    (V : List (QB L × Dig)) (h2 : (A'.runLog G).2 = (A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2)) :
    cutsOf key domain hs hL A' G = cutsOf key domain hs hL A G := by
  unfold cutsOf
  rw [h2, ← h1]
  exact cuts3_ext _ _ V _ hRt

/-- J's root as the header shows it does not move with the log. -/
theorem jr4_ext (jpos : ℕ) (A A' : OC (QB L) Dig JOut) (G : QB L → Dig) (h1 : A.run G = A'.run G) :
    jr4 jpos A' G = jr4 jpos A G := by
  unfold jr4
  rw [h1]

/-- The fourth cut at an absorbed J root does not move under extension. -/
theorem cut4_ext (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (jpos : ℕ) (A A' : OC (QB L) Dig JOut) (G : QB L → Dig)
    (h1 : A.run G = A'.run G) (V : List (QB L × Dig)) (h2 : (A'.runLog G).2 = (A.runLog G).2 ++ V)
    (hJr : ∀ x, jr4 jpos A G = some x → ∃ e ∈ (A.runLog G).2, absOfC (chainEncB key domain hs L hL) e.1 = some x) :
    cut4 key domain hs hL jpos A' G = cut4 key domain hs hL jpos A G := by
  unfold cut4
  rw [jr4_ext jpos A A' G h1, h2]
  exact cutO_ext _ _ _ _ hJr

variable [DecidableEq K] {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]

/-- **LogUp's window event moves to a prover with the same run and an EXTENDED log** (twin of `CBKind.cbLkF_mv`). -/
theorem evLkF_ext (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K)
    (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K) (A A' : OC (QB L) Dig JOut) (G : QB L → Dig)
    (h1 : A.run G = A'.run G) (V : List (QB L × Dig)) (h2 : (A'.runLog G).2 = (A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2))
    (h : EvLkF U pr key domain hs hL R Alk T mlk A G) : EvLkF U pr key domain hs hL R Alk T mlk A' G := by
  have hc := cutsOf_ext key domain hs hL A A' G h1 V h2 hRt
  unfold EvLkF at h ⊢
  rw [hc, ← h1]
  exact h

/-- **The slots' window event moves to a prover with the same run and an EXTENDED log** (twin of
`CBKind.cbScF_mv`). -/
theorem evScF_ext (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (jpos : ℕ)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (A A' : OC (QB L) Dig JOut) (G : QB L → Dig) (h1 : A.run G = A'.run G) (V : List (QB L × Dig))
    (h2 : (A'.runLog G).2 = (A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2))
    (hJr : ∀ x, jr4 jpos A G = some x → ∃ e ∈ (A.runLog G).2, absOfC (chainEncB key domain hs L hL) e.1 = some x)
    (h : EvScF U pr key domain hs hL R jpos F4 A G) : EvScF U pr key domain hs hL R jpos F4 A' G := by
  have hc := cutsOf_ext key domain hs hL A A' G h1 V h2 hRt
  have hc4 := cut4_ext key domain hs hL jpos A A' G h1 V h2 hJr
  have hj := jr4_ext jpos A A' G h1
  unfold EvScF at h ⊢
  rw [hc, hc4, hj, ← h1]
  exact h

end Ext

/-! ## 2. The three covers at a prefix log -/

section Cov

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) {L : ℕ}
  (LC : (HIn → Dig) → LaterCh) (lr : LeafRule)
variable {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw]
  [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg]
  [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hcRel` AT A BLOCK AT A PREFIX LOG** (twin of `SBRk.cbRel_coverG`). -/
theorem cbRel_coverGP (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen)
    (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (nR : ℕ) (DR : ℕ → DefSched K L bi.jp.P)
    (hvR : ∀ bga rs acc, AccTJG U LC key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs
      acc → ∀ i, i < nR → (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
        rs) → SchedVan U bi.jp.P (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdR : ∀ bga rs acc, AccTJG U LC key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs
      acc → (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)))
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (nH : ℕ) (DH : ℕ → DefSched K L bi.jp.P)
    (hvH : ∀ bga rs acc, AccTJG U LC key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs
      acc → ∀ i, i < nH → (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
        rs) → SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdH : ∀ bga rs acc, AccTJG U LC key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs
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
    (hrun : bi.A.run G = f (Ap.run G)) (V : List (QB L × Dig)) (hlog : (Ap.runLog G).2 = (bi.A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB key domain hs L hL)) (bi.A.runLog G).2 (rootsOf (bi.A.run G).2))
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr bi.jp.srcA bi.jp.srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : ¬ (¬ evRelG LC U key domain hs hL k (jcAtH bi fH G) G
      ∧ ¬ EvHlpJG U LC key domain hs hL k (jcAtH bi fH G) HGd G)) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  have hor : evRelG LC U key domain hs hL k (jcAtH bi fH G) G
      ∨ EvHlpJG U LC key domain hs hL k (jcAtH bi fH G) HGd G := by
    by_contra hc
    exact hev ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
  have h := relHCoverG U LC lr key domain hs hL k (jcAtH bi fH G) (jcPrH pr fH G) hpr hL20 hL64 hPm hgt hgeomL R G
    hdec hsq hlab nR DR hvR hgdR HGd nH DH hvH hgdH hor
  have h' : EvDefF U pr key domain hs hL R (nR + nH) (fun i => if i < nR then DR i else DH (i - nR)) bi.A G := h
  exact cbDef_ev U pr key domain hs hL R Ks hL64 hL81 hoff hWr hw hks hdr1 hΦ hgeomL hgt chs G hok
    (evDefF_ext U pr key domain hs hL R _ _ bi.A _ G (hrun.trans (cbRet_run Ap f G).symm) V
      ((cbRet_log Ap f G).trans hlog) hRt h')

/-- **`hcLk` AT A BLOCK AT A PREFIX LOG** (twin of `SBRk.cbLk_coverG`). -/
theorem cbLk_coverGP {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL] (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (fams : List (ℕ × ℕ)) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop)
    (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K) (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K)
    (hbr : ∀ bga rs acc, AccTJG U LC key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs
      acc → ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2)) fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l)
    (hhr : ∀ bga rs acc, AccTJG U LC key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs
      acc → HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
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
    (hrun : bi.A.run G = f (Ap.run G)) (V : List (QB L × Dig)) (hlog : (Ap.runLog G).2 = (bi.A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB key domain hs L hL)) (bi.A.runLog G).2 (rootsOf (bi.A.run G).2))
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr bi.jp.srcA bi.jp.srcH).posA + 1) eI
        (f (Ap.run G)))
    (hev : evLkG LC U key domain hs hL fams k (jcAtH bi fH G) G)
    (hnh : ¬ EvHlpJG U LC key domain hs hL k (jcAtH bi fH G) HGd G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  have h := lkLCoverG U LC lr key domain hs hL fams k (jcAtH bi fH G) (jcPrH pr fH G) hpr hL20 hL64 hPm hgt hgeomL R
    G hdec hsq hlab HGd Alk T mlk hbr hhr ⟨hev, hnh⟩
  have h' : EvLkF U pr key domain hs hL R Alk T mlk bi.A G := h
  exact cbLk_ev U pr key domain hs hL R Ks hL64 hL81 Alk T mlk hoff hWr hw chs G hok
    (evLkF_ext U pr key domain hs hL R Alk T mlk bi.A _ G (hrun.trans (cbRet_run Ap f G).symm) V
      ((cbRet_log Ap f G).trans hlog) hRt h')

/-- **`hcSc` AT A BLOCK OF THE FOUR-CUT FAMILY AT A PREFIX LOG** (twin of `SBRk.cbSc_cover4G`). -/
theorem cbSc_cover4GP (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (b4 : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (pr : JMProf b4.jp)
    (hpr : pr.hdrLen = b4.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (hPm : b4.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : b4.jp.P.geom.slots.length = b4.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < b4.jp.P.geom.slots.length → 1 ≤ (slotShape b4.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape b4.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms b4.jp.P j ≤ L)
    (hgeom : ∀ j, j < b4.jp.P.geom.slots.length → 1 ≤ (slotShape b4.jp.P j).2.2 ∧ (slotShape b4.jp.P j).2.2 < gP
      ∧ 56 + 16 * ((slotShape b4.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms b4.jp.P j ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain (jcJpH b4.jp fH G) k b4.hdrLen G (b4.A.run G) →
      CoreCanon (b4.A.run G).2 ∧ CoreShape b4.jp.P.geom (b4.A.run G).2)
    (hsq : JBlockAccG LC key domain (jcJpH b4.jp fH G) k b4.hdrLen G (b4.A.run G) →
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
    (hrun : b4.A.run G = f (Ap.run G)) (V : List (QB L × Dig)) (hlog : (Ap.runLog G).2 = (b4.A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB key domain hs L hL)) (b4.A.runLog G).2 (rootsOf (b4.A.run G).2))
    (hJr : ∀ x, jr4 b4.jpos b4.A G = some x →
      ∃ e ∈ (b4.A.runLog G).2, absOfC (chainEncB key domain hs L hL) e.1 = some x)
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq b4.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq b4.jp.P 0 b4.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr b4.jp.srcA b4.jp.srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : evScG LC U key domain hs hL k ((jcAt4H b4 fH G).atG key domain hs hL G) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  have h := scCoverG U LC hU lr key domain hs hL k (jcAt4H b4 fH G) (jcPrH pr fH G) hpr hL20 hL64 hPm hgt hgeomL R G
    hdec hsq hlab hpolyC hEvalN hdeg hev
  have h' : EvScF U pr key domain hs hL R b4.jpos b4.F4 b4.A G := h
  exact cbSc_ev U pr hU key domain hs hL R Ks hL64 hL81 b4.jpos hjpos b4.F4 hoff hWr hw hgeom hgt chs G hok
    (evScF_ext U pr key domain hs hL R b4.jpos b4.F4 b4.A _ G (hrun.trans (cbRet_run Ap f G).symm) V
      ((cbRet_log Ap f G).trans hlog) hRt hJr h')

end Cov

/-! ## Non-vacuity -/

/-- `SWIoP`'s (an absorbed root keeps its cut under extension; failure control: an unabsorbed one moves). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWIoP.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWIoP.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRkP
