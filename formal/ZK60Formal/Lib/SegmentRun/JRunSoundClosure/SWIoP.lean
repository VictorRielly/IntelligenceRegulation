/-
Profile J v2 (D109), the J7 bundle's IO cover at a window prover whose log EXTENDS the block prover's (the
coordinator's ruling on mismatch M2 of the integration dry run: at the final prover `OpnOutE2.ApSE2` the run log is
`ApSS`'s followed by the pass's extension, so `SWIo4.cbIO_coverG4`'s `hlog` (equal logs) has no instance).

* **`RtAbs absOf Lg rt`**: each root `rt` shows is absorbed somewhere in `Lg`;
* **`cutO_ext`**, **`cuts3_ext`**: a cut at an absorbed root does not move when the log is extended
  (`ZK60.Exec.cutAt_append`);
* **`evDefF_ext`**: the union window's event `WinCvR.EvDefF` moves from `A` to `A'` when the runs agree and `A'`'s log
  is `A`'s followed by anything, provided `A`'s log absorbs the roots of `A`'s core (twin of `CBKind.cbDefF_mv`);
* **`cbIO_coverG4P`**: `SWIo4.cbIO_coverG4` with `hlog` replaced by the PREFIX premise
  `hlog : Ap log = bi.A log ++ V` and the two absorption facts `hRt` (block `k`'s three core roots) and `hJr` (J's root
  at trace entry `jpos`) in the block prover's log.

Named inputs, none a conclusion: `hRt`, `hJr` are facts of the block prover's own run at `G` (the verifier's
recording pass absorbs each root it reads; to be discharged at S on accepted runs); the rest are `cbIO_coverG4`'s. No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a two-entry log absorbing the root `[1]` keeps its cut at `[1]` under an
extension; failure control: with no absorption of `[1]` the cut is the whole log and moves.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWIo4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (rekeyShaped FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mW_proverLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvR (EvDefF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (cut4 jr4 opAbs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Def (Φ4At Gd4At defSqJ4 defSqJ4_rbr defSqJ4_stab DefWinJ4
  defWinJ4_event ioPhi4 ioGd4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM (jcPrH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB bURB_ev)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind (cbRet_run cbRet_log cbDefF_mv)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG evIOG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (AccTJG ioCoverG)
open scoped ENNReal

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIo4 (ioSq4 ioDefSchedJ_at4 cbDef4_ev)

/-! ## 1. Cuts at absorbed roots under log extension -/

section Ext

/-- **Each root the core shows is absorbed in the log.** -/
def RtAbs {Q D : Type} (absOf : Q → Option (List UInt8)) (Lg : List (Q × D)) (rt : RootsO) : Prop :=
  (∀ x, rt.1 = some x → ∃ e ∈ Lg, absOf e.1 = some x)
    ∧ (∀ x, rt.2.1 = some x → ∃ e ∈ Lg, absOf e.1 = some x)
    ∧ (∀ x, rt.2.2 = some x → ∃ e ∈ Lg, absOf e.1 = some x)

theorem cutO_ext {Q D : Type} (absOf : Q → Option (List UInt8)) (r : Option (List UInt8)) (P V : List (Q × D))
    (h : ∀ x, r = some x → ∃ e ∈ P, absOf e.1 = some x) : cutO absOf r (P ++ V) = cutO absOf r P := by
  cases r with
  | none => rfl
  | some x => exact ZK60.Exec.cutAt_append absOf x P V (h x rfl)

theorem cuts3_ext {L : ℕ} (absOf : QB L → Option (List UInt8)) (P V : List (QB L × Dig)) (rt : RootsO)
    (h : RtAbs absOf P rt) : cuts3 absOf (P ++ V) rt = cuts3 absOf P rt := by
  unfold cuts3
  rw [cutO_ext absOf _ P V h.1, cutO_ext absOf _ P V h.2.1, cutO_ext absOf _ P V h.2.2]

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The union window's event moves to a prover with the same run and an EXTENDED log**, when the first prover's
log absorbs its core's roots (twin of `CBKind.cbDefF_mv`). -/
theorem evDefF_ext (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (n : ℕ) (DS : ℕ → DefSched K L J.P)
    (A A' : OC (QB L) Dig JOut) (G : QB L → Dig) (h1 : A.run G = A'.run G) (V : List (QB L × Dig))
    (h2 : (A'.runLog G).2 = (A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2))
    (h : EvDefF U pr key domain hs hL R n DS A G) : EvDefF U pr key domain hs hL R n DS A' G := by
  have hc : cutsOf key domain hs hL A' G = cutsOf key domain hs hL A G := by
    unfold cutsOf
    rw [h2, ← h1]
    exact cuts3_ext _ _ V _ hRt
  unfold EvDefF at h ⊢
  rw [hc, ← h1]
  exact h

end Ext

/-! ## 2. The IO cover at an extended window prover -/

section Cov

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) {L : ℕ}
  (LC : (HIn → Dig) → LaterCh) (lr : LeafRule)
variable {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw]
  [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg]
  [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}


theorem cbIO_coverG4P (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen)
    (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (jpos : ℕ) (hjpos : jpos < pr.hdrLen)
    (m : ℕ) (h21 : m ≤ bi.jp.P.draws 21) (h22 : m ≤ bi.jp.P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin m → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin m → Bool) → K)
    (π : K → GF) (ix : Ct × Cw → ℕ) (pos : Ct × Cw → (Fin m → Bool)) (Xc : Cuts3 L → RootsO → ℕ → K)
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = π (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = π (aOut cu rt (pos c)))
    (hB : ∀ cu rt c, bIn4 cu (cut4 key domain hs hL jpos bi.A G) (jr4 jpos bi.A G) rt (pos c) = Xc cu rt (k * width + ix c)
      ∧ bOut4 cu (cut4 key domain hs hL jpos bi.A G) (jr4 jpos bi.A G) rt (pos c) = Xc cu rt ((k + 1) * width + ix c))
    (hvIO : ∀ bga rs acc, AccTJG U LC key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs
      acc → SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P m h21 h22 aIn aOut
          (fun cu rt => bIn4 cu (cut4 key domain hs hL jpos bi.A G) (jr4 jpos bi.A G) rt)
          (fun cu rt => bOut4 cu (cut4 key domain hs hL jpos bi.A G) (jr4 jpos bi.A G) rt))
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (Xb : ℕ → K) (hXs : Xc (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) = Xb)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → JOut} {w : W}
    {sk : ℕ → List CSk} {εmax : ℝ≥0∞} (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBUWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr bi.jp.srcA bi.jp.srcH).posH + 1) eI
      st domain hL 1
      (fun _ => sqAt U (ioSq4 bi.jp.P pr.hdrLen jpos (absOfC (chainEncB key domain hs L hL)) m h21 h22 aIn aOut bIn4
        bOut4) (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (hks : ∀ j ∈ [21, 22], j < bi.jp.P.geom.slots.length) (hdr1 : ∀ j ∈ [21, 22], 0 < bi.jp.P.draws j)
    (chs : α → List (ι × List (ItF R Ks L)))
    (hrun : bi.A.run G = f (Ap.run G)) (V : List (QB L × Dig)) (hlog : (Ap.runLog G).2 = (bi.A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB key domain hs L hL)) (bi.A.runLog G).2 (rootsOf (bi.A.run G).2))
    (hJr : ∀ x, jr4 jpos bi.A G = some x → ∃ e ∈ (bi.A.runLog G).2, absOfC (chainEncB key domain hs L hL) e.1 = some x)
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr bi.jp.srcA bi.jp.srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : evIOG LC U key domain hs hL π ix k (jcAtH bi fH G) Xb G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  have h := ioCoverG U LC lr key domain hs hL k (jcAtH bi fH G) (jcPrH pr fH G) hpr hL20 hL64 hPm hgt hgeomL R G hdec
    hsq hlab m h21 h22 aIn aOut
    (fun cu rt => bIn4 cu (cut4 key domain hs hL jpos bi.A G) (jr4 jpos bi.A G) rt)
    (fun cu rt => bOut4 cu (cut4 key domain hs hL jpos bi.A G) (jr4 jpos bi.A G) rt) π ix pos Xc hA hB hvIO Xb hXs hev
  have h' : EvDefF U pr key domain hs hL R 1 (fun _ => ioDefSchedJ bi.jp.P m h21 h22 aIn aOut
      (fun cu rt => bIn4 cu (cut4 key domain hs hL jpos bi.A G) (jr4 jpos bi.A G) rt)
      (fun cu rt => bOut4 cu (cut4 key domain hs hL jpos bi.A G) (jr4 jpos bi.A G) rt)) bi.A G := h
  have h'' := evDefF_ext U pr key domain hs hL R _ _ bi.A _ G (hrun.trans (cbRet_run Ap f G).symm) V
    ((cbRet_log Ap f G).trans hlog) hRt h'
  rw [ioDefSchedJ_at4] at h''
  have hjr : opAbs (f (Ap.run G)).1.1 jpos = jr4 jpos bi.A G := by
    unfold jr4
    rw [hrun]
  have hc4 : cutO (absOfC (chainEncB key domain hs L hL)) (jr4 jpos bi.A G) (Ap.runLog G).2
      = cut4 key domain hs hL jpos bi.A G := by
    unfold cut4
    rw [hlog]
    exact cutO_ext _ _ _ _ hJr
  exact cbDef4_ev U pr key domain hs hL R Ks hL64 hL81 jpos hjpos [21, 22]
    (ioGd4 bi.jp.P m h21 h22 aIn aOut bIn4 bOut4) (ioPhi4 bi.jp.P m h21 h22 aIn aOut bIn4 bOut4) (fun _ => 1) hoff hWr
    hw hks hdr1
    (fun cu c4 jr rt j hh hj h0 => ioDefSchedJ_hΦ bi.jp.P m h21 h22 aIn aOut _ _ cu rt j hh hj h0) hgeomL hgt chs G hok
    _ _ hjr hc4 h''

end Cov

/-! ## Non-vacuity -/

/-- Premises: a log whose first entry absorbs `[1]` keeps its cut at `[1]` when extended. Failure control: a log
absorbing nothing is cut nowhere, so its cut grows with the extension. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (Option (List UInt8) × ℕ)
  premises P := cutO (fun q : Option (List UInt8) => q) (some [1]) (P ++ [(none, 5)])
      = cutO (fun q : Option (List UInt8) => q) (some [1]) P
  honestAccepts _ := cutO (fun q : Option (List UInt8) => q) (some [1]) ([(none, 0)] ++ [(none, 5)])
      ≠ cutO (fun q : Option (List UInt8) => q) (some [1]) [((none : Option (List UInt8)), 0)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[(some [1], 0)], cutO_ext _ _ _ _ (fun x hx => ⟨(some [1], 0), List.mem_singleton_self _, by cases hx; rfl⟩),
    by dsimp only [nonVacuitySpec]; decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP
