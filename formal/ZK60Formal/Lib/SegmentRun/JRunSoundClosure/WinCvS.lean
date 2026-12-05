/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W18: **the slots' (`Sc`) per-window cover under
option (a)**, at the FOUR-CUT instance, through `SlotN`'s `SlotEvalN` (finding L31-1: L16's `SlotEval` is met by no
polynomial at a real block, so it is NOT used here).

* **`EvScF`** (the slots' window bad event at a block prover: the shape, the slots' squeeze count, no rekey-shaped item,
  and the four-cut slots' win `BlockWinR` at J's header with polynomials `F4` read at the run's cuts, fourth cut and J's
  root bytes);
* **`scCover`**: J6's `evSc` at the four-cut instance at `G` (`BlkInst4.atG`) gives `EvScF` (`jsc_bound4`'s pointwise
  step to `BlockWinTJ`, then `SlotN.blockWinTR_blockWinRN` with `hEvalN : SlotEvalN` at every cut);
* **`scFPlug_ev`**: `EvScF` at the block prover `Ap.bind (ret ∘ f)` is the slots' forest window event
  (`WinSc.scJ_event`, `WinBF.bPlug_ev`); the window: schedule `csAt U (blockSchedXR4 (jRootHdr ..) …)`, start
  `hdrLen + posH + 1`, cap `scEps dmax` (`WinBF.scFacts`).

Named premises (none carries a conclusion): `jsc_bound4`'s `hpolyC`, `hdeg`, `hgeom`; `hEvalN` (`SlotEvalN` at every
four-cut reading; the installed instance's is `maskedF_slotEvalN`); `jm_cover`'s `hPm`, `hgt`, `hgeomL`, at `G` `hdec`,
`hsq`, `hlab`, and `hpr`; for the plug-in `hjpos : jpos < hdrLen` (`jsc_bound4`'s).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FourCut.Base.opAbs` (the root bytes `EvScF` reads) on a one-absorb list
at position `0` gives the absorbed bytes, and the failure fixture: at a squeeze position it gives none (`cvs_fail`),
so the plug-in needs J's root at an absorb of the header (`hjpos`). No new probability bound: the slots' window round
bound is `WinBF.bPlug_round` with `scFacts` (fixture `WinCs.nonVacuity`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SlotN

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvS

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mW_proverLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvR (goodOJ_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4 cut4 jr4 opAbs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotN (blockWinTR_blockWinRN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open scoped ENNReal

section Sc

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The slots' window bad event at a block prover**: the shape, the slots' squeeze count, no rekey-shaped item, and
the four-cut slots' win at J's header (polynomials `F4` at the run's cuts, fourth cut `cut4` and root bytes `jr4`). -/
def EvScF (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (jpos : ℕ)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  GoodOJ pr L (A.run G) ∧ Link.fullSq J.P 0 (A.run G).2.slots = Link.shapeSq J.P 0 J.P.geom.slots
    ∧ (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (A.run G))), ¬ rekeyShaped R t)
    ∧ BlockWinR (jRootHdr J.srcA J.srcH) U key domain L J.P pr.hdrLen
      (fun k sn => F4 (cutsOf key domain hs hL A G) (cut4 key domain hs hL jpos A G) (jr4 jpos A G)
        (rootsOf (A.run G).2) k sn) G ((A.run G).1.1, (A.run G).2)

variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **`Sc`'S COVER**: J6's `evSc` at the four-cut instance at `G` gives `EvScF` (no side event). -/
theorem scCover (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), bi.jp.P.define j hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEvalN : ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt))
    (hdeg : ∀ cu c4 jr rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (bi.F4 cu c4 jr rt j sn))
    (hev : evSc U key domain hs hL k (bi.atG key domain hs hL G) G) :
    EvScF U pr key domain hs hL R bi.jpos bi.F4 bi.A G := by
  obtain ⟨bga, rs, acc, hw, ho, hncl⟩ := hev
  have hcs := hdec hw.1
  have hq := hsq hw.1
  have hw' : JAccW key domain bi.jp k pr.hdrLen G (bi.A.run G) bga rs acc := by
    rw [hpr]
    exact hw
  obtain ⟨hacc, hbga, t4, t5, bytes, t', hWl, -, -, -, -⟩ := hw
  obtain ⟨hl, hfit, -⟩ := hacc
  push Not at hncl
  obtain ⟨j, r, hr, hne⟩ := hncl
  subst hbga
  have hT : BlockWinTJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen
      (bi.F4 (cutsOf key domain hs hL bi.A G) (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)
        (rootsOf (bi.A.run G).2))
      (bi.csX4 (cutsOf key domain hs hL bi.A G) (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)
        (rootsOf (bi.A.run G).2))
      (bi.msX (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) G (bi.A.run G) :=
    ⟨_, rs, acc, ⟨hl, hfit, hcs.1, hcs.2, t4, blockSlotsJ_of (liftH G) bi.jp (bi.A.run G).2 _ rs acc t4 hWl⟩,
      ho.1, ho.mfs, j, r, hr, hdeg _ _ _ _ _ _, hne⟩
  rw [blockWinTJ_eqR] at hT
  have hB := blockWinTR_blockWinRN (jRootHdr bi.jp.srcA bi.jp.srcH) U hU key domain bi.jp.P bi.hdrLen _ _ _ hpolyC
    (hEvalN _ _ _ _) (fun j hj => (hgeomL j hj).1) G _ hT
  refine ⟨goodOJ_acc pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL G (bi.A.run G) _ rs acc hw' hcs hq,
    (Link.slots_shape bi.jp.P ((bi.A.run G).1.1, (bi.A.run G).2) hcs.2 hgt).2, noRekey R 0 _ hlab, ?_⟩
  rw [hpr]
  exact hB

/-- **`hEv` at the slots' window**: `EvScF` at the block prover `Ap.bind (ret ∘ f)` is the forest window's event
(`WinSc.scJ_event`, then `WinBF.bPlug_ev`). -/
theorem scFPlug_ev [Fintype K] [DecidableEq K] (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → JOut} {w : W} {sk : List CSk} {εmax : ℝ≥0∞} (jpos : ℕ) (hjpos : jpos < pr.hdrLen)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (hoff : off key = o)
    (hWr : ∀ k, k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWin R Ks pr st key hk domain hL off o Wf
      (csAt U (blockSchedXR4 (jRootHdr J.srcA J.srcH) J.P pr.hdrLen jpos (absOfC (chainEncB key domain hs L hL)) F4)
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) Wd f w)
    (hgeom : ∀ k, k < J.P.geom.slots.length → 1 ≤ (slotShape J.P k).2.2 ∧ (slotShape J.P k).2.2 < gP
      ∧ 56 + 16 * ((slotShape J.P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P k ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hev : EvScF U pr key domain hs hL R jpos F4 (Ap.bind (fun a => OC.ret (f a))) G) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  obtain ⟨hgood, hsh, hnr, hbw⟩ := hev
  have hr : (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G) := by
    rw [OC.run_bind]
    rfl
  have hP := mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hE := (scJ_event U pr hU key domain hs hL hL64 hL81 jpos hjpos F4 hgeom hgt _ G _ hP hgood hbw).2
  rw [hr] at hgood hsh hnr hE
  exact bPlug_ev hL64 hoff hWr (scW_win U _ _ _ (scJ_win (K := K) _ J.P pr.hdrLen jpos _ F4))
    (by rw [(jRootHdr_pos J.srcA J.srcH).2.2.1]; omega) hw Ap chs G hgood hsh hnr hE

end Sc

/-! ## Non-vacuity -/

section NonVac

/-- `opAbs` at an absorb gives its bytes. -/
theorem cvs_ok : opAbs [Op.absorb [1] [7]] 0 = some [7] := rfl

/-- **Failure fixture**: at a squeeze position `opAbs` gives none (J's root must sit at an absorb of the header). -/
theorem cvs_fail : opAbs [Op.squeeze] 0 = none := rfl

/-- The component's non-vacuity (gate convention): the root bytes read at an absorb, none at a squeeze. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises ops := ops ≠ []
  honestAccepts ops := (opAbs ops 0).isSome ∧ opAbs [Op.squeeze] 0 = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Op.absorb [1] [7]], List.cons_ne_nil _ _, rfl, cvs_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvS
