/-
Profile J v2 (D109), the J7 bundle, ruling J7-io1 (a), generic part: **the IO window at a LOG-READ schedule**.

`SBIf.hcIO_SS` asked the `io` window's data `hw` at the IO schedule `SBIf.ioSchS … k G`, whose endpoint planes read
the fourth cut and J's root bytes AT `G`; a window is fixed before `G`, so that `hw` had no instance (finding J7-io1).
Here the window's sub-protocols are the four-cut define draws `FourCut.Def.defSqJ4` (each state reads the fourth cut
and J's root bytes off its OWN log and header, entry `jpos`), as the slots' schedule `FourCut.Sc.blockSchedXR4` does;
the schedule list no longer depends on the oracle.

* `ioSq4`: J's IO sub-protocols `[21, 22]` at `FourCut.Def.ioPhi4`; `ioSq4_win`, `ioSq4_rbr`, `ioSq4_stab` (the
  window's per-sub-protocol facts: start after `hdrLen + posH + 1`, round condition, stability once the header is
  logged), the inputs of the twin window;
* `defJ4_win`, **`defJ4_event`** (twin of `WinSq.defJ_event` at the log-read draws: a define win at the cut read off
  the run's own output and log is the window's event);
* **`cbDef4_ev`** (twin of `CBKind.cbDef_ev`, one log-read schedule): `EvDefF` at the fixed-cut schedule whose cut is
  the run's own gives the window's event;
* `ioDefSchedJ_at4` (the fixed-cut IO schedule is `ioPhi4`/`ioGd4` at that cut, by `rfl`);
* **`cbIO_coverG4`** (twin of `SBRk.cbIO_coverG`): `evIOG LC` at `Xb` gives the `io` window's event, the window at
  the log-read list; every other premise is `cbIO_coverG`'s, plus `hjpos : jpos < pr.hdrLen` (a fact of the instance).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `ioSq4` has two sub-protocols at a concrete instance (W16R2's
parameters) whose windows start after `hdrLen + 11`; failure control: the one at slot `20` would have no draw.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Def
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWIo4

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

/-! ## 1. The log-read IO sub-protocols -/

section Sq

variable {K : Type} [Field K] {L : ℕ}

/-- **J's IO sub-protocols at the log-read schedule**: slots `21` and `22`, each `defSqJ4` at `ioPhi4` (degree `1`):
the endpoint planes are read at the fourth cut and J's root bytes taken from the sub-protocol's own log and header. -/
noncomputable def ioSq4 (P : BlockParams) (hdrLen jpos : ℕ) (absOf : QB L → Option (List UInt8)) (n : ℕ)
    (h21 : n ≤ P.draws 21) (h22 : n ≤ P.draws 22) (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K) :
    List (SqX K L) :=
  [21, 22].map (defSqJ4 P hdrLen jpos absOf (ioPhi4 P n h21 h22 aIn aOut bIn4 bOut4) (fun _ => 1))

/-- **Each IO sub-protocol's round condition** (`defSqJ4_rbr`, degree `1` by `ioDefSchedJ_indDeg`). -/
theorem ioSq4_rbr [Fintype K] [DecidableEq K] (P : BlockParams) (hdrLen jpos : ℕ)
    (absOf : QB L → Option (List UInt8)) (n : ℕ) (h21 : n ≤ P.draws 21) (h22 : n ≤ P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K) :
    ∀ sx ∈ ioSq4 P hdrLen jpos absOf n h21 h22 aIn aOut bIn4 bOut4, sx.Rbr ∧ sx.e ≤ 1 := by
  intro sx hsx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  exact ⟨defSqJ4_rbr P hdrLen jpos absOf _ _ k
    (fun cu c4 jr rt h => ioDefSchedJ_indDeg P n h21 h22 aIn aOut _ _ cu rt k h), le_rfl⟩

/-- **The IO sub-protocols' states are frozen once the header up to the `H` root is logged** (`defSqJ4_stab`). -/
theorem ioSq4_stab (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P : BlockParams) (hdrLen jpos : ℕ) (hj : jpos < hdrLen + 11) (n : ℕ)
    (h21 : n ≤ P.draws 21) (h22 : n ≤ P.draws 22) (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K)
    {β : Type} (A : OC (QB L) Dig β) :
    ∀ (G : QB L → Dig) (P1 P1' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = hdrLen + 11 → (∀ y ∈ qs, y ∈ P1.map Prod.fst) →
      P1 <+: P1' → (∀ e ∈ P1', e.2 = G e.1) →
      ∀ sx ∈ ioSq4 P hdrLen jpos (absOfC (chainEncB key domain hs L hL)) n h21 h22 aIn aOut bIn4 bOut4,
        ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P1) (τ.map entB ++ ext) = sx.St (proverLog A P1') (τ.map entB ++ ext) :=
  defSqJ4_stab key domain hs hL P hdrLen jpos hj [21, 22] (ioPhi4 P n h21 h22 aIn aOut bIn4 bOut4) (fun _ => 1) A

/-- **The fixed-cut IO schedule is the log-read one at that cut** (`rfl`). -/
theorem ioDefSchedJ_at4 (P : BlockParams) (n : ℕ) (h21 : n ≤ P.draws 21) (h22 : n ≤ P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K)
    (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) :
    ioDefSchedJ P n h21 h22 aIn aOut (fun cu rt => bIn4 cu c4 jr rt) (fun cu rt => bOut4 cu c4 jr rt)
      = ⟨[21, 22], Gd4At (ioGd4 P n h21 h22 aIn aOut bIn4 bOut4) c4 jr,
          Φ4At (ioPhi4 P n h21 h22 aIn aOut bIn4 bOut4) c4 jr, fun _ => 1⟩ := rfl

end Sq

/-! ## 2. The window event at the log-read draws -/

section Ev

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The log-read define windows start after `hdrLen + posH + 1` entries** (`defJ_win`'s positions). -/
theorem defJ4_win (jpos : ℕ) (absOf : QB L → Option (List UInt8)) (ks : List ℕ)
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (J.P.draws k) → K) → K)
    (dg : ℕ → ℕ) :
    ∀ sx ∈ ks.map (defSqJ4 J.P pr.hdrLen jpos absOf Φ4 dg),
      pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1 < sx.a := by
  intro sx hsx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  have h := defJ_win pr absOf [k] (Φ4At Φ4 [] none) dg
    (defSqR (jRootHdr J.srcA J.srcH) J.P pr.hdrLen absOf (Φ4At Φ4 [] none) dg k)
    (List.mem_map.mpr ⟨k, List.mem_singleton_self k, rfl⟩)
  show _ < defPos J.P (pr.hdrLen + 6) k
  rw [← defPosR_jRootHdr J.srcA J.srcH]
  exact h

/-- **J's log-read define window event** (twin of `WinSq.defJ_event`): a define win at the fixed-cut schedule whose
fourth cut and root bytes are read off the run's own output and log is, at any log on which the block prover's log
reads back, the window's event at the log-read draws `defSqJ4`. -/
theorem defJ4_event (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (jpos : ℕ) (hjpos : jpos < pr.hdrLen)
    (ks : List ℕ) (hks : ∀ k ∈ ks, k < J.P.geom.slots.length) (hdr1 : ∀ k ∈ ks, 0 < J.P.draws k)
    (Gd4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → Hist → Prop)
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (J.P.draws k) → K) → K)
    (dg : ℕ → ℕ) (hΦ : ∀ cu c4 jr rt k h, k ∈ ks → (∀ x, Φ4 cu c4 jr rt k h x = 0) → Gd4 cu c4 jr rt k h)
    (hgeom : ∀ k, k < J.P.geom.slots.length → 1 ≤ (slotShape J.P k).2.2
      ∧ 56 + 16 * ((slotShape J.P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P k ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (RL : List (QB L × Dig)) (hP : proverLog A RL = (A.runLog G).2)
    (hgood : GoodOJ pr L (A.run G))
    (hw : DefWinR (jRootHdr J.srcA J.srcH) U key domain J.P pr.hdrLen ks
      (Gd4At Gd4 (cutO (absOfC (chainEncB key domain hs L hL)) (opAbs (A.run G).1.1 jpos) (A.runLog G).2)
        (opAbs (A.run G).1.1 jpos))
      (Φ4At Φ4 (cutO (absOfC (chainEncB key domain hs L hL)) (opAbs (A.run G).1.1 jpos) (A.runLog G).2)
        (opAbs (A.run G).1.1 jpos))
      (cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2)) (rootsOf (A.run G).2) G
      ((A.run G).1.1, (A.run G).2)) :
    ¬ csSt pr.W (sqAt U (ks.map (defSqJ4 J.P pr.hdrLen jpos (absOfC (chainEncB key domain hs L hL)) Φ4 dg)) A)
        (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G []
          (((headsJ pr L (A.run G)).take (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1)).flatMap
            (stBJ pr L).items))
      ∧ csSt pr.W (sqAt U (ks.map (defSqJ4 J.P pr.hdrLen jpos (absOfC (chainEncB key domain hs L hL)) Φ4 dg)) A)
        (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G [] ((headsJ pr L (A.run G)).flatMap (stBJ pr L).items)) := by
  have hp := jRootHdr_pos J.srcA J.srcH
  refine ⟨sqW_start U pr.W _ A _ (defJ4_win pr jpos _ ks Φ4 dg) (stBJ pr L) _ RL G _
    (jHeads pr hL64 (A.run G) _ (by rw [hp.2.2.1]; omega)), ?_⟩
  have hw' : DefWinJ4 U key domain J.P J.srcA J.srcH pr.hdrLen ks Gd4 Φ4
      (cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2))
      (cutO (absOfC (chainEncB key domain hs L hL)) (opAbs (A.run G).1.1 jpos) (A.runLog G).2)
      (opAbs (A.run G).1.1 jpos) (rootsOf (A.run G).2) G (A.run G) := by
    unfold DefWinJ4
    rw [defWinJ_eqR]
    exact hw
  obtain ⟨-, -, h1, h2⟩ := defWinJ4_event U key domain hs hL hL81 J.P J.srcA J.srcH pr.hdrLen jpos hjpos ks hks Gd4
    Φ4 dg hΦ hgeom hgt G (A.runLog G).2 (A.run G) hw'
  refine sqW_end U pr key domain hs L hL hL64 _ A G RL hP hgood (jAllOps J.P J.srcA J.srcH (A.run G)) []
    (List.append_nil _).symm (fun sx hsx => ?_) h1 h2
  obtain ⟨ks', ds, rest, hk, hd, hτ, -⟩ := h2 sx hsx
  obtain ⟨k, hk0, rfl⟩ := List.mem_map.mp hsx
  exact (sq_a_le _ (hdr1 k hk0) _ ks' ds rest hk hd hτ).le

/-- **`hEv` at a bounded run-rule window of ONE log-read define schedule** (twin of `CBKind.cbDef_ev`): `EvDefF` at
the fixed-cut schedule, at the cut `c4` and root bytes `jr` the run itself shows (`hjr`, `hc4`), is the window's event
at the log-read draws. -/
theorem cbDef4_ev (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → JOut} {w : W} {sk : ℕ → List CSk} {εmax : ℝ≥0∞} (jpos : ℕ) (hjpos : jpos < pr.hdrLen)
    (ks : List ℕ) (Gd4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → Hist → Prop)
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (J.P.draws k) → K) → K)
    (dg : ℕ → ℕ) (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBUWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI st
      domain hL 1
      (fun _ => sqAt U (ks.map (defSqJ4 J.P pr.hdrLen jpos (absOfC (chainEncB key domain hs L hL)) Φ4 dg))
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (hks : ∀ j ∈ ks, j < J.P.geom.slots.length) (hdr1 : ∀ j ∈ ks, 0 < J.P.draws j)
    (hΦ : ∀ cu c4 jr rt j h, j ∈ ks → (∀ x, Φ4 cu c4 jr rt j h x = 0) → Gd4 cu c4 jr rt j h)
    (hgeom : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hok : GoodOJ pr L (f (Ap.run G)) → Link.fullSq J.P 0 (f (Ap.run G)).2.slots = Link.shapeSq J.P 0 J.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI
        (f (Ap.run G)))
    (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) (hjr : opAbs (f (Ap.run G)).1.1 jpos = jr)
    (hc4 : cutO (absOfC (chainEncB key domain hs L hL)) jr (Ap.runLog G).2 = c4)
    (hev : EvDefF U pr key domain hs hL R 1 (fun _ => ⟨ks, Gd4At Gd4 c4 jr, Φ4At Φ4 c4 jr, dg⟩)
      (Ap.bind (fun a => OC.ret (f a))) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  obtain ⟨hgood, hsh, hnr, i, hi, hwi⟩ := hev
  have hP := mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hjr' : opAbs ((Ap.bind (fun a => OC.ret (f a))).run G).1.1 jpos = jr := by
    rw [cbRet_run]
    exact hjr
  have hc4' : cutO (absOfC (chainEncB key domain hs L hL)) jr ((Ap.bind (fun a => OC.ret (f a))).runLog G).2 = c4 := by
    rw [cbRet_log]
    exact hc4
  have hwi' : DefWinR (jRootHdr J.srcA J.srcH) U key domain J.P pr.hdrLen ks
      (Gd4At Gd4 (cutO (absOfC (chainEncB key domain hs L hL))
          (opAbs ((Ap.bind (fun a => OC.ret (f a))).run G).1.1 jpos) ((Ap.bind (fun a => OC.ret (f a))).runLog G).2)
        (opAbs ((Ap.bind (fun a => OC.ret (f a))).run G).1.1 jpos))
      (Φ4At Φ4 (cutO (absOfC (chainEncB key domain hs L hL))
          (opAbs ((Ap.bind (fun a => OC.ret (f a))).run G).1.1 jpos) ((Ap.bind (fun a => OC.ret (f a))).runLog G).2)
        (opAbs ((Ap.bind (fun a => OC.ret (f a))).run G).1.1 jpos))
      (cuts3 (absOfC (chainEncB key domain hs L hL)) ((Ap.bind (fun a => OC.ret (f a))).runLog G).2
        (rootsOf ((Ap.bind (fun a => OC.ret (f a))).run G).2)) (rootsOf ((Ap.bind (fun a => OC.ret (f a))).run G).2) G
      (((Ap.bind (fun a => OC.ret (f a))).run G).1.1, ((Ap.bind (fun a => OC.ret (f a))).run G).2) := by
    rw [hjr', hc4']
    exact hwi
  have hE := (defJ4_event U pr key domain hs hL hL64 hL81 jpos hjpos ks hks hdr1 Gd4 Φ4 dg hΦ hgeom hgt _ G _ hP hgood
    hwi').2
  rw [cbRet_run] at hgood hsh hnr hE
  exact bURB_ev hL64 hoff hWr (fun _ _ => sqW_win U _ _ _ (defJ4_win pr jpos _ ks Φ4 dg)) (by omega) hw Ap chs G i hi
    (hok hgood hsh hnr) hsh hnr hE

end Ev

/-! ## 3. `hcIO` at a block, the window at the log-read schedule -/

section Cov

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) {L : ℕ}
  (LC : (HIn → Dig) → LaterCh) (lr : LeafRule)
variable {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw]
  [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg]
  [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hcIO` AT A BLOCK, THE WINDOW AT THE LOG-READ IO SCHEDULE** (twin of `SBRk.cbIO_coverG`): the endpoint planes
`bIn4`, `bOut4` read the fourth cut and J's root bytes; the per-outcome facts (`hB`, `hvIO`, `hXs`) are at the cut the
run shows at `G` (`cut4 … jpos bi.A G`, `jr4 jpos bi.A G`), while the window `hw` is at `ioSq4`, which does not depend
on `G`. -/
theorem cbIO_coverG4 (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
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
    (hrun : bi.A.run G = f (Ap.run G)) (hlog : (bi.A.runLog G).2 = (Ap.runLog G).2)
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
  have h'' := cbDefF_mv U pr key domain hs hL R _ _ bi.A _ G (hrun.trans (cbRet_run Ap f G).symm)
    (hlog.trans (cbRet_log Ap f G).symm) h'
  rw [ioDefSchedJ_at4] at h''
  have hjr : opAbs (f (Ap.run G)).1.1 jpos = jr4 jpos bi.A G := by
    unfold jr4
    rw [hrun]
  have hc4 : cutO (absOfC (chainEncB key domain hs L hL)) (jr4 jpos bi.A G) (Ap.runLog G).2
      = cut4 key domain hs hL jpos bi.A G := by
    unfold cut4
    rw [hlog]
  exact cbDef4_ev U pr key domain hs hL R Ks hL64 hL81 jpos hjpos [21, 22]
    (ioGd4 bi.jp.P m h21 h22 aIn aOut bIn4 bOut4) (ioPhi4 bi.jp.P m h21 h22 aIn aOut bIn4 bOut4) (fun _ => 1) hoff hWr
    hw hks hdr1
    (fun cu c4 jr rt j hh hj h0 => ioDefSchedJ_hΦ bi.jp.P m h21 h22 aIn aOut _ _ cu rt j hh hj h0) hgeomL hgt chs G hok
    _ _ hjr hc4 h''

end Cov

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: at W16R2's Shieldstral parameters the log-read IO sub-protocols' slots `21`, `22`
exist and have draws (so `hks`, `hdr1` are inhabited); failure control: slot `20` has no draw. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ks := ks = [21, 22]
  honestAccepts ks := (∀ j ∈ ks, j < ZK60.Exec.Block.W16R2.shieldSlots.length
      ∧ 0 < ZK60.Exec.Block.W16R2.shieldDraws j) ∧ ¬ 0 < ZK60.Exec.Block.W16R2.shieldDraws 20

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[21, 22], rfl, by decide, by decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWIo4
