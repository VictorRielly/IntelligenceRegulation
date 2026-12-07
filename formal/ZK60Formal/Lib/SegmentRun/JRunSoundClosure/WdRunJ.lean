/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 1: **the assembly from
one-window families, and the run-root block kinds (`M`, `Lk`, `Sc`, `Rel`, `IO`) with their `WinOK` and their caps in
units of `ConstJ.uJ = 2^-128`**.

* **`wdOf g`**: the family whose window `w` has the fields of the one-window family `g w` (all six fields read at
  `()`); **`winOK_wdOf`**, **`wdOf_ok`** (the per-window `WinOK` transfers, so `CBWd.wd_round` / `wd_stab` / `wd_cov` /
  `wd_e` / `wd_hℓ` / `wd_hnV` apply to the assembled family), `isBWinRB_wdOf`, `isBUWinRB_wdOf`, `isCenWin_wdOf` (the
  kinds' data equations transfer, so `CBKindJ`'s covers apply at the assembled family), `wdOf_root` (`hroot` from the
  per-window roots), `wdOf_e_le` (`he` from the per-window caps);
* the run-root block kinds as one-window families (`CBFix.bWd` / `bUWd` at the kinds' schedules on the run
  prover's block projection `Ap.bind (ret ∘ f)`, exactly the schedules `CBKindJ.cbM_cover`, `cbLk_cover`,
  `cbSc_cover4`, `cbRel_cover`, `cbIO_cover` read): **`wM`**, **`wLk`**, **`wSc`**, **`wDef`** (`Rel` and `IO`: a
  union of define schedules), their data equations `wM_is`, `wLk_is`, `wSc_is`, `wDef_is` (by construction), and
  **`wM_ok`**, **`wLk_ok`**, **`wSc_ok`**, **`wDef_ok`**: `WinOK` at the kind's cap (`maskEps`, `scEps emax`,
  `scEps dmax`, `n·scEps emax`), every `CBWd.winOK_bRB` / `winOK_bURB` premise discharged from the window cores
  (`WinBF.mFacts` / `mStab0`, `sqFacts` / `sqStab0`, `scFacts` / `scStab0`, `lkSqR_stab`, `defSqR_stab`,
  `WinSc.scJ_stab0`) except public instance facts (`0 < nFunctionals`, the slot degrees, the define degrees, the
  lookup count below the characteristic, `jpos < hdrLen`, `off kB = o`, the root's start);
* **the caps against `ConstJ.capB`** (`uJ` units): `scEps_le_uJ` (from `c·fibC·2^128 ≤ n·2^256`), **`capM_J`**
  (`maskEps 34 23 ≤ 3245831·uJ` at `|K| = p²`; the binding term is `(3071/4096)^256 ≈ 3245830.04·uJ`), `capSc_J`
  (`scEps 5 ≤ 6·uJ`), `capRel_J` (`5·scEps 80 ≤ 401·uJ`), `capIO_J` (`1·scEps 1 ≤ 2·uJ`), **`lkE_u1J`** (J's `Lk`
  escape count at the `export_u1` index types is at most `35422208`, not only `2^26`), **`capLk_J`**
  (`scEps 35422208 ≤ 37774697·uJ`). So each run-root block kind's `WinOK` cap is at most its `ConstJ.capB` value:
  `ConstJ`'s constant stands for these five kinds. (`WinCapLS.jLkCap = scEps 2^26` would be `67108864·uJ`, ABOVE
  `capB .lk`; the exact count is needed.)

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WinOK` transfers to the assembled family at the census fixture
(`fxWd_ok`); failure fixture `fxWd_fail`: at the cap-`1` fixture window the assembled family is not `WinOK` at cap `0`;
the cap comparison is load-bearing (`fxCap_fail`: `5·fibC·2^128 > 5·2^256`, so `scEps 5 ≤ 5·uJ` does not follow). No new
probability bound (the round bounds are the window cores').

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBFix
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBStg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBKind
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCapLS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mCs mSk mW_win)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg (IsCenWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK winOK_bRB winOK_bURB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFix (bWd bUWd bWd_is bUWd_is)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1 card_sgIxU1 card_prIxU1 card_tbIxU1)
open scoped ENNReal

/-! ## 1. The family from one-window families -/

section Asm

variable {W ι It Q D α : Type}

/-- **The family from per-window data**: window `w` has the six fields of the one-window family `g w`. -/
def wdOf (g : W → Wins Unit ι It Q D α) : Wins W ι It Q D α where
  root w := (g w).root ()
  inW w := (g w).inW ()
  St w := (g w).St ()
  s w := (g w).s ()
  heads w := (g w).heads ()
  e w := (g w).e ()

/-- **`WinOK` transfers to the assembled family.** -/
theorem winOK_wdOf [Fintype D] [Nonempty D] (C : ChainEncF ι It Q D) (Stp : Steps It) (g : W → Wins Unit ι It Q D α)
    (w : W) {ε : ℝ≥0∞} {n : ℕ} (h : WinOK C Stp (g w) ε n ()) : WinOK C Stp (wdOf g) ε n w :=
  ⟨h.round, h.stab, h.cov, h.e, h.hh⟩

/-- **Every window `WinOK`** from every one-window family `WinOK`. -/
theorem wdOf_ok [Fintype D] [Nonempty D] (C : ChainEncF ι It Q D) (Stp : Steps It) (g : W → Wins Unit ι It Q D α)
    (εw : W → ℝ≥0∞) (nw : W → ℕ) (h : ∀ w, WinOK C Stp (g w) (εw w) (nw w) ()) :
    ∀ w, WinOK C Stp (wdOf g) (εw w) (nw w) w :=
  fun w => winOK_wdOf C Stp g w (h w)

/-- **`hroot`** from the one-window families' roots. -/
theorem wdOf_root (g : W → Wins Unit ι It Q D α) (rt : W → ι) (h : ∀ w, (g w).root () = rt w) :
    ∀ w, (wdOf g).root w = rt w := h

/-- **`he`** at caps `ε'` above the per-window `WinOK` caps. -/
theorem wdOf_e_le [Fintype D] [Nonempty D] (C : ChainEncF ι It Q D) (Stp : Steps It) (g : W → Wins Unit ι It Q D α)
    (εw ε' : W → ℝ≥0∞) (nw : W → ℕ) (h : ∀ w, WinOK C Stp (g w) (εw w) (nw w) ()) (hle : ∀ w, εw w ≤ ε' w) :
    ∀ w τ it, (wdOf g).e w τ it ≤ ε' w :=
  fun w τ it => ((h w).e τ it).trans (hle w)

/-- **The census window's data equations transfer.** -/
theorem isCenWin_wdOf (g : W → Wins Unit ι It Q D α) (w : W) (h : IsCenWin (g w) ()) : IsCenWin (wdOf g) w :=
  ⟨h.St_eq, h.inW_eq, h.s_eq, h.heads_eq, h.e_eq⟩

end Asm

section AsmB

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} {pr : JMProf J}
variable {kB : Option Dig} {hk : Ks kB} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ}
  {hW : ∀ k, 0 < Wf k} {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH sI eI : ℕ}
variable {ι : Type} {st : ι → QB L} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
variable {W α : Type} {εmax : ℝ≥0∞} {f : α → JOut}

/-- **A bounded block window's data equations transfer.** -/
theorem isBWinRB_wdOf {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk}
    (g : W → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (w : W)
    (h : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax (g w) f ()) :
    IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax (wdOf g) f w :=
  ⟨h.root_eq, h.inW_eq, h.St_eq, h.s_eq, h.heads_eq, h.e_eq⟩

/-- **A bounded union window's data equations transfer.** -/
theorem isBUWinRB_wdOf {n : ℕ} {cs : ℕ → List (QB L × Dig) → List (CSub Dig)} {sk : ℕ → List CSk}
    (g : W → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (w : W)
    (h : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax (g w) f ()) :
    IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax (wdOf g) f w :=
  ⟨h.root_eq, h.inW_eq, h.St_eq, h.s_eq, h.heads_eq, h.e_eq⟩

end AsmB

/-! ## 2. The run-root block kinds -/

section Blk

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (h64 : 64 ≤ L)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH eI : ℕ)
variable {ι α : Type} (c : ι) (f : α → JOut) (Ap : OC (QB L) Dig α)
variable (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-! ### `M` -/

/-- **Block `k`'s `M` window** at the run prover's block projection: `CBKindJ.cbM_cover`'s window. -/
noncomputable def wM : Wins Unit ι (ItF R Ks L) (QB L) Dig α :=
  bWd R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI c (maskEps (K := K) J.P.nFunctionals pr.S) f
    (mCs U hbij pr L h64 kB domain hs hL (Ap.bind (fun a => OC.ret (f a)))) (mSk U hbij pr L h64 kB domain hs hL)

theorem wM_is (st : ι → QB L) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI st domain hL
      (mCs U hbij pr L h64 kB domain hs hL (Ap.bind (fun a => OC.ret (f a)))) (mSk U hbij pr L h64 kB domain hs hL)
      (maskEps (K := K) J.P.nFunctionals pr.S) (wM U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL)
      f () :=
  bWd_is R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI c _ f st domain hL hc _ _

/-- **`M`'s window is `WinOK`** at cap `maskEps nFunctionals S`, heads of at most `eI` items. -/
theorem wM_ok (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (hkF : 0 < J.P.nFunctionals) (hoff : off kB = o) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wM U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL)
      (maskEps (K := K) J.P.nFunctionals pr.S) eI () := by
  obtain ⟨hsk, hR, hε, hrel⟩ := mFacts U hbij pr L h64 kB domain hs hL hkF (Ap.bind (fun a => OC.ret (f a)))
  exact winOK_bRB (hs := hs) hinj hst hsk hR hε hrel hoff (mW_win U hbij pr L h64 kB domain hs hL _)
    (mStab0 U hbij pr L h64 kB domain hs hL (fun x => Wf (x + o)) _)
    (wM_is U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL st hc)

/-! ### `Lk` -/

section Lk

variable {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
  (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K) (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K)

/-- LogUp's one squeeze run at block `k`'s header. -/
noncomputable def lkSxB : List (SqX K L) :=
  [lkSqR (jRootHdr J.srcA J.srcH) pr.hdrLen (absOfC (chainEncB kB domain hs L hL)) Alk T mlk]

/-- **Block `k`'s `Lk` window** (`CBKindJ.cbLk_cover`'s window), cap `scEps emax`. -/
noncomputable def wLk (emax : ℕ) : Wins Unit ι (ItF R Ks L) (QB L) Dig α :=
  bWd R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posA + 1) eI c (scEps emax) f
    (sqAt U (lkSxB pr kB domain hs hL Alk T mlk) (Ap.bind (fun a => OC.ret (f a))))
    (sqSk (lkSxB pr kB domain hs hL Alk T mlk))

theorem wLk_is (emax : ℕ) (st : ι → QB L) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posA + 1) eI st domain hL
      (sqAt U (lkSxB pr kB domain hs hL Alk T mlk) (Ap.bind (fun a => OC.ret (f a))))
      (sqSk (lkSxB pr kB domain hs hL Alk T mlk)) (scEps emax)
      (wLk U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk emax) f () :=
  bWd_is R Ks pr kB hk off o Wf hW hW64 Zh sH _ eI c _ f st domain hL hc _ _

include hbij in
/-- **`Lk`'s window is `WinOK`** at cap `scEps emax` (`hN`: the lookups below the characteristic; `hE`: LogUp's escape
count at most `emax`). -/
theorem wLk_ok (emax : ℕ) (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (hoff : off kB = o)
    (hN : Fintype.card ιL + 2 * Fintype.card πL < ringChar K)
    (hE : Fintype.card ιL + 2 * Fintype.card πL + 2 * (Finset.univ.image T).card ≤ emax) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wLk U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk emax) (scEps emax) eI () := by
  have hR : ∀ sx ∈ lkSxB pr kB domain hs hL Alk T mlk, sx.Rbr := by
    intro sx hsx
    rw [lkSxB, List.mem_singleton] at hsx
    subst hsx
    exact lkSqR_rbr _ pr.hdrLen _ Alk T mlk hN
  have he : ∀ sx ∈ lkSxB pr kB domain hs hL Alk T mlk, sx.e ≤ emax := by
    intro sx hsx
    rw [lkSxB, List.mem_singleton] at hsx
    subst hsx
    exact hE
  obtain ⟨hsk, hR', hε, hrel⟩ := sqFacts U hbij (lkSxB pr kB domain hs hL Alk T mlk) emax hR he
    (Ap.bind (fun a => OC.ret (f a)))
  have hwin := lkJ_win pr (absOfC (chainEncB kB domain hs L hL)) Alk T mlk
  exact winOK_bRB (hs := hs) hinj hst hsk hR' hε hrel hoff (sqW_win U _ _ _ hwin)
    (sqStab0 U (fun x => Wf (x + o)) kB domain hs hL _ _ _ hwin
      (lkSqR_stab (jRootHdr J.srcA J.srcH) kB domain hs hL pr.hdrLen Alk T mlk _))
    (wLk_is U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk emax st hc)

end Lk

/-! ### `Sc` -/

section Sc

variable (jpos : ℕ)
  (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
    (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)

/-- The four-cut slots' schedule at block `k`'s header. -/
noncomputable def scSx : List (SlotX K L) :=
  blockSchedXR4 (jRootHdr J.srcA J.srcH) J.P pr.hdrLen jpos (absOfC (chainEncB kB domain hs L hL)) F4

/-- **Block `k`'s `Sc` window** (`CBKindJ.cbSc_cover4`'s window), cap `scEps dmax`. -/
noncomputable def wSc (dmax : ℕ) : Wins Unit ι (ItF R Ks L) (QB L) Dig α :=
  bWd R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI c (scEps dmax) f
    (csAt U (scSx pr kB domain hs hL jpos F4) (Ap.bind (fun a => OC.ret (f a))))
    (scSk U (scSx pr kB domain hs hL jpos F4))

theorem wSc_is (dmax : ℕ) (st : ι → QB L) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI st domain hL
      (csAt U (scSx pr kB domain hs hL jpos F4) (Ap.bind (fun a => OC.ret (f a))))
      (scSk U (scSx pr kB domain hs hL jpos F4)) (scEps dmax)
      (wSc U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 dmax) f () :=
  bWd_is R Ks pr kB hk off o Wf hW hW64 Zh sH _ eI c _ f st domain hL hc _ _

include hbij in
/-- **`Sc`'s window is `WinOK`** at cap `scEps dmax` (`hsl`: every slot's degree below `p` and at most `dmax`). -/
theorem wSc_ok (dmax : ℕ) (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (hoff : off kB = o) (hjpos : jpos < pr.hdrLen)
    (hsl : ∀ sl ∈ scSx pr kB domain hs hL jpos F4, sl.d < gP ∧ sl.d ≤ dmax) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wSc U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 dmax) (scEps dmax) eI () := by
  obtain ⟨hsk, hR, hε, hrel⟩ := scFacts U hbij (scSx pr kB domain hs hL jpos F4) dmax hsl
    (Ap.bind (fun a => OC.ret (f a)))
  have hwin := scJ_win (K := K) (jRootHdr J.srcA J.srcH) J.P pr.hdrLen jpos (absOfC (chainEncB kB domain hs L hL)) F4
  exact winOK_bRB (hs := hs) hinj hst hsk hR hε hrel hoff (scW_win U _ _ _ hwin)
    (scStab0 U (fun x => Wf (x + o)) kB domain hs hL _ _ _ hwin
      (scJ_stab0 (jRootHdr J.srcA J.srcH) kB domain hs hL J.P pr.hdrLen jpos hjpos F4 _))
    (wSc_is U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 dmax st hc)

end Sc

/-! ### `Rel` and `IO`: unions of define schedules -/

section Def

/-- A define schedule's squeeze runs at block `k`'s header. -/
noncomputable def defSx (DS : DefSched K L J.P) : List (SqX K L) :=
  DS.ks.map (defSqR (jRootHdr J.srcA J.srcH) J.P pr.hdrLen (absOfC (chainEncB kB domain hs L hL)) DS.Φ DS.dg)

/-- **Block `k`'s union window of `n` define schedules** (`CBKindJ.cbRel_cover`'s window at
`DS i := if i < nR then DR i else DH (i - nR)`, `cbIO_cover`'s at one IO schedule), cap `n·scEps emax`. -/
noncomputable def wDef (n : ℕ) (DS : ℕ → DefSched K L J.P) (emax : ℕ) : Wins Unit ι (ItF R Ks L) (QB L) Dig α :=
  bUWd R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI c (scEps emax) f n
    (fun i => sqAt U (defSx pr kB domain hs hL (DS i)) (Ap.bind (fun a => OC.ret (f a))))
    (fun i => sqSk (defSx pr kB domain hs hL (DS i)))

theorem wDef_is (n : ℕ) (DS : ℕ → DefSched K L J.P) (emax : ℕ) (st : ι → QB L)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI st domain hL n
      (fun i => sqAt U (defSx pr kB domain hs hL (DS i)) (Ap.bind (fun a => OC.ret (f a))))
      (fun i => sqSk (defSx pr kB domain hs hL (DS i))) (scEps emax)
      (wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL n DS emax) f () :=
  bUWd_is R Ks pr kB hk off o Wf hW hW64 Zh sH _ eI c _ f st domain hL hc n _ _

include hbij in
/-- **The union window is `WinOK`** at cap `n·scEps emax` (`hdeg`: each define polynomial's individual degree;
`hdg`: each degree at most `emax`). -/
theorem wDef_ok (n : ℕ) (DS : ℕ → DefSched K L J.P) (emax : ℕ) (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (hoff : off kB = o)
    (hdeg : ∀ i < n, ∀ k ∈ (DS i).ks, ∀ cu rt h, IndDegLE ((DS i).dg k) ((DS i).Φ cu rt k h))
    (hdg : ∀ i < n, ∀ k ∈ (DS i).ks, (DS i).dg k ≤ emax) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL n DS emax) ((n : ℝ≥0∞) * scEps emax) eI () := by
  have hF : ∀ i < n, _ := fun i hi => sqFacts U hbij (defSx pr kB domain hs hL (DS i)) emax
    (fun sx hsx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
      exact defSqR_rbr _ J.P pr.hdrLen _ (DS i).Φ (DS i).dg k (hdeg i hi k hk))
    (fun sx hsx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
      exact hdg i hi k hk)
    (Ap.bind (fun a => OC.ret (f a)))
  have hwin : ∀ i, ∀ sx ∈ defSx pr kB domain hs hL (DS i), pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1 < sx.a :=
    fun i => defJ_win pr (absOfC (chainEncB kB domain hs L hL)) (DS i).ks (DS i).Φ (DS i).dg
  exact winOK_bURB (hs := hs) hinj hst (fun i hi => (hF i hi).1) (fun i hi => (hF i hi).2.1)
    (fun i hi => (hF i hi).2.2.1) (fun i hi => (hF i hi).2.2.2) hoff (fun i _ => sqW_win U _ _ _ (hwin i))
    (fun i _ => sqStab0 U (fun x => Wf (x + o)) kB domain hs hL _ _ _ (hwin i)
      (defSqR_stab (jRootHdr J.srcA J.srcH) kB domain hs hL J.P pr.hdrLen (DS i).ks (DS i).Φ (DS i).dg _))
    (wDef_is U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL n DS emax st hc)

end Def

end Blk

/-! ## 3. The caps against `ConstJ.capB`, in units of `uJ = 2^-128` -/

section Caps

/-- `n·uJ = n/2^128`. -/
theorem uJ_frac (n : ℕ) : (n : ℝ≥0∞) * uJ = (n : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  unfold uJ
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-- **`scEps c ≤ n·uJ`** from `c·fibC·2^128 ≤ n·2^256`. -/
theorem scEps_le_uJ {c n : ℕ} (h : c * fibC * 2 ^ 128 ≤ n * 2 ^ 256) : scEps c ≤ (n : ℝ≥0∞) * uJ := by
  unfold scEps
  rw [ZK60.Sound.card_Dig, uJ_frac]
  exact natCast_div_le_div (by positivity) (by positivity) h

/-- `n·scEps d = scEps (n·d)`. -/
theorem natCast_mul_scEps' (n d : ℕ) : (n : ℝ≥0∞) * scEps d = scEps (n * d) := by
  unfold scEps
  rw [Nat.mul_assoc, Nat.cast_mul n (d * fibC), mul_div_assoc]

/-- **`Sc`'s cap at J** (`dmax = 5`): `scEps 5 ≤ 6·uJ` (`capB .sc = 6`). -/
theorem capSc_J : scEps 5 ≤ ((6 : ℕ) : ℝ≥0∞) * uJ :=
  scEps_le_uJ (by norm_num [fibC, gP])

/-- **`Rel`'s cap at J** (`4 + 1` layers at escape count `80`): `5·scEps 80 ≤ 401·uJ` (`capB .rel = 401`). -/
theorem capRel_J : ((5 : ℕ) : ℝ≥0∞) * scEps 80 ≤ ((401 : ℕ) : ℝ≥0∞) * uJ := by
  rw [natCast_mul_scEps']
  exact scEps_le_uJ (by norm_num [fibC, gP])

/-- **`IO`'s cap at J** (one schedule at escape count `1`): `1·scEps 1 ≤ 2·uJ` (`capB .io = 2`). -/
theorem capIO_J : ((1 : ℕ) : ℝ≥0∞) * scEps 1 ≤ ((2 : ℕ) : ℝ≥0∞) * uJ := by
  rw [natCast_mul_scEps']
  exact scEps_le_uJ (by norm_num [fibC, gP])

/-- **J's `Lk` escape count at the `export_u1` index types is at most `35422208`** (`5767168 + 2·14565376 + 2·262144`). -/
theorem lkE_u1J {K : Type} [DecidableEq K] (T : TbIxU1 → Tup K) :
    Fintype.card SgIxU1 + 2 * Fintype.card PrIxU1 + 2 * (Finset.univ.image T).card ≤ 35422208 := by
  have h := Finset.card_image_le (s := (Finset.univ : Finset TbIxU1)) (f := T)
  rw [Finset.card_univ, card_tbIxU1] at h
  rw [card_sgIxU1, card_prIxU1]
  omega

/-- **`Lk`'s cap at J**: `scEps 35422208 ≤ 37774697·uJ` (`capB .lk = 37774697`). -/
theorem capLk_J : scEps 35422208 ≤ ((37774697 : ℕ) : ℝ≥0∞) * uJ :=
  scEps_le_uJ (by norm_num [fibC, gP])

/-- **`M`'s cap at J** (`34` functionals, `S = 23`, `|K| = p²`): `maskEps 34 23 ≤ 3245831·uJ` (`capB .m = 3245831`).
The binding term is the proximity term `(3071/4096)^256 ≈ 3245830.04·uJ`. -/
theorem capM_J {K : Type} [Fintype K] (hK : Fintype.card K = gP ^ 2) :
    maskEps (K := K) 34 23 ≤ ((3245831 : ℕ) : ℝ≥0∞) * uJ := by
  have hb : ∀ j : ℕ, j ≤ 2 ^ 62 → (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ j ≤ ((2 : ℕ) : ℝ≥0∞) :=
    fun j hj => by exact_mod_cast fp2_bias_pow_le_two (by norm_num [gP]) hj
  rw [uJ_frac]
  unfold maskEps
  refine max_le ?_ (max_le ?_ ?_)
  · calc ((34 : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        ≤ ((34 : ℕ) : ℝ≥0∞) / ((gP ^ 2 : ℕ) : ℝ≥0∞) * ((2 : ℕ) : ℝ≥0∞) := by
          rw [hK]
          exact mul_le_mul' le_rfl (hb 2 (by norm_num))
      _ = ((34 * 2 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 1 : ℕ) : ℝ≥0∞) := by
          rw [← natCast_div_mul_div, Nat.cast_one, div_one]
      _ ≤ _ := natCast_div_le_div (by norm_num [gP]) (by norm_num) (by norm_num [gP])
  · calc ((1024 + 1 : ℕ) : ℝ≥0∞) / (Fintype.card K - 1 : ℕ)
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ (2 * (2 * 23 + 2))
        ≤ ((1025 : ℕ) : ℝ≥0∞) / ((gP ^ 2 - 1 : ℕ) : ℝ≥0∞) * ((2 : ℕ) : ℝ≥0∞) := by
          rw [hK]
          exact mul_le_mul' le_rfl (hb _ (by norm_num))
      _ = ((1025 * 2 : ℕ) : ℝ≥0∞) / ((gP ^ 2 - 1) * 1 : ℕ) := by
          rw [← natCast_div_mul_div, Nat.cast_one, div_one]
      _ ≤ _ := natCast_div_le_div (by norm_num [gP]) (by norm_num) (by norm_num [gP])
  · rw [mul_one, Fintype.card_fin]
    refine max_le ?_ ?_
    · rw [natCast_div_pow]
      exact natCast_div_le_div (by positivity) (by norm_num) (by norm_num)
    · rw [natCast_div_pow]
      exact natCast_div_le_div (by positivity) (by norm_num) (by norm_num)

end Caps

/-! ## Non-vacuity -/

section NonVac

/-- **`WinOK` transfers to the assembled family** at the census fixture. -/
theorem fxWd_ok (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit) :
    WinOK C S (wdOf (fun _ : Unit => CBStg.fxCenWd)) 0 0 () :=
  winOK_wdOf C S _ () (CBWd.fxOK_cen C S)

/-- **Failure fixture**: at the cap-`1` window the assembled family is not `WinOK` at cap `0`. -/
theorem fxWd_fail (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit) :
    ¬ WinOK C S (wdOf (fun _ : Unit => CBWd.fxBadWd)) 0 0 () := by
  intro h
  have h1 : (1 : ℝ≥0∞) ≤ 0 := h.e [] ()
  exact absurd h1 (by norm_num)

/-- **The cap comparison is load-bearing**: `5·fibC·2^128 > 5·2^256`, so `scEps 5 ≤ 5·uJ` does not follow. -/
theorem fxCap_fail : ¬ (5 * fibC * 2 ^ 128 ≤ 5 * 2 ^ 256) := by
  norm_num [fibC, gP]

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit),
    WinOK C S (wdOf (fun _ : Unit => CBStg.fxCenWd)) 0 0 ()
  honestAccepts _ := (∀ (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit),
    ¬ WinOK C S (wdOf (fun _ : Unit => CBWd.fxBadWd)) 0 0 ()) ∧ ¬ (5 * fibC * 2 ^ 128 ≤ 5 * 2 ^ 256)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxWd_ok, ⟨fxWd_fail, fxCap_fail⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ
