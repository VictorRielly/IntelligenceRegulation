/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W21: **the lookup helpers in the relation union
window** (the coordinator's option (b) on the window cores' finding 5: J's lookup event splits into the helper define
layers, which start after `hdrLen + 11`, and LogUp's rounds at `hdrLen + 7 .. 9`; one window has one start). The helper
layers join the `rel` union window (common start `hdrLen + 11`); the `lk` window keeps LogUp's rounds only. The window
family `RelInst.JWin` (185 windows) is unchanged; the good predicates become
`jwGood (k, rel) := ¬ evRel ∧ ¬ EvHlpJ`, `jwGood (k, lk) := ¬ (evLk ∧ ¬ EvHlpJ)` (the closure lane's new-file twin of
`RelInst.jwGood`).

* **`EvHlpJ`** (the helpers' event at a block instance: an accepting outcome, `AccTJ`, whose helper start claims `HGd`
  fail);
* **`hlpCover`**: `EvHlpJ` gives the union window's event over the `nH` helper layers (`WinCvR.lkCover`'s left branch,
  stated alone);
* **`relHCover`**: `evRel ∨ EvHlpJ` gives the union window's event over the `nR + nH` layers
  `fun i => if i < nR then DR i else DH (i - nR)` (`WinCvR.relCover`, `hlpCover`, `WinCvR.evDefF_app`): the `rel`
  window's cover; cap `(nR + nH) · scEps (max ddR ddH)` by `WinBU.bUPlug_e` at `εmax = scEps (max ddR ddH)`;
* **`lkLCover`**: `evLk ∧ ¬ EvHlpJ` gives LogUp's window event `EvLkF` (`WinCvR.lkCover`'s right branch: at the
  outcome `evLk` names, `¬ EvHlpJ` gives `HGd`): the `lk` window's cover;
* **`relLk_good`**: the two narrowed good predicates still give `¬ evRel ∧ ¬ evLk` (for the twin of
  `RelInst.jrelD_of_good`; a pure case split, any `EvHlpJ`).

Named premises (none carries a conclusion): `WinCvR.relCover`'s / `lkCover`'s, unchanged (`hdec`, `hsq`, `hlab`,
`hPm`, `hgt`, `hgeomL`, `hpr`; J6's per-outcome facts `hvR`, `hgdR`, `hvH`, `hgdH`, `hbr`, `hhr` at `G`). No side
event.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `relLk_good` at `evRel := False`, `evLk := True`, `EvHlpJ := True` (the
lookup fails through its helpers, which the `rel` window then covers: both narrowed predicates hold only because `rel`
carries `¬ EvHlpJ`); failure fixture `relLk_fail`: with `rel` NOT carrying `¬ EvHlpJ` (old `rel`, narrowed `lk`), the
same values meet both predicates while `evLk` holds, so the helper conjunct in `rel` is necessary. No new probability
bound (the union window's round bound is `WinBU.bUPlug_round`, fixture `WinBU.nonVacuity`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvH

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvR (EvDefF EvLkF defCover evDefF_app relCover goodOJ_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)

/-! ## 1. The composition with the narrowed good predicates -/

/-- **The narrowed `rel` and `lk` good predicates give J6's two events' negations** (any helper event `Hlp`). -/
theorem relLk_good {Rel Lk Hlp : Prop} (hrel : ¬ Rel ∧ ¬ Hlp) (hlk : ¬ (Lk ∧ ¬ Hlp)) : ¬ Rel ∧ ¬ Lk :=
  ⟨hrel.1, fun h => hlk ⟨h, hrel.2⟩⟩

/-! ## 2. The helpers' event and the covers -/

section Cov

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg]
  [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj]
  [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **The lookup helpers' event at a block instance**: an accepting outcome (`AccTJ`) whose helper start claims `HGd`
fail. -/
def EvHlpJ (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc
    ∧ ¬ HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **THE HELPERS' COVER**: `EvHlpJ` gives the union window's event over the `nH` helper layers `DH`. -/
theorem hlpCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S) (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (nH : ℕ) (DH : ℕ → DefSched K L bi.jp.P)
    (hvH : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ∀ i, i < nH → (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdH : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga)
    (hev : EvHlpJ U key domain hs hL k bi HGd G) :
    EvDefF U pr key domain hs hL R nH DH bi.A G := by
  obtain ⟨bga, rs, acc, hT, hh⟩ := hev
  have hw := hT.1
  have hcs := hdec hw.1
  have hq := hsq hw.1
  rw [← hpr] at hw
  exact defCover U pr key domain hs hL k hL20 hL64 hPm hgt hgeomL R nH DH _ bi.A G bga rs acc hw hcs hq hlab
    (hvH bga rs acc hT) (hgdH bga rs acc hT) hh

/-- **THE `rel` WINDOW'S COVER UNDER OPTION (b)**: `evRel ∨ EvHlpJ` gives the union window's event over the
`nR + nH` layers, the relation layers first. -/
theorem relHCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S) (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (nR : ℕ) (DR : ℕ → DefSched K L bi.jp.P)
    (hvR : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ∀ i, i < nR → (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        SchedVan U bi.jp.P (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdR : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)))
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (nH : ℕ) (DH : ℕ → DefSched K L bi.jp.P)
    (hvH : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ∀ i, i < nH → (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdH : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga)
    (hev : evRel U key domain hs hL k bi G ∨ EvHlpJ U key domain hs hL k bi HGd G) :
    EvDefF U pr key domain hs hL R (nR + nH) (fun i => if i < nR then DR i else DH (i - nR)) bi.A G :=
  evDefF_app U pr key domain hs hL R nR nH DR DH bi.A G
    (hev.imp
      (relCover U key domain hs hL k bi pr hpr hL20 hL64 hPm hgt hgeomL R G hdec hsq hlab nR DR hvR hgdR)
      (hlpCover U key domain hs hL k bi pr hpr hL20 hL64 hPm hgt hgeomL R G hdec hsq hlab HGd nH DH hvH hgdH))

variable [DecidableEq K] {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] in
/-- **THE `lk` WINDOW'S COVER UNDER OPTION (b)**: `evLk ∧ ¬ EvHlpJ` gives LogUp's window event (at the outcome
`evLk` names, `¬ EvHlpJ` gives the helpers' start claims `HGd`, then `hbr`, `hhr`). -/
theorem lkLCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (fams : List (ℕ × ℕ)) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S) (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop)
    (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K) (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K)
    (hbr : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
        fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l)
    (hhr : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL bi.A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL bi.A G).1)
          (bga.2.2.toK U) Hh)
    (hev : evLk U key domain hs hL fams k bi G ∧ ¬ EvHlpJ U key domain hs hL k bi HGd G) :
    EvLkF U pr key domain hs hL R Alk T mlk bi.A G := by
  obtain ⟨⟨bga, rs, acc, hw, ho, hcl, hnl⟩, hnh⟩ := hev
  have hT : AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc := ⟨hw, ho, hcl⟩
  have hh : HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga := by
    by_contra hc
    exact hnh ⟨bga, rs, acc, hT, hc⟩
  have hcs := hdec hw.1
  have hq := hsq hw.1
  rw [← hpr] at hw
  have hlj : LkWinJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH pr.hdrLen Alk T mlk (cutsOf key domain hs hL bi.A G).1
      G (bi.A.run G) :=
    ⟨bga, rs, acc, slotsAccJ_of_jAccW key domain bi.jp k pr.hdrLen G (bi.A.run G) bga rs acc hw hcs,
      hbr bga rs acc hT hnl, hhr bga rs acc hT hh⟩
  rw [lkWinJ_eqR] at hlj
  exact ⟨goodOJ_acc pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL G (bi.A.run G) bga rs acc hw hcs hq,
    (Link.slots_shape bi.jp.P ((bi.A.run G).1.1, (bi.A.run G).2) hcs.2 hgt).2, noRekey R 0 _ hlab, hlj⟩

end Cov

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: with `rel` NOT carrying the helpers' conjunct (old `rel`, narrowed `lk`), `Rel := False`,
`Lk := True`, `Hlp := True` meet both predicates while the lookup event holds. -/
theorem relLk_fail : (¬ False) ∧ ¬ (True ∧ ¬ True) ∧ True := ⟨id, fun h => h.2 trivial, trivial⟩

/-- The component's non-vacuity (gate convention): at `Rel := False` the narrowed `rel` predicate with a true helper
event fails (`¬ (¬ False ∧ ¬ True)`), so the helpers are covered by the `rel` window, and `relLk_fail` shows the
helper conjunct in `rel` is needed; `relLk_good` holds at `Rel := False`, `Lk := False`, `Hlp := False`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Prop × Prop × Prop
  premises x := (¬ x.1 ∧ ¬ x.2.2) ∧ ¬ (x.2.1 ∧ ¬ x.2.2)
  honestAccepts x := (¬ x.1 ∧ ¬ x.2.1) ∧ ¬ (¬ False ∧ ¬ True)
    ∧ ((¬ False) ∧ ¬ (True ∧ ¬ True) ∧ True)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(False, False, False), ⟨⟨id, id⟩, fun h => h.1⟩, relLk_good ⟨id, id⟩ (fun h => h.1),
    fun h => h.2 trivial, relLk_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvH
