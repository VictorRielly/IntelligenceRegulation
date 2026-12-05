/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W17: **the per-window covers of the relation
layers (`Rel`), the IO slots (`IO`) and LogUp (`Lk`)** under option (a) (the closure lane's
`RelInstR.run_sound_coverR`: `hacc : Acc → ¬ GoodW w → Ev w ∨ Xw w`). No side event is needed for any of them.

* `goodOJ_acc`: J's acceptance with its W16R2 slot run (header, canonical core of the shape, the header's squeeze
  count) gives the profile's shape `GoodOJ` (`JBlockM.run_accJ`: J's chain is the slot trace and `M`'s, non-empty);
* **`EvDefF`** (a union window's bad event at a block prover: the shape, the slots' squeeze count, no rekey-shaped
  item, and SOME layer `i < n` winning against its define draws, `DefWinR` at J's header), `defCover` (one accepting
  outcome with a failing goal covered by `n` layered schedules, `JBlockRel.cover_layersJ`, gives `EvDefF`);
* **`relCover`**: J6's `evRel` at a block instance gives `EvDefF` over the `nR` relation layers (`hvR`, `hgdR` at
  `G`); **`ioCover`**: J6's `evIO` (planes read from the cuts, `hXs` at `G`) gives `EvDefF` over the ONE IO schedule
  `JRunChain.ioDefSchedJ` (`jio_bound`'s proof); **`lkCover`**: J6's `evLk` gives `EvDefF` over the `nH` helper
  layers OR **`EvLkF`** (LogUp's win, `LkWinR` at J's header; `hsplit_twoJ`'s case split at `G`);
* **`defFPlug_ev`**: `EvDefF` at the block prover `Ap.bind (ret ∘ f)` is the union window's event on the forest
  (`WinSq.defJ_event` for the winning layer, `WinBU.bUPlug_ev`); **`lkFPlug_ev`**: `EvLkF` is LogUp's window event
  (`WinSq.lkJ_event`, `WinBF.bPlug_ev`); `evDefF_app` (two layer families as one).

Named premises (none carries a conclusion): `JBlockM.jm_cover`'s instance facts `hPm`, `hgt`, `hgeomL`, and at `G` the
decoder's guarantee `hdec`, the header's squeeze count `hsq`, `hlab` (no absorb label of J's run through `M` is a rekey
label), `hpr` (`M`'s profile reads the block's header length); J6's per-outcome facts at `G`: `hvR`/`hgdR` (`jrel_bound`'s),
`hvH`/`hgdH`/`hbr`/`hhr` (`jlk_bound`'s), `hvIO`/`hA`/`hB` (`jio_bound`'s) and the IO reading's extraction stability `hXs`
(`jio_bound_run`'s); for the plug-ins the layers' slot facts `hks`, `hdr1` (`0 < draws`), `hΦ`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `evDefF_app`'s index arithmetic at two one-layer families (`cvr_idx`:
index `1` of the joined family is the second family's layer `0`), and the failure fixture `cvr_fail`: no layer index
below `0`, so a union window needs `0 < n` for its event to be inhabited. No new probability bound: the union window's
round bound is `WinBU.bUPlug_round` (fixture `WinBU.nonVacuity`), LogUp's `WinBF.bPlug_round`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinBU
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSq
import ZK60Formal.JRunChain

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvR

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBU
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mW_proverLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open scoped ENNReal

/-! ## 1. The profile's shape from acceptance -/

/-- **J's acceptance gives the profile's shape** (`run_accJ`: J's chain is the slot trace, of length `aM > 0`, and
`M`'s; on an output not of the shape it would be empty). -/
theorem goodOJ_acc {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccW key domain J k pr.hdrLen G out bga rs acc) (hcs : CoreCanon out.2 ∧ CoreShape J.P.geom out.2)
    (hsq : Link.sqN out.1.1 = pr.hdrSq) : GoodOJ pr L out := by
  obtain ⟨tM, tA, Rc⟩ := run_accJ pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL G out bga rs acc hw hcs hsq
  by_contra hg
  have h0 : chJ pr L key domain hs hL G out = [] := by
    unfold chJ headsJ
    rw [ite_eq_right hg]
    rfl
  have h1 := congrArg List.length Rc.chain
  rw [h0, List.length_append, Rc.len] at h1
  have : pr.hdrLen + 8 < pr.aM := by unfold JMProf.aM; omega
  simp only [List.length_nil] at h1
  omega

/-! ## 2. The layered define windows' event and the covers -/

section Def

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **A union window's bad event at a block prover**: the profile's shape, the slots' squeeze count, no rekey-shaped
item of J's run through `M`, and SOME layer `i < n` of the define schedules `DS` winning against its draws. -/
def EvDefF (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (n : ℕ) (DS : ℕ → DefSched K L J.P)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  GoodOJ pr L (A.run G) ∧ Link.fullSq J.P 0 (A.run G).2.slots = Link.shapeSq J.P 0 J.P.geom.slots
    ∧ (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (A.run G))), ¬ rekeyShaped R t)
    ∧ ∃ i < n, DefWinR (jRootHdr J.srcA J.srcH) U key domain J.P pr.hdrLen (DS i).ks (DS i).Gd (DS i).Φ
      (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) G ((A.run G).1.1, (A.run G).2)

/-- **The layered cover at one accepting outcome**: a goal failing although `n` layered schedules cover it
(`cover_layersJ`) gives the union window's bad event. -/
theorem defCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : J.P.maskVerify = maskField pr.tag pr.S) (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (R : List UInt8 → Bool) (n : ℕ) (DS : ℕ → DefSched K L J.P) (Goal : Prop) (A : OC (QB L) Dig JOut)
    (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2) (hsq : Link.sqN (A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (A.run G)) → R l = false)
    (hv : ∀ i, i < n → (∀ j, j < i → SchedGd (DS j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DS i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgd : (∀ i, i < n → SchedGd (DS i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) → Goal)
    (hng : ¬ Goal) :
    EvDefF U pr key domain hs hL R n DS A G := by
  obtain ⟨i, hi, hwi⟩ := cover_layersJ U key domain J.P J.srcA J.srcH pr.hdrLen n DS _ _ G (A.run G) bga rs acc Goal
    (slotsAccJ_of_jAccW key domain J k pr.hdrLen G (A.run G) bga rs acc hw hcs) hv hgd hng
  rw [defWinJ_eqR] at hwi
  exact ⟨goodOJ_acc pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL G (A.run G) bga rs acc hw hcs hsq,
    (Link.slots_shape J.P ((A.run G).1.1, (A.run G).2) hcs.2 hgt).2, noRekey R 0 _ hlab, i, hi, hwi⟩

/-- **Two layer families as one** (e.g. the relation layers and the helper layers in one window). -/
theorem evDefF_app (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (n1 n2 : ℕ) (D1 D2 : ℕ → DefSched K L J.P)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig)
    (h : EvDefF U pr key domain hs hL R n1 D1 A G ∨ EvDefF U pr key domain hs hL R n2 D2 A G) :
    EvDefF U pr key domain hs hL R (n1 + n2) (fun i => if i < n1 then D1 i else D2 (i - n1)) A G := by
  rcases h with ⟨hg, hsh, hnr, i, hi, hwi⟩ | ⟨hg, hsh, hnr, i, hi, hwi⟩
  · refine ⟨hg, hsh, hnr, i, by omega, ?_⟩
    simp only [ite_eq_left hi]
    exact hwi
  · refine ⟨hg, hsh, hnr, n1 + i, by omega, ?_⟩
    have hn : ¬ n1 + i < n1 := by omega
    simp only [ite_eq_right hn, Nat.add_sub_cancel_left]
    exact hwi

variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`Rel`'S COVER**: J6's `evRel` at a block instance `bi` gives the union window's event over the `nR` relation
layers `DR` (W16R2's per-outcome facts `hvR`, `hgdR` at `G`). At the run use `bi := jcAtH (bi k) fH G` and
`pr := jcPrH pr fH G` (the event reads `J.P`, `srcA`, `srcH` only). -/
theorem relCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (pr : JMProf bi.jp)
    (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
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
    (hev : evRel U key domain hs hL k bi G) :
    EvDefF U pr key domain hs hL R nR DR bi.A G := by
  obtain ⟨bga, rs, acc, hw, ho, hcl, hng⟩ := hev
  have hT : AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc := ⟨hw, ho, hcl⟩
  have hcs := hdec hw.1
  have hq := hsq hw.1
  rw [← hpr] at hw
  exact defCover U pr key domain hs hL k hL20 hL64 hPm hgt hgeomL R nR DR _ bi.A G bga rs acc hw hcs hq hlab
    (hvR bga rs acc hT) (hgdR bga rs acc hT) hng

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **`IO`'S COVER**: J6's `evIO` at `Xb` (J's planes read from the block's cuts, `hXs` at `G`) gives the union
window's event over the ONE IO schedule (`jio_bound`'s proof: the start claims tie the planes). -/
theorem ioCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (pr : JMProf bi.jp)
    (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S) (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (m : ℕ) (h21 : m ≤ bi.jp.P.draws 21) (h22 : m ≤ bi.jp.P.draws 22)
    (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin m → Bool) → K)
    (π : K → GF) (ix : Ct × Cw → ℕ) (pos : Ct × Cw → (Fin m → Bool)) (Xc : Cuts3 L → RootsO → ℕ → K)
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = π (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = π (aOut cu rt (pos c)))
    (hB : ∀ cu rt c, bIn cu rt (pos c) = Xc cu rt (k * width + ix c)
      ∧ bOut cu rt (pos c) = Xc cu rt ((k + 1) * width + ix c))
    (hvIO : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs)
    (Xb : ℕ → K) (hXs : Xc (bcu key domain hs hL bi G) (brt bi G) = Xb)
    (hev : evIO U key domain hs hL π ix k bi Xb G) :
    EvDefF U pr key domain hs hL R 1 (fun _ => ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut) bi.A G := by
  subst hXs
  obtain ⟨bga, rs, acc, hw, ho, hcl, hng⟩ := hev
  have hT : AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc := ⟨hw, ho, hcl⟩
  have hcs := hdec hw.1
  have hq := hsq hw.1
  rw [← hpr] at hw
  refine defCover U pr key domain hs hL k hL20 hL64 hPm hgt hgeomL R 1
    (fun _ => ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut)
    (BIO key domain hs hL π ix k bi (Xc (bcu key domain hs hL bi G) (brt bi G)) G) bi.A G bga rs acc hw hcs hq hlab
    (fun _ _ _ => hvIO bga rs acc hT) (fun hall => ?_) hng
  have hg := hall 0 Nat.one_pos
  have g21 := (hg 21 (by simp [ioDefSchedJ])).1 rfl
  have g22 := (hg 22 (by simp [ioDefSchedJ])).2 rfl
  intro c
  rw [(hA _ _ c).1, (hA _ _ c).2, g21, g22, (hB _ _ c).1, (hB _ _ c).2]
  exact ⟨rfl, rfl⟩

variable [DecidableEq K] {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]

/-- **LogUp's window event at a block prover**: the shape, the slots' squeeze count, no rekey-shaped item, and a win
against LogUp on J's header (`LkWinR`). -/
def EvLkF (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K)
    (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K) (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  GoodOJ pr L (A.run G) ∧ Link.fullSq J.P 0 (A.run G).2.slots = Link.shapeSq J.P 0 J.P.geom.slots
    ∧ (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (A.run G))), ¬ rekeyShaped R t)
    ∧ LkWinR (jRootHdr J.srcA J.srcH) U key domain J.P pr.hdrLen Alk T mlk (cutsOf key domain hs hL A G).1 G
      ((A.run G).1.1, (A.run G).2)

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] in
/-- **`Lk`'S COVER**: J6's `evLk` gives the union window's event over the `nH` helper layers `DH` (their start claims
`HGd` fail) OR LogUp's window event (`HGd` holds; `hsplit_twoJ`'s case split at `G`, with `hbr`, `hhr`). -/
theorem lkCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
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
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (nH : ℕ) (DH : ℕ → DefSched K L bi.jp.P)
    (hvH : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ∀ i, i < nH → (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdH : ∀ bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga)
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
    (hev : evLk U key domain hs hL fams k bi G) :
    EvDefF U pr key domain hs hL R nH DH bi.A G ∨ EvLkF U pr key domain hs hL R Alk T mlk bi.A G := by
  obtain ⟨bga, rs, acc, hw, ho, hcl, hnl⟩ := hev
  have hT : AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc := ⟨hw, ho, hcl⟩
  have hcs := hdec hw.1
  have hq := hsq hw.1
  rw [← hpr] at hw
  by_cases hh : HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
  · right
    have hlj : LkWinJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH pr.hdrLen Alk T mlk (cutsOf key domain hs hL bi.A G).1
        G (bi.A.run G) :=
      ⟨bga, rs, acc, slotsAccJ_of_jAccW key domain bi.jp k pr.hdrLen G (bi.A.run G) bga rs acc hw hcs,
        hbr bga rs acc hT hnl, hhr bga rs acc hT hh⟩
    rw [lkWinJ_eqR] at hlj
    exact ⟨goodOJ_acc pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL G (bi.A.run G) bga rs acc hw hcs hq,
      (Link.slots_shape bi.jp.P ((bi.A.run G).1.1, (bi.A.run G).2) hcs.2 hgt).2, noRekey R 0 _ hlab, hlj⟩
  · left
    exact defCover U pr key domain hs hL k hL20 hL64 hPm hgt hgeomL R nH DH _ bi.A G bga rs acc hw hcs hq hlab
      (hvH bga rs acc hT) (hgdH bga rs acc hT) hh

end Def

/-! ## 3. The plug-ins: the events on the forest -/

section Plug

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **`hEv` at a union window of define layers**: `EvDefF` at the block prover `Ap.bind (ret ∘ f)` is the forest
union window's event on the run log of `runF` (`WinSq.defJ_event` for the winning layer, then `WinBU.bUPlug_ev`).
The window: schedules `sqAt U ((DS i).ks.map (defSqR (jRootHdr ..) …))` at the block prover, start
`hdrLen + posH + 1`. -/
theorem defFPlug_ev (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → JOut} {w : W} {n : ℕ} {DS : ℕ → DefSched K L J.P} {sk : ℕ → List CSk} {εmax : ℝ≥0∞}
    (hoff : off key = o)
    (hWr : ∀ k, k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBUWin R Ks pr st key hk domain hL off o Wf n
      (fun i => sqAt U ((DS i).ks.map (defSqR (jRootHdr J.srcA J.srcH) J.P pr.hdrLen
        (absOfC (chainEncB key domain hs L hL)) (DS i).Φ (DS i).dg)) (Ap.bind (fun a => OC.ret (f a))))
      sk εmax (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) Wd f w)
    (hks : ∀ i < n, ∀ j ∈ (DS i).ks, j < J.P.geom.slots.length) (hdr1 : ∀ i < n, ∀ j ∈ (DS i).ks, 0 < J.P.draws j)
    (hΦ : ∀ i < n, ∀ cu rt j h, j ∈ (DS i).ks → (∀ x, (DS i).Φ cu rt j h x = 0) → (DS i).Gd cu rt j h)
    (hgeom : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hev : EvDefF U pr key domain hs hL R n DS (Ap.bind (fun a => OC.ret (f a))) G) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  obtain ⟨hgood, hsh, hnr, i, hi, hwi⟩ := hev
  have hr : (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G) := by
    rw [OC.run_bind]
    rfl
  have hP := mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hE := (defJ_event U pr key domain hs hL hL64 hL81 (DS i).ks (hks i hi) (hdr1 i hi) (DS i).Gd (DS i).Φ
    (DS i).dg (fun cu rt j h hj => hΦ i hi cu rt j h hj) hgeom hgt _ G _ hP hgood hwi).2
  rw [hr] at hgood hsh hnr hE
  exact bUPlug_ev hL64 hoff hWr
    (fun i' _ => sqW_win U _ _ _ (defJ_win pr _ (DS i').ks (DS i').Φ (DS i').dg))
    (by rw [(jRootHdr_pos J.srcA J.srcH).2.2.1]; omega) hw Ap chs G i hi hgood hsh hnr hE

variable [DecidableEq K] {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]

/-- **`hEv` at LogUp's window**: `EvLkF` at the block prover `Ap.bind (ret ∘ f)` is the forest window's event
(`WinSq.lkJ_event`, then `WinBF.bPlug_ev`). The window: schedule `sqAt U [lkSqR (jRootHdr ..) …]` at the block
prover, start `hdrLen + posA + 1`. -/
theorem lkFPlug_ev (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → JOut} {w : W} {sk : List CSk} {εmax : ℝ≥0∞}
    (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K) (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K)
    (hoff : off key = o)
    (hWr : ∀ k, k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWin R Ks pr st key hk domain hL off o Wf
      (sqAt U [lkSqR (jRootHdr J.srcA J.srcH) pr.hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk]
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax (pr.hdrLen + (jRootHdr J.srcA J.srcH).posA + 1) Wd f w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hev : EvLkF U pr key domain hs hL R Alk T mlk (Ap.bind (fun a => OC.ret (f a))) G) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  obtain ⟨hgood, hsh, hnr, hlw⟩ := hev
  have hr : (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G) := by
    rw [OC.run_bind]
    rfl
  have hP := mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hE := (lkJ_event U pr key domain hs hL hL64 hL81 Alk T mlk _ G _ hP hgood hlw).2
  rw [hr] at hgood hsh hnr hE
  exact bPlug_ev hL64 hoff hWr (sqW_win U _ _ _ (lkJ_win pr _ Alk T mlk))
    (by rw [(jRootHdr_pos J.srcA J.srcH).1]; omega) hw Ap chs G hgood hsh hnr hE

end Plug

/-! ## Non-vacuity -/

section NonVac

/-- **The joined family's index**: index `1` of `[d₁] ++ [d₂]` (as `evDefF_app` joins them) is the second family's
layer `0`. -/
theorem cvr_idx : (fun i : ℕ => if i < 1 then (7 : ℕ) else (9 : ℕ)) 1 = 9 ∧ 1 < 1 + 1 := ⟨rfl, by decide⟩

/-- **Failure fixture**: no layer index lies below `0`, so a union window needs `0 < n` for its event. -/
theorem cvr_fail : ¬ ∃ i : ℕ, i < 0 := fun ⟨_, h⟩ => Nat.not_lt_zero _ h

/-- The component's non-vacuity (gate convention): one layer index below `1` exists, the joined family's index `1` is
the second family's layer, and no index lies below `0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := 0 < n
  honestAccepts n := (∃ i, i < n) ∧ (fun i : ℕ => if i < 1 then (7 : ℕ) else (9 : ℕ)) 1 = 9 ∧ ¬ ∃ i : ℕ, i < 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), Nat.one_pos, ⟨0, Nat.one_pos⟩, cvr_idx.1, cvr_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvR
