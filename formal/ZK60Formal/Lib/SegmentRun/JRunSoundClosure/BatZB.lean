/-
Profile J v2 (D109), lane J7 instance, ruling J7-24 option (a), part 1: **the bind window's reading over ANY
whole-step parse `Z` of the run through `M`** (the base twins of the segment-1 bind facts).

FINDING J7-24 (`WinSWf.h1ok_false`): the bind window's premise `h1ok`, `StpOK (fun c => Wf (c + off key)) 0
(vSJ pr o ++ Y)`, is false at the shared run rule for every block `k ≥ 1`, because `vSJ` steps the cumulative header
one squeeze at a time while the rule reads block `0`'s `M` run whole. Every fact the bind window needs reads `vSJ`
only through its OPERATIONS, so here the step list is any `Z` with `stpsOps Z = stpsOps (vSJ pr o)` (at J: the header
parse `CBHdrJ.zhJ` followed by the block's own steps, `CBHdrJ.whole_ok`):

* **`rdJ_forest_takeZ`** (twin of `FirstCtHp.rdJ_forest_take`): the block run's reading is a prefix of the bind
  window's forest reading's first `a₁` entries;
* **`bindPre_forestZ`**, **`tRem_bind_forestZ`** (twins of `FirstCtBat.bindPre_forest`, `BatTwA.tRem_bind_forest`):
  the reading's first `i0J + wT` entries are the keyed block+bind trace, whole steps at `i0J`;
* **`hcx_forestZ`**, **`roots_forestZ`**, **`hx_forestGZ`** (twins of `BatTwA.hcx_forest`, `BatTwA.roots_forest`,
  `BatW2G.hx_forestG`): the child statement, the roots and the accumulator on the bind window's reading;
* **`BindHdZ`** (twin of `FirstCtAsm.BindHd`, the step list `Z` existential), **`bindHdZ_of`**: the v1 / block-0
  `BindHd` IS a `BindHdZ` at `Z := vSJ pr o` (the v1 instance still holds).

All conclusions are those of the v1 lemmas, word for word; only the head list's parse changes. Named premises (none
carrying a conclusion): `hZ` (same operations), `hok` (the parse at `Z`), and v1's own.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`), AT BLOCK `1`: at the shared rule `WinSWf.WfS 5 0 0 2 3 []` and a
header of J's shape with one earlier block (`fxP0`, `fxB`), the header parse `Z := CBHdrJ.zhJ fxP0 [fxB] 1 d`
PARSES (`fxZ_ok`) and has the header's operations (`fxZ_ops`), while the same operations as unit steps (what `vSJ`
uses) do NOT parse (`fxU_bad`, the failure control). No probability bound; the constant does not move.

**Leaf-rule independent (ruling (a) on the first-rung S-instance finding).** Nothing here mentions a leaf rule, a
mask check, a first-rung verifier or a column extractor: the statements read only the run rule, the forest and
`vSJ`'s operations, so they apply unchanged at S's objects.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSWf
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.B6b.TowerExec (Role Shp FirstBlock NIt NItB nestEncB drawFields)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (bdTh)
open ZK60.Lib.SegmentRun.JTowerSound.BindRdJ (cRd_sqOnly childX_of chal_bdTh)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtHp (cChain_forest)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatW2G (clJC_runC jAccC_of_WG)

/-- **`Z`'s operations are `vSJ`'s, followed by any steps.** -/
theorem opsZ_app {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (o : JOut) (Z Y : List Link.Stp)
    (hZ : Link.stpsOps Z = Link.stpsOps (vSJ pr o)) : Link.stpsOps (Z ++ Y) = Link.stpsOps (vSJ pr o ++ Y) := by
  rw [Link.stpsOps_append, Link.stpsOps_append, hZ]

/-! ## 1. The block run's reading on the forest, at any parse -/

section Forest

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (key : Option Dig) (domain : List UInt8)
  (hL : (startMsg domain).length ≤ L) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **`FirstCtHp.rdJ_forest_take` at any whole-step parse `Z` of the run through `M`.** -/
theorem rdJ_forest_takeZ (hs : decodeLink (startMsg domain) = none) (c : ι)
    (hc : st c = (key, ⟨startMsg domain, hL⟩)) (G : QB L → Dig) (o : JOut)
    (Z Y : List Link.Stp) (r : List (NItB R L)) (hF : List (ItF R Ks L))
    (hFv : hF.map Subtype.val = nHeads R L key 0 (Z ++ Y) ++ r)
    (hZ : Link.stpsOps Z = Link.stpsOps (vSJ pr o))
    (hok : Link.StpOK (fun c => W (c + off key)) 0 (Z ++ Y))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr o ++ Y)), NIt.Fits R L (.std key it)) (a₁ : ℕ)
    (ha : (Link.stpsOps (vSJ pr o)).length ≤ a₁) :
    rdJ pr key domain off G o <+: ((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
      (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map (toTE (toTFK R Ks L off))).take a₁ := by
  rw [cChain_forest R Ks L off st hinj hst key domain hL W hW hW64 hs c hc G hF, hFv]
  have hzy := opsZ_app pr o Z Y hZ
  have hfit' : ∀ it ∈ opItems 0 (Link.stpsOps (Z ++ Y)), NIt.Fits R L (.std key it) := by
    rw [hzy]; exact hfit
  have hb := (blockRun_nest R L off key domain hs hL G W hW hW64 _ hok hfit').2
  rw [hzy] at hb
  have h1 : rdJ pr key domain off G o <+: cChain (nestEncB R key domain hs L hL) (toTK R L off)
      (stepsK R L off W hW hW64) G (nHeads R L key 0 (Z ++ Y)) := by
    rw [hb]
    exact rdJ_prefix pr key domain off G o Y
  refine prefix_take_of_le _ _ a₁ (h1.trans (ZK60.ProtocolClassify.cChain_prefix _ _ _ G _ r)) ?_
  rw [rdJ, List.length_map, opTrace_length]
  exact ha

end Forest

/-! ## 2. The bind window's forest reading, at any parse -/

section Bind

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig)
variable {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp) (P : JSegP) (o : JHd)

include hs in
/-- **`FirstCtBat.bindPre_forest` at any parse `Z`**: the reading's first `i0J + wT` entries are the keyed block+bind
trace. -/
theorem bindPre_forestZ (c : ι) (hc : st c = (P.key, ⟨startMsg domain, hL⟩))
    (hF : List (ItF R Ks L)) (rB : List (NItB R L)) (Z : List Link.Stp)
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (Z ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (hZ : Link.stpsOps Z = Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo))
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    ((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
        (toTE (toTFK R Ks L off))).take (i0J pr o + P.wT)
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
          (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))).map (keyE P.key off) := by
  have hzy := opsZ_app pr o.jo Z (bindAb o ++ [.sq P.wT]) hZ
  have hfit' : ∀ it ∈ opItems 0 (Link.stpsOps (Z ++ (bindAb o ++ [.sq P.wT]))), NIt.Fits R L (.std P.key it) := by
    rw [hzy]; exact h1fit
  have hblen : ((nHeads R L P.key 0 (Z ++ (bindAb o ++ [.sq P.wT]))).flatMap
      (stepsK R L off W hW hW64).items).length = i0J pr o + P.wT := by
    rw [len_nHeads R L off W hW hW64 _ 0 _ h1ok hfit', hzy, len_ops_bind]
  obtain ⟨-, hb2⟩ := runSteps_nest R L off W hW hW64 P.key domain hs hL G
    (Z ++ (bindAb o ++ [.sq P.wT])) (Tr.newKeyed (liftH G) domain P.key) P.key 0 [] rfl rfl
    h1ok hfit' (newKeyed_nest R L P.key domain hs hL G)
  rw [List.length_nil, List.drop_zero, hzy] at hb2
  rw [cChain_forest R Ks L off st hinj hst P.key domain hL W hW hW64 hs c hc G hF, hFv]
  unfold cChain
  rw [← List.map_take, chainTake_pre (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G _ rB _
    (le_of_eq hblen.symm), List.take_of_length_le (by rw [ChainEnc.chainFrom_length, List.length_nil, Nat.zero_add,
      hblen])]
  exact hb2

include hs in
/-- **`BatTwA.tRem_bind_forest` at any parse `Z`**: the bind window's forest reading is whole steps at `i0J`. -/
theorem tRem_bind_forestZ (c : ι) (hc : st c = (P.key, ⟨startMsg domain, hL⟩)) (hF : List (ItF R Ks L))
    (rB : List (NItB R L)) (Z : List Link.Stp)
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (Z ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (hZ : Link.stpsOps Z = Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo))
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    tRem W (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
      (toTE (toTFK R Ks L off))).take (i0J pr o)) = some 0 := by
  have hpre := bindPre_forestZ R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o c hc hF rB Z hFv hZ h1ok h1fit
  rw [ops_bind_split, Block.opTrace_append, List.map_append] at hpre
  have hA : ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))).map (keyE P.key off)).length = i0J pr o := by
    rw [List.length_map, Block.opTrace_length, len_ops_bind1]
  have eA : Z ++ (bindAb o ++ [.sq P.wT]) = (Z ++ bindAb o) ++ [.sq P.wT] := (List.append_assoc _ _ _).symm
  have h1ok' := h1ok
  rw [eA] at h1ok'
  rw [show ((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
      (toTE (toTFK R Ks L off))).take (i0J pr o)
      = (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
        (toTE (toTFK R Ks L off))).take (i0J pr o + P.wT)).take (i0J pr o) by
      rw [List.take_take, Nat.min_eq_left (by omega)], hpre, List.take_left' hA]
  have h := ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed (liftH G) W P.key off [] (Tr.newKeyed (liftH G) domain P.key)
    (Z ++ bindAb o) rfl (stpOK_left _ 0 _ _ h1ok')
  rw [opsZ_app pr o.jo Z (bindAb o) hZ] at h
  rwa [List.nil_append] at h

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (mw e kr B : ℕ)
  (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ) (a₂ : ℕ)

include hs in
/-- **`BatTwA.hcx_forest` at any parse `Z`**: the child statement on the bind window's forest reading. -/
theorem hcx_forestZ (c : ι) (hc : st c = (P.key, ⟨startMsg domain, hL⟩)) (hF : List (ItF R Ks L))
    (rB : List (NItB R L)) (Z : List Link.Stp)
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (Z ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (hZ : Link.stpsOps Z = Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo))
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (datB : List (QB L × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ P.G.a.codeLog)) (Fin (P.G.a.width + P.G.a.pads)) (Fin P.wT) kr)
    (uB : List (QB L × Dig) → SxJ → Fin (2 ^ P.G.a.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)
    (ws : List Fp2) (tb : Tr)
    (hws : drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb)) :
    (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) a₂ kk xOf datB uB gYP).childX
        ((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
          (toTE (toTFK R Ks L off)))
      = some (xOf (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map (toTE (toTFK R Ks L off))).take (i0J pr o)),
          bdTh U P.wT ws) := by
  set τB := (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
    (toTE (toTFK R Ks L off)) with hτB
  set T1 := runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
    (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) with hT1
  set ds := (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map Prod.snd with hds
  have eA : Z ++ (bindAb o ++ [.sq P.wT]) = (Z ++ bindAb o) ++ [.sq P.wT] := (List.append_assoc _ _ _).symm
  have h1ok' := h1ok
  rw [eA] at h1ok'
  obtain ⟨hWw, hw0, -⟩ := stpOK_right _ 0 _ _ h1ok'
  have hsq : Link.stpsSq (Z ++ bindAb o) = Link.stpsSq (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o) := by
    rw [← Link.sqN_stpsOps, ← Link.sqN_stpsOps, opsZ_app pr o.jo Z (bindAb o) hZ]
  have hc1 : T1.counter = 0 + UInt64.ofNat (Link.stpsSq (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) := by
    rw [hT1, runOps_counter]
    exact Link.opsCtr_stpsOps 0 _
  have hWT : W (T1.counter + off P.key) = P.wT := by
    rw [hc1, ← hsq]
    exact hWw
  have hpre := bindPre_forestZ R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o c hc hF rB Z hFv hZ h1ok h1fit
  rw [ops_bind_split, Block.opTrace_append, List.map_append] at hpre
  have hA : ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))).map (keyE P.key off)).length = i0J pr o := by
    rw [List.length_map, Block.opTrace_length, len_ops_bind1]
  have hdrop : τB.drop (i0J pr o)
      = (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map (keyE P.key off) ++ τB.drop (i0J pr o + P.wT) := by
    conv_lhs => rw [← List.take_append_drop (i0J pr o + P.wT) τB, hpre, List.append_assoc, List.drop_left' hA]
  have ht1 := tRem_bind_forestZ R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o c hc hF rB Z hFv hZ h1ok h1fit
  have hcrd : cRd (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) a₂ kk xOf datB uB gYP).R₁ W
      (τB.drop (i0J pr o)) = some ([([], ds)], none, []) := by
    rw [hdrop]
    exact cRd_sqOnly (liftH G) _ W P.key off T1 P.wT _ rfl rfl rfl hw0 hWT
  have hcx := childX_of (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) a₂ kk xOf datB uB gYP) τB ds ht1 hcrd
  refine hcx.trans ?_
  have hd := drawFields_trace (liftH G) P.wT T1 P.zB
  rw [hws, Option.map_some] at hd
  have hlen : ds.length = P.wT := by
    rw [hds, List.length_map, Block.opTrace_length, List.length_replicate]
  show some (xOf (τB.take (i0J pr o)),
      chalRows gP (Equiv.ofBijective _ hbij) (Equiv.refl (Fin P.wT)) (vecOf dg0 P.wT (ds.map halves))) = _
  rw [chal_bdTh U hbij P.zB P.wT ds ws hlen hd.symm]

include hs in
/-- **`BatTwA.roots_forest` at any parse `Z`**: the positional reader returns the block output's roots. -/
theorem roots_forestZ (hdrLen : ℕ) (hlen : o.jo.1.1.length = hdrLen) (c : ι)
    (hc : st c = (P.key, ⟨startMsg domain, hL⟩)) (hF : List (ItF R Ks L)) (rB : List (NItB R L)) (Z : List Link.Stp)
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (Z ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (hZ : Link.stpsOps Z = Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo))
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) (cl : List (TItem × Dig) → Acc) :
    aRJ (xOfJP P.key labA labH hdrLen (hdrLen + 10) cl
        (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
          (toTE (toTFK R Ks L off))).take (i0J pr o))) = some o.jo.2.aRoot
      ∧ hRJ (xOfJP P.key labA labH hdrLen (hdrLen + 10) cl
        (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
          (toTE (toTFK R Ks L off))).take (i0J pr o))) = some o.jo.2.hRoot := by
  have hp := rdJ_forest_takeZ R Ks L off st hinj hst P.key domain hL W hW hW64 pr hs c hc G o.jo Z
    (bindAb o ++ [.sq P.wT]) rB hF hFv hZ h1ok h1fit (i0J pr o) (by unfold i0J; omega)
  have ha := posRoot_A pr P.key domain off G o.jo _ hp
  have hh := posRoot_H pr P.key domain off G o.jo _ hp
  rw [hlen] at ha hh
  exact ⟨ha, hh⟩

include hs in
/-- **`BatW2G.hx_forestG` at any parse `Z`**: the positional reader's accumulator is a generic acceptance's. -/
theorem hx_forestGZ (LC : (HIn → Dig) → LaterCh) (k hdrLen : ℕ) (f : SrcC → FirstBlock FP)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (hWa : JAccWG LC P.key domain { Jp with first := f } k hdrLen G o.jo bga rs acc)
    (labA' labH' : List UInt8) (c : ι) (hc : st c = (P.key, ⟨startMsg domain, hL⟩)) (hF : List (ItF R Ks L))
    (rB : List (NItB R L)) (Z : List Link.Stp)
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (Z ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (hZ : Link.stpsOps Z = Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo))
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    (xOfJP P.key labA' labH' hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)
      (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
        (toTE (toTFK R Ks L off))).take (i0J pr o))).2.2 = acc := by
  have hp := rdJ_forest_takeZ R Ks L off st hinj hst P.key domain hL W hW hW64 pr hs c hc G o.jo Z
    (bindAb o ++ [.sq P.wT]) rB hF hFv hZ h1ok h1fit (i0J pr o) (by unfold i0J; omega)
  exact clJC_runC pr P.key domain off hdrLen _ G o.jo bga rs acc
    (jAccC_of_WG LC P.key domain Jp f k hdrLen G o.jo bga rs acc hWa) hp

end Bind

/-! ## 3. `BindHd` at any parse -/

section Hd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} {ι : Type}
  (Wf : UInt64 → ℕ) (a₁ : ℕ) (key : Option Dig) (off : Option Dig → UInt64)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (bi : BlkInst4 K L SrcC FP S Lay) (pr : JMProf bi.jp)
variable {W α : Type}

/-- **The bind window's heads at one oracle are the heads of a whole-step parse `Z` of the block run through `M`,
followed by any steps `Y` and any heads `r`** (the twin of `FirstCtAsm.BindHd`: `Z` in place of `vSJ`, with the same
operations). -/
def BindHdZ (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (wB : W) (Ar : OC (QB L) Dig α) (G : QB L → Dig) : Prop :=
  ∃ (Z Y : List Link.Stp) (r : List (NItB R L)),
    (Wd.heads wB (Ar.run G)).map Subtype.val = nHeads R L key 0 (Z ++ Y) ++ r
    ∧ Link.stpsOps Z = Link.stpsOps (vSJ pr (bi.A.run G))
    ∧ Link.StpOK (fun c => Wf (c + off key)) 0 (Z ++ Y)
    ∧ (∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr (bi.A.run G) ++ Y)), NIt.Fits R L (.std key it))
    ∧ (Link.stpsOps (vSJ pr (bi.A.run G))).length ≤ a₁

/-- **The v1 / block-`0` instance**: `BindHd` is `BindHdZ` at `Z := vSJ pr o`. -/
theorem bindHdZ_of (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (wB : W) (Ar : OC (QB L) Dig α) (G : QB L → Dig)
    (h : ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm.BindHd R Ks Wf a₁ key off bi pr Wd wB Ar G) :
    BindHdZ R Ks Wf a₁ key off bi pr Wd wB Ar G := by
  obtain ⟨Y, r, h1, h2, h3, h4⟩ := h
  exact ⟨_, Y, r, h1, rfl, h2, h3, h4⟩

end Hd

/-! ## Non-vacuity at block `1` -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (BSh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (zhJ hdrJ BsJ zhJ_ok zhJ_parse zhJ_ops hdrJ_sq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS tlWS stpOK_units WfS_M0)

/-- The run's part before block `0`: five squeezes (`cIn = 5`). -/
def fxP0 : List Op := List.replicate 5 Op.squeeze

/-- One earlier block of J's shape: `822` single squeezes, `M` on an empty opening, the bind's `156` draws. -/
def fxB : BSh := ⟨List.replicate 822 Op.squeeze, ⟨[], [], []⟩, [], 156, []⟩

theorem fxP0_sq : Link.sqN fxP0 = 5 := Link.sqN_replicate 5

theorem fxB_J : BsJ [fxB] := by
  intro b hb
  rw [List.mem_singleton.mp hb]
  exact ⟨Link.sqN_replicate 822, rfl, rfl, rfl⟩

/-- **Witness**: block `1`'s header parse `zhJ` PARSES under the shared rule. -/
theorem fxZ_ok (d : Dig) : Link.StpOK (fun c => WfS 5 0 0 2 3 [] (c + 0)) 0 (zhJ fxP0 [fxB] 1 d) :=
  zhJ_ok 5 fxP0 [fxB] 1 d (tlWS 0 0 2 3 []) fxP0_sq rfl (by norm_num) fxB_J (by norm_num)

/-- ... and has the header's operations. -/
theorem fxZ_ops (d : Dig) : Link.stpsOps (zhJ fxP0 [fxB] 1 d) = hdrJ fxP0 [fxB] 1 d := by
  rw [← zhJ_parse 5 fxP0 [fxB] 1 d (tlWS 0 0 2 3 []) fxP0_sq rfl (by norm_num) fxB_J (by norm_num)]
  exact zhJ_ops 5 fxP0 [fxB] 1 d (tlWS 0 0 2 3 [])

/-- **Failure control**: the same operations as unit steps (`vSJ`'s header form) do NOT parse under the rule. -/
theorem fxU_bad (d : Dig) :
    ¬ Link.StpOK (fun c => WfS 5 0 0 2 3 [] (c + 0)) 0 (Link.opsStps (hdrJ fxP0 [fxB] 1 d)) := by
  intro h
  have hsq : Link.sqN (hdrJ fxP0 [fxB] 1 d) = 5 + 1091 * 1 := hdrJ_sq 5 fxP0 [fxB] 1 d fxP0_sq rfl fxB_J
  have hu := stpOK_units _ 0 _ h (5 + 823) (by omega)
  rw [UInt64.zero_add, UInt64.add_zero, WfS_M0 5 0 0 2 3 [] (by norm_num)] at hu
  exact absurd hu (by norm_num)

/-- The component's non-vacuity (gate convention, module header): at block `1` the twin's parse premise holds
(`fxZ_ok`, `fxZ_ops`); failure control `fxU_bad`: v1's unit-step form fails. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ Link.StpOK (fun c => WfS 5 0 0 2 3 [] (c + 0)) 0 (Link.opsStps (hdrJ fxP0 [fxB] 1 zeroDig))
  honestAccepts _ := Link.StpOK (fun c => WfS 5 0 0 2 3 [] (c + 0)) 0 (zhJ fxP0 [fxB] 1 zeroDig)
    ∧ Link.stpsOps (zhJ fxP0 [fxB] 1 zeroDig) = hdrJ fxP0 [fxB] 1 zeroDig

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxU_bad zeroDig, fxZ_ok zeroDig, fxZ_ops zeroDig⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB
