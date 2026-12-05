/-
D102 step 7, lane J7 closure, session 10, item 1: **the relation and helper schedules of `BridgeH.End4.JcBlk4NH` at
J's installed block parameters, and their per-outcome facts on the diagonal `AccTJ4`** (`hgdR`, `hgdH`, `hhr`).

J's installed block parameters have W16R2's Shieldstral draw schedule and slot list (`JRunInst.jPk_draws`,
`jPk_slots`). At such parameters (`hdr`, `hsl`), this file gives, for the schedules the legacy `export_u1` assembly
uses (`nR := 4`, `DR := w16r2DR P spR`; `nH := 1`, `DH := w16r2DH P spH`; degrees `80`, draw weight `80·426`):
* `jcR4_hks`, `jcR4_hdg`, `jcR4_hdeg`, `jcR4_hΦ`, `jcR4_hND` (the fields `hksR`, `hdgR`, `hdegR`, `hΦR`, `hNDR` for ANY
  certified `spR` of degree `≤ 80`; `schedOf_facts`, `shield_defND_le_w16`) and `jcH4_hks`, …, `jcH4_hND` (the helper
  layer's, for ANY certified `spH` of degree `≤ 80`); instances `algSp_dg`, `helperU1_dg` supply the degree bounds;
* **`jcHgdR4H`** (`JcBlk4NH.hgdR` at `DR := w16r2DR P (algSp U sh dt hcard)` with `export_u1`'s algebra data
  `dt := dtU1 Pb Lay Bp P hdr xtE xc pwc` over the instance's own planes `bi.xtE`): `w16Rels_of_algGood` with
  `hspecU1` (holds for ANY planes and ANY `xc`, `pwc`) and the layout's `LayR`;
* **`jcHgdH4H`** (`JcBlk4NH.hgdH` at `HGd := HGdU1 …`, `DH := w16r2DH P (spHU1 …)`): `hgdU1_of`;
* **`jcHhr4H`** (`JcBlk4NH.hhr` at `Alk := AlkU1 … DofA`, `T := TU1`, `mlk := mlkU1 … DofA`, `HGd := HGdU1` over a
  committed-data family `D4` with `xc := xcU1 U P D4 …`): `hhr_u1`'s argument on J's acceptance. The bases `α`, `β` are
  canonical (slot 0's definition succeeds: `JcSlotsDef`, `defineS_ok`; slot 0 exists by the decoder's `CoreShape`), the
  LogUp sum claim is true (`OpenTrue`'s third part) and reads `D4`'s `H` matrix.

Premises added, each adversary-free and named (no outcome conclusion in them): `hdr`, `hsl`, `hdef`, `hlc`, `hls`
(J's installed parameters' facts: `jPk_draws`, `jPk_slots`, and `covParamsW16`'s `define`/`logCols`/`logupSumClaim`),
`hLay` (the layout's `LayR`: `shieldU1BlkAtD_spec`), `hcsH` (the instance's claim semantics reads LogUp's sum claim on
`D4`'s `H` matrix: an identity of the instance's definition, `AHJ4.jcHAH_coef` at the installed instance), `hDA`
(`HbrD4`'s: the lookup's entries read the `A` cut alone and agree with `D4`'s `A` planes; Neon ruling 04:21:00Z, option
(b); note: with `wAH (some a) (some h) = a ++ h`, an extracted `A` column SHORTER than `A`'s 36 packed rows lets rows
`|a| … 35` read `H`'s words, so (b) gives `hDA` only for full-length `A` columns: finding of session 10), `hdec` (the
decoder's, as `End4`'s own).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jcR4_ks_nonempty` (every relation layer has a slot: the schedules are
not empty) and the failure fixture `jcR4_not_ks24` (slot `23` is in no relation layer, so `jcR4_hks`'s bound `< 23` is
not vacuous), plus `jcShield_drawSum` (`426`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgH4
import ZK60Formal.BlockW16U1LookRel
import ZK60Formal.BlockInstW16Shield
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4

open ZK60.Sound
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Exec.Block.Join.W16 (aPl)
open ZK60.Exec.Block.Join.R13H (LayR)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 HGdU1 hgdU1_of)
open ZK60.Exec.Block.Join.W16U1.Look (AlkU1 TU1 mlkU1 hhr_core_u1 SgIxU1 PrIxU1 TbIxU1 sgTupU1 lkAtU1 lkTupU1
  expTupU1 actTupU1)
open ZK60.Exec.Slot.W16R2 (segLn)
open ZK60.Layout (W16Layout W16Pub W16Rels)
open ZK60.Circuit (gP GF)

/-! ## 1. The schedules' data facts at W16R2's Shieldstral parameters -/

section Sched

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- The Shieldstral draw schedule weighs `426` draws (`BlockInstW16Shield.shield_draws_sum_w16`). -/
theorem jcShield_drawSum : ∑ j ∈ Finset.range 23, ZK60.Exec.Block.W16R2.shieldDraws j = 426 :=
  shield_draws_sum_w16

theorem jcShield_len (P : BlockParams) (hsl : P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots) :
    P.geom.slots.length = 23 := by
  rw [hsl]
  rfl

/-- `JcBlk4NH.hksR` at `nR := 4`, `DR := w16r2DR P spR`. -/
theorem jcR4_hks (P : BlockParams) (hsl : P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots)
    (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k)) :
    ∀ i, i < 4 → ∀ j ∈ (w16r2DR P spR i).ks, j < P.geom.slots.length := fun i hi j hj => by
  rw [jcShield_len P hsl]
  exact (w16r2RelKs_facts i hi).2 j hj

/-- `JcBlk4NH.hdgR` at `ddR := 80`. -/
theorem jcR4_hdg (P : BlockParams) (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k)) :
    ∀ i, i < 4 → ∀ j ∈ (w16r2DR P spR i).ks, (w16r2DR P spR i).dg j ≤ 80 := fun _ _ _ _ => le_rfl

/-- `JcBlk4NH.hdegR` for certified polynomials of degree `≤ 80`. -/
theorem jcR4_hdeg (P : BlockParams) (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k))
    (hdg : ∀ i, i < 4 → ∀ cu rt k h, k ∈ w16r2RelKs i → (spR i cu rt k h).dg ≤ 80) :
    ∀ i, i < 4 → ∀ j ∈ (w16r2DR P spR i).ks, ∀ cu rt h,
      IndDegLE ((w16r2DR P spR i).dg j) ((w16r2DR P spR i).Φ cu rt j h) := fun i hi j hj cu rt h =>
  (schedOf_facts P (w16r2RelKs i) (spR i) (fun _ => 80) (hdg i hi)).1 j hj cu rt h

/-- `JcBlk4NH.hΦR` (the certificates). -/
theorem jcR4_hΦ (P : BlockParams) (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k)) :
    ∀ i, i < 4 → ∀ cu rt j h, j ∈ (w16r2DR P spR i).ks → (∀ x, (w16r2DR P spR i).Φ cu rt j h x = 0) →
      (w16r2DR P spR i).Gd cu rt j h := fun _ _ cu rt j h _ h0 => (spR _ cu rt j h).hΦ h0

/-- `JcBlk4NH.hNDR` at `NDdR := 80·426`. -/
theorem jcR4_hND (P : BlockParams) (hdr : P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k)) :
    ∀ i, i < 4 → defND P (w16r2DR P spR i).ks (w16r2DR P spR i).dg ≤ 80 * 426 := fun i hi =>
  shield_defND_le_w16 P hdr i hi _ 80 (fun _ _ => le_rfl)

/-- `JcBlk4NH.hksH` at `nH := 1`, `DH := w16r2DH P spH`. -/
theorem jcH4_hks (P : BlockParams) (hsl : P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots)
    (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k)) :
    ∀ i, i < 1 → ∀ j ∈ (w16r2DH P spH i).ks, j < P.geom.slots.length := fun _ _ j hj => by
  rw [jcShield_len P hsl]
  exact (w16r2RelKs_facts 0 (by norm_num)).2 j hj

/-- `JcBlk4NH.hdgH` at `ddH := 80`. -/
theorem jcH4_hdg (P : BlockParams) (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k)) :
    ∀ i, i < 1 → ∀ j ∈ (w16r2DH P spH i).ks, (w16r2DH P spH i).dg j ≤ 80 := fun _ _ _ _ => le_rfl

/-- `JcBlk4NH.hdegH` for certified polynomials of degree `≤ 80`. -/
theorem jcH4_hdeg (P : BlockParams) (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k))
    (hdg : ∀ cu rt k h, k ∈ w16r2RelKs 0 → (spH cu rt k h).dg ≤ 80) :
    ∀ i, i < 1 → ∀ j ∈ (w16r2DH P spH i).ks, ∀ cu rt h,
      IndDegLE ((w16r2DH P spH i).dg j) ((w16r2DH P spH i).Φ cu rt j h) := fun _ _ j hj cu rt h =>
  (schedOf_facts P (w16r2RelKs 0) spH (fun _ => 80) hdg).1 j hj cu rt h

/-- `JcBlk4NH.hΦH` (the certificates). -/
theorem jcH4_hΦ (P : BlockParams) (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k)) :
    ∀ i, i < 1 → ∀ cu rt j h, j ∈ (w16r2DH P spH i).ks → (∀ x, (w16r2DH P spH i).Φ cu rt j h x = 0) →
      (w16r2DH P spH i).Gd cu rt j h := fun _ _ cu rt j h _ h0 => (spH cu rt j h).hΦ h0

/-- `JcBlk4NH.hNDH` at `NDdH := 80·426`. -/
theorem jcH4_hND (P : BlockParams) (hdr : P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (P.draws k)) :
    ∀ i, i < 1 → defND P (w16r2DH P spH i).ks (w16r2DH P spH i).dg ≤ 80 * 426 := fun _ _ =>
  shield_defND_le_w16 P hdr 0 (by norm_num) _ 80 (fun _ _ => le_rfl)

end Sched

/-! ## 2. The per-outcome facts on the diagonal `AccTJ4` -/

section Outcome

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {SrcC FP : Type} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}

/-- **`JcBlk4NH.hgdR` at `export_u1`'s algebra over the instance's own planes**: the four relation layers' start claims
give `W16Rels` (`w16Rels_of_algGood`; `hspecU1` holds for any planes and any `xc`, `pwc`). -/
theorem jcHgdR4H (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (xc : (k : ℕ) → Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → ℕ → (Fin (tauU1 k) → Bool) → K)
    (pwc : (k : ℕ) → Cuts3 L → RootsO → Fin (mpadU1 k) → (Fin (tauU1 k) → Bool) → K)
    (hcard : 78 < Fintype.card K) (hLay : LayR (c := c0) Lay) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      (∀ i, i < 4 → SchedGd (w16r2DR bi.jp.P (algSp U (algShapeU1 bi.jp.P hdr)
          (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE xc pwc) hcard) i)
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) :=
  fun _ bga rs _ _ hall => w16Rels_of_algGood (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE xc pwc)
    bi.Pb Lay bi.Bp bi.xtE encU1 encHtU1 (hspecU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE xc pwc) hLay.tok hLay.hd _ _ bga
    (algGood_of_gd U _ _ hcard _ _ bga rs hall)

/-- **`JcBlk4NH.hgdH` at `export_u1`'s helper layer**: its start claims give `HGdU1` (`hgdU1_of`). -/
theorem jcHgdH4H (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (hcard : 78 < Fintype.card K) (sh : AlgShape bi.jp.P) (dt : AlgData K L sh)
    (D4 : Cuts3 L → RootsO → CmData K bi.jp.P) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      (∀ i, i < 1 → SchedGd (w16r2DH bi.jp.P (spHU1 U hcard bi.jp.P hdr sh dt D4 bi.Pb S.nG) i)
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      HGdU1 U bi.jp.P sh dt D4 bi.Pb S.nG (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga :=
  fun _ bga rs _ _ hall => hgdU1_of U hcard bi.jp.P hdr sh dt D4 bi.Pb S.nG _ _ bga rs (hall 0 (by norm_num))

/-- On J's acceptance with the decoder's shape, the bases `α` and `β` are canonical (slot 0's definition succeeds). -/
theorem jcBga_canon {SrcC' FP' : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC' FP') (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccW key domain J k hdrLen G out bga rs acc) (hsh : CoreShape J.P.geom out.2)
    (h0 : 0 < J.P.geom.slots.length) (prog : List SlotS) (pubs : PubTabs) (hdef : J.P.define = defineS prog pubs) :
    bga.2.2.Canon ∧ bga.1.Canon := by
  have hsd := jcSlotsDef_of key domain J k hdrLen G out bga rs acc hw
  obtain ⟨-, -, t4, -, -, -, hW, -, -, -, -⟩ := hw
  obtain ⟨hlen, -⟩ := jcLoop_fns (liftH G) J.P _ _ _ _ _ rs acc t4 hW
  have hr0 : 0 < rs.length := by
    rw [hlen, hsh.1]
    exact h0
  obtain ⟨df, hdf, -⟩ := hsd 0 rs[0] (List.getElem?_eq_getElem hr0)
  rw [hdef] at hdf
  have hc := (defineS_ok hdf).1
  exact ⟨hc.1, hc.2.1⟩

/-- **`JcBlk4NH.hhr` at `export_u1`** (diagonal): on J's accepting outcome at the oracle-indexed first rung whose
helper-layer start claims (`HGdU1` over `D4`) hold, the committed `H` planes are helpers satisfying `HelperRel` for
`AlkU1`, `TU1`, `mlkU1` read off `DofA` at the `A` cut. -/
theorem jcHhr4H (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (hsl : bi.jp.P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots)
    {cnA cnM ioIn ioOut : ℕ} (pubs : PubTabs)
    (hdef : bi.jp.P.define = defineS (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs)
    (hlc : bi.jp.P.logCols = 14) (hls : bi.jp.P.logupSumClaim = DefW16.logupSumW16 (cfgU1 cnA cnM))
    (D4 : Cuts3 L → RootsO → CmData K bi.jp.P) (DofA : List (QB L × Dig) → CmData K bi.jp.P)
    (hcsH : ∀ cu c4 jr rt, bi.csX4 cu c4 jr rt .h (DefW16.logupSumW16 c0)
      = Link.claimSem U ((D4 cu rt).rows .h) (rowLog bi.jp.P .h) ((D4 cu rt).Q .h) ((D4 cu rt).X .h)
        (DefW16.logupSumW16 c0))
    (hDA : ∀ G off log b, aPl U bi.jp.P (DofA (cutsOf key domain hs hL bi.A G).1) off log b
      = aPl U bi.jp.P (D4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) off log b)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      HGdU1 U bi.jp.P (algShapeU1 bi.jp.P hdr)
        (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)
          (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) D4 bi.Pb S.nG
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U)
          (AlkU1 U bi.jp.P bi.Pb Lay bi.Bp DofA (cutsOf key domain hs hL bi.A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (TU1 bi.Pb S.nG j))
        (mlkU1 U bi.jp.P DofA (cutsOf key domain hs hL bi.A G).1) (bga.2.2.toK U) Hh := by
  intro G bga rs acc hT hG
  obtain ⟨hα, hβ⟩ := jcBga_canon key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs acc hT.1
    (hdec G hT.1.1).2 (by show 0 < bi.jp.P.geom.slots.length; rw [jcShield_len _ hsl]; norm_num) _ pubs hdef
  obtain ⟨hHost, hLz, hTab, hHU⟩ := hG
  have hx : ∀ k', k' ∈ algHosts → ∀ κ (hκ : κ < segLn (ZK60.Exec.Slot.W16R2.draws shU1 k') .mu
      - segLn (ZK60.Exec.Slot.W16R2.draws shU1 k') .zeta), relCount k' ≤ κ →
      ∀ b : Fin (tauU1 k') → Bool,
        xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp k' (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga κ b
          = 0 := by
    intro k' hk κ hκ hr b
    have e := (hHost k' hk).1 ⟨κ, hκ⟩ b
    rwa [dtU1_cl_xc bi.Pb Lay bi.Bp bi.jp.P hdr _ _ _ k' _ _ bga ⟨κ, hκ⟩ b hr] at e
  have hD := fun κ (h1 : 6 ≤ κ) (h2 : κ < 16) (b : Fin 19 → Bool) =>
    hx 14 (by decide) κ (by show κ < 16; exact h2) (by show 6 ≤ κ; exact h1) b
  have hQ := fun κ (h1 : 1 ≤ κ) (h2 : κ < 4) (b : Fin 19 → Bool) =>
    hx 15 (by decide) κ (by show κ < 4; exact h2) (by show 1 ≤ κ; exact h1) b
  have hK := fun κ (h1 : 1 ≤ κ) (h2 : κ < 4) (b : Fin 17 → Bool) =>
    hx 16 (by decide) κ (by show κ < 4; exact h2) (by show 1 ≤ κ; exact h1) b
  have hS := fun κ (h1 : 4 ≤ κ) (h2 : κ < 9) (b : Fin 19 → Bool) =>
    hx 17 (by decide) κ (by show κ < 9; exact h2) (by show 4 ≤ κ; exact h1) b
  have hF := fun κ (h1 : 1 ≤ κ) (h2 : κ < 6) (b : Fin 21 → Bool) =>
    hx 18 (by decide) κ (by show κ < 6; exact h2) (by show 1 ≤ κ; exact h1) b
  -- LogUp's sum claim is true (`OpenTrue`) and reads `D4`'s `H` matrix (`hcsH`)
  have hcl0 : bi.csX4 (cutsOf key domain hs hL bi.A G) (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)
      (rootsOf (bi.A.run G).2) .h bi.jp.P.logupSumClaim = bi.jp.P.logupSumClaim.value.toK U := hT.2.1.2.2
  rw [hls, logupSumW16_cfgU1, hcsH] at hcl0
  have hcl := hcl0.trans (Fp2.toK_zero U)
  have hfun : aPl U bi.jp.P (DofA (cutsOf key domain hs hL bi.A G).1)
      = aPl U bi.jp.P (D4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) := by
    funext off log b
    exact hDA G off log b
  refine hhr_core_u1 U hU bi.jp.P (D4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
    (show bi.jp.P.logCols = 14 from hlc) bi.Pb Lay bi.Bp S.nG bga hα hβ hD hQ hK hS hF hLz.1 hTab.1 hcl hHU _
    (fun l => ?_) _ (fun j => ?_)
  · rcases l with ⟨s, b⟩ | ⟨d, j, b⟩ | ⟨d, j, b⟩
    · cases s <;> (simp only [AlkU1, sgTupU1, lkAtU1, lkTupU1, expTupU1, actTupU1]; rw [hfun])
    · simp only [AlkU1, lkAtU1, lkTupU1]
      rw [hfun]
    · simp only [AlkU1, lkAtU1, lkTupU1]
      rw [hfun]
  · simp only [mlkU1, ZK60.Exec.Block.Join.W16U1.Tab.multTabU1]
    rw [hfun]

end Outcome

/-! ## Non-vacuity -/

section NonVac

/-- Every relation layer has a slot (the schedules are not empty). -/
theorem jcR4_ks_nonempty : ∀ i, i < 4 → w16r2RelKs i ≠ [] := by decide

/-- Failure fixture: slot `23` is in no relation layer (`jcR4_hks`'s bound is not vacuous). -/
theorem jcR4_not_ks24 : ∀ i, i < 4 → (23 : ℕ) ∉ w16r2RelKs i := by decide

/-- The component's non-vacuity (gate convention): the relation layers are nonempty, the draw weight is `426`, and the
failure fixture (slot `23` in no layer). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ i, i < 4 → w16r2RelKs i ≠ []
  honestAccepts _ := ∑ j ∈ Finset.range 23, ZK60.Exec.Block.W16R2.shieldDraws j = 426
    ∧ ∀ i, i < 4 → (23 : ℕ) ∉ w16r2RelKs i

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcR4_ks_nonempty, jcShield_drawSum, jcR4_not_ks24⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4
