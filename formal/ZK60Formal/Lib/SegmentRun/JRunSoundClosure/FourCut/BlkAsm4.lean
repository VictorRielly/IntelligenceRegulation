/-
D102 step 7, lane J7 closure, session 11, item 3 (first part): **`BridgeH.End4.JcBlk4NH` assembled at J's installed
block parameters, with every field this lane can supply filled and every remaining one an explicit argument**.

`jcBlk4NH_asm` builds block `k`'s `JcBlk4NH` for an instance `bi` with `bi.jp = jInstJ … k` (`hjp`) from:
* the slot geometry: `dmax := 64`, `hdp`, `hgeom`, `hgt` (`InstGeo`), `hpolyC` (`InstDef.jcInst_hpolyC`), `hjpos`
  (`InstK4.jcInst_hjpos` at the run's header length);
* `hdeg` (`EvJ4.jcHdeg4_polyS` at `F4 = maskedF … (polyS … (Dof4 …) prog pubs)`);
* the relation schedule `nR := 4`, `DR := w16r2DR P (algSp U (algShapeU1 P hdr) dt hcard)` over `export_u1`'s algebra
  data `dt := dtU1 Pb Lay Bp P hdr xtE (xcU1 … D4 …) (pwcU1 … D4 …)` with `hksR`, `hdgR`, `hdegR`, `hΦR`, `hNDR`
  (`SchedH4.jcR4_*`, `algSp_dg`), `hvR` (`AlgH4.jcHvR4H`), `hgdR` (`SchedH4.jcHgdR4H`);
* the helper schedule `nH := 1`, `DH := w16r2DH P (spHU1 … D4 …)`, `HGd := HGdU1 … D4 …` with `hksH`, …, `hNDH`
  (`SchedH4.jcH4_*`, `helperU1_dg`), `hvH` (`AlgH4.jcHvH4H`), `hgdH` (`SchedH4.jcHgdH4H`).

**What is left, in one place** (the explicit arguments; none carries an outcome conclusion except the named per-outcome
fields, which are `JcBlk4NH`'s own fields passed through unchanged until discharged):
1. `hEval` (open: `hIO`, Neon ruling (i); `EvJ4.jcHEval4_polyS` + `PolyJ4.jcAgree_withIO4` + `AHJ4.jcHAH_coef` once
   the IO semantics is concrete);
2. `hform`, `hformH` (`formAt_hosts_u1_raw` at `D4`; needs `hX`, `D4`'s A matrix base-valued: FINDING F2,
   2026-12-05T04:54Z);
3. `Alk`, `T`, `mlk`, `hNL`, `hbr`, `hhr` (the lookups: `HbrD4.jcHbr4_D`, `SchedH4.jcHhr4H` need `hDA`: FINDING F1,
   joint decoding of the extracted table, same entry);
4. the IO fields `h22s`, `n`, `h21`, `h22`, `aIn`, `aOut`, `bIn4`, `bOut4`, `pos`, `hA`, `hB`, `hvIO` (ruling (i));
5. instance data equations and parameter facts: `hdec` (`ReplayDec.jcDec_inst`, diagonal), `hF4` (the instance's `F4`
   definition), `hprog` (`progOKb` of the installed program), `hLay` (`LayR`, `InstK4.jcLayR_at`), `hlin` (`M`'s mask
   is linear, `MLin`), `hNs` (slot shape bounds), `hcard` (`78 < |K|`), `hdr` (`InstGeo.jPk_draws` under `hjp`; an
   argument because the open fields' types mention it).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the installed schedules' facts are not empty: every relation layer of
`w16r2RelKs` has a slot below `23` and the helper layer is layer `0` (`SchedH4`'s witness), with its failure fixture.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.EvJ4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.InstK4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InstDef
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.BlkAsm4

open ZK60.Sound
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstDef
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgH4
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.EvJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4 (JcBlk4NH)
open ZK60.Exec.Block.Join.R13H (LayR)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 HGdU1)
open ZK60.Layout (W16Layout W16Pub W16Rels W16Lookups)
open ZK60.Circuit (gP GF)

section Asm

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {SrcC FP : Type} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}

/-- **Block `k`'s `JcBlk4NH` at J's installed block parameters** (the module header lists the filled fields and what
is left). -/
noncomputable def jcBlk4NH_asm (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (fams : List (ℕ × ℕ)) (πr : K → GF)
    (ix : CtU1 × CwU1 → ℕ) (ιL πL κL : Type) [Fintype ιL] [Fintype πL] [Fintype κL]
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    -- the run's header (`InstK4.jcInst_hjpos`)
    (hdrN inLen : ℕ) (bl : ℕ → ℕ) (hjposE : bi.jpos = hdrN + 1)
    (hhlE : bi.hdrLen = hdrN + 2 + inLen + ZK60.J.Run.jBlksLen bl k + 2)
    -- the decoder's guarantee (diagonal; `ReplayDec.jcDec_inst`)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    -- the slot polynomials: the instance's `F4`
    (R : Cuts3 L → RootsO → ℕ → ℕ → K)
    (Dof4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → CmData K bi.jp.P) (prog : List SlotS)
    (pubs : PubTabs)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs))
    (hprog : progOKb (rowLog bi.jp.P) prog bi.jp.P.geom.slots = true)
    -- OPEN 1: `hEval` (ruling (i))
    (hEval : ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt))
    -- the algebra data over the committed-data family `D4`
    (hcard : 78 < Fintype.card K) (D4 : Cuts3 L → RootsO → CmData K bi.jp.P) (hLay : LayR (c := c0) Lay)
    (Wd : ℕ) (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (R cu rt) Wd)
    (hNs : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    -- OPEN 2: `hform`, `hformH` (`formAt_hosts_u1_raw` at `D4`; `hX`, finding F2)
    (hform : ∀ cu c4 jr rt bga rs, JcSlotsDef bi.jp.P bga rs → ∀ j ∈ algHosts,
      FormAt U bi.jp.P (polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs)
        (fun j h => (algSp U (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE
          (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp) (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) hcard 0 cu rt j h).Φ) bga rs j)
    (hformH : ∀ cu c4 jr rt bga rs, JcSlotsDef bi.jp.P bga rs → ∀ j ∈ w16r2RelKs 0,
      FormAt U bi.jp.P (polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs)
        (fun j h => (spHU1 U hcard bi.jp.P hdr (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE
          (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp) (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) D4 bi.Pb S.nG cu rt j h).Φ)
        bga rs j)
    -- OPEN 3: the lookups (`hDA`, finding F1)
    (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K) (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K)
    (hNL : Fintype.card ιL + 2 * Fintype.card πL < ringChar K)
    (hbr : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      ¬ W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l)
    (hhr : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      HGdU1 U bi.jp.P (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE
          (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp) (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) D4 bi.Pb S.nG
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL bi.A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL bi.A G).1)
        (bga.2.2.toK U) Hh)
    -- OPEN 4: the IO slots (ruling (i))
    (h22s : 22 < bi.jp.P.geom.slots.length) (n : ℕ) (h21 : n ≤ bi.jp.P.draws 21) (h22 : n ≤ bi.jp.P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K)
    (pos : CtU1 × CwU1 → (Fin n → Bool))
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = πr (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = πr (aOut cu rt (pos c)))
    (hB : ∀ cu c4 jr rt c, bIn4 cu c4 jr rt (pos c) = xc4J xJ cu c4 jr rt (k * width + ix c)
      ∧ bOut4 cu c4 jr rt (pos c) = xc4J xJ cu c4 jr rt ((k + 1) * width + ix c))
    (hvIO : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
          (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
          (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) :
    JcBlk4NH U key domain hs hL fams πr ix ιL πL κL xJ k bi fH where
  hjpos := by
    rw [hjposE, hhlE]
    exact InstK4.jcInst_hjpos hdrN inLen bl k
  dmax := 64
  hdp := jcInst_hdp
  hgeom := by
    rw [hjp]
    exact jcInst_hgeom tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 L hL20 k
  hgt := by
    rw [hjp]
    exact jcInst_hgt tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k
  hpolyC := by
    rw [hjp]
    exact jcInst_hpolyC tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k
  hEval := hEval
  hdeg := jcHdeg4_polyS U bi R Dof4 prog pubs hF4 (fun j hj => by
      rw [hjp] at hj ⊢
      exact (jcInst_hgeom tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 L hL20 k j hj).1)
    hprog
  nR := 4
  DR := w16r2DR bi.jp.P (algSp U (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE
    (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp) (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) hcard)
  ddR := 80
  NDdR := 80 * 426
  hksR := jcR4_hks bi.jp.P (by rw [hjp]; exact jPk_slots tag ioIn ioOut checkOpening Rp k) _
  hdgR := jcR4_hdg bi.jp.P _
  hdegR := jcR4_hdeg bi.jp.P _ (algSp_dg U (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE
    (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp) (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) hcard)
  hΦR := jcR4_hΦ bi.jp.P _
  hNDR := jcR4_hND bi.jp.P hdr _
  hvR := jcHvR4H U hU (ZK60.Hiding.fp2_bijective hK2 hU seven_not_square) key domain hs hL k bi fH R Wd
    (fun cu c4 jr rt => polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs) hF4 hlin hNs hdec (algShapeU1 bi.jp.P hdr)
    (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp) (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp))
    hcard hform
  hgdR := jcHgdR4H U key domain hs hL k bi fH hdr (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)
    (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp) hcard hLay
  HGd := HGdU1 U bi.jp.P (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE
    (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp) (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) D4 bi.Pb S.nG
  nH := 1
  DH := w16r2DH bi.jp.P (spHU1 U hcard bi.jp.P hdr (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE
    (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp) (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) D4 bi.Pb S.nG)
  ddH := 80
  NDdH := 80 * 426
  hksH := jcH4_hks bi.jp.P (by rw [hjp]; exact jPk_slots tag ioIn ioOut checkOpening Rp k) _
  hdgH := jcH4_hdg bi.jp.P _
  hdegH := jcH4_hdeg bi.jp.P _ (ZK60.Exec.Block.Join.W16U1.Help.helperU1_dg U hcard bi.jp.P hdr
    (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)
      (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) D4 bi.Pb S.nG)
  hΦH := jcH4_hΦ bi.jp.P _
  hNDH := jcH4_hND bi.jp.P hdr _
  hvH := jcHvH4H U hU (ZK60.Hiding.fp2_bijective hK2 hU seven_not_square) key domain hs hL k bi fH R Wd
    (fun cu c4 jr rt => polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs) hF4 hlin hNs hdec _ hformH
  hgdH := jcHgdH4H U key domain hs hL k bi fH hdr hcard (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr
    bi.xtE (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp) (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) D4
  Alk := Alk
  T := T
  mlk := mlk
  hN := hNL
  hbr := hbr
  hhr := hhr
  h22s := h22s
  n := n
  h21 := h21
  h22 := h22
  aIn := aIn
  aOut := aOut
  bIn4 := bIn4
  bOut4 := bOut4
  pos := pos
  hA := hA
  hB := hB
  hvIO := hvIO

end Asm

/-! ## Non-vacuity -/

section NonVac

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.BlkAsm4
