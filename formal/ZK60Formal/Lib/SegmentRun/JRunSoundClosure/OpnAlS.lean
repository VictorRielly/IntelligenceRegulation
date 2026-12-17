/-
Profile J v2 (D109), D105's own-query route (3), step (c), item 2 piece 2a (`OpnAlS`): **at S, stage IN-C's `A`, `H` and `M`
are alive with the salted stage tables** (the S twins of `RunKindsData.rkOpen` / `rkMask`, `RunHalOpB.rh_opB_alive` and
`RunHalM.rh_M_alive`).

v1's kinds data reads `A`'s and `H`'s matrix through v1's two-query leaf (`UxW`, `colX`), and its alive lemma takes the
opened columns' extraction there (`RhOpW.hcolX`). At S the stage's claim semantics read the tables through the salted
extractor `SWExt.cxS` at the stage view's cut and root bytes, and the extraction fact is `OpnXS.RhXOkS`:

* **`uxS`** (`SWExt.uxG` at `cxS`, the cut the header shows at the opening's position: `stgCsvG`'s matrix through the
  stage view), **`uxS_cut`** (a cut reader); **`rkOpenS`** (`rkOpen` with `Ux := uxS`), **`rkOpenS_cut`**;
* **`rh_opB_aliveS`**: `rkOpenS`'s second half is alive at the leaf-rule acceptance `PcsOkL lrV2` given `RhXOkS`
  (`AliveSJ.eb_opB_aliveS`'s proof, the matrix step reading `cxS` directly);
* **`RhOpWSc`** (`RhOpW` at `PcsOkL lrV2` with `hcolX := RhXOkS`), **`rh_opB_ofSc`**.
* `M`: **`colsMS`** (`SWExt.colsG` at `cxS`, `stgMsvG`'s table through the stage view), **`rkMaskS`** (`rkMask` with
  that table), **`rkMaskS_cut`**, **`rh_M_aliveS`** (`RunHalM.rh_M_alive` at S's own check `MaskOkL lrV2`, through
  `SBMk.maskL_subSt_of_ok'`, given `OpnXS.RhXMOkS`).

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the matrix reads the log (on the empty log
`cxS` extracts nothing, so `uxS` is the zero matrix, `fx_uxS_nil`), and `RhXOkS` holds at an opening with no columns
(`OpnXS.fx_rhXOkS_nil`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnXS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AliveSJ
import ZK60Formal.RunKindsData
import ZK60Formal.RunHalM
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMk
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnAlS

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.Exec.StageV ZK60.TokenRun ZK60.Assembly ZK60.StageX Code
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS uxG colsG cxS_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (RhXOkS RhXMOkS fx_rhXOkS_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (MaskOkL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMk (maskL_subSt_of_ok')
open ZK60.Circuit (gP GF)

/-! ## 1. The salted stage matrix and the opening -/

section Open

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **THE SALTED STAGE MATRIX**: `cxS` at depth `d`, `rows`-word columns, on the log cut at the root the header absorbs
at position `i` (`SWExt.stgCsvG`'s `uxG cxS` read through the stage view). -/
noncomputable def uxS (d i rows : ℕ) {N : ℕ} (P : List (QB Lq × Dig)) (hdr : List (TItem × Dig)) :
    Fin rows → Fin N → K :=
  uxG (K := K) (cxS tag Lq h64) d rows (Block.cutO (Block.absOfC (chainEncB key domain hs Lq hL)) (Block.absAt hdr i) P)
    (Block.absAt hdr i)

/-- **The salted stage matrix is a cut reader.** -/
theorem uxS_cut (d i rows N : ℕ) :
    CutReads (Block.absOfC (chainEncB key domain hs Lq hL))
      (fun P hdr => uxS (K := K) tag Lq h64 key domain hs hL d i rows (N := N) P hdr) := by
  intro P P' hdr h
  show uxG (K := K) (cxS tag Lq h64) d rows (Block.cutO (Block.absOfC (chainEncB key domain hs Lq hL))
      (Block.absAt hdr i) P) (Block.absAt hdr i)
    = uxG (K := K) (cxS tag Lq h64) d rows (Block.cutO (Block.absOfC (chainEncB key domain hs Lq hL))
      (Block.absAt hdr i) P') (Block.absAt hdr i)
  rw [h i]

/-- **AN `A`/`H` OPENING AT S** (`rkOpen` with the salted stage matrix). -/
noncomputable def rkOpenS (g : RkGeo) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ) :
    RtOpen K Lq where
  h := g.h
  lc := g.lc
  Q := g.Q
  e := g.e
  rows := g.rows
  nC := nC
  mI := g.mI
  hQm := g.hQm
  cl hdr := oclOf U g.rows g.lc g.Q nC (groupZclaims ((clr hdr).map toZClaim) g.rows g.lc)
  Ux P hdr := uxS tag Lq h64 key domain hs hL g.h g.ipos g.rows P hdr
  vpos := vpos

theorem rkOpenS_cut (g : RkGeo) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ) :
    CutReads (Block.absOfC (chainEncB key domain hs Lq hL))
      (rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).Ux :=
  uxS_cut tag Lq h64 key domain hs hL g.h g.ipos g.rows _

end Open

section OpB

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)


omit [Fintype K] [DecidableEq K] in
include hU in
/-- **AT S, AN `A`/`H` OPENING'S SECOND HALF IS ALIVE WITH THE SALTED STAGE MATRIX** (`RunHalOpB.rh_opB_alive` at
`rkOpenS`, the proof of `AliveSJ.eb_opB_aliveS` with the matrix `uxS`): at the leaf-rule acceptance `PcsOkL lrV2`, with
every opened column that verifies against the root under the v2 leaf the column `cxS` reads at the header's root
(`OpnXS.RhXOkS`). -/
theorem rh_opB_aliveS (W : UInt64 → ℕ) (g : RkGeo) (nC : ℕ)
    (clr : List (TItem × Dig) → List Block.ZClaim)
    (aO aB vpos : ℕ) (P : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (tA tH : Tr) (zo : Block.OpeningZk) (c : ℕ) (rs : List Stp)
    (hpl : (τ.take aO).length = aO)
    (hdrop : τ.drop aO = opTrace (liftH G) tA (stpsOps (pcsStps (nC + g.rows) g.mI zo ++ rs)))
    (hpre : tRem W (τ.take aO) = some 0) (hctr : tA.counter = UInt64.ofNat c)
    (hst : StpOK W (UInt64.ofNat c) (pcsStps (nC + g.rows) g.mI zo ++ rs))
    (hvpos : vpos = aO + (nC + g.rows)) (haB : aB = aO + (nC + g.rows + zo.groupVecs.length))
    (prm : PcsPrm) (ev : Fp → List (List Fp2) → List Fp2) (hlc : prm.logCols = g.lc)
    (hqp : prm.qPad = g.Q) (hnQ : prm.nQ = g.Q) (hnn : prm.nn = 2 ^ g.h) (hpow : isPow2 prm.nn = true)
    (hQ0 : 0 < g.Q) (hm : (g.Q + 3) / 4 = g.mI)
    (hspec : ColEncSpec U (RWL (K := K) g.lc) g.Q (cosetPt (rootFp g.h)) ev)
    (cl : List Block.ZClaim) (root : Dig)
    (hok : PcsOkL lrV2 (liftH G) tag prm (cosetPt (rootFp g.h)) ev root g.rows g.lc (cl.map toZClaim) (toOZ zo) tA tH)
    (hcnt : cl.length = nC) (hrd : clr (τ.take aO) = cl) (hcan : Block.HidingCanon zo)
    (hcolX : RhXOkS tag Lq h64 key domain hs hL g P G (τ.take aO) zo root) :
    subSt W ((rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).opB U hbij W aO aB P) τ := by
  set pre := τ.take aO with hpreDef
  obtain ⟨hW1, hw0, hW2', hm0⟩ := rh_stpOK_pcs W _ _ _ zo rs hst
  have hW1' : W tA.counter = nC + g.rows := by rw [hctr]; exact hW1
  set tP := (runOps (liftH G) (runOps (liftH G) tA (List.replicate (nC + g.rows) Op.squeeze))
    (stpsOps (vecStps zo.groupVecs))).absorb (liftH G) Block.labPcsProx (zo.proxVec.flatMap Fp2.toBytes) with htP
  have hW2 : W tP.counter = g.mI := by
    rw [htP, rh_ctr_pcs (liftH G) tA c (nC + g.rows) zo hctr]
    exact hW2'
  set rest := opTrace (liftH G) (runOps (liftH G) tA (stpsOps (pcsStps (nC + g.rows) g.mI zo))) (stpsOps rs) with hrest
  have hch : τ = pre ++ opTrace (liftH G) tA (stpsOps (pcsStps (nC + g.rows) g.mI zo)) ++ rest := by
    conv_lhs => rw [← List.take_append_drop aO τ]
    rw [hdrop, stpsOps_append, Block.opTrace_append, List.append_assoc]
  have hnC : nMem (groupZclaims (cl.map toZClaim) g.rows g.lc) = nC := by
    unfold nMem
    rw [groupZclaims_count, List.length_map, hcnt]
  have htP' : (absorbVecs (liftH G) (toOZ zo).groupVecs (zkRhosAux (liftH G) g.rows
      (groupZclaims (cl.map toZClaim) g.rows g.lc) tA).2.2).absorbFp2 (liftH G) pcsProxLabel (toOZ zo).proxVec = tP := by
    rw [htP, zkRhosAux_tr', hnC, runOps_vecStps]
    rfl
  obtain ⟨hpath, h3, hgl, h4, -, hcl, hco⟩ := pcsOkL_named lrV2 (liftH G) tag prm _ _ root g.rows g.lc _ (toOZ zo) tA tH hok
    g.Q (2 ^ g.h) g.mI hqp hnQ hnn (by rw [← hnn]; exact hpow) hQ0 hm
  rw [htP'] at hco
  have hJ : ∀ k : Fin g.Q,
      ((idxCode g.h g.hQm (vecOf dg0 g.mI ((sqDs (liftH G) tP g.mI).map halves)) k : Fin (2 ^ g.h)) : ℕ)
        = (idxOf prm.nn g.Q (sqDs (liftH G) ((absorbVecs (liftH G) (toOZ zo).groupVecs
          (zkRhosAux (liftH G) g.rows (groupZclaims (cl.map toZClaim) g.rows g.lc) tA).2.2).absorbFp2 (liftH G)
            pcsProxLabel (toOZ zo).proxVec) g.mI)).getD k 0 := by
    intro k
    rw [htP', hnn]
    exact idxCode_sqDs g.h g.hQm (sqDs (liftH G) tP g.mI) (sqDs_length _ _ _) k
  have hcols : ∀ (k : Fin g.Q) (r : Fin g.rows),
      uxS tag Lq h64 key domain hs hL g.h g.ipos g.rows P pre r
          (idxCode g.h g.hQm (vecOf dg0 g.mI ((sqDs (liftH G) tP g.mI).map halves)) k)
        = algebraMap GF K ((((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1).getD r Fp.zero).toGF := by
    intro k r
    have hkl : (k : ℕ) < (toOZ zo).columns.length := by rw [hcl]; exact k.isLt
    have hkl' : (k : ℕ) < zo.columns.length := by
      have e : (toOZ zo).columns.length = zo.columns.length := List.length_map _
      rw [← e]; exact hkl
    have hc := hco k k.isLt
    have hk1 : ((toOZ zo).columns.getD k (0, [], zeroDig, [])).1
        = ((idxCode g.h g.hQm (vecOf dg0 g.mI ((sqDs (liftH G) tP g.mI).map halves)) k : Fin (2 ^ g.h)) : ℕ) := by
      rw [hc.1]
      exact (idxCode_sqDs g.h g.hQm (sqDs (liftH G) tP g.mI) (sqDs_length _ _ _) k).symm
    have hp : ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.2.length = g.h := by
      rw [hpath _ (mem_of_getD_lt _ _ hkl _), Nat.log2_two_pow]
    have hx := hcolX k k.isLt hkl' hp hc.2.2.1 hc.2.1
    rw [hk1] at hx
    show algebraMap GF K (((cxS tag Lq h64 g.h g.rows
      (Block.cutO (Block.absOfC (chainEncB key domain hs Lq hL)) (Block.absAt pre g.ipos) P) (Block.absAt pre g.ipos)
      ((idxCode g.h g.hQm (vecOf dg0 g.mI ((sqDs (liftH G) tP g.mI).map halves)) k : Fin (2 ^ g.h)) : ℕ)).getD r
        Fp.zero).toGF) = _
    rw [hx]
  have hGA := pcsOkL_groupsAccept' U hU lrV2 (liftH G) tag prm (cosetPt (rootFp g.h)) ev g.lc g.Q (2 ^ g.h) g.rows g.mI hlc
    hqp hnQ hm hpow hQ0 (RWL g.lc) hspec root (cl.map toZClaim) (toOZ zo) tA tH hok (ptsG g.h) (fun _ => rfl)
    (idxCode g.h g.hQm (vecOf dg0 g.mI ((sqDs (liftH G) tP g.mI).map halves))) hJ
    (uxS tag Lq h64 key domain hs hL g.h g.ipos g.rows P pre) hcols nC hnC
  have hlr := lrCode_sqDs U hbij nC g.rows (sqDs (liftH G) tA (nC + g.rows)) (sqDs_length _ _ _)
  have hdec := proxDec_enc U zo.proxVec hcan.2.1 (2 ^ g.lc + g.Q) h4
  have hcl' : (rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).cl pre
      = oclOf U g.rows g.lc g.Q nC (groupZclaims (cl.map toZClaim) g.rows g.lc) := by
    show oclOf U g.rows g.lc g.Q nC (groupZclaims ((clr pre).map toZClaim) g.rows g.lc) = _
    rw [hrd]
  have hv : ∀ gg ∈ Set.range (oclOf U g.rows g.lc g.Q nC (groupZclaims (cl.map toZClaim) g.rows g.lc)).grp,
      (fun (gg : ℕ) (_ : Fin nC → K) (_ : Fin g.rows → K) => vecK U (2 ^ g.lc + g.Q) ((toOZ zo).groupVecs.getD gg [])) gg
        = (fun (gg : ℕ) (_ : Fin nC → K) (_ : Fin g.rows → K) => vRd U (2 ^ g.lc + g.Q) vpos
          (pre ++ opTrace (liftH G) tA (List.replicate (nC + g.rows) Op.squeeze ++ stpsOps (vecStps zo.groupVecs)))
            gg) gg := by
    rintro gg ⟨p, rfl⟩
    have hgp : (oclOf U g.rows g.lc g.Q nC (groupZclaims (cl.map toZClaim) g.rows g.lc)).grp p < zo.groupVecs.length :=
      lt_of_lt_of_eq (oclOf_grp_lt' U g.rows g.lc g.Q nC _ hnC p) h3.symm
    funext _ _
    have hvt := vRd_trace U (liftH G) pre [] tA (nC + g.rows) zo.groupVecs _ hgp
      (hcan.1 _ (mem_of_getD_lt _ _ hgp _)) (2 ^ g.lc + g.Q) (hgl _ hgp)
    rw [List.append_nil, hpl, ← hvpos] at hvt
    exact hvt.symm
  have hacc := groupsAccept_congr_v _ _ _ _ _ _ _ _ _ _ _ _ hv hGA
  rw [← hcl'] at hacc
  have hacc' : GroupsAccept (encGL (K := K) g.lc g.h g.Q)
      (uxS tag Lq h64 key domain hs hL g.h g.ipos g.rows P pre)
      ((rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).cl pre).rw
      ((rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).cl pre).cw
      ((rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).cl pre).grp
      ((rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).cl pre).val
      (fun gg _ _ => vRd U (2 ^ g.lc + g.Q) vpos
        (pre ++ opTrace (liftH G) tA (List.replicate (nC + g.rows) Op.squeeze ++ stpsOps (vecStps zo.groupVecs))) gg)
      (fun _ _ => vecK U (2 ^ g.lc + g.Q) zo.proxVec)
      (lrCode gP (Equiv.ofBijective _ hbij) (finSumFinEquiv.symm : Fin (nC + g.rows) ≃ Fin nC ⊕ Fin g.rows)
        (vecOf dg0 (nC + g.rows) ((sqDs (liftH G) tA (nC + g.rows)).map halves))).1
      (lrCode gP (Equiv.ofBijective _ hbij) (finSumFinEquiv.symm : Fin (nC + g.rows) ≃ Fin nC ⊕ Fin g.rows)
        (vecOf dg0 (nC + g.rows) ((sqDs (liftH G) tA (nC + g.rows)).map halves))).2
      (idxCode g.h g.hQm (vecOf dg0 g.mI ((sqDs (liftH G) tP g.mI).map halves))) := by
    rw [hlr]
    exact hacc
  obtain ⟨-, -, s3⟩ := pcs_subSt_of_acc (liftH G) W (nC + g.rows) g.mI hw0 hm0 zo tA hW1' hW2 pre rest hpre
    (encGL (K := K) g.lc g.h g.Q) g.e (rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).cl
    (uxS tag Lq h64 key domain hs hL g.h g.ipos g.rows P)
    (vRd U (2 ^ g.lc + g.Q) vpos) dg0
    (lrCode gP (Equiv.ofBijective _ hbij) (finSumFinEquiv.symm : Fin (nC + g.rows) ≃ Fin nC ⊕ Fin g.rows))
    (idxCode g.h g.hQm) (proxDec U (2 ^ g.lc + g.Q))
    ((((Fintype.card (Fin (2 ^ g.h)) - (g.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ g.h))) ^ g.Q * 1)
    (vecK U (2 ^ g.lc + g.Q) zo.proxVec) hdec hacc'
  rw [hpl, ← haB, ← hch] at s3
  exact s3

/-- **At S, an `A`/`H` opening's acceptance facts on the run's transcript** (`RhOpW` with the leaf-rule acceptance
`PcsOkL lrV2` and `hcolX := OpnXS.RhXOkS`). -/
structure RhOpWSc (W : UInt64 → ℕ) (g : RkGeo) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim)
    (aO aB vpos : ℕ) (P : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig)) where
  tA : Tr
  tH : Tr
  zo : Block.OpeningZk
  c : ℕ
  rs : List Stp
  prm : PcsPrm
  ev : Fp → List (List Fp2) → List Fp2
  cl : List Block.ZClaim
  root : Dig
  hpl : (τ.take aO).length = aO
  hdrop : τ.drop aO = opTrace (liftH G) tA (stpsOps (pcsStps (nC + g.rows) g.mI zo ++ rs))
  hpre : tRem W (τ.take aO) = some 0
  hctr : tA.counter = UInt64.ofNat c
  hst : StpOK W (UInt64.ofNat c) (pcsStps (nC + g.rows) g.mI zo ++ rs)
  hvpos : vpos = aO + (nC + g.rows)
  haB : aB = aO + (nC + g.rows + zo.groupVecs.length)
  hlc : prm.logCols = g.lc
  hqp : prm.qPad = g.Q
  hnQ : prm.nQ = g.Q
  hnn : prm.nn = 2 ^ g.h
  hpow : isPow2 prm.nn = true
  hQ0 : 0 < g.Q
  hm : (g.Q + 3) / 4 = g.mI
  hspec : ColEncSpec U (RWL (K := K) g.lc) g.Q (cosetPt (rootFp g.h)) ev
  hok : PcsOkL lrV2 (liftH G) tag prm (cosetPt (rootFp g.h)) ev root g.rows g.lc (cl.map toZClaim) (toOZ zo) tA tH
  hcnt : cl.length = nC
  hrd : clr (τ.take aO) = cl
  hcan : Block.HidingCanon zo
  hcolX : RhXOkS tag Lq h64 key domain hs hL g P G (τ.take aO) zo root

include hU in
/-- `rh_opB_aliveS` from the witnesses. -/
theorem rh_opB_ofSc (W : UInt64 → ℕ) (g : RkGeo) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim)
    (aO aB vpos : ℕ) (P : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (w : RhOpWSc U tag Lq h64 key domain hs hL W g nC clr aO aB vpos P G τ) :
    subSt W ((rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).opB U hbij W aO aB P) τ :=
  rh_opB_aliveS U hU hbij tag Lq h64 key domain hs hL W g nC clr aO aB vpos P G τ w.tA w.tH w.zo w.c w.rs w.hpl
    w.hdrop w.hpre w.hctr w.hst w.hvpos w.haB w.prm w.ev w.hlc w.hqp w.hnQ w.hnn w.hpow w.hQ0 w.hm w.hspec w.cl
    w.root w.hok w.hcnt w.hrd w.hcan w.hcolX

end OpB

/-! ## 3. `M` at S -/

section MS

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **`M`'s salted table** (`SWExt.colsG` at `cxS`, the cut the header shows at `mpos`: `stgMsvG`'s table). -/
noncomputable def colsMS (S mpos : ℕ) (P : List (QB Lq × Dig)) (hdr : List (TItem × Dig)) : Fin (2 ^ 12) → List Fp :=
  colsG (cxS tag Lq h64) S (Block.cutO (Block.absOfC (chainEncB key domain hs Lq hL)) (Block.absAt hdr mpos) P)
    (Block.absAt hdr mpos)

/-- **`M` AT S** (`rkMask` with the salted table). -/
noncomputable def rkMaskS (S k mpos : ℕ) (fsr : List (TItem × Dig) → List Block.MaskFunctional) : RtMask K Lq where
  S := S
  k := k
  Dm P hdr := mDataOf U S k (fsr hdr) (colsMS tag Lq h64 key domain hs hL S mpos P hdr)

/-- **`M`'s data at S is a cut reader.** -/
theorem rkMaskS_cut (S k mpos : ℕ) (fsr : List (TItem × Dig) → List Block.MaskFunctional) :
    CutReads (Block.absOfC (chainEncB key domain hs Lq hL)) (rkMaskS U tag Lq h64 key domain hs hL S k mpos fsr).Dm := by
  intro P P' hdr h
  show mDataOf U S k (fsr hdr) (colsG (cxS tag Lq h64) S (Block.cutO (Block.absOfC (chainEncB key domain hs Lq hL))
      (Block.absAt hdr mpos) P) (Block.absAt hdr mpos))
    = mDataOf U S k (fsr hdr) (colsG (cxS tag Lq h64) S (Block.cutO (Block.absOfC (chainEncB key domain hs Lq hL))
      (Block.absAt hdr mpos) P') (Block.absAt hdr mpos))
  rw [h mpos]

end MS

section MAl

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

omit [DecidableEq K] in
include hU in
/-- **`M` IS ALIVE AT THE RUN'S PARSE AT S** (`RunHalM.rh_M_alive` with S's own check `MaskOkL lrV2`,
`SBMk.maskL_subSt_of_ok'`, and the salted table at every sampled index, `OpnXS.RhXMOkS`). -/
theorem rh_M_aliveS (W : UInt64 → ℕ) (S k mpos : ℕ) (fsr : List (TItem × Dig) → List Block.MaskFunctional) (aM : ℕ)
    (P : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig)) (tM tA : Tr) (mo : Block.MaskOpening)
    (c : ℕ) (rs : List Stp) (hpl : (τ.take aM).length = aM)
    (hdrop : τ.drop aM = opTrace (liftH G) tM (stpsOps (mStps S mo ++ rs)))
    (hpre : tRem W (τ.take aM) = some 0) (hctr : tM.counter = UInt64.ofNat c)
    (hst : StpOK W (UInt64.ofNat c) (mStps S mo ++ rs)) (root : Dig) (fs : List Block.MaskFunctional)
    (hcan : Block.MaskCanon mo)
    (hok : MaskOkL lrV2 (liftH G) tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) tM tA)
    (hk : fs.length = k) (hrd : fsr (τ.take aM) = fs)
    (hcols : RhXMOkS tag Lq h64 key domain hs hL S mpos P G (τ.take aM) tM mo) :
    subSt W ((rkMaskS U tag Lq h64 key domain hs hL S k mpos fsr).sub U hbij aM P) τ := by
  set pre := τ.take aM with hpreDef
  obtain ⟨hw1, hw2, hw3⟩ := rh_stpOK_mask W _ S mo rs hst
  obtain ⟨hc1, hc2⟩ := rh_ctr_mask (liftH G) tM c S mo hctr
  set rest := opTrace (liftH G) (runOps (liftH G) tM (stpsOps (mStps S mo))) (stpsOps rs) with hrest
  have hch : τ = pre ++ opTrace (liftH G) tM (stpsOps (mStps S mo)) ++ rest := by
    have e := List.take_append_drop aM τ
    rw [hdrop, stpsOps_append, Block.opTrace_append] at e
    rw [List.append_assoc]
    exact e.symm
  have hDm : (rkMaskS U tag Lq h64 key domain hs hL S k mpos fsr).Dm P pre
      = mDataOf U S k fs (colsMS tag Lq h64 key domain hs hL S mpos P pre) := by
    show mDataOf U S k (fsr pre) (colsMS tag Lq h64 key domain hs hL S mpos P pre) = _
    rw [hrd]
  obtain ⟨-, -, s3⟩ := maskL_subSt_of_ok' U hU hbij lrV2 (liftH G) tag root S fs mo hcan tM tA hok W
    (by rw [hctr]; exact hw1) (by rw [hc1]; exact hw2) (by rw [hc2]; exact hw3) pre rest hpre k hk
    ((rkMaskS U tag Lq h64 key domain hs hL S k mpos fsr).Dm P) (colsMS tag Lq h64 key domain hs hL S mpos P pre) hDm
    hcols
  rw [hpl, ← hch] at s3
  exact s3

end MAl

/-! ## Non-vacuity -/

/-- **On the empty log the salted stage matrix is zero**: `cxS` extracts nothing there (`SWExt.cxS_nil`). -/
theorem fx_uxS_nil (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) (d i rows N : ℕ)
    (hdr : List (TItem × Dig)) :
    uxS (K := GF) tag Lq h64 key domain hs hL d i rows (N := N) [] hdr = fun _ _ => 0 := by
  have hc : ∀ x : Option (List UInt8),
      Block.cutO (Block.absOfC (chainEncB key domain hs Lq hL)) x ([] : List (QB Lq × Dig)) = [] := by
    intro x
    cases x <;> rfl
  funext r j
  show algebraMap GF GF (((cxS tag Lq h64 d rows (Block.cutO (Block.absOfC (chainEncB key domain hs Lq hL))
    (Block.absAt hdr i) []) (Block.absAt hdr i) j).getD r Fp.zero).toGF) = 0
  rw [hc, cxS_nil]
  rfl

/-- Premises: the salted stage matrix is zero on the empty log (it reads the log, `fx_uxS_nil`); honest: `RhXOkS`
holds at an opening with no columns (`OpnXS.fx_rhXOkS_nil`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L
  honestAccepts L := (∀ (h64 : 64 ≤ L) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
      (hL : (startMsg domain).length ≤ L) (hdr : List (TItem × Dig)),
      uxS (K := GF) MTag.legacy L h64 none domain hs hL 14 2 6 (N := 2 ^ 14) [] hdr = fun _ _ => 0)
    ∧ ∀ (h64 : 64 ≤ L) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
      (hL : (startMsg domain).length ≤ L) (g : RkGeo) (G : QB L → Dig) (root : Dig),
      RhXOkS MTag.legacy L h64 none domain hs hL g [] G [] ⟨[], [], []⟩ root

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), (le_rfl : 2 ^ 20 ≤ 2 ^ 20),
    fun h64 domain hs hL hdr => fx_uxS_nil MTag.legacy (2 ^ 20) h64 none domain hs hL 14 2 6 (2 ^ 14) hdr,
    fun h64 domain hs hL g G root => fx_rhXOkS_nil MTag.legacy (2 ^ 20) h64 none domain hs hL g [] G [] root⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnAlS
