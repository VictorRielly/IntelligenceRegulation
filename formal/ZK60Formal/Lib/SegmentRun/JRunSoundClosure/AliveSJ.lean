/-
Profile J v2 (D109) at the salted leaf: **the endpoint column test's second half is alive with the checked salted
extractor** (the far case's `ex_xB_alive` at S).

At v1 the far cover reads the endpoint opening's acceptance through L52's `RhOpWM` (the matrix read by the unchecked
extractor `colXM`) and converts to the checked extractor with `RhXOkC`. At S there is one extractor, the checked salted
one (`SaltEpxJ.epxHnS`), so the opening's matrix is read by it directly:

* `ebOpenS` (L52's `ebOpen` with matrix `exUxS`); `RhXOkCS` (S's `RhXOkC`: every sampled column that verifies under
  the v2 leaf is the one the checked salted extractor returns);
* `RhOpWS` (`RhOpWM` at `PcsOkL lrV2` and the checked salted `hcolX`); **`eb_opB_aliveS`**, `eb_opB_ofS`;
* **`ex_xB_aliveS`**: `(ebT …).cB W exUxS exXxS` is alive (`epx_xB_of_opB` with the matrices equal, `rfl`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RhXOkCS` holds at an opening with no columns (every reader, geometry,
log, oracle, header and root); control: the checked salted extractor returns nothing on the empty log
(`fx_epxHnS_nil`), so on the empty log `RhXOkCS` asks every verifying sampled column to be absent.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ
import ZK60Formal.RunEpXTest
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.Exec.StageV ZK60.TokenRun ZK60.Assembly ZK60.StageX Code
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ
open ZK60.Circuit (gP GF)

section Open

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **AN OPENING OF THE RUN WHOSE MATRIX IS THE CHECKED SALTED EXTRACTOR'S** (`ebOpen` at S). -/
noncomputable def ebOpenS (rdx : List UInt8 → Option Dig) (g : RkGeo) (hr : 32 + 8 * g.rows ≤ Lq) (nC : ℕ)
    (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ) : RtOpen K Lq where
  h := g.h
  lc := g.lc
  Q := g.Q
  e := g.e
  rows := g.rows
  nC := nC
  mI := g.mI
  hQm := g.hQm
  cl hdr := oclOf U g.rows g.lc g.Q nC (groupZclaims ((clr hdr).map toZClaim) g.rows g.lc)
  Ux P hdr := exUxS tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows hr P hdr
  vpos := vpos

/-- **S's `RhXOkC`**: when the opening's words are canonical, every sampled column of `zo` that verifies against
`root` under the v2 leaf at depth `g.h`, with `g.rows` values, is the column the checked salted extractor returns for
the root the header's message at `g.ipos` reads as under `rdx`. -/
def RhXOkCS (rdx : List UInt8 → Option Dig) (g : RkGeo) (hr : 32 + 8 * g.rows ≤ Lq) (P : List (QB Lq × Dig))
    (G : QB Lq → Dig) (hdr : List (TItem × Dig)) (zo : Block.OpeningZk) (root : Dig) : Prop :=
  Block.HidingCanon zo →
  ∀ (k : ℕ), k < g.Q → k < zo.columns.length →
    ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.2.length = g.h →
    verifyPath (liftH G) tag root ((toOZ zo).columns.getD k (0, [], zeroDig, [])).1
      (colLeafR lrV2 (liftH G) tag ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1
        ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.1) ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.2
      = true →
    ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1.length = g.rows →
    (epxHnS tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows hr P hdr
      ((toOZ zo).columns.getD k (0, [], zeroDig, [])).1).map (fun o => o.col.1)
      = some ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1

end Open

section OpB

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

omit [Fintype K] [DecidableEq K] in
include hU in
/-- **AT S, AN OPENING'S SECOND HALF IS ALIVE WITH THE CHECKED SALTED MATRIX** (`eb_opB_alive` at `ebOpenS`): as
there, at the leaf-rule acceptance `PcsOkL lrV2`, with every opened column that verifies against the root under the
v2 leaf the column the checked salted extractor returns at the root the header's message at `g.ipos` reads as. -/
theorem eb_opB_aliveS (rdx : List UInt8 → Option Dig) (W : UInt64 → ℕ) (g : RkGeo) (hr : 32 + 8 * g.rows ≤ Lq) (nC : ℕ)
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
    (hcolX : ∀ (k : ℕ), k < g.Q → k < zo.columns.length →
      ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.2.length = g.h →
      verifyPath (liftH G) tag root ((toOZ zo).columns.getD k (0, [], zeroDig, [])).1
        (colLeafR lrV2 (liftH G) tag ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1
          ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.1) ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.2
        = true →
      ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1.length = g.rows →
      (epxHnS tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows hr P (τ.take aO)
        ((toOZ zo).columns.getD k (0, [], zeroDig, [])).1).map (fun o => o.col.1)
        = some ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1) :
    subSt W ((ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos).opB U hbij W aO aB P) τ := by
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
      exUxS tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows hr P pre r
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
    obtain ⟨o, ho, hoc⟩ := Option.map_eq_some_iff.mp hx
    have hi : (r : ℕ) < o.col.1.length := by rw [o.col.2]; exact r.isLt
    have hU1 : exU (epxHS tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows hr (N := 2 ^ g.h) P pre) r
        (idxCode g.h g.hQm (vecOf dg0 g.mI ((sqDs (liftH G) tP g.mI).map halves)) k) = colGF o.col r :=
      exU_spec _ _ o ho r
    show algebraMap GF K (exU (epxHS tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows hr (N := 2 ^ g.h) P pre) r
      (idxCode g.h g.hQm (vecOf dg0 g.mI ((sqDs (liftH G) tP g.mI).map halves)) k)) = _
    rw [hU1, ← hoc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  have hGA := pcsOkL_groupsAccept' U hU lrV2 (liftH G) tag prm (cosetPt (rootFp g.h)) ev g.lc g.Q (2 ^ g.h) g.rows g.mI hlc
    hqp hnQ hm hpow hQ0 (RWL g.lc) hspec root (cl.map toZClaim) (toOZ zo) tA tH hok (ptsG g.h) (fun _ => rfl)
    (idxCode g.h g.hQm (vecOf dg0 g.mI ((sqDs (liftH G) tP g.mI).map halves))) hJ
    (exUxS tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows hr P pre) hcols nC hnC
  have hlr := lrCode_sqDs U hbij nC g.rows (sqDs (liftH G) tA (nC + g.rows)) (sqDs_length _ _ _)
  have hdec := proxDec_enc U zo.proxVec hcan.2.1 (2 ^ g.lc + g.Q) h4
  have hcl' : (ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos).cl pre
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
      (exUxS tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows hr P pre)
      ((ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos).cl pre).rw
      ((ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos).cl pre).cw
      ((ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos).cl pre).grp
      ((ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos).cl pre).val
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
    (encGL (K := K) g.lc g.h g.Q) g.e (ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos).cl
    (exUxS tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows hr P)
    (vRd U (2 ^ g.lc + g.Q) vpos) dg0
    (lrCode gP (Equiv.ofBijective _ hbij) (finSumFinEquiv.symm : Fin (nC + g.rows) ≃ Fin nC ⊕ Fin g.rows))
    (idxCode g.h g.hQm) (proxDec U (2 ^ g.lc + g.Q))
    ((((Fintype.card (Fin (2 ^ g.h)) - (g.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ g.h))) ^ g.Q * 1)
    (vecK U (2 ^ g.lc + g.Q) zo.proxVec) hdec hacc'
  rw [hpl, ← haB, ← hch] at s3
  exact s3

/-- **At S, the endpoint opening's acceptance facts on the run's transcript** (`RhOpWM` with the leaf-rule acceptance
`PcsOkL lrV2` and `hcolX` speaking of the CHECKED SALTED extractor `epxHnS`). -/
structure RhOpWS (rdx : List UInt8 → Option Dig) (W : UInt64 → ℕ) (g : RkGeo) (hr : 32 + 8 * g.rows ≤ Lq) (nC : ℕ)
    (clr : List (TItem × Dig) → List Block.ZClaim)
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
  hcolX : ∀ (k : ℕ), k < g.Q → k < zo.columns.length →
    ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.2.length = g.h →
    verifyPath (liftH G) tag root ((toOZ zo).columns.getD k (0, [], zeroDig, [])).1
      (colLeafR lrV2 (liftH G) tag ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1
        ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.1) ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.2
      = true →
    ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1.length = g.rows →
    (epxHnS tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows hr P (τ.take aO)
      ((toOZ zo).columns.getD k (0, [], zeroDig, [])).1).map (fun o => o.col.1)
      = some ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1

omit [Fintype K] [DecidableEq K] in
include hU in
/-- `eb_opB_alive` from the witnesses. -/
theorem eb_opB_ofS (rdx : List UInt8 → Option Dig) (W : UInt64 → ℕ) (g : RkGeo) (hr : 32 + 8 * g.rows ≤ Lq) (nC : ℕ)
    (clr : List (TItem × Dig) → List Block.ZClaim)
    (aO aB vpos : ℕ) (P : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (w : RhOpWS U tag Lq h64 key domain hs hL rdx W g hr nC clr aO aB vpos P G τ) :
    subSt W ((ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos).opB U hbij W aO aB P) τ :=
  eb_opB_aliveS U hU hbij tag Lq h64 key domain hs hL rdx W g hr nC clr aO aB vpos P G τ w.tA w.tH w.zo w.c w.rs w.hpl
    w.hdrop w.hpre w.hctr w.hst w.hvpos w.haB w.prm w.ev w.hlc w.hqp w.hnQ w.hnn w.hpow w.hQ0 w.hm w.hspec w.cl
    w.root w.hok w.hcnt w.hrd w.hcan w.hcolX

end OpB

section Alive

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

include hU in
/-- **AT S, THE COLUMN TEST'S SECOND HALF IS ALIVE WITH THE CHECKED SALTED EXTRACTOR'S MATRIX AND COLUMNS**
(`ex_xB_alive` at S): if part `0`'s closing opening (endpoint geometry, `Rr` rows, root read under `rdx` at `xPos`)
meets `RhOpWS` at its windows `aO`, `aB` on `τ`, then `T.cB` of the test built from it (`ebT`), with `exUxS`, `exXxS`,
is alive at the end of `τ`. No unchecked extractor is needed: the opening's matrix is the checked one. -/
theorem ex_xB_aliveS (rdx : List UInt8 → Option Dig) (W : UInt64 → ℕ) (Rr nC xPos : ℕ) (hr : 32 + 8 * Rr ≤ Lq)
    (clr : List (TItem × Dig) → List Block.ZClaim) (aO aB vpos : ℕ) (P : List (QB Lq × Dig)) (G : QB Lq → Dig)
    (τ : List (TItem × Dig))
    (w : RhOpWS U tag Lq h64 key domain hs hL rdx W (rkAt ogEp Rr xPos) hr nC clr aO aB vpos P G τ) (hab : aO ≤ aB) :
    subSt W ((ebT U hbij Rr nC aO aB hab).cB W
      (fun P' hdr => exUxS (K := K) tag Lq h64 key domain hs hL rdx 11 xPos Rr hr (N := 2 ^ 11) P' hdr)
      (fun P' hdr => exXxS tag Lq h64 key domain hs hL rdx 11 xPos Rr hr (N := 2 ^ 11) P' hdr) P) τ := by
  have hop := eb_opB_ofS U hU hbij tag Lq h64 key domain hs hL rdx W (rkAt ogEp Rr xPos) hr nC clr aO aB vpos P G τ w
  obtain ⟨-, -, hW2', hm0⟩ := rh_stpOK_pcs W _ _ _ w.zo w.rs w.hst
  have hW2 : W ((runOps (liftH G) (runOps (liftH G) w.tA (List.replicate (nC + Rr) Op.squeeze))
      (stpsOps (vecStps w.zo.groupVecs))).absorb (liftH G) Block.labPcsProx (w.zo.proxVec.flatMap Fp2.toBytes)).counter
      = 64 := by
    rw [rh_ctr_pcs (liftH G) w.tA w.c (nC + Rr) w.zo w.hctr]
    exact hW2'
  -- the transcript from the opening's window on
  have htr : opTrace (liftH G) w.tA (stpsOps (pcsStps (nC + Rr) 64 w.zo))
      = opTrace (liftH G) w.tA (List.replicate (nC + Rr) Op.squeeze ++ stpsOps (vecStps w.zo.groupVecs))
        ++ ((TItem.absorb Block.labPcsProx (w.zo.proxVec.flatMap Fp2.toBytes),
            ((runOps (liftH G) (runOps (liftH G) w.tA (List.replicate (nC + Rr) Op.squeeze))
              (stpsOps (vecStps w.zo.groupVecs))).absorb (liftH G) Block.labPcsProx
                (w.zo.proxVec.flatMap Fp2.toBytes)).state)
          :: opTrace (liftH G) ((runOps (liftH G) (runOps (liftH G) w.tA (List.replicate (nC + Rr) Op.squeeze))
              (stpsOps (vecStps w.zo.groupVecs))).absorb (liftH G) Block.labPcsProx
                (w.zo.proxVec.flatMap Fp2.toBytes)) (List.replicate 64 Op.squeeze)) := by
    rw [stpsOps_pcsStps_split, Block.opTrace_append, runOps_append]
    rfl
  have hA1l : (opTrace (liftH G) w.tA (List.replicate (nC + Rr) Op.squeeze ++ stpsOps (vecStps w.zo.groupVecs))).length
      = nC + Rr + w.zo.groupVecs.length := by
    rw [Block.opTrace_length, List.length_append, List.length_replicate, stpsOps_vecStps_length]
  have hdropA : τ.drop aO = opTrace (liftH G) w.tA (stpsOps (pcsStps (nC + Rr) 64 w.zo))
      ++ opTrace (liftH G) (runOps (liftH G) w.tA (stpsOps (pcsStps (nC + Rr) 64 w.zo))) (stpsOps w.rs) := by
    have hd0 : τ.drop aO = opTrace (liftH G) w.tA (stpsOps (pcsStps (nC + Rr) 64 w.zo ++ w.rs)) := w.hdrop
    rw [hd0, stpsOps_append, Block.opTrace_append]
  have hdropB : τ.drop aB = (TItem.absorb Block.labPcsProx (w.zo.proxVec.flatMap Fp2.toBytes),
            ((runOps (liftH G) (runOps (liftH G) w.tA (List.replicate (nC + Rr) Op.squeeze))
              (stpsOps (vecStps w.zo.groupVecs))).absorb (liftH G) Block.labPcsProx
                (w.zo.proxVec.flatMap Fp2.toBytes)).state)
          :: (opTrace (liftH G) ((runOps (liftH G) (runOps (liftH G) w.tA (List.replicate (nC + Rr) Op.squeeze))
              (stpsOps (vecStps w.zo.groupVecs))).absorb (liftH G) Block.labPcsProx
                (w.zo.proxVec.flatMap Fp2.toBytes)) (List.replicate 64 Op.squeeze)
            ++ opTrace (liftH G) (runOps (liftH G) w.tA (stpsOps (pcsStps (nC + Rr) 64 w.zo))) (stpsOps w.rs)) := by
    have hd1 : τ.drop aB = τ.drop (aO + (nC + Rr + w.zo.groupVecs.length)) := congrArg (fun n => τ.drop n) w.haB
    rw [hd1, ← List.drop_drop, hdropA, htr, List.append_assoc, List.drop_left' hA1l]
    rfl
  have hrd := cRd_opB (liftH G) W 64 hm0 (w.zo.proxVec.flatMap Fp2.toBytes)
    (runOps (liftH G) (runOps (liftH G) w.tA (List.replicate (nC + Rr) Op.squeeze)) (stpsOps (vecStps w.zo.groupVecs)))
    hW2 (opTrace (liftH G) (runOps (liftH G) w.tA (stpsOps (pcsStps (nC + Rr) 64 w.zo))) (stpsOps w.rs))
  rw [← hdropB] at hrd
  have hnC : nMem (groupZclaims (w.cl.map toZClaim) Rr 8) = nC := by
    unfold nMem
    rw [groupZclaims_count, List.length_map, w.hcnt]
  have htP' : (absorbVecs (liftH G) (toOZ w.zo).groupVecs (zkRhosAux (liftH G) Rr
      (groupZclaims (w.cl.map toZClaim) Rr 8) w.tA).2.2).absorbFp2 (liftH G) pcsProxLabel (toOZ w.zo).proxVec
      = (runOps (liftH G) (runOps (liftH G) w.tA (List.replicate (nC + Rr) Op.squeeze))
          (stpsOps (vecStps w.zo.groupVecs))).absorb (liftH G) Block.labPcsProx (w.zo.proxVec.flatMap Fp2.toBytes) := by
    rw [zkRhosAux_tr', hnC, runOps_vecStps]
    rfl
  obtain ⟨hpath, -, -, -, -, hcl, hco⟩ := pcsOkL_named lrV2 (liftH G) tag w.prm _ _ w.root Rr 8 _ (toOZ w.zo) w.tA w.tH
    w.hok 256 (2 ^ 11) 64 w.hqp w.hnQ w.hnn (by have hp2 := w.hpow; rw [w.hnn] at hp2; exact hp2) w.hQ0 w.hm
  rw [htP'] at hco
  -- at every sampled column: the unchecked extraction reads the opened column, the checked one returns it
  have hk : ∀ k : Fin 256, ∃ o : MerkleOpening Dig Dig (ColR Rr),
      epxHnS tag Lq h64 key domain hs hL rdx 11 xPos Rr hr P (τ.take aO)
        ((idxCode 11 ogEp.hQm (vecOf dg0 64 ((sqDs (liftH G) ((runOps (liftH G) (runOps (liftH G) w.tA
          (List.replicate (nC + Rr) Op.squeeze)) (stpsOps (vecStps w.zo.groupVecs))).absorb (liftH G)
            Block.labPcsProx (w.zo.proxVec.flatMap Fp2.toBytes)) 64).map halves)) k : Fin (2 ^ 11)) : ℕ) = some o := by
    intro k
    have hkl : (k : ℕ) < (toOZ w.zo).columns.length := by rw [hcl]; exact k.isLt
    have hkl' : (k : ℕ) < w.zo.columns.length := by
      have e : (toOZ w.zo).columns.length = w.zo.columns.length := List.length_map _
      rw [← e]; exact hkl
    have hc := hco k k.isLt
    have hk1 : ((toOZ w.zo).columns.getD k (0, [], zeroDig, [])).1
        = ((idxCode 11 ogEp.hQm (vecOf dg0 64 ((sqDs (liftH G) ((runOps (liftH G) (runOps (liftH G) w.tA
          (List.replicate (nC + Rr) Op.squeeze)) (stpsOps (vecStps w.zo.groupVecs))).absorb (liftH G)
            Block.labPcsProx (w.zo.proxVec.flatMap Fp2.toBytes)) 64).map halves)) k : Fin (2 ^ 11)) : ℕ) := by
      rw [hc.1]
      exact (idxCode_sqDs 11 ogEp.hQm (sqDs (liftH G) _ 64) (sqDs_length _ _ _) k).symm
    have hp : ((toOZ w.zo).columns.getD k (0, [], zeroDig, [])).2.2.2.length = 11 := by
      rw [hpath _ (mem_of_getD_lt _ _ hkl _), Nat.log2_two_pow]
    have hx := w.hcolX k k.isLt hkl' hp hc.2.2.1 hc.2.1
    rw [hk1] at hx
    obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨o, ho⟩
  have hin : ∀ k : Fin 256,
      idxCode 11 ogEp.hQm (vecOf dg0 64 ((sqDs (liftH G) ((runOps (liftH G) (runOps (liftH G) w.tA
        (List.replicate (nC + Rr) Op.squeeze)) (stpsOps (vecStps w.zo.groupVecs))).absorb (liftH G)
          Block.labPcsProx (w.zo.proxVec.flatMap Fp2.toBytes)) 64).map halves)) k
        ∈ exXxS tag Lq h64 key domain hs hL rdx 11 xPos Rr hr (N := 2 ^ 11) P ((τ.take aB).take aO) := by
    intro k
    rw [List.take_take, min_eq_left hab]
    obtain ⟨o, ho⟩ := hk k
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show (epxHnS tag Lq h64 key domain hs hL rdx 11 xPos Rr hr P (τ.take aO) _).isSome = true
    exact Option.isSome_iff_exists.mpr ⟨o, ho⟩
  exact epx_xB_of_opB W aO (nC + Rr) (encGL (K := K) 8 11 256) 768
    (ebOpenS U tag Lq h64 key domain hs hL rdx (rkAt ogEp Rr xPos) hr nC clr vpos).cl
    (fun hdr => exUxS (K := K) tag Lq h64 key domain hs hL rdx 11 xPos Rr hr (N := 2 ^ 11) P hdr)
    (fun hdr => exUxS (K := K) tag Lq h64 key domain hs hL rdx 11 xPos Rr hr (N := 2 ^ 11) P hdr)
    (fun hdr => exXxS tag Lq h64 key domain hs hL rdx 11 xPos Rr hr (N := 2 ^ 11) P hdr)
    (vRd U (2 ^ 8 + 256) vpos) dg0
    (lrCode gP (Equiv.ofBijective _ hbij) (finSumFinEquiv.symm : Fin (nC + Rr) ≃ Fin nC ⊕ Fin Rr)) 64
    (idxCode 11 ogEp.hQm) Block.labPcsProx (proxDec U (2 ^ 8 + 256)) aB _ _ τ _ _ _ _ hrd hin (fun _ _ => rfl) hop

end Alive

/-! ## Non-vacuity -/

/-- **`RhXOkCS` holds at an opening with no columns** (every reader, geometry, log, oracle, header, root). -/
theorem rhXOkCS_nil (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) (rdx : List UInt8 → Option Dig)
    (g : RkGeo) (hr : 32 + 8 * g.rows ≤ Lq) (P : List (QB Lq × Dig)) (G : QB Lq → Dig) (hdr : List (TItem × Dig))
    (root : Dig) :
    RhXOkCS tag Lq h64 key domain hs hL rdx g hr P G hdr ⟨[], [], []⟩ root := by
  intro _ k _ hkl
  exact absurd hkl (Nat.not_lt_zero k)

/-- **Control**: on the empty log the checked salted extractor returns nothing at any header and position. -/
theorem fx_epxHnS_nil (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) (rdx : List UInt8 → Option Dig)
    (d i rows : ℕ) (hr : 32 + 8 * rows ≤ Lq) (hdr : List (TItem × Dig)) (j : ℕ) :
    epxHnS tag Lq h64 key domain hs hL rdx d i rows hr [] hdr j = none := by
  unfold epxHnS
  cases (Block.absAt hdr i).bind rdx with
  | none => rfl
  | some r => exact fx_epxAtS_nil tag Lq h64 key domain hs hL rdx d rows hr r j

/-- Non-vacuity: premise `2^20 ≤ Lq` (the deployed bound; refuted at `0`); then `RhXOkCS` holds at the empty opening
for every reader, geometry fitting `Lq`, log, oracle, header and root (`rhXOkCS_nil`). Control: `fx_epxHnS_nil`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := 2 ^ 20 ≤ Lq
  honestAccepts Lq := ∃ h64 : 64 ≤ Lq, ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (g : RkGeo) (hr : 32 + 8 * g.rows ≤ Lq) (P : List (QB Lq × Dig))
    (G : QB Lq → Dig) (hdr : List (TItem × Dig)) (root : Dig),
    RhXOkCS MTag.legacy Lq h64 none domain hs hL abRdIn g hr P G hdr ⟨[], [], []⟩ root

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), le_rfl, ⟨by norm_num, fun domain hs hL g hr P G hdr root =>
    rhXOkCS_nil MTag.legacy _ _ none domain hs hL abRdIn g hr P G hdr root⟩⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ
