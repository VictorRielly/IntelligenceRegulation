/-
D63 Item 6, Wave 3A (`RunBlkU1Alive.lean`): **W16R2 Shieldstral `export_u1` block-side alive theorems,
ValidW unmasking & `SlotEvalN` wiring, concrete `shdU1_RkD_inst` `Al`-combiners for all 6 block/squeeze
kinds (`KslW`, `KR0W`, `KR1W`, `KH0W`, `KH1W`, `KLUW`), and block doom cover (`shdU1_hblk`,
`shdU1_inst_hdblk`).**

What this file proves (only standard Lean foundations `propext`, `Classical.choice`, `Quot.sound`;
zero `sorry`, zero warnings):
1. **ValidW squeeze-entry, `SlotEvalN` wiring, and block unmasking**:
   - `blk_defSqB_entW`: `ValidW` / `rtKsq` entry vanishing at an accepted block reading (`SlotsAcc`);
   - `bnd_hsl_evBN_of_argsW`: `SlotEvalN` over `wrCsB` / `wrMs` at `rxDblkG ogW16` (`rxDblkW16`);
   - `blk_unmask_at_run_u1`: W16U1 unmasking at an accepted block reading on `ValidW`, outside W16R2's
     `EvXR ... 280 280 256 15 15 12 26` and under `¬ rtKMW.Dm`, `¬ rtKslW.Dm`.
2. **General W16U1 block alive theorems (`shdU1_hsl_blk`, `shdU1_hR0_blk`..`shdU1_hLU_blk`) and
   block doom reduction (`shdU1_hblk`)**:
   - `shdU1_hsl_blk`: `RaTermAtB` for `bwFslRun` via `wr_hsem_accW`, `cb_hopX1_{one,mid,last}W`,
     `bnd_hsl_evBN_of_argsW`, `bwFslRun_slotEvalN`, `wrCs_eq_B`, and `wr_termBN`;
   - `shdU1_hR0_blk`: `RaDefAtB` on `D.r0 (k + 1)` (`w16r2RelKs 0` via `formAt_hosts_u1_raw`,
     `dArgs_sameAH_dXof_u1`, `polyS_congr_ah_u1`, `progW16_shieldU1_hosted_lt21`, `relKs0_rest`, and
     IO slots `[21, 22]` via `formAt_ioDefSchedB_u1`);
   - `shdU1_hR1_blk`: `RaDefAtB` on `D.r1 (k + 1)` from `¬ rtKR0W.Dm` (`algSp_van1`);
   - `shdU1_hH0_blk`: `RaDefAtB` on `D.h0 (k + 1)` from `¬ rtKR1W.Dm` (`algSp_van2`, `algSp_van3`);
   - `shdU1_hH1_blk`: `RaDefAtB` on `D.h1 (k + 1)` from `¬ rtKMW.Dm`, `¬ rtKslW.Dm` (`helperU1_formAt_pubs`);
   - `shdU1_AlkL`, `shdU1_TL`, `shdU1_MlkL`, `shdU1_hLU_blk`: `RaLkAtB` on `D.lu (k + 1)` from
     `¬ rtKAW.Dm`, `¬ rtKH1W.Dm` (`hgdU1_of`, `dtU1_cl_xc`, `rx_blk_opHW`, `wr_ndAW`, `wr_rkOpen_sem`,
     `logupSumW16_cfgU1`, `hhr_core_u1`);
   - `shdU1_hblk`: reduces `Nonempty (RdBlkU1B ...)` to `ShieldU1BlkIO_D`.
3. **Concrete `shdU1_RkD_inst` block alive, 6 `Al`-combiners, and block doom cover**:
   - `shdU1_inst_hsl_blk`, `shdU1_inst_KslW_al`;
   - `shdU1_inst_hR0_blk`, `shdU1_inst_KR0W_al`;
   - `shdU1_inst_hR1_blk`, `shdU1_inst_KR1W_al` (no stage hypotheses needed: stage `r1 = []`);
   - `shdU1_inst_hH0_blk`, `shdU1_inst_KH0W_al` (no stage hypotheses needed: stage `h0 = []`);
   - `shdU1_inst_hH1_blk`, `shdU1_inst_KH1W_al` (no stage hypotheses needed: stage `h1 = []`);
   - `shdU1_inst_hLU_blk`, `shdU1_inst_KLUW_al`;
   - `shdU1_inst_hdblk_E`, `shdU1_inst_hdblk` (exact `rc_productionReadyL_runChainP_some_range_cl` `hdblk`
     shape on `shdU1_rtRun`, `shdU1_RkD_inst`, `BadEvW16`, and the wrapped W16R2 extractor).
-/
import ZK60Formal.RunW16ExtractClose
import ZK60Formal.RunBlkU1RkD
import ZK60Formal.RunStgJoinBnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockShape BlockPublic)
open ZK60.Exec.Block (BlockParams Cm Cuts3 RootsO HdrX SlotRec SlotKind SlotS SlotDef PubTabs Seen Hist CmData
  defineS defineS_ok slotShape blockSlotXB blockSchedXB defPos defOff defSqB lkSqB cuts3 rootsOf rootsAt hdrX absAt
  FormAt spSum polyS seenOf histOf histSeen drSeen histSeen_seenOf drSeen_seenOf dXof rowLog algHosts algSp algSp_van1
  algSp_van2 algSp_van3 w16r2RelKs w16r2DR w16r2DH SchedGd card_K_gt tupK blockSlots_fns mdot swk claimed_unmasked
  unmask_slots)
open ZK60.Exec.Block.Join.W16 (aPl piB)
open ZK60.Exec.Block.Join.W16.Lk (relKs0_rest)
open ZK60.Exec.Block.Join.R13H (nD LayR)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 c0 shU1 CtU1 CwU1 CgU1 CjU1 CdU1 CfU1 offU1 xtU1
  algShapeU1 dtU1 xcU1 pwcU1 precR_shieldU1 dXof_base_w16U1 logupSumW16_cfgU1 dtU1_cl_xc)
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 hgdU1_of helperU1_formAt_pubs)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1 AlkU1 TU1 mlkU1 hhr_core_u1)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1 pubR_of_u1)
open ZK60.RunShape (ClassifyRunPublicP RunBlock)
open ZK60.RunShape.Shield (ShieldLayer shieldCal shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (shieldExportU1 ShieldU1Run)

/-! ## 1. `ValidW` squeeze-entry, `SlotEvalN` wiring, and W16U1 block unmasking -/

section HelpersW16U1

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **From `¬ rtKsq.Dm` at a block reading (covering `rtKR0W`, `rtKR1W`, `rtKH0W`, `rtKH1W`), a `defSqB` entry
vanishes identically at `(cuts3, rootsOf, hdrX, histOf)`** (`ValidW` twin of `blk_defSqB_ent`). -/
theorem blk_defSqB_entW {Lq : ℕ} (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    {α : Type} (pf : RtProf) (rd : α → List Op × List RtData) (hL64 : Lq < 2 ^ 64) (hv : pf.Valid)
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (emax ND : ℕ) (sxs : ℕ → List (SqX K Lq))
    (hsx : RtSqOk (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf emax ND sxs)
    (n i : ℕ) (hin : i < n) (hi : i < pf.parts.length)
    (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hnd : ¬ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij emax ND sxs hsx).Dm n lg τ)
    (P : BlockParams) (hdrLen : ℕ)
    (G : QB Lq → Dig) (hgt : P.geom.slots.length = P.geom.terms.length)
    (hd1 : ∀ j, j < P.geom.slots.length → 1 ≤ (slotShape P j).2.2)
    (hdr : List Op) (core : Exec.Block.Core) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Exec.Block.Acc)
    (T' : List Op) (hsa : Exec.Block.SlotsAcc key domain P hdrLen G (hdr, core) bga rs acc)
    (htr : τ = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Exec.Block.allOps P (hdr, core) ++ T'))
    (Φ : Cuts3 Lq → RootsO → HdrX Lq → (j : ℕ) → Hist → (Fin (P.draws j) → K) → K) (dg : ℕ → ℕ) (s : ℕ)
    (hs_lt : s < P.geom.slots.length)
    (hmem : defSqB P hdrLen (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) Φ dg s ∈ sxs i) :
    ∀ y, Φ (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg (rootsOf core)) (rootsOf core)
      (hdrX (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg hdrLen τ) s
      (histOf bga.1 bga.2.1 bga.2.2 (rs.take s)) y = 0 :=
  blk_defSqB_ent key domain hs hL pf rd hL64 hv U hbij emax ND sxs hsx n i hin hi lg τ hnd P hdrLen G hgt hd1
    hdr core bga rs acc T' hsa htr Φ dg s hs_lt hmem

omit [Fintype K] [DecidableEq K] in
/-- **`SlotEvalN` on the classify run from the slot polynomials alone, at W16R2 (`rxDblkG ogW16` = `rxDblkW16`)**
(W16R2 twin of `bnd_hsl_evBN_of_args`). -/
theorem bnd_hsl_evBN_of_argsW (U : K) (tag : MTag)
    {Hdr : Type} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
    (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
    (Pk : ℕ → BlockParams) (sgeom : ClsStmt Hdr → ℕ → Exec.Block.SegGeom)
    (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr →
      Except String Tr)
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (rdx : List UInt8 → Option Dig) (base : ℕ → RkPart K Lq) (din dout : RxMAH) (Sf kMf rAf rHf nAf nHf : ℕ → ℕ)
    (acc : ℕ → List (TItem × Dig) → Exec.Block.Acc) (lsc : ℕ → Exec.Block.ZClaim) (eL : ℕ)
    (Fsl : (k : ℕ) → Cuts3 Lq → RootsO → HdrX Lq → (j : ℕ) → Seen →
      (Fin ((slotShape (Pk k) j).1 + (slotShape (Pk k) j).2.1) → K) → K)
    (hargs : ∀ k, k < Lb → ∀ (c3 : Cuts3 Lq) (rt : RootsO) (hx : HdrX Lq),
      Exec.Block.SlotEvalN U (Pk k)
        (csArgs U tag Lq h64
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opA (k + 1))
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opH (k + 1))
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opX (k + 1))
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opX (k + 1 + 1))
          c3 rt hx (R.pf.off k + 2) (R.pf.off (k + 1) + 2))
        (msArgs U tag Lq h64 (Sf k) c3 rt) (fun j sn pt => Fsl k c3 rt hx j sn pt))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) :
    ∀ k, k < Lb → ∀ (hdr : List Op) (core : Exec.Block.Core) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
      (acc' : Exec.Block.Acc) (T' : List Op),
      Exec.Block.SlotsAcc key domain (Pk k) (R.pf.off (k + 1) + 5) G (hdr, core) bga rs acc' →
      τ = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Exec.Block.allOps (Pk k) (hdr, core) ++ T') →
      Exec.Block.SlotEvalN U (Pk k)
        (wrCsB U tag Lq h64 (ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL) R.pf k lg τ
          (hdrX (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg (R.pf.off (k + 1) + 5) τ))
        (wrMs U tag Lq h64 key domain hs hL
          (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
          R.pf (k + 1) lg τ)
        (fun j sn pt => Fsl k (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg (rootsOf core))
          (rootsOf core) (hdrX (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg (R.pf.off (k + 1) + 5) τ)
          j sn pt) := by
  intro k hk hdr core bga rs acc' T' hsa htr
  have hps : rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout (k + 1)
      = rxSet (base (k + 1)) (rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) :=
    rxPs_blk base Lb din _ dout k hk
  obtain ⟨pA, pH, pM⟩ := rx_dblkG_pos ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)
  have hσb := ra_blk_seg Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen R cx0 pin pout bp wXk gXk mXk hσ k hk
  have hpart : R.pf.part (k + 1) = rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m
      ((bp k).nH + (bp k).pH.rows) (bp k).pH.m (wXk k) (gXk k) (mXk k) := rx_part_of R (k + 1) _ hσb
  have hmp : R.pf.off (k + 1) + 5 + 3 < R.pf.off (k + 1) + (R.pf.part (k + 1)).pre := by
    rw [hpart]
    show R.pf.off (k + 1) + 5 + 3 < R.pf.off (k + 1) + (15 + shapeLen (Pk k) 0 (Pk k).geom.slots)
    omega
  have hrt : rootsAt (R.pf.off (k + 1) + 5) τ = rootsOf core := by
    have hl : hdr.length = R.pf.off (k + 1) + 5 := hsa.1
    have e : Exec.Block.allOps (Pk k) (hdr, core) ++ T'
        = hdr ++ Exec.Block.rootOps (Pk k) core ++ (Exec.Block.fullOps (Pk k) 0 core.slots ++ T') := by
      simp [Exec.Block.allOps, List.append_assoc]
    rw [htr, ← hl, e]
    exact Exec.Block.rootsAt_trace _ _ _ _ _ _
  have hS : (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout
      (k + 1)).S = Sf k := by
    rw [hps]
    rfl
  exact bnd_slotEvalN_args U tag Lq h64 key domain hs hL rdx R.pf
    (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout) acc lsc eL
    lg τ k core (Pk k) (Fsl k) (by rw [hps]; exact pA) (by rw [hps]; exact pH) (by rw [hps]; exact pM) hmp hrt
    (by rw [hS]; exact hargs k hk)

/-- **Direct W16U1 unmasking at an accepted Shieldstral block reading on the classify run** (`ValidW` twin of
`blk_unmask_at_run`, outside W16R2's `EvXR ... 280 280 256 15 15 12 26` and under `¬ rtKMW.Dm`, `¬ rtKslW.Dm`). -/
theorem blk_unmask_at_run_u1
    {Hdr : Type} {Lq : ℕ} (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (Lb : ℕ) (hLb : Lb ≤ 26) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
    (Pk : ℕ → BlockParams) (sgeom : ClsStmt Hdr → ℕ → Exec.Block.SegGeom)
    (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr →
      Except String Tr)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : (RtRun.pf Rn).Valid) (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k))
    (wXk gXk mXk : ℕ → ℕ)
    (hσ : RtRun.σs Rn = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (htB : ∀ k, (bp k).tag = tag) (hfBM : ∀ k, 8 * (2 * (bp k).S + 4) ≤ Lq)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (IinA_rows IinH_rows Iin_nA Iin_nH OoutA_rows OoutH_rows Oout_nA Oout_nH : ℕ)
    (base : ℕ → RkPart K Lq) (eL : ℕ) (D : RtKData K Lq)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn))
    (hDe : D = ebData U tag Lq h64 key domain hs hL abRdIn (RtRun.pf Rn)
      (rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn IinA_rows IinH_rows Iin_nA Iin_nH mIn)
        (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA
          (bp k).nH)
        (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut OoutA_rows OoutH_rows Oout_nA Oout_nH))
      (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    {S0 : BlockShape} {blks : List (RunBlock S0)}
    (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (hoAK : ∀ k, k < Lb → (D.opA (k + 1)).lc = rowLog (Pk k) .a)
    (hoHK : ∀ k, k < Lb → (D.opH (k + 1)).lc = rowLog (Pk k) .h)
    (hoIK : ∀ k, k < Lb → (D.opX (k + 1)).lc = rowLog (Pk k) .inp)
    (hoOK : ∀ k, k < Lb → (D.opX (k + 1 + 1)).lc = rowLog (Pk k) .out)
    (hslB : ∀ k, k < Lb → D.sls (k + 1) = blockSchedXB (Pk k) ((RtRun.pf Rn).off (k + 1) + 5)
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (bwFslRun U tag Lq h64 Lb Pk (fun k => (bp k).S) D (RtRun.pf Rn) hoAK hoHK hoIK hoOK
        (shieldU1RunProg hPkD) (shieldU1RunPubs hPkD) k))
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hnoX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (n : ℕ) (hn : Lb + 2 ≤ n)
    (hM : ¬ (rtKMW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm n (A.runLog G).2
      (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
    (hsl : ¬ (rtKslW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm n (A.runLog G).2
      (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
    (k : ℕ) (hk : k < Lb)
    (prog2 : List SlotS) (pubs2 : PubTabs) (hdef2 : (Pk k).define = defineS prog2 pubs2)
    (hdr : List Op) (core : Exec.Block.Core) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Exec.Block.Acc)
    (T' : List Op)
    (hsa : Exec.Block.SlotsAcc key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G (hdr, core) bga rs acc)
    (htr : rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Exec.Block.allOps (Pk k) (hdr, core) ++ T'))
    (j : ℕ) (r : SlotRec) (hr : rs[j]? = some r) :
    ∃ df, (Pk k).define j (histOf bga.1 bga.2.1 bga.2.2 (rs.take j)) r.draws = .ok df
      ∧ bga.2.2.Canon ∧ bga.1.Canon
      ∧ ((Pk k).kind j = SlotKind.standalone →
          spSum (Pk k) (polyS U (Pk k)
            (dArgs tag Lq h64 (Pk k) (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1)) (D.opX (k + 1 + 1))
              (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk)
              (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
              (rootsOf core)
              (hdrX (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2
                ((RtRun.pf Rn).off (k + 1) + 5) (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
              ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2))
            prog2 pubs2) bga rs j = 0)
      ∧ ((Pk k).kind j = SlotKind.host → (∀ hk' ∈ df.hosted, (Pk k).kind hk'.1 ≠ SlotKind.host) →
          spSum (Pk k) (polyS U (Pk k)
            (dArgs tag Lq h64 (Pk k) (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1)) (D.opX (k + 1 + 1))
              (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk)
              (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
              (rootsOf core)
              (hdrX (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2
                ((RtRun.pf Rn).off (k + 1) + 5) (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
              ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2))
            prog2 pubs2) bga rs j
          = (df.hosted.map (fun hk' => hk'.2.toK U * spSum (Pk k) (polyS U (Pk k)
              (dArgs tag Lq h64 (Pk k) (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1)) (D.opX (k + 1 + 1))
                (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk)
                (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
                (rootsOf core)
                (hdrX (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2
                  ((RtRun.pf Rn).off (k + 1) + 5) (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
                ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2))
              prog2 pubs2) bga rs hk'.1)).sum) := by
  set τ := rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)
  set lg := (A.runLog G).2
  set absOf := Exec.Block.absOfC (chainEncB key domain hs Lq hL)
  set hdrLen := (RtRun.pf Rn).off (k + 1) + 5
  have hk26 : k < 26 := by omega
  have hparts : (RtRun.pf Rn).parts.length = Lb + 2 := RtRun.parts_length Rn
  have hi1 : k + 1 < (RtRun.pf Rn).parts.length := by omega
  have hin1 : k + 1 < n := by omega
  -- 1. Extract `MTrue` on `acc.fs ++ acc.hostFs` from `rx_blk_MW` + `wr_ndMW` + `wr_rkMask_sem`
  have hσb := ra_blk_seg Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen Rn cx0 pin pout bp wXk gXk mXk hσ k hk
  have hpart : (RtRun.pf Rn).part (k + 1) = rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m
      ((bp k).nH + (bp k).pH.rows) (bp k).pH.m (wXk k) (gXk k) (mXk k) := rx_part_of Rn (k + 1) _ hσb
  have hpre_eq : ((RtRun.pf Rn).part (k + 1)).pre = 15 + shapeLen (Pk k) 0 (Pk k).geom.slots := by
    rw [hpart]; rfl
  have hacc_rd := wr_acc_rd key domain (Pk k) hdrLen G (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1)
    hdr core bga rs acc T' hsa τ htr
  obtain ⟨oM⟩ := rx_blk_MW tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen Rn hv G
    (A.run G).1 (A.run G).2 hE k hk26 (bp k) (wXk k) (gXk k) (mXk k) hσb (hgeo k) (htB k) incG outcG Lb A
    (Prod.eta (A.run G)).symm hnoX (hfBM k)
  have hndM : ¬ EntD (rtW (RtRun.pf Rn).sqs) ((D.msk (k + 1)).sub U hbij ((RtRun.pf Rn).off (k + 1)
      + ((RtRun.pf Rn).part (k + 1)).pre) lg) τ :=
    wr_ndMW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD n lg τ hM (k + 1) hi1 (by omega)
  have hmsk_eq : D.msk (k + 1) = rkMask U tag Lq h64 key domain hs hL (bp k).S (Pk k).nFunctionals
      ((RtRun.pf Rn).off (k + 1) + (5 + 3))
      (fun hdr' => (rkAccBlk (Pk k) hdrLen ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).pre) hdr').fs
        ++ (rkAccBlk (Pk k) hdrLen ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).pre) hdr').hostFs) := by
    rw [hDe]
    show rkMask U tag Lq h64 key domain hs hL _ _ _ _ = _
    rw [rxPs_blk _ Lb _ _ _ k hk, rxAcc_blk _ _ _ _ _ k hk]
    rfl
  rw [hmsk_eq] at hndM
  have hlen_m : (RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).pre ≤ τ.length := by
    have h : (τ.take ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).pre)).length = _ := oM.hpl
    rw [List.length_take] at h
    omega
  have sM := wr_rkMask_sem U hbij tag Lq h64 key domain hs hL (bp k).S (Pk k).nFunctionals
    ((RtRun.pf Rn).off (k + 1) + (5 + 3)) _ (rtW (RtRun.pf Rn).sqs) _ lg τ hndM hlen_m oM.hpre
    (by
      have h := oM.hk
      rw [← oM.hrd, ← hpart] at h
      exact h)
  have hrd_pre : rkAccBlk (Pk k) hdrLen ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).pre)
      (τ.take ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).pre)) = acc := by
    show Exec.Block.tAccRd (Pk k) hdrLen ((τ.take _).take _) = acc
    rw [List.take_take, min_self, hpre_eq,
      show (RtRun.pf Rn).off (k + 1) + (15 + shapeLen (Pk k) 0 (Pk k).geom.slots)
        = hdrLen + (10 + shapeLen (Pk k) 0 (Pk k).geom.slots) by unfold hdrLen; omega]
    exact hacc_rd
  obtain ⟨-, hrt_τ, hrslen, _⟩ := blk_trace_at_slot key domain (Pk k) hdrLen G (bp k).hgt
    (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa τ htr
  have hMTrue : Exec.Block.MTrue U (msOfTab U (bp k).S (colsC tag Lq h64
      (cuts3 absOf lg (rootsOf core)).2.1 (rootsOf core).2.1)) (acc.fs ++ acc.hostFs) := by
    intro mf hmf
    have h1 := sM mf (by rw [hrd_pre]; exact hmf)
    have hcol : rkColsM tag Lq h64 key domain hs hL ((RtRun.pf Rn).off (k + 1) + (5 + 3)) lg
        (τ.take ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).pre))
        = colsC tag Lq h64 (cuts3 absOf lg (rootsOf core)).2.1 (rootsOf core).2.1 := by
      funext idx
      simp only [rkColsM, colsC]
      have hmp : (RtRun.pf Rn).off (k + 1) + (5 + 3)
          < (RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).pre := by rw [hpre_eq]; omega
      have eM : absAt τ ((RtRun.pf Rn).off (k + 1) + (5 + 3)) = (rootsOf core).2.1 := by
        rw [show (RtRun.pf Rn).off (k + 1) + (5 + 3) = hdrLen + 3 by unfold hdrLen; omega, ← hrt_τ]; rfl
      rw [colX_eq_cut tag Lq h64 key domain hs hL, absAt_take, ite_eq_left hmp, eM]
      rfl
    rwa [hcol] at h1
  -- 2. Extract `claimed = spSum + c * mdot` for every slot `i` from `¬ rtKslW.Dm`
  obtain ⟨hhl, -, hcan, hsh, t', hbs⟩ := hsa
  simp only at hhl hcan hsh hbs
  obtain ⟨hlen_c, hall_fns⟩ := blockSlots_fns (liftH G) (Pk k) core _ bga rs acc t' hbs
  have hdef1 := shieldU1Run_hdef hPkD k hk
  have hprog1 := shieldU1Run_hprog hPkD k hk
  have hN1 := shieldU1Run_hN hPkD k hk
  have hP_k := (shieldU1BlkAtD_spec hPkD k hk).1
  have hsl23 : (Pk k).geom.slots.length = 23 := by rw [hP_k.hsl]; rfl
  have hN64 : ∀ i, i < (Pk k).geom.slots.length → (slotShape (Pk k) i).1 + (slotShape (Pk k) i).2.1 < 64 := by
    intro i hi
    rw [hsl23] at hi
    unfold slotShape
    rw [hP_k.hsl]
    revert i hi; decide
  have hbga_can : bga.2.2.Canon ∧ bga.1.Canon := by
    have h0 : 0 < rs.length := by omega
    obtain ⟨r0, hr0⟩ : ∃ r0, rs[0]? = some r0 := ⟨_, List.getElem?_eq_getElem h0⟩
    obtain ⟨sp0, hsp0⟩ : ∃ sp0, core.slots[0]? = some sp0 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨df0, hdf0, -⟩ := hall_fns 0 sp0 r0 hsp0 hr0
    rw [hdef2] at hdf0
    have hc0 := (defineS_ok hdf0).1
    exact ⟨hc0.1, hc0.2.1⟩
  have hbs' := hbs
  rw [Exec.Block.blockSlots_eq] at hbs'
  simp only [← runOps_append] at hbs'
  cases hloop_eq : Exec.Block.slotsLoop (liftH G) (Pk k)
      ((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Exec.Block.rootOpsA (Pk k) core)).challengeFp2
        (liftH G)).1
      (((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Exec.Block.rootOpsA (Pk k) core)).challengeFp2
        (liftH G)).2.challengeFp2 (liftH G)).1
      ((((runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Exec.Block.rootOpsA (Pk k) core)).challengeFp2
        (liftH G)).2.challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).1
      [] 0 core.slots {}
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Exec.Block.rootOps (Pk k) core)) with
  | error e => rw [hloop_eq] at hbs'; cases hbs'
  | ok res =>
    rw [hloop_eq] at hbs'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hbs'
    obtain ⟨hbga_eq, hres_eq⟩ := hbs'
    have hd1_loop : ∀ i, i < core.slots.length → 1 ≤ (slotShape (Pk k) (0 + i)).2.2 := fun i hi => by
      rw [Nat.zero_add]; exact ((bp k).hgeomL i (by omega)).1
    obtain ⟨rs', hrs', hlen_loop, hall_loop⟩ := Exec.Block.slotsLoop_ok (liftH G) (Pk k) _ _ _ core.slots [] 0 {} _
      rs acc t' hd1_loop (hres_eq ▸ hloop_eq)
    simp only [List.nil_append] at hrs'
    subst hrs'
    have hround : ∀ i q, core.slots[i]? = some q → q.rounds.length = (slotShape (Pk k) i).1 + (slotShape (Pk k) i).2.1 := by
      intro i q hq
      have hi : i < (Pk k).geom.slots.length := by rw [← hsh.1]; exact (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨ss, hs'⟩ : ∃ ss, (Pk k).geom.slots[i]? = some ss := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨tt, htt⟩ : ∃ tt, (Pk k).geom.terms[i]? = some tt := ⟨_, List.getElem?_eq_getElem (by rw [← (bp k).hgt]; exact hi)⟩
      have := (hsh.2.1 i q ss tt hq hs' htt).1
      rw [this, slotShape, List.getD_eq_getElem?_getD, hs', Option.getD_some]
    have hscal : ∀ r' ∈ rs, r'.scalar.Canon := by
      intro r' hr'
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr'
      obtain ⟨q, hq⟩ : ∃ q, core.slots[i]? = some q :=
        ⟨_, List.getElem?_eq_getElem (by rw [← hlen_loop]; exact (List.getElem?_eq_some_iff.mp hi).1)⟩
      rw [(hall_loop i q r' hq hi).2.1]
      exact (hcan.1 q (List.mem_of_getElem? hq)).1
    set Fk := bwFslRun U tag Lq h64 Lb Pk (fun k => (bp k).S) D (RtRun.pf Rn) hoAK hoHK hoIK hoOK
      (shieldU1RunProg hPkD) (shieldU1RunPubs hPkD) k
    have hFk : Fk = bwFsl U tag Lq h64 (bp k).S (Pk k) (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1))
        (D.opX (k + 1 + 1)) (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk)
        ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2)
        (shieldU1RunProg hPkD k) (shieldU1RunPubs hPkD k) := by
      funext c3 rt hx i sn pt
      simp only [Fk, bwFslRun, dite_eq_left hk]
    have hclS : ∀ i r', rs[i]? = some r' → r'.claimed.toK U
        = spSum (Pk k) (polyS U (Pk k)
            (dArgs tag Lq h64 (Pk k) (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1)) (D.opX (k + 1 + 1))
              (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk)
              (cuts3 absOf lg (rootsOf core)) (rootsOf core) (hdrX absOf lg hdrLen τ)
              ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2))
            prog2 pubs2) bga rs i
          + r'.c.toK U * mdot U (mRowX U (bp k).S (colsC tag Lq h64 (cuts3 absOf lg (rootsOf core)).2.1
              (rootsOf core).2.1)) 512 (i, swk (Pk k) i) := by
      intro i r' hr'
      have hi_lt : i < (Pk k).geom.slots.length := by
        rw [← hrslen]; exact (List.getElem?_eq_some_iff.mp hr').1
      have hic : i < core.slots.length := by rw [hsh.1]; exact hi_lt
      obtain ⟨q, hq⟩ : ∃ q, core.slots[i]? = some q := ⟨_, List.getElem?_eq_getElem hic⟩
      obtain ⟨df_i, hdf_i, hcl_i⟩ := (hall_loop i q r' hq hr').2.2.1
      set sl := blockSlotXB (Pk k) hdrLen absOf Fk i
      have hsl_get : (D.sls (k + 1))[i]? = some sl := by
        rw [hslB k hk]; exact blockSchedXB_getElem? (Pk k) hdrLen absOf Fk i hi_lt
      have hwin_eq : slotsLenX ((D.sls (k + 1)).take i) + sl.s = defPos (Pk k) hdrLen i + ((Pk k).draws i + 3) := by
        rw [hslB k hk]; exact blockSchedXB_win (Pk k) hdrLen absOf Fk i hi_lt.le
      have hsplit_slots : core.slots = core.slots.take i ++ (q :: core.slots.drop (i + 1)) := by
        have hq' : core.slots[i] = q := (List.getElem?_eq_some_iff.mp hq).2
        conv_lhs => rw [← List.take_append_drop i core.slots, List.drop_eq_getElem_cons hic, hq']
      have hfull_split : Exec.Block.fullOps (Pk k) 0 core.slots
          = Exec.Block.fullOps (Pk k) 0 (core.slots.take i)
            ++ Exec.Block.slotPreOps (Pk k) i q
            ++ (scOps q.rounds ++ [Exec.Block.termOp q] ++ Exec.Block.fullOps (Pk k) (i + 1) (core.slots.drop (i + 1))) := by
        conv_lhs => rw [hsplit_slots]
        rw [Exec.Block.fullOps_append, List.length_take_of_le hic.le, Nat.zero_add, Exec.Block.fullOps]
        simp only [List.append_assoc]
      set preOps := hdr ++ Exec.Block.rootOps (Pk k) core ++ Exec.Block.fullOps (Pk k) 0 (core.slots.take i)
        ++ Exec.Block.slotPreOps (Pk k) i q
      have hpre_len : preOps.length = defPos (Pk k) hdrLen i + ((Pk k).draws i + 3) := by
        have hf_take : (Exec.Block.fullOps (Pk k) 0 (core.slots.take i)).length = defOff (Pk k) 0 i := by
          have h := Exec.Block.fullOps_length (Pk k) 0 (core.slots.take i) (fun m qm hqm => by
            rw [Nat.zero_add]
            rw [List.getElem?_take] at hqm
            split_ifs at hqm with hm
            exact hround m qm hqm)
          rw [List.length_take_of_le hic.le] at h
          exact h
        simp only [preOps, List.length_append, hhl, Exec.Block.rootOps_length, hf_take, Exec.Block.slotPreOps_length,
          defPos]
      have hτ_split : τ = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) preOps
          ++ opTrace (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) preOps)
            (scOps q.rounds ++ [Exec.Block.termOp q] ++ Exec.Block.fullOps (Pk k) (i + 1) (core.slots.drop (i + 1)) ++ T') := by
        rw [htr]
        have hall_eq : Exec.Block.allOps (Pk k) (hdr, core) ++ T'
            = preOps ++ (scOps q.rounds ++ [Exec.Block.termOp q]
                ++ Exec.Block.fullOps (Pk k) (i + 1) (core.slots.drop (i + 1)) ++ T') := by
          simp only [Exec.Block.allOps, hfull_split, preOps, List.append_assoc]
        rw [hall_eq, Exec.Block.opTrace_append]
      have hwin_le : slotsLenX ((D.sls (k + 1)).take i) + sl.s ≤ τ.length := by
        rw [hwin_eq, hτ_split, List.length_append, Exec.Block.opTrace_length, hpre_len]
        omega
      have hτ_take : τ.take (slotsLenX ((D.sls (k + 1)).take i) + sl.s)
          = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) preOps := by
        rw [hwin_eq, ← hpre_len, hτ_split, List.take_left' (Exec.Block.opTrace_length _ _ _)]
      have hst_ent := ra_KslW_ent key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD n lg τ hsl
        (k + 1) hin1 hi1 i sl hsl_get hwin_le
      rw [ra_slot_ent_iff, hτ_take] at hst_ent
      have hseen_tr := Exec.Block.tSeen_trace (liftH G) (Pk k) core hdr (Tr.newKeyed (liftH G) domain key) i q hq
        hround bga rs hbga_eq.symm hlen_loop (fun m q' r'' h1 h2 => by simpa using (hall_loop m q' r'' h1 h2).1)
      have hrt_pre : rootsAt hdr.length (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) preOps) = rootsOf core := by
        simp only [preOps, List.append_assoc (hdr ++ Exec.Block.rootOps (Pk k) core)]
        exact Exec.Block.rootsAt_trace _ _ _ _ _ _
      have hhx_pre : hdrX absOf lg hdr.length (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) preOps)
          = hdrX absOf lg hdrLen τ := by
        have h1 : hdrX absOf lg hdr.length (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) preOps)
            = hdrX absOf lg hdr.length (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) := by
          simp only [preOps, List.append_assoc (hdr ++ Exec.Block.rootOps (Pk k) core), List.append_assoc hdr]
          exact Exec.Block.hdrX_opTrace_pre absOf lg (liftH G) _ hdr _ hdr.length rfl
        have h2 : hdrX absOf lg hdrLen τ
            = hdrX absOf lg hdrLen (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) := by
          rw [htr]
          exact Exec.Block.hdrX_allOps absOf lg (liftH G) _ (Pk k) hdr core T' hdrLen hhl
        rw [h1, h2, hhl]
      have hsc_i := (hall_loop i q r' hq hr').2.1
      have hstmt_eq : (sl.at lg).stmt (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) preOps)
          = (Fk (cuts3 absOf lg (rootsOf core)) (rootsOf core) (hdrX absOf lg hdrLen τ) i (seenOf bga rs i),
              r'.claimed) := by
        simp only [sl, SlotX.at, blockSlotXB]
        rw [← hhl, hseen_tr]
        simp only
        rw [hrt_pre, hhx_pre, hhl]
        rw [Exec.Block.claimOf_seenOf (Pk k) bga rs i r' hr' hscal df_i
          (by rw [← hbga_eq]; simpa [histOf] using hdf_i) (by rw [hsc_i]; simpa using hcl_i)]
      rw [hstmt_eq] at hst_ent
      have hdeg_Fk : IndDegLE (sl.at lg).d
          (Fk (cuts3 absOf lg (rootsOf core)) (rootsOf core) (hdrX absOf lg hdrLen τ) i (seenOf bga rs i)) := by
        rw [hFk]
        exact bwFsl_indDeg U tag Lq h64 (bp k).S (Pk k) _ _ _ _ (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk)
          _ _ _ _ (fun m hm => ((bp k).hgeomL m hm).1) hprog1 _ _ _ i (seenOf bga rs i)
      have hcl_cube : r'.claimed.toK U
          = cubeSum (Fk (cuts3 absOf lg (rootsOf core)) (rootsOf core) (hdrX absOf lg hdrLen τ) i (seenOf bga rs i)) := by
        rcases hst_ent with hndeg | hcube
        · exact absurd hdeg_Fk hndeg
        · exact hcube
      rw [hFk] at hcl_cube
      have hcu := claimed_unmasked U hU hbij
        (mRowX U (bp k).S (colsC tag Lq h64 (cuts3 absOf lg (rootsOf core)).2.1 (rootsOf core).2.1))
        512 (Pk k)
        (polyS U (Pk k)
          (dArgs tag Lq h64 (Pk k) (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1)) (D.opX (k + 1 + 1))
            (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk)
            (cuts3 absOf lg (rootsOf core)) (rootsOf core) (hdrX absOf lg hdrLen τ)
            ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2))
          (shieldU1RunProg hPkD k) (shieldU1RunPubs hPkD k))
        bga rs i r' hr' (hN1 i hi_lt).1 (hN64 i hi_lt) (hN1 i hi_lt).2 hcl_cube
      have hdf_i' : (Pk k).define i (histSeen (seenOf bga rs i) i) (drSeen (seenOf bga rs i) i) = .ok df_i := by
        rw [histSeen_seenOf, drSeen_seenOf bga rs i r' hr', ← hbga_eq]
        simpa [histOf] using hdf_i
      have hcongr := polyS_congr_define U hU hbij (Pk k)
        (dArgs tag Lq h64 (Pk k) (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1)) (D.opX (k + 1 + 1))
          (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk)
          (cuts3 absOf lg (rootsOf core)) (rootsOf core) (hdrX absOf lg hdrLen τ)
          ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2))
        (shieldU1RunProg hPkD k) prog2 (shieldU1RunPubs hPkD k) pubs2 hdef1 hdef2 i (seenOf bga rs i) hdf_i'
      unfold spSum at hcu ⊢
      rwa [hcongr] at hcu
    -- 3. Apply `unmask_slots` directly
    have hj_c : j < core.slots.length := by
      rw [hsh.1, ← hrslen]; exact (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨sp_j, hsp_j⟩ : ∃ sp_j, core.slots[j]? = some sp_j := ⟨_, List.getElem?_eq_getElem hj_c⟩
    obtain ⟨df_j, hdf_j, -⟩ := hall_fns j sp_j r hsp_j hr
    have hum := unmask_slots U hU (liftH G) (Pk k) core _ bga rs acc t' hbs hcan _ _ 512
      (msOfTab_mlin U (bp k).S (colsC tag Lq h64 (cuts3 absOf lg (rootsOf core)).2.1 (rootsOf core).2.1))
      hMTrue
      (fun i => spSum (Pk k) (polyS U (Pk k)
        (dArgs tag Lq h64 (Pk k) (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1)) (D.opX (k + 1 + 1))
          (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk)
          (cuts3 absOf lg (rootsOf core)) (rootsOf core) (hdrX absOf lg hdrLen τ)
          ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2))
        prog2 pubs2) bga rs i)
      hclS j r hr df_j hdf_j
    exact ⟨df_j, hdf_j, hbga_can.1, hbga_can.2, hum.1, hum.2⟩

end HelpersW16U1

/-! ## 2. General W16U1 block slots alive, five squeeze-kind alive theorems, and block doom reduction -/

section GeneralBlockAliveU1

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable {Hdr : Type} {Lq : ℕ} (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
  (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
  (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) (hL64 : Lq < 2 ^ 64)
  (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
  (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
  (Pk : ℕ → BlockParams) (sgeom : ClsStmt Hdr → ℕ → Exec.Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr →
    Except String Tr)

include hU in
/-- **Block slots alive (`RaTermAtB`) for W16U1 Shieldstral** via `wr_hsem_accW`, `cb_hopX1_{one,mid,last}W`,
`bnd_hsl_evBN_of_argsW`, `bwFslRun_slotEvalN`, `wrCs_eq_B`, and `wr_termBN`. -/
theorem shdU1_hsl_blk
    {S0 : BlockShape} (Rp : ClassifyRunPublicP S0)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : (RtRun.pf Rn).Valid) (hLb1 : 0 < Lb) (hLb : Lb ≤ 26)
    (cx0 : IncCtx) (pin pout : RtPart) (Iin : RtInc Lq inc incG pin) (Oout : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : RtRun.σs Rn = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (hIA : RkPcsAt U tag ogStage Iin.pA) (hIH : RkPcsAt U tag ogStage Iin.pH)
    (hOA : RkPcsAt U tag ogStage Oout.pA) (hOH : RkPcsAt U tag ogStage Oout.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (htI : Iin.tag = tag) (htO : Oout.tag = tag) (htB : ∀ k, (bp k).tag = tag)
    (hfIA : 8 * Iin.pA.rows ≤ Lq) (hfIH : 8 * Iin.pH.rows ≤ Lq)
    (hfOA : 8 * Oout.pA.rows ≤ Lq) (hfOH : 8 * Oout.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (hfIM : 8 * (2 * pin.S + 4) ≤ Lq) (hfOM : 8 * (2 * pout.S + 4) ≤ Lq) (hfBM : ∀ k, 8 * (2 * (bp k).S + 4) ≤ Lq)
    (pXk : ∀ k, RtPcs (fun (s : ClsStmt Hdr) H root cl o t => bndOpen H s k root cl o t))
    (hXk : ∀ k, RkPcsAt U tag ogW16 (pXk k))
    (hwXk : ∀ k, k + 1 < Lb → wXk (k + 1) = (bp k).nOut + (bp (k + 1)).nIn + (pXk (k + 1)).rows)
    (hmXk : ∀ k, k + 1 < Lb → mXk (k + 1) = (pXk (k + 1)).m)
    (hfitXk : ∀ k, 8 * (pXk k).rows ≤ Lq)
    (hwX0 : wXk 0 = Iin.nOut + (bp 0).nIn + (pXk 0).rows) (hmX0 : mXk 0 = (pXk 0).m)
    (hOX : RkPcsAt U tag ogW16 Oout.pX)
    (hwXo : ∀ k, k + 1 = Lb → pout.wX = (bp k).nOut + Oout.nIn + Oout.pX.rows)
    (hfitXo : 8 * Oout.pX.rows ≤ Lq)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut)
    (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (hkIn : ∀ hd, (inc hd).lay.nFunctionals = kIn) (hkOut : ∀ hd v, (outc hd v).lay.nFunctionals = kOut)
    (base : ℕ → RkPart K Lq) (eL : ℕ)
    (hgX1 : (base 1).gX = rkAt ogW16 (pXk 0).rows ((RtRun.pf Rn).off 0 + 2))
    (hnX1 : (base 1).nX = Iin.nOut + (bp 0).nIn)
    (hgXk : ∀ k, k + 1 < Lb → (base (k + 1 + 1)).gX = rkAt ogW16 (pXk (k + 1)).rows ((RtRun.pf Rn).off (k + 1) + 2))
    (hnXk : ∀ k, k + 1 < Lb → (base (k + 1 + 1)).nX = (bp k).nOut + (bp (k + 1)).nIn)
    (hgXo : ∀ k, k + 1 = Lb → (base (k + 1 + 1)).gX = rkAt ogW16 Oout.pX.rows ((RtRun.pf Rn).off (k + 1) + 2))
    (hnXo : ∀ k, k + 1 = Lb → (base (k + 1 + 1)).nX = (bp k).nOut + Oout.nIn)
    (D : RtKData K Lq)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn))
    (hDe : D = ebData U tag Lq h64 key domain hs hL abRdIn (RtRun.pf Rn)
      (rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
        (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA
          (bp k).nH)
        (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH))
      (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hPkD : ShieldU1RunAtD tag dPos0 Pk Rp.blks Lb)
    (hoAK : ∀ k, k < Lb → (D.opA (k + 1)).lc = rowLog (Pk k) .a)
    (hoHK : ∀ k, k < Lb → (D.opH (k + 1)).lc = rowLog (Pk k) .h)
    (hoIK : ∀ k, k < Lb → (D.opX (k + 1)).lc = rowLog (Pk k) .inp)
    (hoOK : ∀ k, k < Lb → (D.opX (k + 1 + 1)).lc = rowLog (Pk k) .out)
    (hLb_eq : Lb = Rp.blks.length)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hWin : vdWin Vi ((Rn.tr G (A.run G)).take ((RtRun.pf Rn).off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : vdWout F ((Rn.tr G (A.run G)).take ((RtRun.pf Rn).off (Lb + 1) + pout.pre))
      = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hnoX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm (Rp.blks.length + 2)
      (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
    (hM : ¬ (rtKMW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm (Rp.blks.length + 2)
      (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G))) :
    ∀ k, k < Lb →
      RaTermAtB U key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (bwFslRun U tag Lq h64 Lb Pk (fun k => (bp k).S) D (RtRun.pf Rn) hoAK hoHK hoIK hoOK
          (shieldU1RunProg hPkD) (shieldU1RunPubs hPkD) k)
        G (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)) := by
  subst hDe
  intro k hk
  have hparts : (RtRun.pf Rn).parts.length = Lb + 2 := RtRun.parts_length Rn
  have hσ0 : Rn.σs[0]? = some (rtIncSeg inc incG cx0 pin) := by rw [hσ]; rfl
  have hσb : ∀ j, j < Lb → Rn.σs[j + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen j
      (rtBlockPart (Pk j) (bp j).S ((bp j).nA + (bp j).pA.rows) (bp j).pA.m ((bp j).nH + (bp j).pH.rows)
        (bp j).pH.m (wXk j) (gXk j) (mXk j))) :=
    fun j hj => by rw [hσ]; exact rx_getBlk _ _ _ _ j hj
  have hσo : Rn.σs[Lb + 1]? = some (rtOutcSeg outc outcG pout) := by rw [hσ]; exact rx_getOut _ _ _ _
  have hgXB : ∀ j, j ≤ Lb → (base (j + 1)).gX.ipos = (RtRun.pf Rn).off j + 2 := by
    intro j hj
    rcases j with _ | j'
    · rw [hgX1]; rfl
    · by_cases hlt : j' + 1 < Lb
      · rw [hgXk j' hlt]; rfl
      · have heq : j' + 1 = Lb := by omega
        rw [hgXo j' heq]; rfl
  have hX1 : ∀ i, 0 < i → i < (RtRun.pf Rn).parts.length →
      EbXW U tag Lq h64 key domain hs hL abRdIn i (rtW (RtRun.pf Rn).sqs)
        ((rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
          (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows
            (bp k).nA (bp k).nH)
          (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH)) i).gX
        ((rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
          (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows
            (bp k).nA (bp k).nH)
          (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH)) i).nX
        (fun hdr => rkPend (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) i hdr
          ++ (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb i hdr).claims.inp)
        ((RtRun.pf Rn).off i + ((RtRun.pf Rn).part i).oX) ((RtRun.pf Rn).off i + ((RtRun.pf Rn).part i).oBX)
        ((RtRun.pf Rn).off i + ((RtRun.pf Rn).part i).oX
          + (((rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
            (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows
              (bp k).nA (bp k).nH)
            (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH)) i).nX
          + ((rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
            (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows
              (bp k).nA (bp k).nH)
            (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH)) i).gX.rows))
        (A.runLog G).2 G (Rn.tr G (A.run G)) := by
    intro i hi0 hiL
    rcases i with _ | j
    · omega
    · rcases j with _ | j'
      · exact cb_hopX1_oneW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen Rn hv G
          (A.run G).1 (A.run G).2 hE Lb hLb1 pin inc incG cx0 Iin hσ0 (vdWin Vi) hWin bp _ hσb
          (fun s j => hgeo j s) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          pXk hXk hwX0 hmX0 hfitXk base _ _ _ hgX1 hnX1 (vdWout F) abRdIn outcG A (Prod.eta (A.run G)).symm hnoX
      · by_cases hlt : j' + 1 < Lb
        · exact cb_hopX1_midW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen Rn hv G
            (A.run G).1 (A.run G).2 hE Lb hLb bp _ hσb (fun s j => hgeo j s) (fun _ => rfl) (fun _ => rfl)
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) pXk hXk hwXk hmXk hfitXk base _ _ _ hgXk hnXk
            (vdWin Vi) (vdWout F) abRdIn incG outcG A (Prod.eta (A.run G)).symm hnoX j' hlt
        · have heq : j' + 1 = Lb := by omega
          rw [heq]
          exact cb_hopX1_lastW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen Rn hv G
            (A.run G).1 (A.run G).2 hE Lb hLb1 hLb bp _ hσb (fun s j => hgeo j s) pout outc outcG Oout hσo
            (vdWout F) hWout hOX hwXo hfitXo base _ _ _ hgXo hnXo (vdWin Vi) abRdIn incG A
            (Prod.eta (A.run G)).symm hnoX
  have hsl_argsN := bwFslRun_slotEvalN U hU hbij tag Lq h64 Lb Pk (fun j => (bp j).S) _ (RtRun.pf Rn)
    hoAK hoHK hoIK hoOK (shieldU1RunProg hPkD) (shieldU1RunPubs hPkD)
    (shieldU1Run_hN hPkD) (shieldU1Run_hdef hPkD) (shieldU1Run_hprog hPkD)
  have hev := bnd_hsl_evBN_of_argsW U tag h64 hs hL Lb preA preB start inc incG outc outcG Pk sgeom check paths
    digest bRows bLogN bndCheck bndOpen Rn cx0 pin pout bp wXk gXk mXk hσ abRdIn base
    (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
    (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH)
    (fun j => (bp j).S) (fun j => (Pk j).nFunctionals) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH)
    (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) (rxLsc lscIn lscOut Pk Lb) eL
    (bwFslRun U tag Lq h64 Lb Pk (fun j => (bp j).S) _ (RtRun.pf Rn) hoAK hoHK hoIK hoOK
      (shieldU1RunProg hPkD) (shieldU1RunPubs hPkD))
    hsl_argsN G (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)) k hk
  have e := wrCs_eq_B U tag Lq h64 key domain hs hL abRdIn (RtRun.pf Rn) base Lb
    (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
    (fun j => rxDblkG ogW16 (RtRun.pf Rn) j (bp j).S (Pk j).nFunctionals (bp j).pA.rows (bp j).pH.rows
      (bp j).nA (bp j).nH)
    (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH)
    (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) (rxLsc lscIn lscOut Pk Lb) eL
    (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)) k hgXB hk
  exact wr_termBN U hU key domain (Pk k) _ _ _ G (A.runLog G).2 _ _ _
    (fun j hj => ((bp k).hgeomL j hj).1)
    (Exec.Block.defineS_polyC (Pk k) (shieldU1RunProg hPkD k) (shieldU1RunPubs hPkD k) (shieldU1Run_hdef hPkD k hk))
    (fun hdr core bga rs acc T' hsa htr =>
      wr_hsem_accW U hbij tag h64 hs hL hL64 Lb preA preB start inc incG outc outcG Pk sgeom check paths digest
        bRows bLogN bndCheck bndOpen Rn hv cx0 pin pout Iin Oout bp wXk gXk mXk hσ hLb hgeo
        ogStage ogStage_ok (by show 256 ≤ 280; norm_num) hIA hIH hOA hOH hBA hBH htI htO htB
        hfIA hfIH hfOA hfOH hfBA hfBH hfIM hfOM hfBM (vdWin Vi) (vdWout F) lscIn lscOut mIn kIn kOut
        hlscIn hlscOut hmIn hkIn hkOut base abRdIn eL hD (Rp.blks.length + 2) (by omega) A G hE hWin hWout hnoX
        hX1 hA hM k hk hdr core bga rs acc T' hsa htr)
    (fun hdr core bga rs acc T' hsa htr => by
      have h2 := hev hdr core bga rs acc T' hsa htr
      rwa [← e] at h2)

include hU in
/-- **`hR0_blk` PROVED at W16U1 Shieldstral**: every `sx ∈ D.r0 (k + 1)` (`w16r2RelKs 0` and `[21, 22]`)
meets `RaDefAtB` once `¬ EvXR`, `¬ rtKMW.Dm`, `¬ rtKslW.Dm`. -/
theorem shdU1_hR0_blk
    {S0 : BlockShape} (Rp : ClassifyRunPublicP S0)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : (RtRun.pf Rn).Valid) (hLb : Lb ≤ 26)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k))
    (wXk gXk mXk : ℕ → ℕ)
    (hσ : RtRun.σs Rn = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (htB : ∀ k, (bp k).tag = tag) (hfBM : ∀ k, 8 * (2 * (bp k).S + 4) ≤ Lq)
    (hbpRows : ∀ k, k < Lb → (bp k).pA.rows = 2504 ∧ (bp k).pH.rows = 2606)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (IinA_rows IinH_rows Iin_nA Iin_nH OoutA_rows OoutH_rows Oout_nA Oout_nH : ℕ)
    (base : ℕ → RkPart K Lq) (eL : ℕ) (D : RtKData K Lq)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn))
    (hDe : D = ebData U tag Lq h64 key domain hs hL abRdIn (RtRun.pf Rn)
      (rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn IinA_rows IinH_rows Iin_nA Iin_nH mIn)
        (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA
          (bp k).nH)
        (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut OoutA_rows OoutH_rows Oout_nA Oout_nH))
      (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hPkD : ShieldU1RunAtD tag dPos0 Pk Rp.blks Lb)
    (hoAK : ∀ k, k < Lb → (D.opA (k + 1)).lc = rowLog (Pk k) .a)
    (hoHK : ∀ k, k < Lb → (D.opH (k + 1)).lc = rowLog (Pk k) .h)
    (hoIK : ∀ k, k < Lb → (D.opX (k + 1)).lc = rowLog (Pk k) .inp)
    (hoOK : ∀ k, k < Lb → (D.opX (k + 1 + 1)).lc = rowLog (Pk k) .out)
    (hslB : ∀ k, k < Lb → D.sls (k + 1) = blockSchedXB (Pk k) ((RtRun.pf Rn).off (k + 1) + 5)
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (bwFslRun U tag Lq h64 Lb Pk (fun k => (bp k).S) D (RtRun.pf Rn) hoAK hoHK hoIK hoOK
        (shieldU1RunProg hPkD) (shieldU1RunPubs hPkD) k))
    (hbBlk : ∀ k (hk : k < Lb), BlkLists (base (k + 1))
      (blkR0_u1 U tag h64 hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (D.opX (k + 1)) (D.opX (k + 1 + 1)) ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkR1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH0_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkLU_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))))
    (hLb_eq : Lb = Rp.blks.length)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hnoX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm (Rp.blks.length + 2)
      (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
    (hsl : ¬ (rtKslW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm (Rp.blks.length + 2)
      (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G))) :
    ∀ k, k < Lb → ∀ sx ∈ D.r0 (k + 1),
      RaDefAtB U key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G (A.runLog G).2
        (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)) sx := by
  intro k hk sx hsx
  have hr0_eq : D.r0 (k + 1) = (base (k + 1)).r0 := by
    rw [hDe]; exact rxPs_r0_blk base Lb _ _ _ hk
  rw [hr0_eq, (hbBlk k hk).hr0] at hsx
  obtain ⟨hP, hdef, hlc, hep14, -, -, -, hk21, hk22, -, hLay, -⟩ := shieldU1BlkAtD_spec hPkD k hk
  have hLy := shieldU1LyD_mem hPkD k hk
  have hsl23 : (Pk k).geom.slots.length = 23 := by rw [hP.hsl]; rfl
  obtain ⟨hrA, hrH⟩ := hbpRows k hk
  have hAg : (D.opA (k + 1)).h = 15 ∧ (D.opA (k + 1)).lc = 14 ∧ (D.opA (k + 1)).Q = 280
      ∧ (D.opA (k + 1)).e = 8052 ∧ (D.opA (k + 1)).rows = 2504 := by
    have hopA : D.opA (k + 1) = rkOpen U tag Lq h64 key domain hs hL
        (rkAt ogW16 2504 ((RtRun.pf Rn).off (k + 1) + 5)) (bp k).nA
        (fun hdr' => (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb (k + 1) hdr').claims.a)
        ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).oA + ((bp k).nA + 2504)) := by
      rw [hDe]
      show rkOpen U tag Lq h64 key domain hs hL _ _ _ _ = _
      rw [rxPs_blk base Lb _ _ _ k hk]
      simp only [rxSet, rxDblkG, hrA]
      rfl
    rw [hopA]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hHg : (D.opH (k + 1)).h = 15 ∧ (D.opH (k + 1)).lc = 14 ∧ (D.opH (k + 1)).Q = 280
      ∧ (D.opH (k + 1)).e = 8052 ∧ (D.opH (k + 1)).rows = 2606 := by
    have hopH : D.opH (k + 1) = rkOpen U tag Lq h64 key domain hs hL
        (rkAt ogW16 2606 ((RtRun.pf Rn).off (k + 1) + (5 + 7))) (bp k).nH
        (fun hdr' => (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb (k + 1) hdr').claims.h
          ++ [rxLsc lscIn lscOut Pk Lb (k + 1)])
        ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).oH + ((bp k).nH + 2606)) := by
      rw [hDe]
      show rkOpen U tag Lq h64 key domain hs hL _ _ _ _ = _
      rw [rxPs_blk base Lb _ _ _ k hk]
      simp only [rxSet, rxDblkG, hrH]
      rfl
    rw [hopH]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases List.mem_append.mp hsx with hrel | hio
  · obtain ⟨s, hs0, rfl⟩ := List.mem_map.mp hrel
    refine ⟨_, _, s, rfl, fun hdr core bga rs acc T' hsa _ htr => ?_⟩
    have hs23 : s < (Pk k).geom.slots.length := by
      rw [hsl23]; exact (Exec.Block.w16r2RelKs_facts 0 (by norm_num)).2 s hs0
    obtain ⟨-, -, -, hslots_tr⟩ := blk_trace_at_slot key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G
      (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa _ htr
    obtain ⟨⟨r, hr⟩, -, -⟩ := hslots_tr s hs23
    refine ⟨r, hr, ?_⟩
    by_cases hhost : s ∈ algHosts
    · obtain ⟨df, hdf, -, -, hst_s, hho_s⟩ :=
        blk_unmask_at_run_u1 h64 U hU hbij tag dPos0 key domain hs hL hL64 Lb hLb preA preB start inc incG outc outcG
          Pk sgeom check paths digest bRows bLogN bndCheck bndOpen Rn hv cx0 pin pout bp wXk gXk mXk hσ hgeo
          htB hfBM Vi F lscIn lscOut mIn kIn kOut _ _ _ _ _ _ _ _ base eL D hD hDe hPkD
          hoAK hoHK hoIK hoOK hslB A G hE hnoX (Rp.blks.length + 2) (by omega) hM hsl k hk _ _ hdef
          hdr core bga rs acc T' hsa htr s r hr
      rcases hsa.2.2.2 with ⟨hsh', t'', hbs''⟩
      obtain ⟨-, hall_fns⟩ := blockSlots_fns (liftH G) (Pk k) core _ bga rs acc t'' hbs''
      have hslots_kind : ∀ j r', rs[j]? = some r' →
          ∃ df', (Pk k).define j (histOf bga.1 bga.2.1 bga.2.2 (rs.take j)) r'.draws = .ok df'
            ∧ ((Pk k).kind j = SlotKind.host ↔ df'.hosted ≠ []) := by
        intro j r' hr'
        have hjc : j < core.slots.length := by
          obtain ⟨-, -, hrslen, -⟩ := blk_trace_at_slot key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G
            (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa _ htr
          rw [hsh'.1, ← hrslen]
          exact (List.getElem?_eq_some_iff.mp hr').1
        obtain ⟨sp', hsp'⟩ : ∃ sp', core.slots[j]? = some sp' := ⟨_, List.getElem?_eq_getElem hjc⟩
        obtain ⟨df', hdf', -, -, -, hkind', -⟩ := hall_fns j sp' r' hsp' hr'
        exact ⟨df', hdf', hkind'⟩
      have hcn := Exec.Block.Join.W16U1.Dzc.shieldExportU1_cn_lt (shieldU1LyD hPkD k hk) hLy
      have hf_dXof := formAt_hosts_u1_raw U hU (card_K_gt K)
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (Pk k) hP.hdr hP.hsl (shieldU1LyD hPkD k hk).cnA (shieldU1LyD hPkD k hk).cnM hcn.1 hcn.2
        (shieldU1IoInD hPkD k hk) (shieldU1IoOutD hPkD k hk)
        (pubsU1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
          (shieldShape (shieldU1LyD hPkD k hk)).nG)
        hdef (blkDof_u1 tag hL20 (Pk k) hlc)
        (fun cu' rt' => dXof_base_w16U1 tag hL20 (Pk k) hlc rE0 QE0 XE0 cu' rt')
        (by show 0 < (Pk k).logCols; rw [hlc]; norm_num)
        (precR_shieldU1 _ hLy) hLay (pubR_of_u1 U hU (shieldU1PbD hPkD k hk)
          (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk) (shieldShape (shieldU1LyD hPkD k hk)).nG)
        (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
        (rootsOf core) bga rs hslots_kind s hhost
      have hsame_k := dArgs_sameAH_dXof_u1 tag h64 hL20 (Pk k) hlc
        (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1)) (D.opX (k + 1 + 1))
        hAg.1 hAg.2.1 hAg.2.2.1 hAg.2.2.2.1 hAg.2.2.2.2
        hHg.1 hHg.2.1 hHg.2.2.1 hHg.2.2.2.1 hHg.2.2.2.2
        (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk) rE0 QE0 XE0
        (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
        (rootsOf core)
        (hdrX (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2
          ((RtRun.pf Rn).off (k + 1) + 5) (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
        ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2)
      have hs21 : s < 21 := by
        simp only [algHosts, List.mem_cons, List.not_mem_nil, or_false] at hhost
        omega
      have hf_dArgs := formAt_congr_poly U (Pk k) _ _ _ bga rs s
        (polyS_congr_ah_u1 U (Pk k) hsame_k _ _ _ _ _ s hs21 _)
        (fun r' df' _ hdf' hk' hmem' =>
          polyS_congr_ah_u1 U (Pk k) hsame_k _ _ _ _ _ hk'.1
            (progW16_shieldU1_hosted_lt21 _ _ _ _ s _ _ _ df' (hdef ▸ hdf') hk' hmem') _)
        hf_dXof
      exact formAt_vanish U (Pk k) _ _ bga rs s r df hr hdf hst_s hho_s hf_dArgs
    · rcases relKs0_rest s hs0 hhost with rfl | rfl | rfl <;> rfl
  · obtain ⟨s, hsio, rfl⟩ := List.mem_map.mp hio
    refine ⟨_, _, s, rfl, fun hdr core bga rs acc T' hsa _ htr => ?_⟩
    have hs23 : s < (Pk k).geom.slots.length := by
      rw [hsl23]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsio; omega
    obtain ⟨-, -, -, hslots_tr⟩ := blk_trace_at_slot key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G
      (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa _ htr
    obtain ⟨⟨r, hr⟩, -, -⟩ := hslots_tr s hs23
    obtain ⟨df, hdf, -, -, hst_s, hho_s⟩ :=
      blk_unmask_at_run_u1 h64 U hU hbij tag dPos0 key domain hs hL hL64 Lb hLb preA preB start inc incG outc outcG
        Pk sgeom check paths digest bRows bLogN bndCheck bndOpen Rn hv cx0 pin pout bp wXk gXk mXk hσ hgeo
        htB hfBM Vi F lscIn lscOut mIn kIn kOut _ _ _ _ _ _ _ _ base eL D hD hDe hPkD
        hoAK hoHK hoIK hoOK hslB A G hE hnoX (Rp.blks.length + 2) (by omega) hM hsl k hk _ _ hdef
        hdr core bga rs acc T' hsa htr s r hr
    refine ⟨r, hr, ?_⟩
    have hf_io := formAt_ioDefSchedB_u1 U tag h64 hL20
      (shieldU1LyD hPkD k hk).cnA (shieldU1LyD hPkD k hk).cnM (Pk k) _ hP
      hlc hep14 hk21 hk22 (shieldU1IoInD hPkD k hk) (shieldU1IoOutD hPkD k hk)
      (pubsU1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (shieldShape (shieldU1LyD hPkD k hk)).nG)
      (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1)) (D.opX (k + 1 + 1))
      hAg.1 hAg.2.1 hAg.2.2.1 hAg.2.2.2.1 hAg.2.2.2.2
      hHg.1 hHg.2.1 hHg.2.2.1 hHg.2.2.2.1 hHg.2.2.2.2
      (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk) rE0 QE0 XE0
      (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
      (rootsOf core)
      (hdrX (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2
        ((RtRun.pf Rn).off (k + 1) + 5) (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
      ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2) bga rs s hsio
    exact formAt_vanish U (Pk k) _ _ bga rs s r df hr hdf hst_s hho_s hf_io

/-- **`hR1_blk` PROVED at W16U1 Shieldstral**: every `sx ∈ D.r1 (k + 1)` (`w16r2RelKs 1`) meets `RaDefAtB`
once `¬ rtKR0W.Dm` holds (`algSp_van1`). -/
theorem shdU1_hR1_blk
    {S0 : BlockShape} (Rp : ClassifyRunPublicP S0)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : (RtRun.pf Rn).Valid) (bp : ∀ k, RtBlk Lq (Pk k))
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (IinA_rows IinH_rows Iin_nA Iin_nH OoutA_rows OoutH_rows Oout_nA Oout_nH : ℕ)
    (pin pout : RtPart)
    (base : ℕ → RkPart K Lq) (eL : ℕ) (D : RtKData K Lq)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn))
    (hDe : D = ebData U tag Lq h64 key domain hs hL abRdIn (RtRun.pf Rn)
      (rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn IinA_rows IinH_rows Iin_nA Iin_nH mIn)
        (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA
          (bp k).nH)
        (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut OoutA_rows OoutH_rows Oout_nA Oout_nH))
      (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hPkD : ShieldU1RunAtD tag dPos0 Pk Rp.blks Lb)
    (hbBlk : ∀ k (hk : k < Lb), BlkLists (base (k + 1))
      (blkR0_u1 U tag h64 hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (D.opX (k + 1)) (D.opX (k + 1 + 1)) ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkR1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH0_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkLU_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))))
    (hLb_eq : Lb = Rp.blks.length)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hR0 : ¬ (rtKR0W key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm (Rp.blks.length + 2)
      (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G))) :
    ∀ k, k < Lb → ∀ sx ∈ D.r1 (k + 1),
      RaDefAtB U key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G (A.runLog G).2
        (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)) sx := by
  intro k hk sx hsx
  have hr1_eq : D.r1 (k + 1) = (base (k + 1)).r1 := by
    rw [hDe]; exact rxPs_r1_blk base Lb _ _ _ hk
  rw [hr1_eq, (hbBlk k hk).hr1] at hsx
  obtain ⟨s, hs1, rfl⟩ := List.mem_map.mp hsx
  obtain ⟨hP, -, hlc, -⟩ := shieldU1BlkAtD_spec hPkD k hk
  have hsl23 : (Pk k).geom.slots.length = 23 := by rw [hP.hsl]; rfl
  have hparts : (RtRun.pf Rn).parts.length = Lb + 2 := RtRun.parts_length Rn
  refine ⟨_, _, s, rfl, fun hdr core bga rs acc T' hsa _ htr => ?_⟩
  have hs23 : s < (Pk k).geom.slots.length := by
    rw [hsl23]; exact (Exec.Block.w16r2RelKs_facts 1 (by norm_num)).2 s hs1
  obtain ⟨-, -, -, hslots_tr⟩ := blk_trace_at_slot key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G
    (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa _ htr
  obtain ⟨⟨r, hr⟩, -, -⟩ := hslots_tr s hs23
  refine ⟨r, hr, ?_⟩
  have hgd0 : SchedGd (w16r2DR (Pk k) (algSp U
      (algShapeU1 (Pk k) hP.hdr)
      (blkAlgDt_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) hP.hdr hlc
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk))
      (card_K_gt K)) 0)
      (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
      (rootsOf core) bga rs := by
    intro s0 hs0
    have hs0_23 : s0 < (Pk k).geom.slots.length := by
      rw [hsl23]; exact (Exec.Block.w16r2RelKs_facts 0 (by norm_num)).2 s0 hs0
    have hmem0 : blkRelSq_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) hP.hdr hlc
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) 0 s0 ∈ D.r0 (k + 1) := by
      have hr0_eq : D.r0 (k + 1) = (base (k + 1)).r0 := by rw [hDe]; exact rxPs_r0_blk base Lb _ _ _ hk
      rw [hr0_eq, (hbBlk k hk).hr0]
      exact List.mem_append_left _ (List.mem_map_of_mem hs0)
    have hvan0 := blk_defSqB_entW key domain hs hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij 80 (80 * 451) D.r0 hD.r0
      (Rp.blks.length + 2) (k + 1) (by omega) (by omega) (A.runLog G).2 _ hR0 (Pk k)
      ((RtRun.pf Rn).off (k + 1) + 5) G (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1)
      hdr core bga rs acc T' hsa htr _ _ s0 hs0_23 hmem0
    exact (algSp U _ _ (card_K_gt K) 0 _ _ s0 _).hΦ hvan0
  exact algSp_van1 U _ _ (card_K_gt K) _ _ bga rs hgd0 s hs1 r hr

/-- **`hH0_blk` PROVED at W16U1 Shieldstral**: every `sx ∈ D.h0 (k + 1)` (`w16r2RelKs 2` and `w16r2RelKs 3`)
meets `RaDefAtB` once `¬ rtKR1W.Dm` holds (`algSp_van2`, `algSp_van3`). -/
theorem shdU1_hH0_blk
    {S0 : BlockShape} (Rp : ClassifyRunPublicP S0)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : (RtRun.pf Rn).Valid) (bp : ∀ k, RtBlk Lq (Pk k))
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (IinA_rows IinH_rows Iin_nA Iin_nH OoutA_rows OoutH_rows Oout_nA Oout_nH : ℕ)
    (pin pout : RtPart)
    (base : ℕ → RkPart K Lq) (eL : ℕ) (D : RtKData K Lq)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn))
    (hDe : D = ebData U tag Lq h64 key domain hs hL abRdIn (RtRun.pf Rn)
      (rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn IinA_rows IinH_rows Iin_nA Iin_nH mIn)
        (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA
          (bp k).nH)
        (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut OoutA_rows OoutH_rows Oout_nA Oout_nH))
      (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hPkD : ShieldU1RunAtD tag dPos0 Pk Rp.blks Lb)
    (hbBlk : ∀ k (hk : k < Lb), BlkLists (base (k + 1))
      (blkR0_u1 U tag h64 hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (D.opX (k + 1)) (D.opX (k + 1 + 1)) ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkR1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH0_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkLU_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))))
    (hLb_eq : Lb = Rp.blks.length)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hR1 : ¬ (rtKR1W key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm (Rp.blks.length + 2)
      (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G))) :
    ∀ k, k < Lb → ∀ sx ∈ D.h0 (k + 1),
      RaDefAtB U key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G (A.runLog G).2
        (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)) sx := by
  intro k hk sx hsx
  have hh0_eq : D.h0 (k + 1) = (base (k + 1)).h0 := by
    rw [hDe]; exact rxPs_h0_blk base Lb _ _ _ hk
  rw [hh0_eq, (hbBlk k hk).hh0] at hsx
  obtain ⟨hP, -, hlc, -⟩ := shieldU1BlkAtD_spec hPkD k hk
  have hsl23 : (Pk k).geom.slots.length = 23 := by rw [hP.hsl]; rfl
  have hparts : (RtRun.pf Rn).parts.length = Lb + 2 := RtRun.parts_length Rn
  have hgd1_of : ∀ hdr core bga rs acc T',
      Exec.Block.SlotsAcc key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G (hdr, core) bga rs acc →
      rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)
        = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Exec.Block.allOps (Pk k) (hdr, core) ++ T') →
      SchedGd (w16r2DR (Pk k) (algSp U
        (algShapeU1 (Pk k) hP.hdr)
        (blkAlgDt_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) hP.hdr hlc
          (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk))
        (card_K_gt K)) 1)
        (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
        (rootsOf core) bga rs := by
    intro hdr core bga rs acc T' hsa htr s1 hs1
    have hs1_23 : s1 < (Pk k).geom.slots.length := by
      rw [hsl23]; exact (Exec.Block.w16r2RelKs_facts 1 (by norm_num)).2 s1 hs1
    have hmem1 : blkRelSq_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) hP.hdr hlc
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) 1 s1 ∈ D.r1 (k + 1) := by
      have hr1_eq : D.r1 (k + 1) = (base (k + 1)).r1 := by rw [hDe]; exact rxPs_r1_blk base Lb _ _ _ hk
      rw [hr1_eq, (hbBlk k hk).hr1]
      exact List.mem_map_of_mem hs1
    have hvan1 := blk_defSqB_entW key domain hs hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij 80 (80 * 451) D.r1 hD.r1
      (Rp.blks.length + 2) (k + 1) (by omega) (by omega) (A.runLog G).2 _ hR1 (Pk k)
      ((RtRun.pf Rn).off (k + 1) + 5) G (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1)
      hdr core bga rs acc T' hsa htr _ _ s1 hs1_23 hmem1
    exact (algSp U _ _ (card_K_gt K) 1 _ _ s1 _).hΦ hvan1
  simp only [blkH0_u1, List.mem_cons, List.not_mem_nil, or_false] at hsx
  rcases hsx with rfl | rfl | rfl
  · refine ⟨_, _, 5, rfl, fun hdr core bga rs acc T' hsa _ htr => ?_⟩
    obtain ⟨-, -, -, hslots_tr⟩ := blk_trace_at_slot key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G
      (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa _ htr
    obtain ⟨⟨r, hr⟩, -, -⟩ := hslots_tr 5 (by rw [hsl23]; norm_num)
    exact ⟨r, hr, algSp_van2 U _ _ (card_K_gt K) _ _ bga rs (hgd1_of hdr core bga rs acc T' hsa htr) 5
      (show 5 ∈ w16r2RelKs 2 by decide) r hr⟩
  · refine ⟨_, _, 5, rfl, fun hdr core bga rs acc T' hsa _ htr => ?_⟩
    obtain ⟨-, -, -, hslots_tr⟩ := blk_trace_at_slot key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G
      (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa _ htr
    obtain ⟨⟨r, hr⟩, -, -⟩ := hslots_tr 5 (by rw [hsl23]; norm_num)
    exact ⟨r, hr, algSp_van3 U _ _ (card_K_gt K) _ _ bga rs (hgd1_of hdr core bga rs acc T' hsa htr) 5
      (show 5 ∈ w16r2RelKs 3 by decide) r hr⟩
  · refine ⟨_, _, 11, rfl, fun hdr core bga rs acc T' hsa _ htr => ?_⟩
    obtain ⟨-, -, -, hslots_tr⟩ := blk_trace_at_slot key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G
      (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa _ htr
    obtain ⟨⟨r, hr⟩, -, -⟩ := hslots_tr 11 (by rw [hsl23]; norm_num)
    exact ⟨r, hr, algSp_van2 U _ _ (card_K_gt K) _ _ bga rs (hgd1_of hdr core bga rs acc T' hsa htr) 11
      (show 11 ∈ w16r2RelKs 2 by decide) r hr⟩

include hU in
/-- **`hH1_blk` PROVED at W16U1 Shieldstral**: every `sx ∈ D.h1 (k + 1)` (`w16r2RelKs 0` on `spHU1`) meets
`RaDefAtB` once `¬ EvXR`, `¬ rtKMW.Dm`, `¬ rtKslW.Dm` (`helperU1_formAt_pubs`). -/
theorem shdU1_hH1_blk
    {S0 : BlockShape} (Rp : ClassifyRunPublicP S0)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : (RtRun.pf Rn).Valid) (hLb : Lb ≤ 26)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k))
    (wXk gXk mXk : ℕ → ℕ)
    (hσ : RtRun.σs Rn = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (htB : ∀ k, (bp k).tag = tag) (hfBM : ∀ k, 8 * (2 * (bp k).S + 4) ≤ Lq)
    (hbpRows : ∀ k, k < Lb → (bp k).pA.rows = 2504 ∧ (bp k).pH.rows = 2606)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (IinA_rows IinH_rows Iin_nA Iin_nH OoutA_rows OoutH_rows Oout_nA Oout_nH : ℕ)
    (base : ℕ → RkPart K Lq) (eL : ℕ) (D : RtKData K Lq)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn))
    (hDe : D = ebData U tag Lq h64 key domain hs hL abRdIn (RtRun.pf Rn)
      (rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn IinA_rows IinH_rows Iin_nA Iin_nH mIn)
        (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA
          (bp k).nH)
        (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut OoutA_rows OoutH_rows Oout_nA Oout_nH))
      (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hPkD : ShieldU1RunAtD tag dPos0 Pk Rp.blks Lb)
    (hoAK : ∀ k, k < Lb → (D.opA (k + 1)).lc = rowLog (Pk k) .a)
    (hoHK : ∀ k, k < Lb → (D.opH (k + 1)).lc = rowLog (Pk k) .h)
    (hoIK : ∀ k, k < Lb → (D.opX (k + 1)).lc = rowLog (Pk k) .inp)
    (hoOK : ∀ k, k < Lb → (D.opX (k + 1 + 1)).lc = rowLog (Pk k) .out)
    (hslB : ∀ k, k < Lb → D.sls (k + 1) = blockSchedXB (Pk k) ((RtRun.pf Rn).off (k + 1) + 5)
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (bwFslRun U tag Lq h64 Lb Pk (fun k => (bp k).S) D (RtRun.pf Rn) hoAK hoHK hoIK hoOK
        (shieldU1RunProg hPkD) (shieldU1RunPubs hPkD) k))
    (hbBlk : ∀ k (hk : k < Lb), BlkLists (base (k + 1))
      (blkR0_u1 U tag h64 hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (D.opX (k + 1)) (D.opX (k + 1 + 1)) ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkR1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH0_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkLU_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))))
    (hLb_eq : Lb = Rp.blks.length)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hnoX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm (Rp.blks.length + 2)
      (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
    (hsl : ¬ (rtKslW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm (Rp.blks.length + 2)
      (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G))) :
    ∀ k, k < Lb → ∀ sx ∈ D.h1 (k + 1),
      RaDefAtB U key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G (A.runLog G).2
        (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)) sx := by
  intro k hk sx hsx
  have hh1_eq : D.h1 (k + 1) = (base (k + 1)).h1 := by
    rw [hDe]; exact rxPs_h1_blk base Lb _ _ _ hk
  rw [hh1_eq, (hbBlk k hk).hh1] at hsx
  obtain ⟨s, hs0, rfl⟩ := List.mem_map.mp hsx
  obtain ⟨hP, hdef, hlc, -, hk3, hk19, hk20, -, -, -, hLay, -⟩ := shieldU1BlkAtD_spec hPkD k hk
  have hLy := shieldU1LyD_mem hPkD k hk
  have hsl23 : (Pk k).geom.slots.length = 23 := by rw [hP.hsl]; rfl
  obtain ⟨hrA, hrH⟩ := hbpRows k hk
  have hAg : (D.opA (k + 1)).h = 15 ∧ (D.opA (k + 1)).lc = 14 ∧ (D.opA (k + 1)).Q = 280
      ∧ (D.opA (k + 1)).e = 8052 ∧ (D.opA (k + 1)).rows = 2504 := by
    have hopA : D.opA (k + 1) = rkOpen U tag Lq h64 key domain hs hL
        (rkAt ogW16 2504 ((RtRun.pf Rn).off (k + 1) + 5)) (bp k).nA
        (fun hdr' => (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb (k + 1) hdr').claims.a)
        ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).oA + ((bp k).nA + 2504)) := by
      rw [hDe]
      show rkOpen U tag Lq h64 key domain hs hL _ _ _ _ = _
      rw [rxPs_blk base Lb _ _ _ k hk]
      simp only [rxSet, rxDblkG, hrA]
      rfl
    rw [hopA]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hHg : (D.opH (k + 1)).h = 15 ∧ (D.opH (k + 1)).lc = 14 ∧ (D.opH (k + 1)).Q = 280
      ∧ (D.opH (k + 1)).e = 8052 ∧ (D.opH (k + 1)).rows = 2606 := by
    have hopH : D.opH (k + 1) = rkOpen U tag Lq h64 key domain hs hL
        (rkAt ogW16 2606 ((RtRun.pf Rn).off (k + 1) + (5 + 7))) (bp k).nH
        (fun hdr' => (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb (k + 1) hdr').claims.h
          ++ [rxLsc lscIn lscOut Pk Lb (k + 1)])
        ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).oH + ((bp k).nH + 2606)) := by
      rw [hDe]
      show rkOpen U tag Lq h64 key domain hs hL _ _ _ _ = _
      rw [rxPs_blk base Lb _ _ _ k hk]
      simp only [rxSet, rxDblkG, hrH]
      rfl
    rw [hopH]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨_, _, s, rfl, fun hdr core bga rs acc T' hsa _ htr => ?_⟩
  have hs23 : s < (Pk k).geom.slots.length := by
    rw [hsl23]; exact (Exec.Block.w16r2RelKs_facts 0 (by norm_num)).2 s hs0
  obtain ⟨-, -, -, hslots_tr⟩ := blk_trace_at_slot key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G
    (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa _ htr
  obtain ⟨⟨r, hr⟩, -, -⟩ := hslots_tr s hs23
  obtain ⟨df, hdf, -, -, hst_s, hho_s⟩ :=
    blk_unmask_at_run_u1 h64 U hU hbij tag dPos0 key domain hs hL hL64 Lb hLb preA preB start inc incG outc outcG
      Pk sgeom check paths digest bRows bLogN bndCheck bndOpen Rn hv cx0 pin pout bp wXk gXk mXk hσ hgeo
      htB hfBM Vi F lscIn lscOut mIn kIn kOut _ _ _ _ _ _ _ _ base eL D hD hDe hPkD
      hoAK hoHK hoIK hoOK hslB A G hE hnoX (Rp.blks.length + 2) (by omega) hM hsl k hk _ _ hdef
      hdr core bga rs acc T' hsa htr s r hr
  refine ⟨r, hr, ?_⟩
  rcases hsa.2.2.2 with ⟨hsh', t'', hbs''⟩
  obtain ⟨-, hall_fns⟩ := blockSlots_fns (liftH G) (Pk k) core _ bga rs acc t'' hbs''
  have hslots_kind : ∀ j r', rs[j]? = some r' →
      ∃ df', (Pk k).define j (histOf bga.1 bga.2.1 bga.2.2 (rs.take j)) r'.draws = .ok df'
        ∧ ((Pk k).kind j = SlotKind.host ↔ df'.hosted ≠ []) := by
    intro j r' hr'
    have hjc : j < core.slots.length := by
      obtain ⟨-, -, hrslen, -⟩ := blk_trace_at_slot key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G
        (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa _ htr
      rw [hsh'.1, ← hrslen]
      exact (List.getElem?_eq_some_iff.mp hr').1
    obtain ⟨sp', hsp'⟩ : ∃ sp', core.slots[j]? = some sp' := ⟨_, List.getElem?_eq_getElem hjc⟩
    obtain ⟨df', hdf', -, -, -, hkind', -⟩ := hall_fns j sp' r' hsp' hr'
    exact ⟨df', hdf', hkind'⟩
  have hcn := Exec.Block.Join.W16U1.Dzc.shieldExportU1_cn_lt (shieldU1LyD hPkD k hk) hLy
  have hhosts_dXof := formAt_hosts_u1_raw U hU (card_K_gt K)
    (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
    (Pk k) hP.hdr hP.hsl (shieldU1LyD hPkD k hk).cnA (shieldU1LyD hPkD k hk).cnM hcn.1 hcn.2
    (shieldU1IoInD hPkD k hk) (shieldU1IoOutD hPkD k hk)
    (pubsU1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
      (shieldShape (shieldU1LyD hPkD k hk)).nG)
    hdef (blkDof_u1 tag hL20 (Pk k) hlc)
    (fun cu' rt' => dXof_base_w16U1 tag hL20 (Pk k) hlc rE0 QE0 XE0 cu' rt')
    (by show 0 < (Pk k).logCols; rw [hlc]; norm_num)
    (precR_shieldU1 _ hLy) hLay (pubR_of_u1 U hU (shieldU1PbD hPkD k hk)
      (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk) (shieldShape (shieldU1LyD hPkD k hk)).nG)
    (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
    (rootsOf core) bga rs hslots_kind
  have hf_help := helperU1_formAt_pubs U (card_K_gt K) (Pk k) hP.hdr
    (algShapeU1 (Pk k) hP.hdr)
    (blkAlgDt_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) hP.hdr hlc
      (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk))
    (blkDof_u1 tag hL20 (Pk k) hlc)
    (shieldU1PbD hPkD k hk) (shieldShape (shieldU1LyD hPkD k hk)).nG
    hU hP.hsl (shieldU1LyD hPkD k hk).cnA (shieldU1LyD hPkD k hk).cnM
    (shieldU1IoInD hPkD k hk) (shieldU1IoOutD hPkD k hk)
    (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
    (by show 0 < (Pk k).logCols; rw [hlc]; norm_num) hk3 hk19 hk20
    (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
    (rootsOf core) bga rs hhosts_dXof s hs0
  have hsame_k := dArgs_sameAH_dXof_u1 tag h64 hL20 (Pk k) hlc
    (D.opA (k + 1)) (D.opH (k + 1)) (D.opX (k + 1)) (D.opX (k + 1 + 1))
    hAg.1 hAg.2.1 hAg.2.2.1 hAg.2.2.2.1 hAg.2.2.2.2
    hHg.1 hHg.2.1 hHg.2.2.1 hHg.2.2.2.1 hHg.2.2.2.2
    (hoAK k hk) (hoHK k hk) (hoIK k hk) (hoOK k hk) rE0 QE0 XE0
    (cuts3 (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2 (rootsOf core))
    (rootsOf core)
    (hdrX (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (A.runLog G).2
      ((RtRun.pf Rn).off (k + 1) + 5) (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
    ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2)
  have hs21 : s < 21 := by
    simp only [w16r2RelKs, List.mem_cons, List.not_mem_nil, or_false] at hs0
    omega
  have hf_dArgs := formAt_congr_poly U (Pk k) _ _ _ bga rs s
    (polyS_congr_ah_u1 U (Pk k) hsame_k _ _ _ _ _ s hs21 _)
    (fun r' df' _ hdf' hk' hmem' =>
      polyS_congr_ah_u1 U (Pk k) hsame_k _ _ _ _ _ hk'.1
        (progW16_shieldU1_hosted_lt21 _ _ _ _ s _ _ _ df' (hdef ▸ hdf') hk' hmem') _)
    hf_help
  exact formAt_vanish U (Pk k) _ _ bga rs s r df hr hdf hst_s hho_s hf_dArgs

omit [Fintype K] [DecidableEq K] in
/-- **Run-level W16U1 `AlkL` across `k : ℕ`** (over fixed index types `SgIxU1`, `PrIxU1`). -/
noncomputable def shdU1_AlkL {S0 : BlockShape} {blks : List (RunBlock S0)}
    (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ)
    (cr : List (QB Lq × Dig) × Option (List UInt8)) :
    SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K :=
  if hk : k < Lb then
    AlkU1B U (Pk k) (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
      (dofAU1B tag hL20 (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1 rE0 QE0 XE0) cr
  else fun _ => ⟨0, 0, 0, 0⟩

omit [Fintype K] [DecidableEq K] in
/-- **Run-level W16U1 `TL` across `k : ℕ`** (over fixed index type `TbIxU1`). -/
noncomputable def shdU1_TL {S0 : BlockShape} {blks : List (RunBlock S0)}
    (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) : TbIxU1 → Tup K :=
  if hk : k < Lb then
    TU1 (K := K) (shieldU1PbD hPkD k hk) (shieldShape (shieldU1LyD hPkD k hk)).nG
  else fun _ => ⟨0, 0, 0, 0⟩

omit [Fintype K] [DecidableEq K] in
/-- **Run-level W16U1 `mlkL` across `k : ℕ`** (over fixed index type `TbIxU1`). -/
noncomputable def shdU1_MlkL {S0 : BlockShape} {blks : List (RunBlock S0)}
    (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ)
    (cr : List (QB Lq × Dig) × Option (List UInt8)) : TbIxU1 → K :=
  if hk : k < Lb then
    mlkU1B U (Pk k) (dofAU1B tag hL20 (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1 rE0 QE0 XE0) cr
  else fun _ => 0

include hU in
/-- **`hLU_blk` PROVED at W16U1 Shieldstral**: every `sx ∈ D.lu (k + 1)` meets `RaLkAtB` once `¬ EvXR`,
`¬ rtKAW.Dm`, `¬ rtKH1W.Dm` (`hgdU1_of`, `dtU1_cl_xc`, `rx_blk_opHW`, `wr_ndAW`, `wr_rkOpen_sem`,
`logupSumW16_cfgU1`, `hhr_core_u1`). -/
theorem shdU1_hLU_blk
    {S0 : BlockShape} (Rp : ClassifyRunPublicP S0)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : (RtRun.pf Rn).Valid) (hLb : Lb ≤ 26)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k))
    (wXk gXk mXk : ℕ → ℕ)
    (hσ : RtRun.σs Rn = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (hbpRows : ∀ k, k < Lb → (bp k).pA.rows = 2504 ∧ (bp k).pH.rows = 2606)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (IinA_rows IinH_rows Iin_nA Iin_nH OoutA_rows OoutH_rows Oout_nA Oout_nH : ℕ)
    (base : ℕ → RkPart K Lq) (eL : ℕ) (D : RtKData K Lq)
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn))
    (hDe : D = ebData U tag Lq h64 key domain hs hL abRdIn (RtRun.pf Rn)
      (rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn IinA_rows IinH_rows Iin_nA Iin_nH mIn)
        (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA
          (bp k).nH)
        (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut OoutA_rows OoutH_rows Oout_nA Oout_nH))
      (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hPkD : ShieldU1RunAtD tag dPos0 Pk Rp.blks Lb)
    (hbBlk : ∀ k (hk : k < Lb), BlkLists (base (k + 1))
      (blkR0_u1 U tag h64 hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (D.opX (k + 1)) (D.opX (k + 1 + 1)) ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkR1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH0_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkLU_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))))
    (hLb_eq : Lb = Rp.blks.length)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hnoX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hA : ¬ (rtKAW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm (Rp.blks.length + 2)
      (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)))
    (hH1 : ¬ (rtKH1W key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD).Dm (Rp.blks.length + 2)
      (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G))) :
    ∀ k, k < Lb → ∀ sx ∈ D.lu (k + 1),
      RaLkAtB U key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (shdU1_AlkL hL20 U tag dPos0 Lb Pk hPkD k)
        (shdU1_TL tag dPos0 Lb Pk hPkD k)
        (shdU1_MlkL hL20 U tag dPos0 Lb Pk hPkD k)
        G (A.runLog G).2 (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)) sx := by
  intro k hk sx hsx
  have hlu_eq : D.lu (k + 1) = (base (k + 1)).lu := by
    rw [hDe]; exact rxPs_lu_blk base Lb _ _ _ hk
  rw [hlu_eq, (hbBlk k hk).hlu] at hsx
  simp only [blkLU_u1, List.mem_singleton] at hsx
  have hAlk_eq : shdU1_AlkL hL20 U tag dPos0 Lb Pk hPkD k
      = AlkU1B U (Pk k) (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
          (dofAU1B tag hL20 (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1 rE0 QE0 XE0) := by
    funext cr; exact dite_eq_left hk
  have hT_eq : shdU1_TL (K := K) tag dPos0 Lb Pk hPkD k
      = TU1 (K := K) (shieldU1PbD hPkD k hk) (shieldShape (shieldU1LyD hPkD k hk)).nG :=
    dite_eq_left hk
  have hMlk_eq : shdU1_MlkL hL20 U tag dPos0 Lb Pk hPkD k
      = mlkU1B U (Pk k) (dofAU1B tag hL20 (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1 rE0 QE0 XE0) := by
    funext cr; exact dite_eq_left hk
  rw [hAlk_eq, hT_eq, hMlk_eq]
  refine ⟨hsx, fun hdr core bga rs acc T' hsa _ htr => ?_⟩
  set τ := rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G)
  set lg := (A.runLog G).2
  set absOf := Exec.Block.absOfC (chainEncB key domain hs Lq hL)
  set hdrLen := (RtRun.pf Rn).off (k + 1) + 5
  obtain ⟨hP, hdef, hlc, -, -, -, -, -, -, hls, -, -⟩ := shieldU1BlkAtD_spec hPkD k hk
  have hsl23 : (Pk k).geom.slots.length = 23 := by rw [hP.hsl]; rfl
  have hk26 : k < 26 := by omega
  have hparts : (RtRun.pf Rn).parts.length = Lb + 2 := RtRun.parts_length Rn
  have hi1 : k + 1 < (RtRun.pf Rn).parts.length := by omega
  obtain ⟨_, hrH⟩ := hbpRows k hk
  -- 1. Canonical `(α, β)` from slot 0's `defineS`
  obtain ⟨-, hrt_τ, hrslen, _⟩ := blk_trace_at_slot key domain (Pk k) hdrLen G (bp k).hgt
    (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa τ htr
  rcases hsa.2.2.2 with ⟨hsh_c, t'', hbs''⟩
  obtain ⟨-, hall_fns⟩ := blockSlots_fns (liftH G) (Pk k) core _ bga rs acc t'' hbs''
  have hbga_can : bga.2.2.Canon ∧ bga.1.Canon := by
    have h0 : 0 < rs.length := by omega
    obtain ⟨r0, hr0⟩ : ∃ r0, rs[0]? = some r0 := ⟨_, List.getElem?_eq_getElem h0⟩
    obtain ⟨sp0, hsp0⟩ : ∃ sp0, core.slots[0]? = some sp0 := ⟨_, List.getElem?_eq_getElem (by rw [hsh_c.1]; omega)⟩
    obtain ⟨df0, hdf0, -⟩ := hall_fns 0 sp0 r0 hsp0 hr0
    rw [hdef] at hdf0
    have hc0 := (defineS_ok hdf0).1
    exact ⟨hc0.1, hc0.2.1⟩
  -- 2. `HGdU1` from `¬ rtKH1W.Dm`
  have hgdH : SchedGd (w16r2DH (Pk k) (spHU1 U (card_K_gt K) (Pk k) hP.hdr (algShapeU1 (Pk k) hP.hdr)
      (blkAlgDt_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) hP.hdr hlc
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk))
      (blkDof_u1 tag hL20 (Pk k) hlc)
      (shieldU1PbD hPkD k hk) (shieldShape (shieldU1LyD hPkD k hk)).nG) 0)
      (cuts3 absOf lg (rootsOf core)) (rootsOf core) bga rs := by
    intro s0 hs0
    have hs0_23 : s0 < (Pk k).geom.slots.length := by
      rw [hsl23]; exact (Exec.Block.w16r2RelKs_facts 0 (by norm_num)).2 s0 hs0
    have hmemH1 : blkHelpSq_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) hP.hdr hlc
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        hdrLen absOf s0 ∈ D.h1 (k + 1) := by
      have hh1_eq : D.h1 (k + 1) = (base (k + 1)).h1 := by rw [hDe]; exact rxPs_h1_blk base Lb _ _ _ hk
      rw [hh1_eq, (hbBlk k hk).hh1]
      exact List.mem_map_of_mem hs0
    have hvan := blk_defSqB_entW key domain hs hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij 80 (80 * 451) D.h1 hD.h1
      (Rp.blks.length + 2) (k + 1) (by omega) hi1 lg τ hH1 (Pk k) hdrLen G (bp k).hgt
      (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa htr _ _ s0 hs0_23 hmemH1
    exact (spHU1 U (card_K_gt K) (Pk k) hP.hdr _ _ _ _ _ _ _ s0 _).hΦ hvan
  have hG := hgdU1_of U (card_K_gt K) (Pk k) hP.hdr (algShapeU1 (Pk k) hP.hdr)
    (blkAlgDt_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) hP.hdr hlc
      (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk))
    (blkDof_u1 tag hL20 (Pk k) hlc)
    (shieldU1PbD hPkD k hk) (shieldShape (shieldU1LyD hPkD k hk)).nG
    (cuts3 absOf lg (rootsOf core)) (rootsOf core) bga rs hgdH
  obtain ⟨hHost, hLz, hTab, hHU⟩ := hG
  have hx : ∀ kh, kh ∈ algHosts → ∀ κ (hκ : κ < Exec.Slot.W16R2.segLn (Exec.Slot.W16R2.draws shU1 kh) .mu
      - Exec.Slot.W16R2.segLn (Exec.Slot.W16R2.draws shU1 kh) .zeta),
      Exec.Block.relCount kh ≤ κ →
      ∀ b : Fin (Exec.Block.Join.W16U1.tauU1 kh) → Bool,
        xcU1 U (Pk k) (blkDof_u1 tag hL20 (Pk k) hlc) (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk)
          (shieldU1BD hPkD k hk) kh (cuts3 absOf lg (rootsOf core)) (rootsOf core) bga κ b = 0 := by
    intro kh hkh κ hκ hrk b
    have e := (hHost kh hkh).1 ⟨κ, hκ⟩ b
    dsimp only [blkAlgDt_u1] at e
    rwa [dtU1_cl_xc (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk) (Pk k) hP.hdr _ _ _
      kh _ _ bga ⟨κ, hκ⟩ b hrk] at e
  have hD_xc := fun κ (h1 : 6 ≤ κ) (h2 : κ < 16) (b : Fin 19 → Bool) =>
    hx 14 (by decide) κ (by show κ < 16; exact h2) (by show 6 ≤ κ; exact h1) b
  have hQ_xc := fun κ (h1 : 1 ≤ κ) (h2 : κ < 4) (b : Fin 19 → Bool) =>
    hx 15 (by decide) κ (by show κ < 4; exact h2) (by show 1 ≤ κ; exact h1) b
  have hK_xc := fun κ (h1 : 1 ≤ κ) (h2 : κ < 4) (b : Fin 17 → Bool) =>
    hx 16 (by decide) κ (by show κ < 4; exact h2) (by show 1 ≤ κ; exact h1) b
  have hS_xc := fun κ (h1 : 4 ≤ κ) (h2 : κ < 9) (b : Fin 19 → Bool) =>
    hx 17 (by decide) κ (by show κ < 9; exact h2) (by show 4 ≤ κ; exact h1) b
  have hF_xc := fun κ (h1 : 1 ≤ κ) (h2 : κ < 6) (b : Fin 21 → Bool) =>
    hx 18 (by decide) κ (by show κ < 6; exact h2) (by show 1 ≤ κ; exact h1) b
  -- 3. `claimSem ... (logupSumW16 c0) = 0` from `rx_blk_opHW` + `wr_ndAW` + `wr_rkOpen_sem`
  have hσb := ra_blk_seg Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen Rn cx0 pin pout bp wXk gXk mXk hσ k hk
  have hpart : (RtRun.pf Rn).part (k + 1) = rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m
      ((bp k).nH + (bp k).pH.rows) (bp k).pH.m (wXk k) (gXk k) (mXk k) := rx_part_of Rn (k + 1) _ hσb
  obtain ⟨oH⟩ := rx_blk_opHW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen Rn hv G
    (A.run G).1 (A.run G).2 hE k hk26 (bp k) (wXk k) (gXk k) (mXk k) hσb (hgeo k) (hBH k) incG outcG Lb A
    (Prod.eta (A.run G)).symm hnoX (hfBH k)
  have ndA := wr_ndAW key domain hs Lq hL (RtRun.pf Rn) (RtRun.rd Rn) hL64 hv U hbij D hD (Rp.blks.length + 2)
    lg τ hA (k + 1) hi1 (by omega)
  have hndH := ndA _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hopH_eq : D.opH (k + 1) = rkOpen U tag Lq h64 key domain hs hL
      (rkAt ogW16 (bp k).pH.rows ((RtRun.pf Rn).off (k + 1) + (5 + 7))) (bp k).nH
      (fun hdr' => (rkAccBlk (Pk k) hdrLen
        ((RtRun.pf Rn).off (k + 1) + (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m
          ((bp k).nH + (bp k).pH.rows) (bp k).pH.m (wXk k) (gXk k) (mXk k)).pre) hdr').claims.h
        ++ [(Pk k).logupSumClaim])
      ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).oH + ((bp k).nH + (bp k).pH.rows)) := by
    rw [hDe]
    show rkOpen U tag Lq h64 key domain hs hL _ _ _ _ = _
    rw [rxPs_blk base Lb _ _ _ k hk]
    simp only [rxSet, rxDblkG, rxAcc_blk _ _ _ _ _ k hk, rxLsc_blk _ _ _ _ k hk, hpart]
    rfl
  rw [hopH_eq] at hndH
  have hlen_oH : (RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).oH ≤ τ.length := by
    have h : (τ.take ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).oH)).length = _ := oH.hpl
    rw [List.length_take] at h
    omega
  have sH := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL
    (rkAt ogW16 (bp k).pH.rows ((RtRun.pf Rn).off (k + 1) + (5 + 7))) (bp k).nH _ _ (rtW (RtRun.pf Rn).sqs) _ lg τ
    hndH hlen_oH oH.hpre (by have h := oH.hcnt; rw [← oH.hrd] at h; exact h)
  have hcl_wr := sH ((Pk k).logupSumClaim) (List.mem_append_right _ (List.mem_singleton_self _))
  rw [hls, logupSumW16_cfgU1] at hcl_wr
  have hval0 : (Exec.Block.DefW16.logupSumW16 c0).value.toK U = 0 := by
    show Fp2.zero.toK U = 0
    exact Fp2.toK_zero U
  rw [hval0] at hcl_wr
  have hcl : Link.claimSem U
      ((blkDof_u1 tag hL20 (Pk k) hlc (cuts3 absOf lg (rootsOf core)) (rootsOf core)).rows .h)
      (rowLog (Pk k) .h)
      ((blkDof_u1 tag hL20 (Pk k) hlc (cuts3 absOf lg (rootsOf core)) (rootsOf core)).Q .h)
      ((blkDof_u1 tag hL20 (Pk k) hlc (cuts3 absOf lg (rootsOf core)) (rootsOf core)).X .h)
      (Exec.Block.DefW16.logupSumW16 c0) = 0 := by
    have hpos_lt : (RtRun.pf Rn).off (k + 1) + (5 + 7)
        < (RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).oH := by
      have hp_pre : ((RtRun.pf Rn).part (k + 1)).pre = 15 + shapeLen (Pk k) 0 (Pk k).geom.slots := by
        rw [hpart]; rfl
      simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
      omega
    have habs_H : absAt (τ.take ((RtRun.pf Rn).off (k + 1) + ((RtRun.pf Rn).part (k + 1)).oH))
        ((RtRun.pf Rn).off (k + 1) + (5 + 7)) = (rootsOf core).2.2 := by
      rw [absAt_take, ite_eq_left hpos_lt,
        show (RtRun.pf Rn).off (k + 1) + (5 + 7) = hdrLen + 7 by unfold hdrLen; omega, ← hrt_τ]
      rfl
    have henc : encGL (K := K) 14 15 280 = encG (K := K) 15 280 := encGL_14 15 280
    dsimp only [blkDof_u1, rowLog, Exec.Block.dXof, Exec.Block.rowsOfX, Exec.Block.qOfX, Exec.Block.xOfX,
      Exec.Block.colCast]
    rw [claimSem_cast_lc U 2606 280 14 (Pk k).logCols hlc.symm
      (Link.xHof tag Lq (le64_of_le20 hL20) 15 280 8052 2606 (cuts3 absOf lg (rootsOf core)) (rootsOf core))]
    rw [hrH] at hcl_wr
    rw [← hcl_wr]
    unfold wrOSem
    dsimp only [rkOpen, rkAt, ogW16]
    refine claimSem_congr_cast U 14 2606 2606 280 280 rfl rfl _ _ (fun i t => ?_) _
    dsimp only [Link.xHof]
    rw [henc, UxW_eq_cut tag Lq h64 key domain hs hL, habs_H]
    exact congrArg₂ _ (Fin.ext rfl) (Fin.ext rfl)
  -- 4. Assemble `HelperRel` via `hhr_core_u1`
  refine hhr_core_u1 U hU (Pk k) (blkDof_u1 tag hL20 (Pk k) hlc (cuts3 absOf lg (rootsOf core)) (rootsOf core))
    hlc (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
    (shieldShape (shieldU1LyD hPkD k hk)).nG bga hbga_can.1 hbga_can.2 hD_xc hQ_xc hK_xc hS_xc hF_xc
    hLz.1 hTab.1 hcl hHU _ (fun l => ?_) _ (fun _ => rfl)
  rcases l with ⟨s, b⟩ | ⟨d, j, b⟩ | ⟨d, j, b⟩
  · cases s <;> rfl
  · rfl
  · rfl

/-- **`hblk` reduced to `ShieldU1BlkIO_D`**: on an accepted run (`classifyVerifyE = .ok ()`), `BlkLists` +
`ra_blk_acc` + `blk_trace_at_slot` + `ShieldU1BlkIO_D` produce `Nonempty (RdBlkU1B ... Rp.blks[k].pub Xin Xout)`
at every `k < Rp.blks.length`. -/
theorem shdU1_hblk
    (Rp : ClassifyRunPublicP shieldS0)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : (RtRun.pf Rn).Valid) (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k))
    (wXk gXk mXk : ℕ → ℕ)
    (hσ : RtRun.σs Rn = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (IinA_rows IinH_rows Iin_nA Iin_nH OoutA_rows OoutH_rows Oout_nA Oout_nH : ℕ)
    (base : ℕ → RkPart K Lq) (eL : ℕ) (D : RtKData K Lq)
    (hDe : D = ebData U tag Lq h64 key domain hs hL abRdIn (RtRun.pf Rn)
      (rxPs base Lb (rxDinG ogStage (RtRun.pf Rn) pin.S kIn IinA_rows IinH_rows Iin_nA Iin_nH mIn)
        (fun k => rxDblkG ogW16 (RtRun.pf Rn) k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA
          (bp k).nH)
        (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut OoutA_rows OoutH_rows Oout_nA Oout_nH))
      (rxAcc (vdWin Vi) (vdWout F) Pk (RtRun.pf Rn) Lb) (rxLsc lscIn lscOut Pk Lb) eL)
    (hPkD : ShieldU1RunAtD tag dPos0 Pk Rp.blks Lb)
    (hbBlk : ∀ k (hk : k < Lb), BlkLists (base (k + 1))
      (blkR0_u1 U tag h64 hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (D.opX (k + 1)) (D.opX (k + 1 + 1)) ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkR1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH0_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkH1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)))
      (blkLU_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        ((RtRun.pf Rn).off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))))
    (hLb_eq : Lb = Rp.blks.length)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (k : ℕ) (hk : k < Rp.blks.length)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (Xin Xout : shieldS0.Pos → GF)
    (hio : ShieldU1BlkIO_D h64 U tag dPos0 Lb hPkD D (RtRun.pf Rn) k (hLb_eq.symm ▸ hk) (A.runLog G).2
      (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) Xin Xout) :
    Nonempty (RdBlkU1B U D k (A.runLog G).2
      (rtTr key domain Lq (RtRun.pf Rn) (RtRun.rd Rn) G (A.run G))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (card_K_gt K) Rp.blks[k].pub Xin Xout) := by
  have hkLb : k < Lb := hLb_eq.symm ▸ hk
  have hσb := ra_blk_seg Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen Rn cx0 pin pout bp wXk gXk mXk hσ k hkLb
  obtain ⟨hdr, core, bga, rs, acc, T', hsa, -, htr⟩ := ra_blk_acc Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen Rn hv G (A.run G).1 (A.run G).2 hE (k + 1) k _ hσb (bp k) (hgeo k)
  obtain ⟨hlen_τ, -, -, hslots_tr⟩ := blk_trace_at_slot key domain (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) G
    (bp k).hgt (fun i hi => ((bp k).hgeomL i hi).1) hdr core bga rs acc T' hsa _ htr
  obtain ⟨hLyOpt, hblkOpt, hcal, hPb_heq, _⟩ := shieldU1RunAtD_spec hPkD k hkLb
  obtain ⟨hP, -, hlc, -, -, -, -, -, -, -, hLay, -⟩ := shieldU1BlkAtD_spec hPkD k hkLb
  have hsl23 : (Pk k).geom.slots.length = 23 := by rw [hP.hsl]; rfl
  have hblk_eq : Rp.blks[k] = shieldU1BlkD hPkD k hkLb := (List.getElem?_eq_some_iff.mp hblkOpt).2
  refine nonempty_rdBlkU1B_of_shieldU1BlkRunData hL20 Rp Pk U D k hk (A.runLog G).2 _ _ Xin Xout ⟨?_⟩
  refine ⟨shieldU1LyD hPkD k hkLb, shieldU1PbD hPkD k hkLb, tag, shieldU1RowsOfD hPkD k hkLb,
    shieldU1LayD hPkD k hkLb, shieldU1BD hPkD k hkLb, hP, hlc, (RtRun.pf Rn).off (k + 1) + 5, rE0, QE0, XE0,
    bndPl U tag Lq h64 (D.opX (k + 1)) ((RtRun.pf Rn).off k + 2) (nD c0),
    bndPl U tag Lq h64 (D.opX (k + 1 + 1)) ((RtRun.pf Rn).off (k + 1) + 2) (nD c0),
    bga, rs, List.mem_of_getElem? hLyOpt, by rw [hblk_eq]; exact hcal, by rw [hblk_eq]; exact hPb_heq,
    hLay, hio.1, hio.2, ?_, ?_, ?_, hlen_τ⟩
  · intro i hi4 s hs_rel
    have hs23 : s < (Pk k).geom.slots.length := by
      rw [hsl23]; exact (Exec.Block.w16r2RelKs_facts i hi4).2 s hs_rel
    obtain ⟨-, hpos, hhist⟩ := hslots_tr s hs23
    refine ⟨?_, hpos, [], hhist⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi' with rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      have hr0_eq : D.r0 (k + 1) = (base (k + 1)).r0 := by rw [hDe]; exact rxPs_r0_blk base Lb _ _ _ hkLb
      rw [hr0_eq, (hbBlk k hkLb).hr0]
      exact List.mem_append_left _ (List.mem_map_of_mem hs_rel)
    · refine Or.inr (Or.inl ?_)
      have hr1_eq : D.r1 (k + 1) = (base (k + 1)).r1 := by rw [hDe]; exact rxPs_r1_blk base Lb _ _ _ hkLb
      rw [hr1_eq, (hbBlk k hkLb).hr1]
      exact List.mem_map_of_mem hs_rel
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hh0_eq : D.h0 (k + 1) = (base (k + 1)).h0 := by rw [hDe]; exact rxPs_h0_blk base Lb _ _ _ hkLb
      rw [hh0_eq, (hbBlk k hkLb).hh0]
      simp only [w16r2RelKs, List.mem_cons, List.not_mem_nil, or_false] at hs_rel
      rcases hs_rel with rfl | rfl
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl))))
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hh0_eq : D.h0 (k + 1) = (base (k + 1)).h0 := by rw [hDe]; exact rxPs_h0_blk base Lb _ _ _ hkLb
      rw [hh0_eq, (hbBlk k hkLb).hh0]
      simp only [w16r2RelKs, List.mem_cons, List.not_mem_nil, or_false] at hs_rel
      subst hs_rel
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  · intro s hs_io
    have hs23 : s < (Pk k).geom.slots.length := by
      rw [hsl23]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_io; omega
    obtain ⟨-, hpos, hhist⟩ := hslots_tr s hs23
    refine ⟨Or.inl ?_, hpos, [], hhist⟩
    have hr0_eq : D.r0 (k + 1) = (base (k + 1)).r0 := by rw [hDe]; exact rxPs_r0_blk base Lb _ _ _ hkLb
    rw [hr0_eq, (hbBlk k hkLb).hr0]
    exact List.mem_append_right _ (List.mem_map_of_mem hs_io)
  · have hlu_eq : D.lu (k + 1) = (base (k + 1)).lu := by rw [hDe]; exact rxPs_lu_blk base Lb _ _ _ hkLb
    rw [hlu_eq, (hbBlk k hkLb).hlu]
    exact List.mem_singleton_self _

end GeneralBlockAliveU1

/-! ## 3. Concrete `shdU1_RkD_inst` block alive, 6 `Al`-combiners, and block doom cover -/

section ConcreteInstAliveU1

private theorem shdU1A_le64 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) : 64 ≤ Lq := by omega
private theorem shdU1A_le81 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) : 81 ≤ Lq := by omega
private theorem shdU1A_zero_lt_26 : 0 < 26 := by decide

variable {Hdr K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (tag : MTag)
  (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (hw : Hdr → ClsHdrW)
  (hhdrFit : ∀ hd : Hdr,
    64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
  (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
  (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
  (wDigest : Dig) (bOutRow : ℕ) (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
  (check0 : ClsStmt Hdr → ℕ → Except String Unit)
  (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig)
  (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)

set_option quotPrecheck false in
local notation "RnI" =>
  shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck

set_option quotPrecheck false in
local notation "PkI" => shdU1_Pk0 tag ioIn ioOut checkOpening Rp

set_option quotPrecheck false in
local notation "DI" =>
  shdU1_RkD_inst U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck

set_option quotPrecheck false in
local notation "RunVI" =>
  shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow PkI check0 paths digest bndCheck

set_option quotPrecheck false in
local notation "BadI" =>
  BadEvW16 tag Lq (shdU1A_le64 hL20) key domain hs hL
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    (shdU1_sgeom Hdr PkI) 26

private theorem shdU1A_inst_vd_hW_of_E (G : QB Lq → Dig) (s : ClsStmt Hdr) (rc : ClsReceipt)
    (hE : classifyVerifyE RunVI (liftH G) s rc = .ok ()) :
    vdWin (shdP_incV tag Rp embDigest embFold bInRow)
        (((RnI).tr G (s, rc)).take ((RnI).pf.off 0 + (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256).pre))
        = shdP_incV tag Rp embDigest embFold bInRow
      ∧ vdWout (shdU1_outcV tag Rp wDigest bOutRow)
          (((RnI).tr G (s, rc)).take ((RnI).pf.off 27
            + (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1).pre))
        = shdU1_outcV tag Rp wDigest bOutRow s.verdict := by
  refine ⟨rfl, ?_⟩
  have hv1 : s.verdict ≤ 1 := vdChk_le check0 s (vd_check0_of_accept _ _ s rc hE shdU1A_zero_lt_26)
  have h8 := ab_off0 hw (RnI)
    (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck) G s rc hE
  rw [RtProf.off_zero] at h8
  have hle : (RnI).pf.hdrLen ≤ (RnI).pf.off 27 := Nat.le_add_right _ _
  have h6 : 6 < (RnI).pf.off 27 + (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1).pre := by omega
  have habs := ab_verdictAbs hw (RnI)
    (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck) G s rc hE _ h6
  unfold vdWout
  rw [vdByte_eq _ _ habs (by omega)]

private theorem shdU1A_inst_r1_zero : (DI).r1 0 = [] := by
  unfold shdU1_RkD_inst
  rw [shdU1_RkD_eq_ebData]
  exact (shdU1_hb0 U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
    (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).hr1

private theorem shdU1A_inst_r1_out : (DI).r1 27 = [] := by
  unfold shdU1_RkD_inst
  rw [shdU1_RkD_eq_ebData]
  dsimp only [ebData, rkData]
  rw [show (27 : ℕ) = 26 + 1 from rfl, rxPs_out]
  exact (shdU1_hbL U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
    (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).hr1

private theorem shdU1A_inst_h0_zero : (DI).h0 0 = [] := by
  unfold shdU1_RkD_inst
  rw [shdU1_RkD_eq_ebData]
  exact (shdU1_hb0 U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
    (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).hh0

private theorem shdU1A_inst_h0_out : (DI).h0 27 = [] := by
  unfold shdU1_RkD_inst
  rw [shdU1_RkD_eq_ebData]
  dsimp only [ebData, rkData]
  rw [show (27 : ℕ) = 26 + 1 from rfl, rxPs_out]
  exact (shdU1_hbL U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
    (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).hh0

private theorem shdU1A_inst_h1_zero : (DI).h1 0 = [] := by
  unfold shdU1_RkD_inst
  rw [shdU1_RkD_eq_ebData]
  exact (shdU1_hb0 U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
    (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).hh1

private theorem shdU1A_inst_h1_out : (DI).h1 27 = [] := by
  unfold shdU1_RkD_inst
  rw [shdU1_RkD_eq_ebData]
  dsimp only [ebData, rkData]
  rw [show (27 : ℕ) = 26 + 1 from rfl, rxPs_out]
  exact (shdU1_hbL U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
    (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).hh1

include hU in
/-- **Concrete `shdU1_RkD_inst` block slots alive (`RaTermAtB`) across all 26 blocks.** -/
theorem shdU1_inst_hsl_blk
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hBad : ¬ BadI A G)
    (hA : ¬ (rtKAW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hM : ¬ (rtKMW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G))) :
    ∀ k, k < 26 →
      RaTermAtB U key domain (PkI k) ((RnI).pf.off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (bwFslRun U tag Lq (shdU1A_le64 hL20) 26 PkI
          (fun j => (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp j).S) (DI) (RnI).pf
          (shdU1_RkD_hoAK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
            (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (shdU1_RkD_hoHK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
            (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (shdU1_RkD_hoIK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
            (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (shdU1_RkD_hoOK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
            (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (shieldU1RunProg (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR))
          (shieldU1RunPubs (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)) k)
        G (A.runLog G).2 ((RnI).tr G (A.run G)) := by
  have hin_lay := shdP_incLay_nums Rp embDigest embFold
  have hout_lay := shdP_outcLay_nums Rp wDigest
  have hin_logs := shdP_incPub_logs Rp embDigest embFold
  have hin_S := shdP_incPart_S tag Rp embDigest embFold bInRow
  have hout_S := shdU1_outcPart_S tag Rp wDigest bOutRow
  have hW := shdU1A_inst_vd_hW_of_E Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck G (A.run G).1 (A.run G).2 hE
  refine shdU1_hsl_blk (shdU1A_le64 hL20) U hU hbij tag shieldDPos0 key domain hs hL hL64 26
    preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    Rp (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    shdU1A_zero_lt_26 le_rfl rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdP_Iin (Hdr := Hdr) Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Oout (Hdr := Hdr) Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (fun _ _ => rfl)
    (rcIncAt_pA_stage U tag Lq hL20 (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow)
      shdP_stgDim shdP_epDim 3 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
      (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl)
    (rcIncAt_pH_stage U tag Lq hL20 (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow)
      shdP_stgDim shdP_epDim 3 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
      (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl)
    (shdU1_Oout_pA_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_Oout_pH_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_rtBlk_pA_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdU1_rtBlk_pH_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    rfl rfl (fun _ => rfl)
    (by show 8 * (incLay (shdP_incPub Rp embDigest embFold) 14).aRows ≤ Lq; rw [hin_lay.1]; omega)
    (by show 8 * (incLay (shdP_incPub Rp embDigest embFold) 14).hRows ≤ Lq; rw [hin_lay.2.1]; omega)
    (by show 8 * (outcLay (rcVerdict (shdP_outcPub Rp wDigest) 0) 14).aRows ≤ Lq
        rw [rc_outcLay_verdict, hout_lay.1]; omega)
    (by show 8 * (outcLay (rcVerdict (shdP_outcPub Rp wDigest) 0) 14).hRows ≤ Lq
        rw [rc_outcLay_verdict, hout_lay.2.1]; omega)
    (fun _ => by show 8 * 2504 ≤ Lq; omega)
    (fun _ => by show 8 * 2606 ≤ Lq; omega)
    (by rw [hin_S]; omega) (by rw [hout_S]; omega)
    (fun _ => by show 8 * (2 * 23 + 4) ≤ Lq; omega)
    (shdU1_bndPcs tag 38) (shdU1_bndPcs_at U tag 38)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by show 8 * 38 ≤ Lq; omega)
    rfl rfl (shdU1_Oout_pX_at U Lq hL20 tag Rp wDigest bOutRow)
    (fun _ _ => rfl) (by show 8 * 38 ≤ Lq; omega)
    (shdP_incV tag Rp embDigest embFold bInRow) (shdU1_outcV tag Rp wDigest bOutRow)
    (shdP_incV tag Rp embDigest embFold bInRow).lay.logupSumClaim
    (shdU1_outcV tag Rp wDigest bOutRow 0).lay.logupSumClaim
    15 8 14 (fun _ => rfl)
    (fun _ v => by
      show (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).logupSumClaim
        = (outcLay (rcVerdict (shdP_outcPub Rp wDigest) 0) 14).logupSumClaim
      rw [rc_outcLay_verdict, rc_outcLay_verdict])
    (fun _ => hin_logs.2.2.2.2) (fun _ => hin_lay.2.2.1)
    (fun _ v => by
      show (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).nFunctionals = 14
      rw [rc_outcLay_verdict]
      exact hout_lay.2.2.1)
    _ (2 ^ 26)
    (by
      rw [(shdU1_RkBase_gX_nX U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
        (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1).1]
      exact (shdU1_RkBaseX_1_gX Lq 26 shdU1A_zero_lt_26 (RnI).pf _ _ _ _ _ _ _ _).1)
    (by
      rw [(shdU1_RkBase_gX_nX U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
        (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1).2]
      exact (shdU1_RkBaseX_1_gX Lq 26 shdU1A_zero_lt_26 (RnI).pf _ _ _ _ _ _ _ _).2)
    (fun j hj => by
      rw [(shdU1_RkBase_gX_nX U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
        (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (j + 1 + 1)).1]
      exact (shdU1_RkBaseX_blk_gX Lq 26 (RnI).pf _ _ _ _ _ _ _ _ j hj).1)
    (fun j hj => by
      rw [(shdU1_RkBase_gX_nX U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
        (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (j + 1 + 1)).2]
      exact (shdU1_RkBaseX_blk_gX Lq 26 (RnI).pf _ _ _ _ _ _ _ _ j hj).2)
    (fun j hj => by
      rw [(shdU1_RkBase_gX_nX U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
        (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (j + 1 + 1)).1]
      exact (shdU1_RkBaseX_out_gX Lq 26 (RnI).pf _ _ _ _ _ _ _ _ j hj).1)
    (fun j hj => by
      rw [(shdU1_RkBase_gX_nX U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
        (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (j + 1 + 1)).2]
      exact (shdU1_RkBaseX_out_gX Lq 26 (RnI).pf _ _ _ _ _ _ _ _ j hj).2)
    (DI) hD
    (shdU1_RkD_eq_ebData U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    _ _ _ _ (shdU1_blks_length hR).symm A G hE hW.1 hW.2 (fun h => hBad (Or.inl h)) hA hM

include hU in
/-- **Concrete `shdU1_RkD_inst` `rtKslW.Al` combiner**: takes ONLY stage `0` and stage `27` slot aliveness and
discharges all 26 blocks automatically via `ra_hal_slBW` + `shdU1_inst_hsl_blk`. -/
theorem shdU1_inst_KslW_al
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hBad : ¬ BadI A G)
    (hA : ¬ (rtKAW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hM : ¬ (rtKMW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hS0 : allSt W1 (slotSubs U (slotsAt ((DI).sls 0) (A.runLog G).2)) ((RnI).tr G (A.run G)))
    (hS1 : allSt W1 (slotSubs U (slotsAt ((DI).sls 27) (A.runLog G).2)) ((RnI).tr G (A.run G))) :
    (rtKslW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Al
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)) :=
  ra_hal_slBW U hbij hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    hU (shdU1A_le81 hL20) (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (DI) hD rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (fun _ _ => rfl) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) _
    (fun k hk => shdU1_hslB U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk)
    (Rp.blks.length + 2) (A.runLog G).2 G (A.run G).1 (A.run G).2 hE
    (shdU1_inst_hsl_blk U hU hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold
      bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck hD A G hE hBad hA hM)
    hS0 hS1

include hU in
/-- **Concrete `shdU1_RkD_inst` `hR0_blk` across all 26 blocks.** -/
theorem shdU1_inst_hR0_blk
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hBad : ¬ BadI A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hsl : ¬ (rtKslW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G))) :
    ∀ k, k < 26 → ∀ sx ∈ (DI).r0 (k + 1),
      RaDefAtB U key domain (PkI k) ((RnI).pf.off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G (A.runLog G).2 ((RnI).tr G (A.run G)) sx :=
  shdU1_hR0_blk (shdU1A_le64 hL20) hL20 U hU hbij tag shieldDPos0 key domain hs hL hL64 26
    preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    Rp (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    le_rfl rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => by show 8 * (2 * 23 + 4) ≤ Lq; omega)
    (fun _ _ => ⟨rfl, rfl⟩)
    (shdP_incV tag Rp embDigest embFold bInRow) (shdU1_outcV tag Rp wDigest bOutRow)
    (shdP_incV tag Rp embDigest embFold bInRow).lay.logupSumClaim
    (shdU1_outcV tag Rp wDigest bOutRow 0).lay.logupSumClaim
    15 8 14 _ _ _ _ _ _ _ _ _ (2 ^ 26) (DI) hD
    (shdU1_RkD_eq_ebData U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    (shdU1_RkD_hoAK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_RkD_hoHK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_RkD_hoIK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_RkD_hoOK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fun k hk => shdU1_hslB U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk)
    (fun k hk => shdU1_hbBlk U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk)
    (shdU1_blks_length hR).symm A G hE (fun h => hBad (Or.inl h)) hM hsl

include hU in
/-- **Concrete `shdU1_RkD_inst` `rtKR0W.Al` combiner**: takes ONLY stage `0` and stage `27` `r0` aliveness. -/
theorem shdU1_inst_KR0W_al
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hBad : ¬ BadI A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hsl : ¬ (rtKslW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hS0 : ∀ sx ∈ (DI).r0 0, subSt W1 (sqSub U sx (A.runLog G).2) ((RnI).tr G (A.run G)))
    (hS1 : ∀ sx ∈ (DI).r0 27, subSt W1 (sqSub U sx (A.runLog G).2) ((RnI).tr G (A.run G))) :
    (rtKR0W key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Al
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)) :=
  ra_hal_r0BW U hbij hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (DI) hD rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (fun _ _ => rfl) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (Rp.blks.length + 2) (A.runLog G).2 G (A.run G).1 (A.run G).2 hE
    (shdU1_inst_hR0_blk U hU hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold
      bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck hD A G hE hBad hM hsl)
    hS0 hS1

/-- **Concrete `shdU1_RkD_inst` `hR1_blk` across all 26 blocks.** -/
theorem shdU1_inst_hR1_blk
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hR0 : ¬ (rtKR0W key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G))) :
    ∀ k, k < 26 → ∀ sx ∈ (DI).r1 (k + 1),
      RaDefAtB U key domain (PkI k) ((RnI).pf.off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G (A.runLog G).2 ((RnI).tr G (A.run G)) sx :=
  shdU1_hR1_blk (shdU1A_le64 hL20) hL20 U hbij tag shieldDPos0 key domain hs hL hL64 26
    preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    Rp (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdP_incV tag Rp embDigest embFold bInRow) (shdU1_outcV tag Rp wDigest bOutRow)
    (shdP_incV tag Rp embDigest embFold bInRow).lay.logupSumClaim
    (shdU1_outcV tag Rp wDigest bOutRow 0).lay.logupSumClaim
    15 8 14 _ _ _ _ _ _ _ _
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    _ (2 ^ 26) (DI) hD
    (shdU1_RkD_eq_ebData U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    (fun k hk => shdU1_hbBlk U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk)
    (shdU1_blks_length hR).symm A G hR0

/-- **Concrete `shdU1_RkD_inst` `rtKR1W.Al` combiner** (no stage hypotheses needed: stage `0` and `27` have `r1 = []`). -/
theorem shdU1_inst_KR1W_al
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hR0 : ¬ (rtKR0W key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G))) :
    (rtKR1W key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Al
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)) :=
  ra_hal_r1BW U hbij hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (DI) hD rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (fun _ _ => rfl) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (Rp.blks.length + 2) (A.runLog G).2 G (A.run G).1 (A.run G).2 hE
    (shdU1_inst_hR1_blk U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold
      bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck hD A G hR0)
    (fun _ h => by rw [shdU1A_inst_r1_zero] at h; exact absurd h List.not_mem_nil)
    (fun _ h => by rw [shdU1A_inst_r1_out] at h; exact absurd h List.not_mem_nil)

/-- **Concrete `shdU1_RkD_inst` `hH0_blk` across all 26 blocks.** -/
theorem shdU1_inst_hH0_blk
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hR1 : ¬ (rtKR1W key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G))) :
    ∀ k, k < 26 → ∀ sx ∈ (DI).h0 (k + 1),
      RaDefAtB U key domain (PkI k) ((RnI).pf.off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G (A.runLog G).2 ((RnI).tr G (A.run G)) sx :=
  shdU1_hH0_blk (shdU1A_le64 hL20) hL20 U hbij tag shieldDPos0 key domain hs hL hL64 26
    preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    Rp (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdP_incV tag Rp embDigest embFold bInRow) (shdU1_outcV tag Rp wDigest bOutRow)
    (shdP_incV tag Rp embDigest embFold bInRow).lay.logupSumClaim
    (shdU1_outcV tag Rp wDigest bOutRow 0).lay.logupSumClaim
    15 8 14 _ _ _ _ _ _ _ _
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    _ (2 ^ 26) (DI) hD
    (shdU1_RkD_eq_ebData U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    (fun k hk => shdU1_hbBlk U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk)
    (shdU1_blks_length hR).symm A G hR1

/-- **Concrete `shdU1_RkD_inst` `rtKH0W.Al` combiner** (no stage hypotheses needed: stage `0` and `27` have `h0 = []`). -/
theorem shdU1_inst_KH0W_al
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hR1 : ¬ (rtKR1W key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G))) :
    (rtKH0W key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Al
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)) :=
  ra_hal_h0BW U hbij hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (DI) hD rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (fun _ _ => rfl) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (Rp.blks.length + 2) (A.runLog G).2 G (A.run G).1 (A.run G).2 hE
    (shdU1_inst_hH0_blk U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold
      bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck hD A G hR1)
    (fun _ h => by rw [shdU1A_inst_h0_zero] at h; exact absurd h List.not_mem_nil)
    (fun _ h => by rw [shdU1A_inst_h0_out] at h; exact absurd h List.not_mem_nil)

include hU in
/-- **Concrete `shdU1_RkD_inst` `hH1_blk` across all 26 blocks.** -/
theorem shdU1_inst_hH1_blk
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hBad : ¬ BadI A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hsl : ¬ (rtKslW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G))) :
    ∀ k, k < 26 → ∀ sx ∈ (DI).h1 (k + 1),
      RaDefAtB U key domain (PkI k) ((RnI).pf.off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) G (A.runLog G).2 ((RnI).tr G (A.run G)) sx :=
  shdU1_hH1_blk (shdU1A_le64 hL20) hL20 U hU hbij tag shieldDPos0 key domain hs hL hL64 26
    preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    Rp (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    le_rfl rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => by show 8 * (2 * 23 + 4) ≤ Lq; omega)
    (fun _ _ => ⟨rfl, rfl⟩)
    (shdP_incV tag Rp embDigest embFold bInRow) (shdU1_outcV tag Rp wDigest bOutRow)
    (shdP_incV tag Rp embDigest embFold bInRow).lay.logupSumClaim
    (shdU1_outcV tag Rp wDigest bOutRow 0).lay.logupSumClaim
    15 8 14 _ _ _ _ _ _ _ _ _ (2 ^ 26) (DI) hD
    (shdU1_RkD_eq_ebData U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    (shdU1_RkD_hoAK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_RkD_hoHK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_RkD_hoIK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_RkD_hoOK U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fun k hk => shdU1_hslB U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk)
    (fun k hk => shdU1_hbBlk U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk)
    (shdU1_blks_length hR).symm A G hE (fun h => hBad (Or.inl h)) hM hsl

include hU in
/-- **Concrete `shdU1_RkD_inst` `rtKH1W.Al` combiner** (no stage hypotheses needed: stage `0` and `27` have `h1 = []`). -/
theorem shdU1_inst_KH1W_al
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hBad : ¬ BadI A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hsl : ¬ (rtKslW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G))) :
    (rtKH1W key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Al
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)) :=
  ra_hal_h1BW U hbij hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (DI) hD rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (fun _ _ => rfl) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (Rp.blks.length + 2) (A.runLog G).2 G (A.run G).1 (A.run G).2 hE
    (shdU1_inst_hH1_blk U hU hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold
      bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck hD A G hE hBad hM hsl)
    (fun _ h => by rw [shdU1A_inst_h1_zero] at h; exact absurd h List.not_mem_nil)
    (fun _ h => by rw [shdU1A_inst_h1_out] at h; exact absurd h List.not_mem_nil)

include hU in
/-- **Concrete `shdU1_RkD_inst` `hLU_blk` across all 26 blocks.** -/
theorem shdU1_inst_hLU_blk
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hBad : ¬ BadI A G)
    (hA : ¬ (rtKAW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hH1 : ¬ (rtKH1W key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G))) :
    ∀ k, k < 26 → ∀ sx ∈ (DI).lu (k + 1),
      RaLkAtB U key domain (PkI k) ((RnI).pf.off (k + 1) + 5)
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (shdU1_AlkL hL20 U tag shieldDPos0 26 PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR) k)
        (shdU1_TL tag shieldDPos0 26 PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR) k)
        (shdU1_MlkL hL20 U tag shieldDPos0 26 PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR) k)
        G (A.runLog G).2 ((RnI).tr G (A.run G)) sx :=
  shdU1_hLU_blk (shdU1A_le64 hL20) hL20 U hU hbij tag shieldDPos0 key domain hs hL hL64 26
    preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    Rp (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    le_rfl rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (fun _ _ => rfl)
    (shdU1_rtBlk_pH_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => by show 8 * 2606 ≤ Lq; omega)
    (fun _ _ => ⟨rfl, rfl⟩)
    (shdP_incV tag Rp embDigest embFold bInRow) (shdU1_outcV tag Rp wDigest bOutRow)
    (shdP_incV tag Rp embDigest embFold bInRow).lay.logupSumClaim
    (shdU1_outcV tag Rp wDigest bOutRow 0).lay.logupSumClaim
    15 8 14 _ _ _ _ _ _ _ _ _ (2 ^ 26) (DI) hD
    (shdU1_RkD_eq_ebData U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    (fun k hk => shdU1_hbBlk U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
      (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk)
    (shdU1_blks_length hR).symm A G hE (fun h => hBad (Or.inl h)) hA hH1

include hU in
/-- **Concrete `shdU1_RkD_inst` `rtKLUW.Al` combiner**: takes ONLY stage `0` and stage `27` `lu` aliveness. -/
theorem shdU1_inst_KLUW_al
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hBad : ¬ BadI A G)
    (hA : ¬ (rtKAW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hH1 : ¬ (rtKH1W key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)))
    (hS0 : ∀ sx ∈ (DI).lu 0, subSt W1 (sqSub U sx (A.runLog G).2) ((RnI).tr G (A.run G)))
    (hS1 : ∀ sx ∈ (DI).lu 27, subSt W1 (sqSub U sx (A.runLog G).2) ((RnI).tr G (A.run G))) :
    (rtKLUW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD).Al
      (Rp.blks.length + 2) (A.runLog G).2 ((RnI).tr G (A.run G)) :=
  ra_hal_luBW U hbij hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    (RnI)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (DI) hD rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (fun _ _ => rfl) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
    (shdU1_AlkL hL20 U tag shieldDPos0 26 PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR))
    (shdU1_TL tag shieldDPos0 26 PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR))
    (shdU1_MlkL hL20 U tag shieldDPos0 26 PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR))
    (Rp.blks.length + 2) (A.runLog G).2 G (A.run G).1 (A.run G).2 hE
    (shdU1_inst_hLU_blk U hU hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold
      bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck hD A G hE hBad hA hH1)
    hS0 hS1

/-- **Concrete `shdU1_RkD_inst` block doom cover from `classifyVerifyE = .ok ()`** on the wrapped W16R2 extractor
`epxE ... (epxBndEW ... (epxIOEW ... E0b))`. -/
theorem shdU1_inst_hdblk_E
    {Salt : Type} (C : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt) (mk : C.SaltMk)
    (pos : shieldS0.Tok → Fin C.dR × Fin C.n)
    (ops : List (QB Lq × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (prow : shieldS0.Tok)
    (E0b : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt)
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig) (k : ℕ) (hk : k < Rp.blks.length)
    (hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hno : ¬ BlockOn Rp.blks[k].pub
      ((epxE C mk pos ops (epxBndEW U tag Lq (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0
        (epxIOEW C pos ops U tag (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0 26 prow E0b))
        (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).planes k)
      ((epxE C mk pos ops (epxBndEW U tag Lq (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0
        (epxIOEW C pos ops U tag (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0 26 prow E0b))
        (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).planes (k + 1))) :
    ∃ K' ∈ rtKoW key domain hs Lq hL (RnI).pf (RnI).rd hL64
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD,
      ∃ i, i < Rp.blks.length + 2 ∧ ∃ c ∈ K'.cs i (A.runLog G).2,
        EntD K'.RC.W c ((RnI).tr G (A.run G)) := by
  have hnp : (RnI).pf.parts.length = Rp.blks.length + 2 := by
    rw [shdU1_rtRun_parts_length, shdU1_blks_length hR]
  have hlink : ∀ (A' : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G' : QB Lq → Dig) (j : ℕ) (hj : j < Rp.blks.length),
      classifyVerifyE RunVI (liftH G') (A'.run G').1 (A'.run G').2 = .ok () →
      Nonempty (RdBlkU1B U (DI) j (A'.runLog G').2 ((RnI).tr G' (A'.run G'))
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (card_K_gt K) Rp.blks[j].pub
        ((epxE C mk pos ops (epxBndEW U tag Lq (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0
          (epxIOEW C pos ops U tag (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0 26 prow E0b))
          (A'.runLog G').2 (A'.runLog G').1.1 (A'.runLog G').1.2).planes j)
        ((epxE C mk pos ops (epxBndEW U tag Lq (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0
          (epxIOEW C pos ops U tag (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0 26 prow E0b))
          (A'.runLog G').2 (A'.runLog G').1.1 (A'.runLog G').1.2).planes (j + 1))) := by
    intro A' G' j hj hE'
    have hp' : ((A'.runLog G').1.1, (A'.runLog G').1.2) = A'.run G' := by
      rw [Prod.eta, OC.runLog_fst]
    rw [epxIOEW_planes, hp']
    exact shdU1_hblk (shdU1A_le64 hL20) hL20 U tag shieldDPos0 key domain hs hL 26
      preA preB (clsStart domain key hw)
      (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
      (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
      (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
      (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
      PkI (shdU1_sgeom Hdr PkI) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
      Rp (RnI)
      (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck)
      rcCx0
      (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
      (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
      (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
      (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
      (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck)
      (fun _ _ => rfl)
      (shdP_incV tag Rp embDigest embFold bInRow) (shdU1_outcV tag Rp wDigest bOutRow)
      (shdP_incV tag Rp embDigest embFold bInRow).lay.logupSumClaim
      (shdU1_outcV tag Rp wDigest bOutRow 0).lay.logupSumClaim
      15 8 14 _ _ _ _ _ _ _ _ _ (2 ^ 26) (DI)
      (shdU1_RkD_eq_ebData U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
        (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
      (fun k' hk' => shdU1_hbBlk U hbij tag shieldDPos0 Lq (shdU1A_le64 hL20) hL20 key domain hs hL 26 shdU1A_zero_lt_26
        (RnI).pf PkI (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k' hk')
      (shdU1_blks_length hR).symm A' G' j hj hE' _ _
      (shdU1_hblkIO (shdU1A_le64 hL20) U tag shieldDPos0 26 key domain hs hL (RnI).pf (RnI).rd
        (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR) (DI) j
        ((shdU1_blks_length hR).symm ▸ hj) G' (A'.runLog G').2 (A'.run G'))
  exact rd_hdblkU1B_some key domain hs Lq hL (RnI).pf (RnI).rd hL64
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    U hbij (DI) hD Rp hnp (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (card_K_gt K)
    (fun A' G' => classifyVerifyE RunVI (liftH G') (A'.run G').1 (A'.run G').2 = .ok ())
    (fun A' G' j =>
      (epxE C mk pos ops (epxBndEW U tag Lq (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0
        (epxIOEW C pos ops U tag (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0 26 prow E0b))
        (A'.runLog G').2 (A'.runLog G').1.1 (A'.runLog G').1.2).planes j)
    hlink A G k hk hE hno

/-- **Concrete `shdU1_RkD_inst` block doom cover (`hdblk` of `rc_productionReadyL_runChainP_some_range_cl`)** on
`classifyProtocolUP` / `shdU1_runV` / `shdU1_rtRun` / `shdU1_RkD_inst` / `BadEvW16` and the wrapped W16R2 extractor
`epxE ... (epxBndEW ... (epxIOEW ... E0b))`. -/
theorem shdU1_inst_hdblk
    {Salt Coins : Type} (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
    (C : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt) (hr : 8 * C.R ≤ Lq)
    (base : Coins → Salt) (e : ℕ) (mk : C.SaltMk)
    (pos : shieldS0.Tok → Fin C.dR × Fin C.n)
    (ops : List (QB Lq × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (prow : shieldS0.Tok)
    (E0b : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt)
    (hD : (DI).ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RnI).pf) :
    ∀ (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig) (k : ℕ) (hk : k < Rp.blks.length),
      (RunShapeP.classifyProtocolUP Rp Lq RunVI P C (shdU1A_le64 hL20) hr base e).verify G ()
        (A.runLog G).1.1 (A.runLog G).1.2 = true →
      ¬ BadI A G →
      ¬ BlockOn Rp.blks[k].pub
        ((epxE C mk pos ops (epxBndEW U tag Lq (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0
          (epxIOEW C pos ops U tag (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0 26 prow E0b))
          (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).planes k)
        ((epxE C mk pos ops (epxBndEW U tag Lq (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0
          (epxIOEW C pos ops U tag (shdU1A_le64 hL20) key domain hs hL (RnI).pf (RnI).rd (DI) shieldDPos0 26 prow E0b))
          (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2).planes (k + 1)) →
      ∃ K' ∈ rtKoW key domain hs Lq hL (RnI).pf (RnI).rd hL64
        (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
          ioIn ioOut checkOpening check0 paths digest bndCheck) U hbij (DI) hD,
        ∃ i, i < Rp.blks.length + 2 ∧ ∃ c ∈ K'.cs i (A.runLog G).2,
          EntD K'.RC.W c ((RnI).tr G (A.run G)) := by
  intro A G k hk hacc _hBad hno
  have hE : classifyVerifyE RunVI (liftH G) (A.run G).1 (A.run G).2 = .ok () := by
    have h1 := (RunShapeP.verify_true_iffP Rp Lq RunVI P C (shdU1A_le64 hL20) hr base G
      (A.runLog G).1.1 (A.runLog G).1.2).mp hacc
    rwa [OC.runLog_fst] at h1
  exact shdU1_inst_hdblk_E U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold
    bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck C mk pos ops prow E0b hD A G k hk
    hE hno

end ConcreteInstAliveU1

end ZK60.ProtocolClassify
