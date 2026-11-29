/-
D63 Item 6, Wave 4 (`RunShieldU1OpenShell.lean`): **end-to-end 28-segment run-level soundness &
`ClassifyOpenP` shell for the installed W16R2 Shieldstral-1.0-3B T128 classifier profile
(`export_u1`, `W16R2_SHIELD_T128_H24`, `RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV`,
`shdU1_runDomain`, `w16r2Prm`: `N = 2^15`, `lc = 14`, `Q = 280`, `e = 8052`, `mI = 70`).**

Wires Wave 3A (`RunBlkU1Alive.lean`) and Wave 3B (`RunStgShieldU1Run.lean`) directly onto
`RunStgShieldClCover.rc_productionReadyL_runChainP_some_range_cl` with ZERO clamping (`shdU1_Pk0`
directly on `BlockW16U1Cover.covParamsW16`) and the concrete embedding fold `embFoldL Rp.inp`,
discharging all nine ordered run kinds (`rtKoW`), the 11-kind `≤ 2^26` budget (`55,828,314 ≤ 2^26`),
the combined Merkle extraction event `BadEvW16`, all three per-part doom covers (`hdin_cl`, `hdblk`,
`hdout`), the zero-padding cover (`hdzero`), and the input-endpoint column test (`hX`).

What this file proves (only `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`):
1. **`ZK60.ProtocolClassify.RunShapeP`**:
   - `shieldU1Run_length`: any `ShieldU1Run` has `26` blocks;
   - `shieldU1_classifyOpenP`: constructs `ClassifyOpenP` at `ShieldU1Run Rp` (discharging O1
     `width`, O5 `shapes`, and O6 `blocks`).
2. **`ZK60.ProtocolClassify`**:
   - `shdU1_inst_halive`: full 9-kind `AliveOrd (rtKoW ...)` across all 28 segments (`opB`, `M`,
     `opA`, slots, `r0`, `r1`, `h0`, `h1`, `lu`) via `rc_aliveOrd9`;
   - **`sshU1_productionReadyL_epP_blkEF_zg`** (generic in `{εzk}` + `hzkB`) and
     **`sshU1_productionReadyL_epP_blkEF`** (at `refErr RunK.kinds`, `shdP_hzk`): end-to-end
     `ProductionReadyL` at `classifyProtocolUExecP` with `shdU1_runDomain`, `shdU1_Pk0`,
     `shdU1_bndOpen tag 38`, `shdU1_outcV`, and `embFoldL Rp.inp`;
   - `shdU1_classifyOpenP_shell`: concrete `ClassifyOpenP` shell on `ShieldU1Run Rp` and
     `shdU1_runV` (reusing `shdP_cin_commit`, `shdP_SiteIdx`, `shdP_kOf`, `shdP_δOf`, `shdP_counts`,
     `classifyP_refuse_of_cover`);
   - **`sshU1_productionReadyL_epP_openShell_zg`**,
     **`sshU1_productionReadyL_epP_openShell_okPre_zg`**,
     **`sshU1_productionReadyL_epP_openShell`**, and
     **`sshU1_productionReadyL_epP_openShell_okPre`**: top-level open-shell `ProductionReadyL`
     theorems ready for Item (7)'s concrete W16R2 honest prover & `W_zk` closure.
-/
import ZK60Formal.RunBlkU1Alive
import ZK60Formal.RunStgShieldU1Run
import ZK60Formal.RunStgShieldClCover
import ZK60Formal.RunShieldOpenShell

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## 1. `ClassifyOpenP` constructor for `ShieldU1Run` -/

namespace ZK60.ProtocolClassify.RunShapeP

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.TokenRun ZK60.Sound ZK60.Assembly ZK60.StageX ZK60.RunShape
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (shieldExportU1 shieldExportU1_length ShieldU1Run shieldU1Run_valid)
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockShape)

variable {Hdr Salt Coins : Type}

/-- **A run carrying `export_u1`'s calibrations has 26 blocks.** -/
theorem shieldU1Run_length (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) : R.blks.length = 26 := by
  have h := congrArg List.length hR
  rw [List.length_map, List.length_map] at h
  rw [h]
  exact shieldExportU1_length

variable [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K]

omit [DecidableEq K] in
/-- **`ClassifyOpenP` at `export_u1`'s 26 per-block shapes (`ShieldU1Run`)**: O1 (`width`), O5 (`shapes`), and
O6's model block count are proved directly from `shieldU1Run_valid` and `shieldU1Run_length`. -/
theorem shieldU1_classifyOpenP (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (Lq : ℕ) (V : RunV Hdr)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins) (Cin : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq)
    (hr : 8 * Cin.R ≤ Lq) (hon : HonestIn Coins Cin) (U : K) {ι : Type} [Fintype ι]
    (site : (shieldS0.Tok → ℕ) → ι → Site (QB Lq) Coins K) (kOf : ι → ℕ) (δOf : ι → ℝ≥0∞) {εzk : ℕ → ℕ → ℝ≥0∞}
    (weights : ∀ b ∈ R.blks, b.pub.Valid) (inPub : R.inp.Valid) (outPub : R.out.Valid) (hL : V.L = 26)
    (commit : (∀ x, (∀ t, x t < gP) → Cin.ok x) ∧ Cin.N ≤ 2 ^ Cin.depth ∧ (∀ s, Cin.root s = s.inRoot) ∧
      Cin.depth ≤ 64)
    (policy : V.preA P.hdr = .ok () ∧ V.preB P.hdr = .ok ())
    (parts : List.Forall₂ (SegComplete (classifyModelP R).admissible liftH (clsStmtOfP R Lq P Cin h64 hr hon.base))
      (P.parts V.L) V.parts)
    (refuse : ∀ x, (classifyModelP R).admissible x → ∀ G c, (∀ i, ¬ (site x i).fires U G c) →
      ∃ r, honestSegs V P (liftH G) (honestRoot Cin Lq h64 hr G x (hon.base c)) ((classifySpecP R x).getD 0) x c
        = .ok r)
    (counts : (∀ x i, (site x i).k ≤ kOf i) ∧ (∀ x i, (site x i).δ ≤ δOf i) ∧ ∑ i, kOf i ≤ 2 ^ 85
      ∧ ∑ i, δOf i ≤ (2⁻¹ : ℝ≥0∞) ^ 41)
    (zk : ZeroKnowledge (classifyModelP R) (classifyProtocolP R Lq V P Cin h64 hr hon.base) εzk) :
    ClassifyOpenP R Lq V P Cin h64 hr hon U site kOf δOf εzk := by
  have hv := shieldU1Run_valid R hR inPub outPub weights
  exact
    { width := hv.d_le
      shapes := fun b hb => (hv.blks b hb).shape
      weights := weights
      inPub := inPub
      outPub := outPub
      blocks := ⟨by rw [shieldU1Run_length R hR]; norm_num, by rw [hL, shieldU1Run_length R hR]⟩
      commit := commit
      policy := policy
      parts := parts
      refuse := refuse
      counts := counts
      zk := zk }

end ZK60.ProtocolClassify.RunShapeP

/-! ## 2. Full 9-Kind `AliveOrd` and Top-Level W16R2 Shieldstral `export_u1` `ProductionReadyL` Theorems -/

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX ZK60.RunShape
open Code
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockShape BlockPublic)
open ZK60.Exec.Block (BlockParams Cm Segment SegGeom)
open ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)

section AliveOrdU1

variable {Hdr K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (tag : MTag)
  (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (hw : Hdr → ClsHdrW)
  (hhdrFit : ∀ hd : Hdr,
    64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
  (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
  (embDigest : Dig) (bInRow : ℕ)
  (wDigest : Dig) (bOutRow : ℕ) (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
  (check0 : ClsStmt Hdr → ℕ → Except String Unit)
  (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig)
  (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)

set_option quotPrecheck false

local notation "PkO" => shdU1_Pk0 tag ioIn ioOut checkOpening Rp
local notation "ViO" => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow
local notation "FoO" => shdU1_outcV tag Rp wDigest bOutRow
local notation "AbsO" => Exec.Block.absOfC (chainEncB key domain hs Lq hL)
local notation "RunVO" =>
  shdU1_runV tag key domain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow PkO check0 paths digest
    bndCheck
local notation "RnO" =>
  shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "HvO" =>
  shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "RkDO" =>
  shdU1_RkD_inst U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest (embFoldL Rp.inp) bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "BadO" =>
  BadEvW16 tag Lq (le64_of_le20 hL20) key domain hs hL
    (fun _ => rcIncGeom (ViO) 28) (fun _ => rcOutcGeom (FoO 0) 28) (shdU1_sgeom Hdr PkO) 26

include hU in
/-- **Full 9-kind `AliveOrd` (`halive`)** on `shdU1_rtRun` / `shdU1_RkD_inst` at `embFoldL Rp.inp`:
combines Wave 3A's block aliveness combiners (`KslW`, `KR0W`, `KR1W`, `KH0W`, `KH1W`, `KLUW`) with
Wave 3B's opening/mask and stage aliveness (`KBW`, `KMW`, `KAW`, `hal_sl_stg`, `hal_r0_stg`, `hal_lu_stg`)
via `rc_aliveOrd9`. -/
theorem shdU1_inst_halive
    (hV131072 : Rp.inp.V = 131072) (hinPub : Rp.inp.Valid)
    (hD : (RkDO).ValidW AbsO (RnO).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVO (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hbad : ¬ BadO A G) :
    AliveOrd (rtKoW key domain hs Lq hL (RnO).pf (RnO).rd hL64 HvO U hbij RkDO hD)
      (Rp.blks.length + 2) (A.runLog G).2 ((RnO).tr G (A.run G)) := by
  refine rc_aliveOrd9 _ _ _ _ _ _ _ _ _ _ _ _
    (shdU1_inst_KBW_al U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
      hU hD A G hE hbad)
    (fun _ =>
      shdU1_inst_KMW_al U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hU hD A G hE hbad)
    (fun hB _ =>
      shdU1_inst_KAW_al U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hD A G hE hB)
    (fun _ hM hA =>
      let hStg := shdU1_inst_hal_sl_stg U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hU hD A G hE hbad hM hA
      shdU1_inst_KslW_al U hU hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hD A G hE hbad hA hM hStg.1 hStg.2)
    (fun _ hM hA hsl =>
      let hStg := shdU1_inst_hal_r0_stg U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hU hD A G hE hbad hM hA hsl
      shdU1_inst_KR0W_al U hU hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hD A G hE hbad hM hsl hStg.1 hStg.2)
    (fun _ _ _ _ hR0 =>
      shdU1_inst_KR1W_al U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hD A G hE hR0)
    (fun _ _ _ _ _ hR1 =>
      shdU1_inst_KH0W_al U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hD A G hE hR1)
    (fun _ hM _ hsl _ _ _ =>
      shdU1_inst_KH1W_al U hU hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hD A G hE hbad hM hsl)
    (fun _ hM hA hsl hR0 _ _ hH1 =>
      let hStg := shdU1_inst_hal_lu_stg U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hU hV131072 hinPub hD A G hE hbad hM hA hsl hR0
      shdU1_inst_KLUW_al U hU hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hD A G hE hbad hA hH1 hStg.1 hStg.2)

end AliveOrdU1

section TopU1

variable {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
  (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
  (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
  (hw : Hdr → ClsHdrW)
  (hhdrFit : ∀ hd : Hdr,
    64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
  (preA preB : Hdr → Except String Unit)
  (check0 : ClsStmt Hdr → ℕ → Except String Unit)
  (paths : ClsStmt Hdr → Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig)
  (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
  (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
  (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
  (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
  (epBase : Coins → EpxSalt 6)

set_option quotPrecheck false

local notation "PkU1" => shdU1_Pk0 tag ioIn ioOut checkOpening Rp
local notation "DomU1" => shdU1_runDomain
local notation "HsU1" => shdU1_runDomain_start_none
local notation "HLU1" => shdU1_runDomain_start_le hL20
local notation "ViU1" => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow
local notation "FoU1" => shdU1_outcV tag Rp wDigest bOutRow
local notation "RunVU1" =>
  shdU1_runV tag key DomU1 hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow PkU1 check0 paths digest
    bndCheck
local notation "RnU1" =>
  shdU1_rtRun Lq hL20 tag key DomU1 hw hhdrFit preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "HvU1" =>
  shdU1_rtProf_valid Lq hL20 tag key DomU1 hw hhdrFit preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "RkDU1" =>
  shdU1_RkD_inst shdP_U shdP_hbij Lq hL20 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp hR embDigest
    (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "CinU1" => shdP_cin Hdr tag
local notation "OpsU1" => epxOps (Hdr := Hdr) tag Lq (le64_of_le20 hL20) key DomU1 HsU1 HLU1 abRdIn 11 6 (N := 2 ^ 11)
local notation "ProtoU1" =>
  classifyProtocolUExecP Rp Lq 26 preA preB (clsStart DomU1 key hw)
    (fun _ => ViU1) (fun _ => rcIncGeom (ViU1) 28)
    (d12aBlockProf PkU1 (shdU1_sgeom Hdr PkU1) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
      bndCheck (shdU1_bndOpen tag 38))
    (fun _ v => FoU1 v) (fun _ => rcOutcGeom (FoU1 0) 28)
    P CinU1 (le64_of_le20 hL20) (shdP_hr tag hL20) (shdP_honestIn (Hdr := Hdr) tag epBase).base 768

include hL64 hR hhdrFit in
/-- **END-TO-END 28-SEGMENT W16R2 SHIELDSTRAL `export_u1` TOP THEOREM (GENERIC IN `εzk`)**:
wires Wave 3A + Wave 3B directly into `RunStgShieldClCover.rc_productionReadyL_runChainP_some_range_cl`
at `shdU1_runDomain`, `shdU1_Pk0` (no clamping), `shdU1_bndOpen tag 38`, `shdU1_outcV`, and concrete
embedding fold `embFoldL Rp.inp`. -/
theorem sshU1_productionReadyL_epP_blkEF_zg
    {ι : Type} [Fintype ι]
    (site : (shieldS0.Tok → ℕ) → ι → Site (QB Lq) Coins shdP_K)
    (kOf : ι → ℕ) (δOf : ι → ℝ≥0∞)
    {εzk : ℕ → ℕ → ℝ≥0∞}
    (O : ClassifyOpenP Rp Lq RunVU1 P CinU1 (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn tag epBase) shdP_U site kOf δOf εzk)
    (hzkB : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 → εzk q R' ≤ εzkTarget q R')
    (E0b : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 (EpxSalt 6))
    (hV131072 : Rp.inp.V = 131072) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp) ProtoU1
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget := by
  have hV : Rp.inp.V ≤ 2 ^ 17 := by omega
  have hD := shdU1_RkD_inst_valid P.hdr shdP_U shdP_hU shdP_hbij Lq hL20 tag key DomU1 HsU1 HLU1 hw hhdrFit
    preA preB Rp hR hV embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths
    digest bndCheck
  have hbl := shdU1_blks_length hR
  have hL2 := shdU1_rtRun_parts_length Lq hL20 tag key DomU1 hw hhdrFit preA preB Rp embDigest (embFoldL Rp.inp)
    bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  let KsW : List (KindRun (rtTr key DomU1 Lq (RnU1).pf (RnU1).rd) × ℕ) :=
    [(rtKslW key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD, 7 + 7 * 370),
     (rtKMW key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD, 3 * 2 ^ 20),
     (rtKAW key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD, 2 ^ 15),
     (rtKBW key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD, 2 ^ 13),
     (rtKR0W key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD, 80 + 80 * 451),
     (rtKR1W key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD, 80 + 80 * 451),
     (rtKH0W key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD, 80 + 80 * 451),
     (rtKH1W key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD, 80 + 80 * 451),
     (rtKLUW key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD, 50331700)]
  let mkU1 := epxMk (St := ClsStmt Hdr) 6 1 shdP_epPlace shdP_epPos_injective shdP_epPlace_injective
    (ClsStmt.inRoot (Hdr := Hdr)) tag
  let EXTU1 := epxE CinU1 mkU1 shdP_epPos OpsU1
    (epxBndEW shdP_U tag Lq (le64_of_le20 hL20) key DomU1 HsU1 HLU1 (RnU1).pf (RnU1).rd RkDU1 shieldDPos0
      (epxIOEW CinU1 shdP_epPos OpsU1 shdP_U tag (le64_of_le20 hL20) key DomU1 HsU1 HLU1 (RnU1).pf (RnU1).rd RkDU1
        shieldDPos0 26 Rp.row E0b))
  have hE_of_acc : ∀ (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig),
      (classifyProtocolUP Rp Lq RunVU1 P CinU1 (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768).verify G () (A.runLog G).1.1 (A.runLog G).1.2 = true →
      classifyVerifyE RunVU1 (liftH G) (A.run G).1 (A.run G).2 = .ok () := by
    intro A G hacc
    have h1 := (RunShapeP.verify_true_iffP Rp Lq RunVU1 P CinU1 (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base G (A.runLog G).1.1 (A.runLog G).1.2).mp hacc
    rwa [OC.runLog_fst] at h1
  have hch := rtK_chainW key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD
  have hfm := rtK_formsW key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD
  exact rc_productionReadyL_runChainP_some_range_cl Rp Lq RunVU1 P CinU1 (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn tag epBase) shdP_U shdP_hbij site kOf δOf EXTU1 O 768
    (by show 2 * 768 + (2 ^ 8 + 256) ≤ 2 ^ 11; norm_num)
    (by show 2 ^ 11 ≤ 2 ^ 20; norm_num)
    (rtTr key DomU1 Lq (RnU1).pf (RnU1).rd)
    KsW
    (fun p hp => by
      simp only [KsW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact le_rfl)
    (fun p hp => by
      have hm : p.1 ∈ KsW.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hp
      exact (hch p.1 hm).2.trans (by omega))
    (rtKoW key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD)
    (fun K' hK' => rtKoW_mem key DomU1 HsU1 Lq HLU1 (RnU1).pf (RnU1).rd hL64 HvU1 shdP_U shdP_hbij RkDU1 hD K' hK')
    (shdU1_epKinds shdP_U shdP_hbij Lq hL20 hL64 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp embDigest
      (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    (shdU1_epKinds_ℓ shdP_U shdP_hbij Lq hL20 hL64 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp embDigest
      (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    (BadEvW16 tag Lq (le64_of_le20 hL20) key DomU1 HsU1 HLU1
      (fun _ => rcIncGeom (ViU1) 28) (fun _ => rcOutcGeom (FoU1 0) 28) (shdU1_sgeom Hdr PkU1) 26)
    (fun q => εxRun q + εxRun q)
    (fun q A hA => badEvW16_le tag Lq (le64_of_le20 hL20) key DomU1 HsU1 HLU1
      (fun _ => rcIncGeom (ViU1) 28) (fun _ => rcOutcGeom (FoU1 0) 28) (shdU1_sgeom Hdr PkU1) 26 q A hA)
    (fun A G hacc hbad =>
      shdU1_inst_halive shdP_U shdP_hU shdP_hbij Lq hL20 hL64 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp hR
        embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        hV131072 O.inPub hD A G (hE_of_acc A G hacc) hbad)
    OpsU1
    (fun A G hacc hbad hcl hnot =>
      shdU1_inst_hdin_cl shdP_U shdP_hbij Lq hL20 hL64 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp hR
        embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        shdP_hU hV131072 O.inPub E0b hD A G (hE_of_acc A G hacc) hbad hcl hnot)
    (shdU1_inst_hdblk shdP_U shdP_hbij Lq hL20 hL64 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp hR
      embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
      P CinU1 (shdP_hr tag hL20) (shdP_honestIn (Hdr := Hdr) tag epBase).base 768 mkU1 shdP_epPos OpsU1 Rp.row E0b hD)
    (fun A G hacc hbad hnot =>
      shdU1_inst_hdout shdP_U shdP_hbij Lq hL20 hL64 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        shdP_hU O.outPub E0b hD A G (hE_of_acc A G hacc) hbad hnot)
    shdP_epPos (fun _ => rfl) mkU1 (epxE_hE CinU1 mkU1 shdP_epPos OpsU1 _)
    (ex_hops tag Lq (le64_of_le20 hL20) key DomU1 HsU1 HLU1 abRdIn 11 6 (shdP_hr (Hdr := Hdr) tag hL20))
    (ex_hcan tag Lq (le64_of_le20 hL20) key DomU1 HsU1 HLU1 abRdIn 11 6)
    (fun A G hacc hbad hnc =>
      shdU1_inst_hX shdP_U shdP_hbij Lq hL20 hL64 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        shdP_hU KsW A G (hE_of_acc A G hacc) hbad hnc)
    (fun A G hacc hbad hnot =>
      shdU1_inst_hdzero shdP_U shdP_hbij Lq hL20 hL64 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp hR
        embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
        shdP_hU hV131072 hD A G (hE_of_acc A G hacc) hbad hnot)
    ((2 ^ 16 + 2 ^ 18) + (2 ^ 16 + 2 ^ 18))
    (nine_lin_w16u1 _ _ _ _ _ _ _ _ _ hfm.1 hfm.2.1 hfm.2.2.1 hfm.2.2.2.1 hfm.2.2.2.2.1 hfm.2.2.2.2.2.1
      hfm.2.2.2.2.2.2.1 hfm.2.2.2.2.2.2.2.1 (RkDU1).eL hD.heL hfm.2.2.2.2.2.2.2.2)
    (shdU1_epKinds_lin shdP_U shdP_hbij Lq hL20 hL64 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp embDigest
      (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    badEvW16_u126
    (shdU1_epKinds_bud shdP_U shdP_hbij Lq hL20 hL64 tag key DomU1 HsU1 HLU1 hw hhdrFit preA preB Rp hR embDigest
      (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck hD)
    hzkB

include hL64 hR hhdrFit in
/-- **Specialization of `sshU1_productionReadyL_epP_blkEF_zg` at `refErr RunK.kinds` (`shdP_hzk`).** -/
theorem sshU1_productionReadyL_epP_blkEF
    {ι : Type} [Fintype ι]
    (site : (shieldS0.Tok → ℕ) → ι → Site (QB Lq) Coins shdP_K)
    (kOf : ι → ℕ) (δOf : ι → ℝ≥0∞)
    (O : ClassifyOpenP Rp Lq RunVU1 P CinU1 (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn tag epBase) shdP_U site kOf δOf (ZK60.ZKHonest.refErr ZK60.ZKCount.RunK.kinds))
    (E0b : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 (EpxSalt 6))
    (hV131072 : Rp.inp.V = 131072) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp) ProtoU1
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  sshU1_productionReadyL_epP_blkEF_zg tag Lq hL20 hL64 key Rp hR hw hhdrFit preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow P epBase site kOf δOf O shdP_hzk E0b hV131072

end TopU1

/-! ## 3. Concrete W16R2 Shieldstral `export_u1` `ClassifyOpenP` Shell -/

section OpenShellU1

/-- **Heterogeneous `ClassifyOpenP` shell for W16R2 Shieldstral `export_u1`** (parametric in `εzk`,
`embFold`, `Pk`, and `P : RunP`): discharges O1 (`width`), O5 (`shapes`), O6 (`blocks`), `commit`,
and O10's two global sum bounds (`∑ kOf ≤ 2^85`, `∑ δOf ≤ 2^-41`), and reduces `refuse` to `hcover`. -/
theorem shdU1_classifyOpenP_shell {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins) (epBase : Coins → EpxSalt 6)
    (site : (shieldS0.Tok → ℕ) → shdP_SiteIdx → Site (QB Lq) Coins shdP_K)
    {εzk : ℕ → ℕ → ℝ≥0∞}
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid)
    (hinPub : Rp.inp.Valid)
    (houtPub : Rp.out.Valid)
    (hpol : preA P.hdr = .ok () ∧ preB P.hdr = .ok ())
    (hparts : List.Forall₂
      (SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base))
      (P.parts 26)
      (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck).parts)
    (hk : ∀ x i, (site x i).k ≤ shdP_kOf i)
    (hδ : ∀ x i, (site x i).δ = 0)
    (hcover : ∀ x, (classifyModelP Rp).admissible x → ∀ G c,
      honestSegs
        (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
          check0 paths digest bndCheck)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c = .error ()
        → ∃ i, (site x i).fires shdP_U G c)
    (hzk : ZeroKnowledge (classifyModelP Rp)
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
          check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      εzk) :
    ClassifyOpenP Rp Lq
      (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
        check0 paths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn tag epBase) shdP_U site shdP_kOf shdP_δOf εzk :=
  shieldU1_classifyOpenP Rp hR Lq
    (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk
      check0 paths digest bndCheck)
    P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20) (shdP_honestIn tag epBase)
    shdP_U site shdP_kOf shdP_δOf hweights hinPub houtPub rfl (shdP_cin_commit Hdr tag) hpol hparts
    (classifyP_refuse_of_cover Rp Lq _ P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn tag epBase) shdP_U site hcover)
    (shdP_counts site hk hδ) hzk

/-- **JOINED W16R2 SHIELDSTRAL `export_u1` TOP THEOREM WITH `ClassifyOpenP` SHELL SPLIT (GENERIC IN `εzk`)**:
chains `shdU1_classifyOpenP_shell`, `classifyP_parts_of_segs`, and `shdP_zeroRunExt` directly into
`sshU1_productionReadyL_epP_blkEF_zg`. Ready for Item (7)'s concrete W16R2 honest prover & `W_zk` closure. -/
theorem sshU1_productionReadyL_epP_openShell_zg {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
    (epBase : Coins → EpxSalt 6)
    (site : (shieldS0.Tok → ℕ) → shdP_SiteIdx → Site (QB Lq) Coins shdP_K)
    {εzk : ℕ → ℕ → ℝ≥0∞}
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid)
    (hinPub : Rp.inp.Valid)
    (houtPub : Rp.out.Valid)
    (hpol : preA P.hdr = .ok () ∧ preB P.hdr = .ok ())
    (hsegIn : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.inC
      (inSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).inC))
    (hsegBlk : ∀ k, k < 26 →
      SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base)
        (P.blk k)
        (blockSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).blk k))
    (hsegOut : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.outC
      (outSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).outC))
    (hk : ∀ x i, (site x i).k ≤ shdP_kOf i)
    (hδ : ∀ x i, (site x i).δ = 0)
    (hcover : ∀ x, (classifyModelP Rp).admissible x → ∀ G c,
      honestSegs
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c = .error ()
        → ∃ i, (site x i).fires shdP_U G c)
    (hzk : ZeroKnowledge (classifyModelP Rp)
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      εzk)
    (hzkB : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 → εzk q R' ≤ εzkTarget q R') :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  sshU1_productionReadyL_epP_blkEF_zg tag Lq hL20 hL64 key Rp hR hw hhdrFit preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow P epBase site shdP_kOf shdP_δOf
    (shdU1_classifyOpenP_shell tag Lq hL20 key shdU1_runDomain hw preA preB Rp hR
      embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
      check0 paths digest bndCheck P epBase site hweights hinPub houtPub hpol
      (classifyP_parts_of_segs Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base hsegIn hsegBlk hsegOut)
      hk hδ hcover hzk)
    hzkB
    (fun _ _ _ => shdP_zeroRunExt)
    hV131072

/-- Corollary of `sshU1_productionReadyL_epP_openShell_zg` with `preA = preB = fun _ => .ok ()`
(discharging `hpol` by `⟨rfl, rfl⟩`, generic in `εzk`). -/
theorem sshU1_productionReadyL_epP_openShell_okPre_zg {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins]
    [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
    (epBase : Coins → EpxSalt 6)
    (site : (shieldS0.Tok → ℕ) → shdP_SiteIdx → Site (QB Lq) Coins shdP_K)
    {εzk : ℕ → ℕ → ℝ≥0∞}
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid)
    (hinPub : Rp.inp.Valid)
    (houtPub : Rp.out.Valid)
    (hsegIn : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.inC
      (inSeg (shdU1_runV tag key shdU1_runDomain hw (fun _ => .ok ()) (fun _ => .ok ()) Rp embDigest (embFoldL Rp.inp)
        bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).inC))
    (hsegBlk : ∀ k, k < 26 →
      SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base)
        (P.blk k)
        (blockSeg (shdU1_runV tag key shdU1_runDomain hw (fun _ => .ok ()) (fun _ => .ok ()) Rp embDigest
          (embFoldL Rp.inp) bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          check0 paths digest bndCheck).blk k))
    (hsegOut : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.outC
      (outSeg (shdU1_runV tag key shdU1_runDomain hw (fun _ => .ok ()) (fun _ => .ok ()) Rp embDigest (embFoldL Rp.inp)
        bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).outC))
    (hk : ∀ x i, (site x i).k ≤ shdP_kOf i)
    (hδ : ∀ x i, (site x i).δ = 0)
    (hcover : ∀ x, (classifyModelP Rp).admissible x → ∀ G c,
      honestSegs
        (shdU1_runV tag key shdU1_runDomain hw (fun _ => .ok ()) (fun _ => .ok ()) Rp embDigest (embFoldL Rp.inp)
          bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c = .error ()
        → ∃ i, (site x i).fires shdP_U G c)
    (hzk : ZeroKnowledge (classifyModelP Rp)
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw (fun _ => .ok ()) (fun _ => .ok ()) Rp embDigest (embFoldL Rp.inp)
          bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      εzk)
    (hzkB : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 → εzk q R' ≤ εzkTarget q R') :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 (fun _ => .ok ()) (fun _ => .ok ()) (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  sshU1_productionReadyL_epP_openShell_zg tag Lq hL20 hL64 key Rp hR hw hhdrFit
    (fun _ => .ok ()) (fun _ => .ok ()) check0 paths digest bndCheck ioIn ioOut checkOpening
    embDigest bInRow wDigest bOutRow P epBase site hV131072
    hweights hinPub houtPub ⟨rfl, rfl⟩ hsegIn hsegBlk hsegOut hk hδ hcover hzk hzkB

/-- **Specialization of `sshU1_productionReadyL_epP_openShell_zg` at `refErr RunK.kinds`** (W16R2 twin of
`RunShieldOpenShell.sshC_productionReadyL_epP_openShell`). -/
theorem sshU1_productionReadyL_epP_openShell {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
    (epBase : Coins → EpxSalt 6)
    (site : (shieldS0.Tok → ℕ) → shdP_SiteIdx → Site (QB Lq) Coins shdP_K)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid)
    (hinPub : Rp.inp.Valid)
    (houtPub : Rp.out.Valid)
    (hpol : preA P.hdr = .ok () ∧ preB P.hdr = .ok ())
    (hsegIn : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.inC
      (inSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).inC))
    (hsegBlk : ∀ k, k < 26 →
      SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base)
        (P.blk k)
        (blockSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).blk k))
    (hsegOut : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.outC
      (outSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).outC))
    (hk : ∀ x i, (site x i).k ≤ shdP_kOf i)
    (hδ : ∀ x i, (site x i).δ = 0)
    (hcover : ∀ x, (classifyModelP Rp).admissible x → ∀ G c,
      honestSegs
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c = .error ()
        → ∃ i, (site x i).fires shdP_U G c)
    (hzk : ZeroKnowledge (classifyModelP Rp)
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      (ZK60.ZKHonest.refErr ZK60.ZKCount.RunK.kinds)) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  sshU1_productionReadyL_epP_openShell_zg tag Lq hL20 hL64 key Rp hR hw hhdrFit preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow P epBase site hV131072
    hweights hinPub houtPub hpol hsegIn hsegBlk hsegOut hk hδ hcover hzk shdP_hzk

/-- Corollary of `sshU1_productionReadyL_epP_openShell` with `preA = preB = fun _ => .ok ()` (W16R2 twin of
`RunShieldOpenShell.sshC_productionReadyL_epP_openShell_okPre`). -/
theorem sshU1_productionReadyL_epP_openShell_okPre {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins]
    [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
    (epBase : Coins → EpxSalt 6)
    (site : (shieldS0.Tok → ℕ) → shdP_SiteIdx → Site (QB Lq) Coins shdP_K)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid)
    (hinPub : Rp.inp.Valid)
    (houtPub : Rp.out.Valid)
    (hsegIn : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.inC
      (inSeg (shdU1_runV tag key shdU1_runDomain hw (fun _ => .ok ()) (fun _ => .ok ()) Rp embDigest (embFoldL Rp.inp)
        bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).inC))
    (hsegBlk : ∀ k, k < 26 →
      SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base)
        (P.blk k)
        (blockSeg (shdU1_runV tag key shdU1_runDomain hw (fun _ => .ok ()) (fun _ => .ok ()) Rp embDigest
          (embFoldL Rp.inp) bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          check0 paths digest bndCheck).blk k))
    (hsegOut : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.outC
      (outSeg (shdU1_runV tag key shdU1_runDomain hw (fun _ => .ok ()) (fun _ => .ok ()) Rp embDigest (embFoldL Rp.inp)
        bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).outC))
    (hk : ∀ x i, (site x i).k ≤ shdP_kOf i)
    (hδ : ∀ x i, (site x i).δ = 0)
    (hcover : ∀ x, (classifyModelP Rp).admissible x → ∀ G c,
      honestSegs
        (shdU1_runV tag key shdU1_runDomain hw (fun _ => .ok ()) (fun _ => .ok ()) Rp embDigest (embFoldL Rp.inp)
          bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c = .error ()
        → ∃ i, (site x i).fires shdP_U G c)
    (hzk : ZeroKnowledge (classifyModelP Rp)
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw (fun _ => .ok ()) (fun _ => .ok ()) Rp embDigest (embFoldL Rp.inp)
          bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      (ZK60.ZKHonest.refErr ZK60.ZKCount.RunK.kinds)) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 (fun _ => .ok ()) (fun _ => .ok ()) (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  sshU1_productionReadyL_epP_openShell_okPre_zg tag Lq hL20 hL64 key Rp hR hw hhdrFit
    check0 paths digest bndCheck ioIn ioOut checkOpening
    embDigest bInRow wDigest bOutRow P epBase site hV131072
    hweights hinPub houtPub hsegIn hsegBlk hsegOut hk hδ hcover hzk shdP_hzk

end OpenShellU1

end ZK60.ProtocolClassify
