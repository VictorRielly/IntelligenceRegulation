/-
D63 Item (7), Wave 1A (`HonestShieldU1BlockBase.lean`):
W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `w16r2Prm = ⟨14, 2, 280, 280⟩`, depth `15`, `Q = 280`,
`A = 2504` rows, `H = 2606` rows) 26-layer block verifier completeness infrastructure:
1. `shdU1_Pk0` accessors (`_aRows`, `_hRows`, `_aPath`, `_hPath`, `_maskPath`, `_preChecks`,
   `_draws`, `_nFunctionals`, `_maskVerify`, `_pcsVerify`, `_slots`, `_terms`, `_slots_length`,
   `_slotD_bounds`, `shdU1_blkGeom50`, `shdU1_Pk0_geom`, `shdU1_sgeom_facts`) with zero unfolding
   of `@[irreducible] shdU1_Pk0`.
2. Concrete `paths` hook (`shdU1_segPaths`, `shdU1_segPaths_ok`) and `vdChk` discharge
   (`shdU1_vdChk_ok`).
3. Bounded W16R2 core verifier completeness (`shdU1_blockVerify_of_tables_w16`), transcript-aware
   honest block segment prover (`shdU1_blkSegP`, reusing `ShdBlkTables` directly), and full
   `SegComplete` bridge (`shdU1_blk_segComplete`) discharging `hsegBlk` of
   `RunShieldU1OpenShell.sshU1_productionReadyL_epP_openShell`.
4. Concrete W16R2 `OpenGeom` (`shdU1_blkOpenGeomA`, `shdU1_blkOpenGeomH`, `shdU1_blkOpenGeom`) and
   `checkOpeningExec` group-count dischargers (`shdU1_blk_hgrpA_of_checkOpeningExec`,
   `shdU1_blk_hgrpH_of_checkOpeningExec`).

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/
import ZK60Formal.HonestShieldCore
import ZK60Formal.HonestRunBlock
import ZK60Formal.RunShieldU1OpenShell
import ZK60Formal.HonestShieldBlockBase
import ZK60Formal.HonestShieldU1Stages

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.TokenRun ZK60.ProtocolClassify
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun
open ZK60.HonestShield
open ZK60.Circuit (gP GF)
open ZK60.Exec.Block (BlockParams Cm Segment SegGeom Geom Core SlotProof CoreCanon CoreShape
  HidingCanon HidingShape SlotCanon encSeg decodeSegment pathsDepth slotShape slotTerms posTag)
open ZK60.Exec.Block.Join.W16U1.Cover (covRowsW16)
open ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP classifySpecP_lt)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldU1Run_valid)

/-! ## 1. `shdU1_Pk0` accessors (zero unfolding of `@[irreducible] shdU1_Pk0`) -/

section Pk0AccessorsU1

variable (tag : MTag) (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
  (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26)

include hR hk in
theorem shdU1_Pk0_aRows :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).aRows = 2504 := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_hRows :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).hRows = 2606 := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_aPath :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).aPath = 15 := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_hPath :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).hPath = 15 := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_maskPath :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).maskPath = 12 := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_preChecks :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).preChecks = .ok () := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_draws :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).draws = Exec.Block.W16R2.shieldDraws := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_nFunctionals :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).nFunctionals = 34 := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_maskVerify :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).maskVerify = maskField tag 23 := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_pcsVerify :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).pcsVerify = pcsField tag covRowsW16 := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_slots :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.slots = Exec.Block.W16R2.shieldSlots := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_terms :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.terms = Exec.Block.W16R2.shieldTerms := by
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]; rfl

include hR hk in
theorem shdU1_Pk0_slots_length :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.slots.length = 23 := by
  rw [shdU1_Pk0_slots tag ioIn ioOut checkOpening Rp hR k hk]; decide

include hR hk in
theorem shdU1_Pk0_slotD_bounds (s : ℕ)
    (hs : s < (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.slots.length) :
    1 ≤ slotD (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) s
      ∧ slotD (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) s < gP := by
  rw [shdU1_Pk0_slots_length tag ioIn ioOut checkOpening Rp hR k hk] at hs
  obtain ⟨h1, h5, -, -⟩ := Exec.Block.W16R2.shield_slot_facts s hs
  change 1 ≤ ((shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.slots.getD s (0, 0, 0)).2.2
    ∧ ((shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom.slots.getD s (0, 0, 0)).2.2 < gP
  rw [shdU1_Pk0_slots tag ioIn ioOut checkOpening Rp hR k hk]
  exact ⟨h1, lt_of_le_of_lt h5 (by norm_num [gP])⟩

/-- Target W16R2 block geometry (`mRows = 50`, `A = 2504`, `H = 2606`, `blk = shdU1_blkDim`). -/
def shdU1_blkGeom50 : Geom :=
  { Exec.Block.R13.geom Exec.Block.W16R2.shieldSlots Exec.Block.W16R2.shieldTerms 50 36 2504 9 2606
      with blk := shdU1_blkDim }

/-- Every index `k : ℕ` of `shdU1_Pk0` has `.geom = shdU1_blkGeom50` (unconditionally via
`shdU1_Pk0_exists_blkParams`). -/
theorem shdU1_Pk0_geom :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).geom = shdU1_blkGeom50 := by
  obtain ⟨Ly, Pb, heq⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  rw [heq]; rfl

theorem shdU1_sgeom_facts (k : ℕ) (hk : k < 26) :
    let sg : SegGeom := ⟨shdU1_blkGeom50, shdU1_blkDim, 0, 28, k + 1, 38, 2⟩
    sg.g.slots.length = sg.g.terms.length
      ∧ sg.g.maskDom ≤ 2 ^ 64 ∧ sg.g.blk.encCols ≤ 2 ^ 64 ∧ sg.ed.encCols ≤ 2 ^ 64
      ∧ sg.commits = true ∧ sg.closes = false ∧ sg.incoming = (2, 38)
      ∧ sg.len ≤ sg.g.ceiling := by
  intro sg
  have hcm : sg.commits = true := by
    simp [sg, Exec.Block.SegGeom.commits]; omega
  have hcl : sg.closes = false := by
    simp [sg, Exec.Block.SegGeom.closes]; omega
  have hinc : sg.incoming = (2, 38) := rfl
  have hgEq : sg.g = shdU1_blkGeom50 := rfl
  have hedEq : sg.ed = shdU1_blkDim := rfl
  have herEq : sg.eRows = 0 := rfl
  refine ⟨by rw [hgEq]; decide, by rw [hgEq]; decide, by rw [hgEq]; decide, by rw [hedEq]; decide,
    hcm, hcl, hinc, ?_⟩
  unfold Exec.Block.SegGeom.len
  rw [hcm, hcl, hinc, hgEq, hedEq, herEq]
  decide

end Pk0AccessorsU1

/-! ## 2. Concrete W16R2 `paths` hook (`shdU1_segPaths`) and `vdChk` discharge -/

section BlockHooksU1

/-- Concrete `paths` hook (`segment_paths_are_the_tree_depth`) for Shieldstral W16R2 blocks
(`A: 15`, `H: 15`, `M: 12`, `B: 15`). -/
def shdU1_segPaths {Hdr : Type} (_ : ClsStmt Hdr) (sg : Segment) : Except String Unit := do
  pathsDepth "A" 15 0 sg.core.aOpen.columns
  pathsDepth "H" 15 0 sg.core.hOpen.columns
  pathsDepth "M" 12 0 sg.core.maskOpen.columns
  pathsDepth "B" 15 0 sg.inOpen.columns

theorem shdU1_segPaths_ok {Hdr : Type} (s : ClsStmt Hdr) (sg : Segment)
    (hA : pathsDepth "A" 15 0 sg.core.aOpen.columns = .ok ())
    (hH : pathsDepth "H" 15 0 sg.core.hOpen.columns = .ok ())
    (hM : pathsDepth "M" 12 0 sg.core.maskOpen.columns = .ok ())
    (hB : pathsDepth "B" 15 0 sg.inOpen.columns = .ok ()) :
    shdU1_segPaths s sg = .ok () := by
  unfold shdU1_segPaths
  exact bind_ok_of hA (bind_ok_of hH (bind_ok_of hM hB))

theorem shdU1_vdChk_ok {Hdr Salt Coins : Type}
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (Lq : ℕ) (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
    (Cin : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (G : QB Lq → Dig) (x : shieldS0.Tok → ℕ) (c : Coins) (k : ℕ)
    (hx : (classifyModelP Rp).admissible x)
    (hchk0 : check0 (clsStmtOfP Rp Lq P Cin h64 hr base G x c) k = .ok ()) :
    vdChk check0 (clsStmtOfP Rp Lq P Cin h64 hr base G x c) k = .ok () := by
  obtain ⟨b, hb⟩ := hx
  have hv := (classifySpecP_lt Rp (shieldU1Run_valid Rp hR hinPub houtPub hweights) hb).2
  have hver : (clsStmtOfP Rp Lq P Cin h64 hr base G x c).verdict ≤ 1 := by
    change ((classifySpecP Rp x).getD 0) ≤ 1
    rw [hb]; exact hv
  rw [vdChk_eq check0 _ k hver]
  exact hchk0

end BlockHooksU1

/-! ## 3. Bounded W16R2 core verifier completeness & `SegComplete` bridge -/

section BoundedBlockW16

/-- Bounded W16R2 block core completeness (`w16r2Prm`, depth `15`, `Q = 280`, `2 ^ 15` encoded cols),
reusing `HonestOpen.pcsField_of_prove` and `blockVerify_of_prove_bd`. -/
theorem shdU1_blockVerify_of_tables_w16 (H : HIn → Dig) (tag : MTag) (P : BlockParams) (S : ℕ)
    (rowsOf : Cm → ℕ)
    (hPm : P.maskVerify = maskField tag S) (hPp : P.pcsVerify = pcsField tag rowsOf)
    (hdA : P.aPath = 15) (hdH : P.hPath = 15) (hdM : P.maskPath = 12)
    (C : CoreTables P) (t : Tr) (R : CoreRun)
    (h : coreProve H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t = .ok R)
    (hdeg : ∀ s, s < P.geom.slots.length → 1 ≤ slotD P s ∧ slotD P s < gP)
    (hpre : P.preChecks = .ok ())
    (hslots : SlotsSum H P shdP_U C.slot
      (coreB H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1
      (coreG H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1
      (coreA H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1
      P.geom.slots.length [] 0 {}
      (coreT3 H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t))
    (hMh : MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) C.M S)
    (hMt : ∀ i : Fin ((R.acc.fs ++ R.acc.hostFs).map toMF).length,
      (((R.acc.fs ++ R.acc.hostFs).map toMF).get i).value.toK shdP_U
        = mTrue (algebraMap GF shdP_K (rootFp 9).toGF)
            (wtOf shdP_U ((R.acc.fs ++ R.acc.hostFs).map toMF) S) (mA shdP_U C.M S) i)
    (hrA : rowsOf .a = C.TA.rows.length)
    (hcA : ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) C.TA)
    (htA : ∀ c ∈ R.acc.claims.a, ClaimTrue shdP_U (2 ^ 14) 14 C.TA.rows (toZClaim c))
    (hrH : rowsOf .h = (C.TH
      (coreB H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1
      (coreG H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1
      (coreA H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1).rows.length)
    (hcH : ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15)
      (C.TH
        (coreB H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1
        (coreG H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1
        (coreA H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1))
    (htH : ∀ c ∈ R.acc.claims.h ++ [P.logupSumClaim], ClaimTrue shdP_U (2 ^ 14) 14
      (C.TH
        (coreB H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1
        (coreG H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1
        (coreA H P (coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t) t).1).rows (toZClaim c)) :
    Exec.Block.blockVerify H P R.core t = .ok ((R.acc.claims.inp, R.acc.claims.out), R.t7) := by
  let D := coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 S P C t
  obtain ⟨-, -, -, -, -, -, hhR, -, hmo, hao, hho⟩ := coreProve_ok H P D t R h
  have hm1 : R.core.maskOpen = (bMask H tag shdP_U shdP_hbij C.M S (R.acc.fs ++ R.acc.hostFs) R.t4).1 :=
    congrArg Prod.fst hmo
  have hm2 : R.t5 = (bMask H tag shdP_U shdP_hbij C.M S (R.acc.fs ++ R.acc.hostFs) R.t4).2 :=
    congrArg Prod.snd hmo
  have ha1 : R.core.aOpen = (bOpen H tag w16r2Prm 15 C.TA R.acc.claims.a R.t5).1 :=
    congrArg Prod.fst hao
  have ha2 : R.t6 = (bOpen H tag w16r2Prm 15 C.TA R.acc.claims.a R.t5).2 :=
    congrArg Prod.snd hao
  let hTH := C.TH (coreB H P D t).1 (coreG H P D t).1 (coreA H P D t).1
  have hho' : (R.core.hOpen, R.t7) = bOpen H tag w16r2Prm 15 hTH (R.acc.claims.h ++ [P.logupSumClaim]) R.t6 := by
    dsimp only [D, coreDataAt] at hho; exact hho
  have hh1 : R.core.hOpen = (bOpen H tag w16r2Prm 15 hTH (R.acc.claims.h ++ [P.logupSumClaim]) R.t6).1 :=
    congrArg Prod.fst hho'
  have hh2 : R.t7 = (bOpen H tag w16r2Prm 15 hTH (R.acc.claims.h ++ [P.logupSumClaim]) R.t6).2 :=
    congrArg Prod.snd hho'
  have hhR' : R.core.hRoot = rootOf H tag 15 hTH := by
    dsimp only [D, coreDataAt] at hhR; exact hhR
  have hnn : w16r2Prm.nn = 2 ^ 15 := by norm_num [PcsPrm.nn, w16r2Prm]
  have hnQ : 0 < w16r2Prm.nQ := by norm_num [w16r2Prm]
  refine blockVerify_of_prove_bd H P shdP_U shdP_hU D t R h hdeg hpre ?_ ?_ ?_ hslots ?_ ?_ ?_
  · rw [hdA, ha1]; exact bOpen_pathsDepth H tag "A" w16r2Prm 15 hnn hnQ C.TA _ _ 0
  · rw [hdH, hh1]; exact bOpen_pathsDepth H tag "H" w16r2Prm 15 hnn hnQ hTH _ _ 0
  · rw [hdM, hm1]; exact bMask_pathsDepth H tag shdP_U shdP_hbij "M" C.M S _ _ 0
  · rw [hPm, hm1, hm2]
    exact maskField_of_prove H tag shdP_U shdP_hbij shdP_hU C.M S hMh _ hMt _
  · rw [hPp, ha1, ha2]
    exact HonestOpen.pcsField_of_prove H tag shdP_U shdP_hU rowsOf .a C.TA hrA hcA _ htA _
  · rw [hPp, hhR', hh1, hh2]
    exact HonestOpen.pcsField_of_prove H tag shdP_U shdP_hU rowsOf .h hTH hrH hcH _ htH _

open Classical in
/-- Transcript-aware W16R2 honest block segment prover (`w16r2Prm`, depth `15`, reusing `ShdBlkTables`). -/
noncomputable def shdU1_blkSegP {St X Coins : Type} (tag : MTag) (Pk : ℕ → BlockParams)
    (sgeom : St → ℕ → SegGeom) (check : St → ℕ → Except String Unit)
    (paths : St → Segment → Except String Unit) (digest : St → ℕ → Dig)
    (bRows bLogN : ℕ → ℕ)
    (bndCheck : St → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (W : (HIn → Dig) → St → X → Coins → (k : ℕ) → ShdBlkTables Pk k)
    (k : ℕ) : SegP St X Coins where
  run H s x c bnd start cr t :=
    let w := W H s x c k
    let own := decide (cr.root = rootOf H tag 15 w.TB_prev
      ∧ ∀ cl ∈ cr.pending, ClaimTrue shdP_U (2 ^ 14) 14 w.TB_prev.rows (toZClaim cl))
    if own then
      let bRoot := rootOf H tag 15 w.TB_next
      let tFrame := blockFrame (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) H s k bRoot t
      let D := coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 23 (Pk k) w.coreT tFrame
      match coreProve H (Pk k) D tFrame with
      | .error _ => .error ()
      | .ok R =>
        match bndCheck s k (cr.pending ++ R.acc.claims.inp) R.t7 with
        | .error _ => .error ()
        | .ok _ =>
          let io := HonestOpen.bOpen H tag w16r2Prm 15 w.TB_prev (cr.pending ++ R.acc.claims.inp) R.t7
          .ok (fun e => encSeg bnd (sgeom s k).l (sgeom s k).k start ⟨some bRoot, R.core, io.1, none⟩ e,
            ⟨R.acc.claims.out, bRoot⟩, io.2)
    else .error ()

open Classical in
/-- **W16R2 Block `k` `SegComplete` bridge** (`k < 26`): discharges `hsegBlk k` of
`RunShieldU1OpenShell.sshU1_productionReadyL_epP_openShell` from per-block table & slot arithmetic! -/
theorem shdU1_blk_segComplete {Γ Hdr Coins : Type} (tag : MTag) (_ioIn _ioOut : ℕ)
    (_checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (_hR : ShieldU1Run Rp)
    (check : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (adm : (shieldS0.Tok → ℕ) → Prop) (hOf : Γ → HIn → Dig)
    (stOf : Γ → (shieldS0.Tok → ℕ) → Coins → ClsStmt Hdr)
    (Pk : ℕ → BlockParams)
    (k : ℕ) (hk : k < 26)
    (hgeom50 : (Pk k).geom = shdU1_blkGeom50)
    (hPm : (Pk k).maskVerify = maskField tag 23)
    (hPp : (Pk k).pcsVerify = pcsField tag covRowsW16)
    (hdA : (Pk k).aPath = 15) (hdH : (Pk k).hPath = 15) (hdM : (Pk k).maskPath = 12)
    (hpre : (Pk k).preChecks = .ok ())
    (W : (HIn → Dig) → ClsStmt Hdr → (shieldS0.Tok → ℕ) → Coins → (k' : ℕ) → ShdBlkTables Pk k')
    (hCheck : ∀ g x c, adm x → check (stOf g x c) k = .ok ())
    (hArith : ∀ g x c (cr : Carry) t R, adm x →
      let H := hOf g
      let st := stOf g x c
      let w := W H st x c k
      let bRoot := rootOf H tag 15 w.TB_next
      let tFrame := blockFrame (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) check shdU1_segPaths digest
        (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)) H st k bRoot t
      let D := coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 23 (Pk k) w.coreT tFrame
      let bga := ((coreB H (Pk k) D tFrame).1, (coreG H (Pk k) D tFrame).1, (coreA H (Pk k) D tFrame).1)
      let TH := w.coreT.TH bga.1 bga.2.1 bga.2.2
      coreProve H (Pk k) D tFrame = .ok R →
      bndCheck st k (cr.pending ++ R.acc.claims.inp) R.t7 = .ok () →
      (∀ s hist acc df ch0, (w.coreT.slot.scalar s hist acc df ch0).Canon)
      ∧ (∀ s hist acc df ch0 rho, ∀ w' ∈ w.coreT.slot.terms s hist acc df ch0 rho, w'.Canon)
      ∧ (∀ j, ∀ w' ∈ w.coreT.TA.cols j, w'.Canon)
      ∧ (∀ j, ∀ w' ∈ TH.cols j, w'.Canon)
      ∧ (∀ j, ∀ w' ∈ w.TB_prev.cols j, w'.Canon)
      ∧ (∀ j, (w.coreT.TA.cols j).length = w.coreT.TA.rows.length)
      ∧ (∀ j, (TH.cols j).length = TH.rows.length)
      ∧ (∀ j, (w.TB_prev.cols j).length = w.TB_prev.rows.length)
      ∧ (groupZclaims (R.acc.claims.a.map toZClaim) w.coreT.TA.rows.length 14).length = 36
      ∧ (groupZclaims ((R.acc.claims.h ++ [(Pk k).logupSumClaim]).map toZClaim) TH.rows.length 14).length = 9
      ∧ (groupZclaims ((cr.pending ++ R.acc.claims.inp).map toZClaim) w.TB_prev.rows.length 14).length = 2
      ∧ SlotsSum H (Pk k) shdP_U w.coreT.slot bga.1 bga.2.1 bga.2.2 23 [] 0 {} (coreT3 H (Pk k) D tFrame)
      ∧ MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) w.coreT.M 23
      ∧ (∀ i : Fin ((R.acc.fs ++ R.acc.hostFs).map toMF).length,
          (((R.acc.fs ++ R.acc.hostFs).map toMF).get i).value.toK shdP_U
            = mTrue (algebraMap GF shdP_K (rootFp 9).toGF)
                (wtOf shdP_U ((R.acc.fs ++ R.acc.hostFs).map toMF) 23) (mA shdP_U w.coreT.M 23) i)
      ∧ 2504 = w.coreT.TA.rows.length
      ∧ ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) w.coreT.TA
      ∧ (∀ cl ∈ R.acc.claims.a, ClaimTrue shdP_U (2 ^ 14) 14 w.coreT.TA.rows (toZClaim cl))
      ∧ 2606 = TH.rows.length
      ∧ ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) TH
      ∧ (∀ cl ∈ R.acc.claims.h ++ [(Pk k).logupSumClaim], ClaimTrue shdP_U (2 ^ 14) 14 TH.rows (toZClaim cl))
      ∧ 38 = w.TB_prev.rows.length
      ∧ ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) w.TB_prev
      ∧ (∀ cl ∈ R.acc.claims.inp, ClaimTrue shdP_U (2 ^ 14) 14 w.TB_prev.rows (toZClaim cl))) :
    SegComplete adm hOf stOf
      (shdU1_blkSegP tag Pk (shdU1_sgeom Hdr Pk) check shdU1_segPaths digest
        (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) W k)
      (blockSeg (d12aBlockProf Pk (shdU1_sgeom Hdr Pk) check shdU1_segPaths digest
        (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)) k) := by
  let prof := d12aBlockProf Pk (shdU1_sgeom Hdr Pk) check shdU1_segPaths digest
    (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
  intro g x c bnd cr t enc cr' t' hx hrun
  let H := hOf g
  let st := stOf g x c
  let w := W H st x c k
  let bRoot := rootOf H tag 15 w.TB_next
  let tFrame := blockFrame prof H st k bRoot t
  let D := coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 23 (Pk k) w.coreT tFrame
  let bga := ((coreB H (Pk k) D tFrame).1, (coreG H (Pk k) D tFrame).1, (coreA H (Pk k) D tFrame).1)
  let TH := w.coreT.TH bga.1 bga.2.1 bga.2.2
  dsimp only [shdU1_blkSegP] at hrun
  split_ifs at hrun with hown
  obtain ⟨hcrRoot, hcrPend⟩ := of_decide_eq_true hown
  cases hR' : coreProve H (Pk k) D tFrame with
  | error _ => rw [hR'] at hrun; cases hrun
  | ok R =>
    rw [hR'] at hrun
    dsimp only at hrun
    cases hbc : bndCheck (stOf g x c) k (cr.pending ++ R.acc.claims.inp) R.t7 with
    | error _ => rw [hbc] at hrun; cases hrun
    | ok _ =>
      rw [hbc] at hrun
      simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl⟩ := hrun
      obtain ⟨hSc, hTm, hcanA, hcanH, hcanB, hlenA, hlenH, hlenB,
        hgA, hgH, hgB, hslots, hMh, hMt, hrA, hcA, htA, hrH, hcH, htH, hrB, hcB, htB_inp⟩ :=
        hArith g x c cr t R hx hR' hbc
      obtain ⟨hs, -, -, -, -, -, -, -, hmo, hao, hho⟩ := coreProve_ok H (Pk k) D tFrame R hR'
      have hm1 : R.core.maskOpen = (bMask H tag shdP_U shdP_hbij w.coreT.M 23 (R.acc.fs ++ R.acc.hostFs) R.t4).1 :=
        congrArg Prod.fst hmo
      have ha1 : R.core.aOpen = (bOpen H tag w16r2Prm 15 w.coreT.TA R.acc.claims.a R.t5).1 :=
        congrArg Prod.fst hao
      have hho' : (R.core.hOpen, R.t7) = bOpen H tag w16r2Prm 15 TH (R.acc.claims.h ++ [(Pk k).logupSumClaim]) R.t6 := by
        dsimp only [D, coreDataAt] at hho; exact hho
      have hh1 : R.core.hOpen = (bOpen H tag w16r2Prm 15 TH (R.acc.claims.h ++ [(Pk k).logupSumClaim]) R.t6).1 :=
        congrArg Prod.fst hho'
      let io := HonestOpen.bOpen H tag w16r2Prm 15 w.TB_prev (cr.pending ++ R.acc.claims.inp) R.t7
      have hnn : w16r2Prm.nn = 2 ^ 15 := by norm_num [w16r2Prm, PcsPrm.nn]
      have hslen23 : (Pk k).geom.slots.length = 23 := by rw [hgeom50]; decide
      have hdeg : ∀ s, s < (Pk k).geom.slots.length → 1 ≤ slotD (Pk k) s ∧ slotD (Pk k) s < gP := by
        intro s hs
        rw [hslen23] at hs
        obtain ⟨h1, h5, -, -⟩ := Exec.Block.W16R2.shield_slot_facts s hs
        change 1 ≤ ((Pk k).geom.slots.getD s (0, 0, 0)).2.2 ∧ ((Pk k).geom.slots.getD s (0, 0, 0)).2.2 < gP
        rw [hgeom50]
        exact ⟨h1, lt_of_le_of_lt h5 (by norm_num [gP])⟩
      have hslots' : SlotsSum H (Pk k) shdP_U w.coreT.slot bga.1 bga.2.1 bga.2.2
          (Pk k).geom.slots.length [] 0 {} (coreT3 H (Pk k) D tFrame) := by
        rw [hslen23]; exact hslots
      have hbv := shdU1_blockVerify_of_tables_w16 H tag (Pk k) 23 covRowsW16
        hPm hPp hdA hdH hdM w.coreT tFrame R hR' hdeg hpre hslots' hMh hMt hrA hcA htA hrH hcH htH
      have hsgEq : shdU1_sgeom Hdr Pk st k = ⟨shdU1_blkGeom50, shdU1_blkDim, 0, 28, k + 1, 38, 2⟩ := by
        unfold shdU1_sgeom; rw [hgeom50]
      obtain ⟨hgt, hdom, henc, hee, hcm, hcl, hinc, hceil⟩ := shdU1_sgeom_facts k hk
      obtain ⟨hslLen, hslCan, hslSh⟩ := slotsProve_shape_canon H (Pk k) shdP_U w.coreT.slot
        bga.1 bga.2.1 bga.2.2 hSc hTm (Pk k).geom.slots.length [] 0 {} (coreT3 H (Pk k) D tFrame)
        R.core.slots R.recs R.acc R.t4 hslots' hs
      have hnQ : 0 < w16r2Prm.nQ := by norm_num [w16r2Prm]
      have hcan : CoreCanon R.core := by
        refine ⟨hslCan, ?_, ?_, ?_⟩
        · rw [hm1]; exact bMask_canon H tag shdP_U shdP_hbij w.coreT.M 23 _ _
        · rw [ha1]; exact bOpen_canon H tag w16r2Prm 15 hnn hnQ w.coreT.TA hcanA _ _
        · rw [hh1]; exact bOpen_canon H tag w16r2Prm 15 hnn hnQ TH hcanH _ _
      have hmSh := bMask_shape H tag shdP_U shdP_hbij w.coreT.M 23 (R.acc.fs ++ R.acc.hostFs) R.t4
      have haSh := bOpen_shape H tag w16r2Prm 15 hnn hnQ w.coreT.TA hlenA R.acc.claims.a R.t5
      have hhSh := bOpen_shape H tag w16r2Prm 15 hnn hnQ TH hlenH (R.acc.claims.h ++ [(Pk k).logupSumClaim]) R.t6
      have hbSh := bOpen_shape H tag w16r2Prm 15 hnn hnQ w.TB_prev hlenB (cr.pending ++ R.acc.claims.inp) R.t7
      have hsh : CoreShape (shdU1_sgeom Hdr Pk st k).g R.core := by
        rw [hsgEq]
        refine ⟨by rw [hslLen, hslen23]; rfl, fun i p s t' hp hs' ht' =>
            hslSh i p s t' hp (by rw [Nat.zero_add, hgeom50]; exact hs') (by rw [Nat.zero_add, hgeom50]; exact ht'),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hm1]; exact hmSh.1
        · rw [hm1]; exact hmSh.2.1
        · rw [hm1]; exact hmSh.2.2.1
        · rw [hm1]; exact hmSh.2.2.2
        · intro o ho
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · rw [ha1]
            exact ⟨haSh.2.2.1, haSh.2.1, haSh.2.2.2.1, fun col hcol => ⟨(haSh.2.2.2.2 col hcol).1, (haSh.2.2.2.2 col hcol).2.2⟩⟩
          · rw [hh1]
            exact ⟨hhSh.2.2.1, hhSh.2.1, hhSh.2.2.2.1, fun col hcol => ⟨(hhSh.2.2.2.2 col hcol).1, (hhSh.2.2.2.2 col hcol).2.2⟩⟩
        · rw [ha1, haSh.1, show w16r2Prm.logCols = 14 from rfl, hgA]; rfl
        · rw [hh1, hhSh.1, show w16r2Prm.logCols = 14 from rfl, hgH]; rfl
        · intro col hcol; rw [ha1] at hcol
          exact (haSh.2.2.2.2 col hcol).2.1.trans hrA.symm
        · intro col hcol; rw [hh1] at hcol
          exact (hhSh.2.2.2.2 col hcol).2.1.trans hrH.symm
      have hic : HidingCanon io.1 := bOpen_canon H tag w16r2Prm 15 hnn hnQ w.TB_prev hcanB _ _
      have his : HidingShape (shdU1_sgeom Hdr Pk st k).ed (shdU1_sgeom Hdr Pk st k).incoming.1
          (shdU1_sgeom Hdr Pk st k).incoming.2 io.1 := by
        rw [hsgEq]
        refine ⟨hbSh.1.trans hgB, hbSh.2.1, hbSh.2.2.1, hbSh.2.2.2.1, fun col hcol => ?_⟩
        obtain ⟨hj, hclen, hcp⟩ := hbSh.2.2.2.2 col hcol
        exact ⟨hj, hclen.trans hrB.symm, hcp⟩
      have hdec : decodeSegment (shdU1_sgeom Hdr Pk st k) bnd (posTag H t)
            (encSeg bnd (shdU1_sgeom Hdr Pk st k).l (shdU1_sgeom Hdr Pk st k).k (posTag H t)
              ⟨some bRoot, R.core, io.1, none⟩ (posTag H io.2))
          = .ok (⟨some bRoot, R.core, io.1, none⟩, posTag H io.2) :=
        d12a_codec_of_enc (shdU1_sgeom Hdr Pk st k) (by rw [hsgEq]; exact hgt)
          (by rw [hsgEq]; exact hdom) (by rw [hsgEq]; exact henc) (by rw [hsgEq]; exact hee)
          bnd bRoot R.core io.1 hcan hsh (by rw [hsgEq]; exact hcm) hic his (by rw [hsgEq]; exact hcl)
          (fun start e => encSeg_length (shdU1_sgeom Hdr Pk st k) (by rw [hsgEq]; exact hgt) bnd start
            ⟨some bRoot, R.core, io.1, none⟩ e hsh (by rw [hsgEq, hcm]; rfl) his (by rw [hsgEq]; exact hcl) rfl)
          (by rw [hsgEq]; exact hceil) (posTag H t) (posTag H io.2)
      have hpaths : shdU1_segPaths st ⟨some bRoot, R.core, io.1, none⟩ = .ok () :=
        shdU1_segPaths_ok st _
          (by rw [ha1]; exact bOpen_pathsDepth H tag "A" w16r2Prm 15 hnn hnQ w.coreT.TA _ _ 0)
          (by rw [hh1]; exact bOpen_pathsDepth H tag "H" w16r2Prm 15 hnn hnQ TH _ _ 0)
          (by rw [hm1]; exact bMask_pathsDepth H tag shdP_U shdP_hbij "M" w.coreT.M 23 _ _ 0)
          (bOpen_pathsDepth H tag "B" w16r2Prm 15 hnn hnQ w.TB_prev _ _ 0)
      have hcb : shdU1_bndOpen tag 38 H st k cr.root (cr.pending ++ R.acc.claims.inp) io.1 R.t7 = .ok io.2 := by
        have htAll : ∀ cl ∈ cr.pending ++ R.acc.claims.inp, ClaimTrue shdP_U (2 ^ 14) 14 w.TB_prev.rows (toZClaim cl) := by
          intro cl hcl
          rcases List.mem_append.mp hcl with h1 | h2
          · exact hcrPend cl h1
          · exact htB_inp cl h2
        show pcsAt tag 14 1 280 H cr.root 38 (cr.pending ++ R.acc.claims.inp) io.1 R.t7 = .ok io.2
        rw [hcrRoot, hrB]
        exact pcsAt_of_prove H tag shdP_U shdP_hU 14 1 280 (by norm_num) (by norm_num) w.TB_prev
          (by simpa only [show (2 : ℕ) ^ 14 * 2 ^ 1 = 2 ^ 15 by norm_num] using hcB) _ htAll _
      -- Assemble `blockSeg (d12aBlockProf ...) k` acceptance step-by-step
      dsimp only [blockSeg, d12aBlockProf]
      refine bind_ok_of (hCheck g x c hx) ?_
      refine bind_ok_of hdec ?_
      refine bind_ok_of hpaths ?_
      refine bind_ok_of (a := bRoot) rfl ?_
      refine bind_ok_of hbv ?_
      refine bind_ok_of hbc ?_
      refine bind_ok_of hcb ?_
      rfl

end BoundedBlockW16

/-! ## 4. Concrete W16R2 `OpenGeom` & `checkField` group-count lemmas -/

section OpenGeomU1

/-- Concrete `OpenGeom` for Shieldstral W16R2 (`export_u1`) block commitment `A`:
`2280` data rows + `2 * 111 = 222` site mask rows (`2280..2501`) + `2` prox rows (`2502..2503`) = `2504` rows,
`36` opening groups. -/
def shdU1_blkOpenGeomA : OpenGeom := ⟨2504, (List.range 222).map (2280 + ·), none, 2502, 36⟩

/-- Concrete `OpenGeom` for Shieldstral W16R2 (`export_u1`) block commitment `H`:
`2516` data rows (ending with the zero-sum helper pair `U = (2514, 2515)`) + `2 * 44 = 88` site mask rows
(`2516..2603`) + `2` prox rows (`2604..2605`) = `2606` rows, `9` opening groups. -/
def shdU1_blkOpenGeomH : OpenGeom := ⟨2606, (List.range 88).map (2516 + ·), some (2514, 2515), 2604, 9⟩

/-- Concrete `Cm → OpenGeom` for `Exec.checkField` on Shieldstral W16R2 blocks. -/
def shdU1_blkOpenGeom : Cm → OpenGeom
  | .a => shdU1_blkOpenGeomA
  | _ => shdU1_blkOpenGeomH

private theorem range_map_add (s n : ℕ) : (List.range n).map (s + ·) = List.range' s n := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

theorem shdU1_blkOpenGeomA_siteRows :
    shdU1_blkOpenGeomA.siteRows = List.range' 2280 222 :=
  range_map_add 2280 222

theorem shdU1_blkOpenGeomH_siteRows :
    shdU1_blkOpenGeomH.siteRows = List.range' 2516 88 :=
  range_map_add 2516 88

/-- Consistency check: `H` plane `43` (the zero-sum helper `U`) in `DefW16.logupSumW16 c0` occupies rows `(2514, 2515)`. -/
theorem shdU1_hOff_U :
    Exec.Block.DefW16.hOff Exec.Block.Join.W16U1.c0 43 = (2514 * 2 ^ 14, 2515 * 2 ^ 14) := by
  decide +kernel

/-- Concrete `checkOpeningExec` group-count discharge for W16R2 block `A` (`36` groups). -/
theorem shdU1_blk_hgrpA_of_checkOpeningExec (H : HIn → Dig) (cl : List Exec.Block.ZClaim) (t : Tr)
    (h : checkOpeningExec H shdU1_blkOpenGeomA 14 cl t = .ok ()) :
    (groupZclaims (cl.map toZClaim) 2504 14).length = 36 :=
  groupZclaims_length_of_checkOpeningExec H shdU1_blkOpenGeomA 14 2504 cl t h

/-- Concrete `checkOpeningExec` group-count discharge for W16R2 block `H` (`9` groups). -/
theorem shdU1_blk_hgrpH_of_checkOpeningExec (H : HIn → Dig) (cl : List Exec.Block.ZClaim) (t : Tr)
    (h : checkOpeningExec H shdU1_blkOpenGeomH 14 cl t = .ok ()) :
    (groupZclaims (cl.map toZClaim) 2606 14).length = 9 :=
  groupZclaims_length_of_checkOpeningExec H shdU1_blkOpenGeomH 14 2606 cl t h

end OpenGeomU1

end ZK60.HonestShieldU1
