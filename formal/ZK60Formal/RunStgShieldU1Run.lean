/-
D63 Item 6, Wave 3B (part 2 — `RunStgShieldU1Run.lean`): **concrete W16R2 Shieldstral `export_u1` 28-segment
run-level opening/mask aliveness (`rtKBW`, `rtKMW`, `rtKAW`), stage aliveness (`hsl_stg`, `hR0_stg`, `hR1_stg`,
`hH0_stg`, `hH1_stg`, `hLU_stg`), stage/endpoint doom covers (`hdin_cl`, `hdout`, `hdzero`), and endpoint
column-test cover (`shdU1_epKinds`, `shdU1_inst_hX`).**

Builds directly on `RunStgShieldU1Bridges.lean` (W16R2 stage run bridges) and `RunBlkU1RkD.lean`
(`shdU1_rtRun`, `shdU1_RkD_inst`, `shdU1_RkD_inst_valid`), with zero dependency on `RunBlkU1Alive.lean`.

Exported declarations (in `namespace ZK60.ProtocolClassify`):
1. **Kinds 1–3 alive across all 28 parts (`rtKBW`, `rtKMW`, `rtKAW`)**:
   `shdU1_inst_KBW_al`, `shdU1_inst_KMW_al`, `shdU1_inst_KAW_al`.
2. **Concrete stage aliveness at parts `0` and `27`**:
   `shdU1_inst_hal_sl_stg`, `shdU1_inst_hal_r0_stg`, `shdU1_inst_hal_r1_stg`, `shdU1_inst_hal_h0_stg`,
   `shdU1_inst_hal_h1_stg`, `shdU1_inst_hal_lu_stg_gen`, `shdU1_inst_hal_lu_stg`.
3. **Stage/endpoint doom covers**:
   `shdU1_inst_hdin_cl`, `shdU1_inst_hdout`, `shdU1_inst_hdzero`.
4. **Endpoint column-test cover and budget**:
   `shdU1_epT`, `shdU1_epKinds`, `shdU1_epKinds_ℓ`, `shdU1_epKinds_lin`, `shdU1_epKinds_bud`, `shdU1_inst_hX`.

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/
import ZK60Formal.RunStgShieldU1Bridges
import ZK60Formal.RunBlkU1RkD
import ZK60Formal.RunStgShieldU1OutAlg
import ZK60Formal.RunStgShieldEmbFold
import ZK60Formal.RunStgShieldClTopL
import ZK60Formal.RunTrWin
import ZK60Formal.RunEpXTest
import ZK60Formal.RunChainAssemble
import ZK60Formal.RunStgShieldIOPin

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockShape BlockPublic)
open ZK60.Exec.Block (BlockParams Cm)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.ProtocolClassify.RunShapeP (InOkP OutOkP)
open ZK60.Out (OutCSat)

/-! ## 1. Transport and concrete geometry helpers for `shdU1_rtRun` / `shdU1_RkD_inst` -/

section Helpers

private theorem shdU1_zero_lt_26_run : 0 < 26 := by decide

private theorem rtKBW_al_congr {K α : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf) (rd : α → List Op × List RtData)
    (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {D D' : RtKData K Lq} (heq : D = D')
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (hD' : D'.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hal : (rtKBW key domain hs Lq hL pf rd hL64 hv U hbij D' hD').Al n lg τ) :
    (rtKBW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ := by
  subst heq
  exact hal

private theorem rtKMW_al_congr {K α : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf) (rd : α → List Op × List RtData)
    (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {D D' : RtKData K Lq} (heq : D = D')
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (hD' : D'.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hal : (rtKMW key domain hs Lq hL pf rd hL64 hv U hbij D' hD').Al n lg τ) :
    (rtKMW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ := by
  subst heq
  exact hal

private theorem rtKMW_dm_congr {K α : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf) (rd : α → List Op × List RtData)
    (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {D D' : RtKData K Lq} (heq : D = D')
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (hD' : D'.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ¬ (rtKMW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) :
    ¬ (rtKMW key domain hs Lq hL pf rd hL64 hv U hbij D' hD').Dm n lg τ := by
  subst heq
  exact h

private theorem rtKAW_dm_congr {K α : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf) (rd : α → List Op × List RtData)
    (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {D D' : RtKData K Lq} (heq : D = D')
    (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (hD' : D'.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ¬ (rtKAW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) :
    ¬ (rtKAW key domain hs Lq hL pf rd hL64 hv U hbij D' hD').Dm n lg τ := by
  subst heq
  exact h

private theorem shdU1_hW_of_E {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (G : QB Lq → Dig) (s : ClsStmt Hdr) (segs : ClsReceipt)
    (hE : classifyVerifyE (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow
      (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck) (liftH G) s segs = .ok ()) :
    let Rn := shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck
    let Vi := shdP_incV tag Rp embDigest embFold bInRow
    let F := shdU1_outcV tag Rp wDigest bOutRow
    vdWin Vi ((Rn.tr G (s, segs)).take (Rn.pf.off 0 + (rcIncPart Vi 256 256).pre)) = Vi
      ∧ vdWout F ((Rn.tr G (s, segs)).take (Rn.pf.off 27 + (rcOutcPart (F 0) 256 280 1).pre)) = F s.verdict := by
  intro Rn Vi F
  refine ⟨rfl, ?_⟩
  have hv1 : s.verdict ≤ 1 := vdChk_le check0 s (vd_check0_of_accept _ _ _ _ hE shdU1_zero_lt_26_run)
  have h8 := ab_off0 hw Rn (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck) G s segs hE
  rw [RtProf.off_zero] at h8
  have hle : Rn.pf.hdrLen ≤ Rn.pf.off 27 := Nat.le_add_right _ _
  have h6 : 6 < Rn.pf.off 27 + (rcOutcPart (F 0) 256 280 1).pre := by omega
  have habs := ab_verdictAbs hw Rn (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold
    bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck) G s segs hE _ h6
  unfold vdWout
  rw [vdByte_eq _ _ habs (by omega)]

private theorem shdU1_Iin_pA_at {Hdr K : Type} [Field K] [Algebra GF K] (U : K) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    RkPcsAt U tag ogStage (shdP_Iin (Hdr := Hdr) Lq hL20 tag Rp embDigest embFold bInRow).pA :=
  rcIncAt_pA_stage U tag Lq hL20 (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow)
    shdP_stgDim shdP_epDim 3 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl

private theorem shdU1_Iin_pH_at {Hdr K : Type} [Field K] [Algebra GF K] (U : K) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    RkPcsAt U tag ogStage (shdP_Iin (Hdr := Hdr) Lq hL20 tag Rp embDigest embFold bInRow).pH :=
  rcIncAt_pH_stage U tag Lq hL20 (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow)
    shdP_stgDim shdP_epDim 3 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl

private theorem shdU1_Iin_pX_at {Hdr K : Type} [Field K] [Algebra GF K] (U : K) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    RkPcsAt U tag ogEp (shdP_Iin (Hdr := Hdr) Lq hL20 tag Rp embDigest embFold bInRow).pX :=
  rcIncAt_pX_ep U tag Lq hL20 (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow)
    shdP_stgDim shdP_epDim 2 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl

/-- Generic `C`/`ops` wrapper around `ssh_hdzW_coreU` (avoids unfolding `epTokenCommit` at concrete `6, 1`). -/
private theorem shdU1_hdzW_epxOps {K Hdr Salt : Type} [Field K] [Fintype K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq)
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (P0 : Block.BlockParams) (Vi : IncV) (Pof : List Fp2 → Block.BlockParams)
    (hPof : ∀ ch, Pof ch = Vi.bp (incCtx Vi.pub ch)) (n0 hdrLen m lc h Q e rA rH : ℕ)
    {T : Type} (Rr dR : ℕ) {pos : T → Fin dR × Fin (2 ^ 8)}
    (hpos : Function.Injective pos) (place : Fin dR → Fin Rr) (hPlace : ∀ k : Fin dR, (place k).val = k.val)
    (msg : (T → ℕ) → Salt → Fin Rr → Fin (2 ^ 8) → GF)
    (msg_place : ∀ v r k, msg v r (place k) = posPlane pos v k) (pad : Salt → Fin Rr → Fin 256 → GF)
    (salt : Salt → Fin (2 ^ 11) → Dig) (path : Salt → Fin (2 ^ 11) → List Dig) (tagc : MTag)
    (C : PlaneCommit (T → ℕ) (ClsStmt Hdr) Salt)
    (hC : C = epTokenCommit Rr dR hpos place msg msg_place pad salt path (ClsStmt.inRoot (Hdr := Hdr)) tagc)
    (ops : List (QB Lq × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (hops : ∀ lg s, HEq (ops lg s) (epxOps (Hdr := Hdr) tag Lq h64 key domain hs hL abRdIn 11 Rr (N := 2 ^ 11) lg s))
    (rO lcO QO : ℕ) (XO : StgVw Lq → Fin rO → Fin (2 ^ lcO + QO) → K)
    (hostOf : ℕ → List (ℕ × ℕ)) (F : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (dg : ℕ → ℕ) (eI : ℕ) (Λ : StgVw Lq → List (List UInt8 × K) → Prop)
    (G : QB Lq → Dig) (Lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) (s : ClsStmt Hdr)
    (hP : ∀ ch, StgSame P0 (Pof ch))
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hslots : 0 < P0.geom.slots.length)
    (hlc : Vi.pub.lt ≤ lc) (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hroot : ∀ a, 1 < a → (Block.absAt (τ.take a) 1).bind abRdIn = some s.inRoot)
    (k : Fin C.dR) (i : Fin C.n)
    (hT : Vi.pub.tokens ≤ k.val * 2 ^ 8 + i.val) (hx0 : k.val * 2 ^ 8 + i.val < Vi.pub.inEpWords)
    (hnz : (C.decodeIn (ops Lg s) 768).1 (C.place k) i ≠ 0) :
    StgDoomAtV U key domain P0 Pof m hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostOf
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) F
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen m lc h Q e rA rH
        (stgCsIOm U Rr 8 256 rO lcO QO (epUxV tag Lq h64 key domain hs hL Rr) XO))
      dg eI Λ G Lg τ := by
  subst hC
  have ho : ops Lg s = epxOps (Hdr := Hdr) tag Lq h64 key domain hs hL abRdIn 11 Rr (N := 2 ^ 11) Lg s :=
    eq_of_heq (hops Lg s)
  rw [ho] at hnz
  obtain ⟨x0, hx0d⟩ : ∃ x0, x0 = k.val * 2 ^ 8 + i.val := ⟨_, rfl⟩
  rw [← hx0d] at hT hx0
  have hiLt : i.val < 2 ^ 8 := i.isLt
  have hk : x0 / 2 ^ 8 = k.val := by
    rw [hx0d, Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hiLt, zero_add]
  have hi : x0 % 2 ^ 8 = i.val := by
    rw [hx0d, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiLt]
  have hR : x0 / 2 ^ 8 < Rr := by rw [hk, ← hPlace k]; exact (place k).isLt
  have e1 : (epTokenCommit Rr dR hpos place msg msg_place pad salt path (ClsStmt.inRoot (Hdr := Hdr)) tagc).place k
      = ⟨x0 / 2 ^ 8, hR⟩ :=
    Fin.ext (by show (place k).val = x0 / 2 ^ 8; rw [hPlace k, hk])
  have e2 : i = ⟨x0 % 2 ^ 8, Nat.mod_lt _ (Nat.two_pow_pos 8)⟩ := Fin.ext hi.symm
  rw [e1, e2] at hnz
  exact ssh_hdzW_coreU U hbij tag h64 hU key domain hs hL P0 Vi Pof hPof n0 hdrLen m lc h Q e rA rH Rr dR hpos place
    msg msg_place pad salt path (ClsStmt.inRoot (Hdr := Hdr)) tagc rO lcO QO XO hostOf F dg eI Λ G Lg τ s.inRoot hP
    hgeom hgt hslots hlc hep hpow hroot x0 hT hx0 hR hnz

/-- Generic W16R2 `hXI` at the wrapped extractor `epxBndEW`/`epxIOEW` (twin of `epxIO_hXI`, avoiding concrete
`epTokenCommit` unfolding). -/
private theorem shdU1_epxIOEW_hXI {K Hdr Salt : Type} [Field K] [Fintype K] [Algebra GF K] {Lq : ℕ}
    (R dR : ℕ) {pos : shieldS0.Tok → Fin dR × Fin (2 ^ 8)} (hpos : Function.Injective pos)
    (place : Fin dR → Fin R) (msg : (shieldS0.Tok → ℕ) → Salt → Fin R → Fin (2 ^ 8) → GF)
    (msg_place : ∀ v r k, msg v r (place k) = posPlane pos v k) (pad : Salt → Fin R → Fin 256 → GF)
    (salt : Salt → Fin (2 ^ 11) → Dig) (path : Salt → Fin (2 ^ 11) → List Dig) (tagc : MTag)
    (C : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt)
    (hC : C = epTokenCommit R dR hpos place msg msg_place pad salt path (ClsStmt.inRoot (Hdr := Hdr)) tagc)
    (mk : C.SaltMk) (posC : shieldS0.Tok → Fin C.dR × Fin C.n) (hposC : HEq posC pos)
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf)
    (rd : ClsStmt Hdr × ClsReceipt → List Op × List RtData)
    (D : RtKData K Lq) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool)) (Lb : ℕ) (prow : shieldS0.Tok)
    (E0 : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt)
    (ops : List (QB Lq × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (hops : ∀ lg s, HEq (ops lg s) (epxOps (Hdr := Hdr) tag Lq h64 key domain hs hL abRdIn 11 R (N := 2 ^ 11) lg s))
    (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) (hdr : List (TItem × Dig)) (x : List UInt8)
    (r : Dig) (hx : Block.absAt hdr 1 = some x) (hr : abRdIn x = some r) (hsr : s.inRoot = r)
    (hex : ∃ (Mg : Fin C.R → Fin C.n → GF) (Pd : Fin C.R → Fin C.Q → GF) (S : Finset (Fin C.N)),
      C.N ≤ S.card + 768 ∧ ∀ j ∈ S, ∃ o, ops lg s j = some o ∧ o.col = C.colOf Mg Pd j)
    (t : shieldS0.Tok) (row : Fin R) (col : Fin (2 ^ 8 + 256)) (hrow : row = place (pos t).1)
    (hcol : col.val = (pos t).2.val) :
    epUxV (K := K) tag Lq h64 key domain hs hL R (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg hdr)
        row col
      = algebraMap GF K ((epxE C mk posC ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0
          (epxIOEW C posC ops U tag h64 key domain hs hL pf rd D dPos0 Lb prow E0)) lg s rc).tokW t) := by
  subst hC hsr
  have hp : posC = pos := eq_of_heq hposC
  have ho : ops = epxOps (Hdr := Hdr) tag Lq h64 key domain hs hL abRdIn 11 R (N := 2 ^ 11) := by
    funext lg' s'
    exact eq_of_heq (hops lg' s')
  rw [hp, ho]
  rw [ho] at hex
  exact epUxV_tokW tag Lq h64 key domain hs hL R dR hpos place msg msg_place pad salt path (ClsStmt.inRoot (Hdr := Hdr))
    tagc s.inRoot lg hdr x hx hr hex t row col hrow hcol

end Helpers

/-! ## 2. Concrete 28-segment run theorems on `shdU1_rtRun` / `shdU1_RkD_inst` -/

section ConcreteU1Run

variable {Hdr K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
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

set_option quotPrecheck false

local notation "PkU" => shdU1_Pk0 tag ioIn ioOut checkOpening Rp
local notation "HPkU" => shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR
local notation "ViU" => shdP_incV tag Rp embDigest embFold bInRow
local notation "FoU" => shdU1_outcV tag Rp wDigest bOutRow
local notation "IinU" => shdP_Iin (Hdr := Hdr) Lq hL20 tag Rp embDigest embFold bInRow
local notation "OoutU" => shdU1_Oout (Hdr := Hdr) Lq hL20 tag Rp wDigest bOutRow
local notation "BpU" => shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp
local notation "PXkU" => shdU1_bndPcs (St := ClsStmt Hdr) tag 38
local notation "P0inU" => shdP_P0in tag Rp embDigest embFold bInRow
local notation "P0outU" => shdU1_P0out tag Rp wDigest bOutRow
local notation "PinU" => rcIncPart (ViU) 256 256
local notation "PoutU" => rcOutcPart (FoU 0) 256 280 1
local notation "AbsU" => Exec.Block.absOfC (chainEncB key domain hs Lq hL)
local notation "RunVU" =>
  shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow PkU check0 paths digest bndCheck
local notation "RnU" =>
  shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "HvU" =>
  shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "CsIOIU" =>
  csIOI_w16 U tag (le64_of_le20 hL20) key domain hs hL 6 (PXkU 0).rows ((RnU).pf.off 0 + 2)
local notation "CsIOOU" =>
  csIOO_w16 U tag (le64_of_le20 hL20) (OoutU).pX.rows ((RnU).pf.off 26 + 2)
local notation "ΛIU" =>
  shd_ΛIW16 U tag (le64_of_le20 hL20) Rp.inp (shdP_incPub Rp embDigest embFold) (shdEpad Rp.inp)
    ((RnU).pf.off 0 + 2) ((RnU).pf.off 0 + 5)
local notation "ΛOU" =>
  shd_ΛO U tag (le64_of_le20 hL20) (shdP_outcPub Rp wDigest) ((RnU).pf.off 27 + 2)
local notation "RkDU" =>
  shdU1_RkD_inst U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "BaseU" =>
  shdU1_RkBase U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26 shdU1_zero_lt_26_run
    (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
local notation "BadU" =>
  BadEvW16 tag Lq (le64_of_le20 hL20) key domain hs hL
    (fun _ => rcIncGeom (ViU) 28) (fun _ => rcOutcGeom (FoU 0) 28) (shdU1_sgeom Hdr PkU) 26
local notation "CinU" => shdP_cin Hdr tag
local notation "OpsU" =>
  epxOps (Hdr := Hdr) tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
local notation "XEU" => fun (_ : StgVw Lq) (_ : Fin 0) (_ : Fin (2 ^ 0 + 0)) => (0 : K)

private theorem shdU1_RkDU_eq_ebData :
    RkDU = ebData U tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn (RnU).pf
      (rxPs (BaseU) 26
        (rxDinG ogStage (RnU).pf (PinU).S 8 (IinU).pA.rows (IinU).pH.rows (IinU).nA (IinU).nH 15)
        (fun k => rxDblkG ogW16 (RnU).pf k (BpU k).S (PkU k).nFunctionals (BpU k).pA.rows (BpU k).pH.rows
          (BpU k).nA (BpU k).nH)
        (rxDoutG ogStage (RnU).pf 26 (PoutU).S 14 (OoutU).pA.rows (OoutU).pH.rows (OoutU).nA (OoutU).nH))
      (rxAcc (vdWin ViU) (vdWout FoU) PkU (RnU).pf 26)
      (rxLsc (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PkU 26) (2 ^ 26) :=
  shdU1_RkD_eq_ebData U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26 shdU1_zero_lt_26_run
    (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU

private theorem shdU1_BaseU_0 :
    (BaseU 0).gX = rkAt ogEp (IinU).pX.rows 1 ∧ (BaseU 0).nX = (IinU).nIn :=
  let h := shdU1_RkBase_gX_nX U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU 0
  ⟨h.1.trans (shdU1_RkBaseX_0_gX (K := K) Lq 26 (RnU).pf _ _ _ _ _ _ _ _).1,
   h.2.trans (shdU1_RkBaseX_0_gX (K := K) Lq 26 (RnU).pf _ _ _ _ _ _ _ _).2⟩

private theorem shdU1_BaseU_1 :
    (BaseU 1).gX = rkAt ogW16 (PXkU 0).rows ((RnU).pf.off 0 + 2)
      ∧ (BaseU 1).nX = (IinU).nOut + (BpU 0).nIn :=
  let h := shdU1_RkBase_gX_nX U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU 1
  ⟨h.1.trans (shdU1_RkBaseX_1_gX (K := K) Lq 26 shdU1_zero_lt_26_run (RnU).pf _ _ _ _ _ _ _ _).1,
   h.2.trans (shdU1_RkBaseX_1_gX (K := K) Lq 26 shdU1_zero_lt_26_run (RnU).pf _ _ _ _ _ _ _ _).2⟩

private theorem shdU1_BaseU_blk (k : ℕ) (hk : k + 1 < 26) :
    (BaseU (k + 1 + 1)).gX = rkAt ogW16 (PXkU (k + 1)).rows ((RnU).pf.off (k + 1) + 2)
      ∧ (BaseU (k + 1 + 1)).nX = (BpU k).nOut + (BpU (k + 1)).nIn :=
  let h := shdU1_RkBase_gX_nX U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU (k + 1 + 1)
  ⟨h.1.trans (shdU1_RkBaseX_blk_gX (K := K) Lq 26 (RnU).pf _ _ _ _ _ _ _ _ k hk).1,
   h.2.trans (shdU1_RkBaseX_blk_gX (K := K) Lq 26 (RnU).pf _ _ _ _ _ _ _ _ k hk).2⟩

private theorem shdU1_BaseU_out (k : ℕ) (hk : k + 1 = 26) :
    (BaseU (k + 1 + 1)).gX = rkAt ogW16 (OoutU).pX.rows ((RnU).pf.off (k + 1) + 2)
      ∧ (BaseU (k + 1 + 1)).nX = (BpU k).nOut + (OoutU).nIn :=
  let h := shdU1_RkBase_gX_nX U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU (k + 1 + 1)
  ⟨h.1.trans (shdU1_RkBaseX_out_gX (K := K) Lq 26 (RnU).pf _ _ _ _ _ _ _ _ k hk).1,
   h.2.trans (shdU1_RkBaseX_out_gX (K := K) Lq 26 (RnU).pf _ _ _ _ _ _ _ _ k hk).2⟩

private theorem shdU1_RkDU_lu0 :
    (RkDU).lu 0 = [stgLkSqV 15 ((RnU).pf.off 0 + 5) shdP_eI AbsU ΛIU] := by
  rw [shdU1_RkDU_eq_ebData]
  exact (shdU1_hb0 U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26 shdU1_zero_lt_26_run
    (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU).hlu

private theorem shdU1_RkDU_lu27 :
    (RkDU).lu 27 = [stgLkSqV 2 ((RnU).pf.off 27 + 2) shdP_eO AbsU ΛOU] := by
  rw [shdU1_RkDU_eq_ebData]
  have hOut := rxPs_out (BaseU) 26
    (rxDinG ogStage (RnU).pf (PinU).S 8 (IinU).pA.rows (IinU).pH.rows (IinU).nA (IinU).nH 15)
    (fun k => rxDblkG ogW16 (RnU).pf k (BpU k).S (PkU k).nFunctionals (BpU k).pA.rows (BpU k).pH.rows
      (BpU k).nA (BpU k).nH)
    (rxDoutG ogStage (RnU).pf 26 (PoutU).S 14 (OoutU).pA.rows (OoutU).pH.rows (OoutU).nA (OoutU).nH)
  exact (congrArg RkPart.lu hOut).trans (shdU1_hbL U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL
    26 shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU).hlu

private theorem shdU1_RkDU_nil0 :
    (RkDU).r1 0 = [] ∧ (RkDU).h0 0 = [] ∧ (RkDU).h1 0 = [] := by
  rw [shdU1_RkDU_eq_ebData]
  have h0 := shdU1_hb0 U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26 shdU1_zero_lt_26_run
    (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  exact ⟨h0.hr1, h0.hh0, h0.hh1⟩

private theorem shdU1_RkDU_nil27 :
    (RkDU).r1 27 = [] ∧ (RkDU).h0 27 = [] ∧ (RkDU).h1 27 = [] := by
  rw [shdU1_RkDU_eq_ebData]
  have hL' := shdU1_hbL U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26 shdU1_zero_lt_26_run
    (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hOut := rxPs_out (BaseU) 26
    (rxDinG ogStage (RnU).pf (PinU).S 8 (IinU).pA.rows (IinU).pH.rows (IinU).nA (IinU).nH 15)
    (fun k => rxDblkG ogW16 (RnU).pf k (BpU k).S (PkU k).nFunctionals (BpU k).pA.rows (BpU k).pH.rows
      (BpU k).nA (BpU k).nH)
    (rxDoutG ogStage (RnU).pf 26 (PoutU).S 14 (OoutU).pA.rows (OoutU).pH.rows (OoutU).nA (OoutU).nH)
  exact ⟨(congrArg RkPart.r1 hOut).trans hL'.hr1,
    (congrArg RkPart.h0 hOut).trans hL'.hh0,
    (congrArg RkPart.h1 hOut).trans hL'.hh1⟩

/-! ### 2.1 Opening & Mask Kinds Alive across ALL 28 Parts (`rtKBW`, `rtKMW`, `rtKAW`) -/

/-- **Kind 1 (`rtKBW`) alive across all 28 parts** on any accepted W16R2 Shieldstral `export_u1` run outside
`BadEvW16`. -/
theorem shdU1_inst_KBW_al
    (hU : U ^ 2 = algebraMap GF K 7)
    (hD : (RkDU).ValidW AbsU (RnU).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVU (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hbad : ¬ BadU A G) :
    (rtKBW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Al
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)) := by
  have hDe := shdU1_RkDU_eq_ebData U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hDe_valid : (ebData U tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn (RnU).pf
      (rxPs (BaseU) 26
        (rxDinG ogStage (RnU).pf (PinU).S 8 (IinU).pA.rows (IinU).pH.rows (IinU).nA (IinU).nH 15)
        (fun k => rxDblkG ogW16 (RnU).pf k (BpU k).S (PkU k).nFunctionals (BpU k).pA.rows (BpU k).pH.rows
          (BpU k).nA (BpU k).nH)
        (rxDoutG ogStage (RnU).pf 26 (PoutU).S 14 (OoutU).pA.rows (OoutU).pH.rows (OoutU).nA (OoutU).nH))
      (rxAcc (vdWin ViU) (vdWout FoU) PkU (RnU).pf 26)
      (rxLsc (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PkU 26) (2 ^ 26)).ValidW AbsU (RnU).pf :=
    hDe ▸ hD
  refine rtKBW_al_congr key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij hDe hD hDe_valid _ _ _ ?_
  have hW := shdU1_hW_of_E Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck G (A.run G).1 (A.run G).2 hE
  have hin_lay := shdP_incLay_nums Rp embDigest embFold
  have hout_lay := shdP_outcLay_nums Rp wDigest
  have hfIA : 8 * (IinU).pA.rows ≤ Lq := by
    change 8 * (incLay (shdP_incPub Rp embDigest embFold) 14).aRows ≤ Lq
    rw [hin_lay.1]; omega
  have hfIH : 8 * (IinU).pH.rows ≤ Lq := by
    change 8 * (incLay (shdP_incPub Rp embDigest embFold) 14).hRows ≤ Lq
    rw [hin_lay.2.1]; omega
  have hfOA : 8 * (OoutU).pA.rows ≤ Lq := by
    change 8 * (outcLay (shdP_outcPub Rp wDigest) 14).aRows ≤ Lq
    rw [hout_lay.1]; omega
  have hfOH : 8 * (OoutU).pH.rows ≤ Lq := by
    change 8 * (outcLay (shdP_outcPub Rp wDigest) 14).hRows ≤ Lq
    rw [hout_lay.2.1]; omega
  have hσ := shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  have hσ0 : (RnU).σs[0]? = some (rtIncSeg (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) rcCx0 PinU) := by
    rw [hσ]; rfl
  have hσb : ∀ k, k < 26 → (RnU).σs[k + 1]? = some (rtBlockSeg PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest
      (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) k
      (rtBlockPart (PkU k) (BpU k).S ((BpU k).nA + (BpU k).pA.rows) (BpU k).pA.m ((BpU k).nH + (BpU k).pH.rows)
        (BpU k).pH.m (1 + 1 + 38) 2 70)) := by
    intro k hk
    rw [hσ]
    exact rx_getBlk _ _ _ _ k hk
  have hσo : (RnU).σs[27]? = some (rtOutcSeg (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28) PoutU) := by
    rw [hσ]
    exact rx_getOut _ _ _ _
  have hL2 : (RnU).pf.parts.length = 28 := shdU1_rtRun_parts_length Lq hL20 tag key domain hw hhdrFit preA preB Rp
    embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  refine eb_hal_opBW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij hU tag (le64_of_le20 hL20) abRdIn
    _ _ _ (2 ^ 26) hDe_valid (Rp.blks.length + 2) (A.runLog G).2 G ((RnU).tr G (A.run G)) (fun i hi => ?_)
  have hAH := rx_parts_AHGW (U := U) (gS := ogStage) (hgS := ogStage_ok) (hgSQ := by decide)
    (tag := tag) (h64 := le64_of_le20 hL20) (hs := hs) (hL := hL) (Lb := 26)
    (preA := preA) (preB := preB) (start := clsStart domain key hw)
    (inc := fun _ => ViU) (incG := fun _ => rcIncGeom (ViU) 28)
    (outc := fun _ v => FoU v) (outcG := fun _ => rcOutcGeom (FoU 0) 28)
    (Pk := PkU) (sgeom := shdU1_sgeom Hdr PkU) (check := vdChk check0) (paths := paths) (digest := digest)
    (bRows := fun _ => 38) (bLogN := fun _ => 14) (bndCheck := bndCheck) (bndOpen := shdU1_bndOpen tag 38)
    (R := RnU) (hv := HvU) (cx0 := rcCx0) (pin := PinU) (pout := PoutU) (I := IinU) (O := OoutU)
    (bp := BpU) (wXk := fun _ => 1 + 1 + 38) (gXk := fun _ => 2) (mXk := fun _ => 70) (hσ := hσ)
    (hLb := le_rfl) (hgeo := fun _ _ => rfl)
    (hIA := shdU1_Iin_pA_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (hIH := shdU1_Iin_pH_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (hOA := shdU1_Oout_pA_at U Lq hL20 tag Rp wDigest bOutRow)
    (hOH := shdU1_Oout_pH_at U Lq hL20 tag Rp wDigest bOutRow)
    (hBA := shdU1_rtBlk_pA_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (hBH := shdU1_rtBlk_pH_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (hfIA := hfIA) (hfIH := hfIH) (hfOA := hfOA) (hfOH := hfOH)
    (hfBA := fun _ => by change 8 * 2504 ≤ Lq; omega)
    (hfBH := fun _ => by change 8 * 2606 ≤ Lq; omega)
    (Win := vdWin ViU) (Wout := vdWout FoU)
    (lscIn := (ViU).lay.logupSumClaim) (lscOut := (FoU 0).lay.logupSumClaim) (mIn := 15) (kIn := 8) (kOut := 14)
    (hlscIn := fun _ => rfl)
    (hlscOut := fun _ v => by
      show (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).logupSumClaim
        = (outcLay (rcVerdict (shdP_outcPub Rp wDigest) 0) 14).logupSumClaim
      rw [rc_outcLay_verdict, rc_outcLay_verdict])
    (hmIn := fun _ => (shdP_incPub_logs Rp embDigest embFold).2.2.2.2)
    (base := BaseU) (ps := _) (hps := rfl) (acc := _) (hacc := rfl) (lsc := _) (hlsc := rfl)
    (A := A) (G := G) (hE := hE) (hWin := hW.1) (hWout := hW.2) (hX := fun h => hbad (Or.inl h)) (i := i) (hi := hi)
  refine ⟨hAH.1, hAH.2, ?_⟩
  rcases i with _ | j
  · have hXM : ¬ EvXM tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 256 256 256 16 16 12 26
        (rxCoreOf (shdU1_sgeom Hdr PkU))
        (rxVx tag Lq (le64_of_le20 hL20) (fun _ => rcIncGeom (ViU) 28) (fun _ => rcOutcGeom (FoU 0) 28)
          (shdU1_sgeom Hdr PkU) 26) ebInRoots A G :=
      fun h => hbad (Or.inr (evXC_of_xm tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 256 256 256 16 16 12 26
        (rxCoreOf (shdU1_sgeom Hdr PkU))
        (rxVx tag Lq (le64_of_le20 hL20) (fun _ => rcIncGeom (ViU) 28) (fun _ => rcOutcGeom (FoU 0) 28)
          (shdU1_sgeom Hdr PkU) 26) ebInRoots A G h))
    have hb0 := shdU1_BaseU_0 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
    exact eb_hopX0 U tag (le64_of_le20 hL20) hs hL hw RnU
      (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck)
      HvU G (A.run G).1 (A.run G).2 hE PinU (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) rcCx0 IinU hσ0
      (vdWin ViU) (vdWout FoU) PkU 26 BaseU _ _ _ hW.1 ogEp ogEp_ok (by decide)
      (shdU1_Iin_pX_at U Lq hL20 tag Rp embDigest embFold bInRow) hb0.1 hb0.2
      (fun _ => rcOutcGeom (FoU 0) 28) (shdU1_sgeom Hdr PkU) A rfl hXM (by change 8 * 6 ≤ Lq; omega)
  · rcases j with _ | k
    · have hb1 := shdU1_BaseU_1 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
        embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
      exact cb_hopX1_oneW U tag (le64_of_le20 hL20) hs hL PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest
        (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) RnU HvU G (A.run G).1 (A.run G).2 hE
        26 shdU1_zero_lt_26_run PinU (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) rcCx0 IinU hσ0 (vdWin ViU) hW.1
        BpU _ hσb (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        PXkU (shdU1_bndPcs_at U tag 38) rfl rfl (fun _ => by change 8 * 38 ≤ Lq; omega)
        BaseU _ _ _ hb1.1 hb1.2 (vdWout FoU) abRdIn (fun _ => rcOutcGeom (FoU 0) 28) A rfl
        (fun h => hbad (Or.inl h))
    · by_cases hk : k + 1 < 26
      · exact cb_hopX1_midW U tag (le64_of_le20 hL20) hs hL PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest
          (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) RnU HvU G (A.run G).1 (A.run G).2 hE
          26 le_rfl BpU _ hσb (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) PXkU (shdU1_bndPcs_at U tag 38) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ => by change 8 * 38 ≤ Lq; omega) BaseU _ _ _
          (fun k' hk' => (shdU1_BaseU_blk U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
            embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck k' hk').1)
          (fun k' hk' => (shdU1_BaseU_blk U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
            embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck k' hk').2)
          (vdWin ViU) (vdWout FoU) abRdIn (fun _ => rcIncGeom (ViU) 28) (fun _ => rcOutcGeom (FoU 0) 28)
          A rfl (fun h => hbad (Or.inl h)) k hk
      · have hk_eq : k + 1 = 26 := by omega
        have heq_idx : k + 2 = 26 + 1 := by omega
        rw [heq_idx]
        exact cb_hopX1_lastW U tag (le64_of_le20 hL20) hs hL PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest
          (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) RnU HvU G (A.run G).1 (A.run G).2 hE
          26 shdU1_zero_lt_26_run le_rfl BpU _ hσb (fun _ _ => rfl) PoutU (fun _ v => FoU v)
          (fun _ => rcOutcGeom (FoU 0) 28) OoutU hσo (vdWout FoU) hW.2
          (shdU1_Oout_pX_at U Lq hL20 tag Rp wDigest bOutRow) (fun _ _ => rfl)
          (by change 8 * 38 ≤ Lq; omega) BaseU _ _ _
          (fun k' hk' => (shdU1_BaseU_out U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
            embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck k' hk').1)
          (fun k' hk' => (shdU1_BaseU_out U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
            embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck k' hk').2)
          (vdWin ViU) abRdIn (fun _ => rcIncGeom (ViU) 28) A rfl (fun h => hbad (Or.inl h))

/-- **Kind 2 (`rtKMW`) alive across all 28 parts** on any accepted W16R2 Shieldstral `export_u1` run outside
`BadEvW16`. -/
theorem shdU1_inst_KMW_al
    (hU : U ^ 2 = algebraMap GF K 7)
    (hD : (RkDU).ValidW AbsU (RnU).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVU (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hbad : ¬ BadU A G) :
    (rtKMW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Al
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)) := by
  have hDe := shdU1_RkDU_eq_ebData U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hDe_valid : (ebData U tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn (RnU).pf
      (rxPs (BaseU) 26
        (rxDinG ogStage (RnU).pf (PinU).S 8 (IinU).pA.rows (IinU).pH.rows (IinU).nA (IinU).nH 15)
        (fun k => rxDblkG ogW16 (RnU).pf k (BpU k).S (PkU k).nFunctionals (BpU k).pA.rows (BpU k).pH.rows
          (BpU k).nA (BpU k).nH)
        (rxDoutG ogStage (RnU).pf 26 (PoutU).S 14 (OoutU).pA.rows (OoutU).pH.rows (OoutU).nA (OoutU).nH))
      (rxAcc (vdWin ViU) (vdWout FoU) PkU (RnU).pf 26)
      (rxLsc (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PkU 26) (2 ^ 26)).ValidW AbsU (RnU).pf :=
    hDe ▸ hD
  refine rtKMW_al_congr key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij hDe hD hDe_valid _ _ _ ?_
  have hW := shdU1_hW_of_E Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck G (A.run G).1 (A.run G).2 hE
  have hin_lay := shdP_incLay_nums Rp embDigest embFold
  have hout_lay := shdP_outcLay_nums Rp wDigest
  have hin_S := shdP_incPart_S tag Rp embDigest embFold bInRow
  have hout_S := shdU1_outcPart_S tag Rp wDigest bOutRow
  have hσ := shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  exact eb_hal_MW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij hU tag (le64_of_le20 hL20) abRdIn
    _ _ _ (2 ^ 26) hDe_valid (Rp.blks.length + 2) (A.runLog G).2 G ((RnU).tr G (A.run G)) (fun i hi =>
      rx_parts_MGW (tag := tag) (gS := ogStage) (h64 := le64_of_le20 hL20) (hs := hs) (hL := hL) (Lb := 26)
        (preA := preA) (preB := preB) (start := clsStart domain key hw)
        (inc := fun _ => ViU) (incG := fun _ => rcIncGeom (ViU) 28)
        (outc := fun _ v => FoU v) (outcG := fun _ => rcOutcGeom (FoU 0) 28)
        (Pk := PkU) (sgeom := shdU1_sgeom Hdr PkU) (check := vdChk check0) (paths := paths) (digest := digest)
        (bRows := fun _ => 38) (bLogN := fun _ => 14) (bndCheck := bndCheck) (bndOpen := shdU1_bndOpen tag 38)
        (R := RnU) (hv := HvU) (cx0 := rcCx0) (pin := PinU) (pout := PoutU) (I := IinU) (O := OoutU)
        (bp := BpU) (wXk := fun _ => 1 + 1 + 38) (gXk := fun _ => 2) (mXk := fun _ => 70) (hσ := hσ)
        (hLb := le_rfl) (hgeo := fun _ _ => rfl)
        (htI := rfl) (htO := rfl) (htB := fun _ => rfl)
        (hfIM := by rw [hin_S]; omega) (hfOM := by rw [hout_S]; omega)
        (hfBM := fun _ => by change 8 * (2 * 23 + 4) ≤ Lq; omega)
        (Win := vdWin ViU) (Wout := vdWout FoU) (mIn := 15) (kIn := 8) (kOut := 14)
        (hkIn := fun _ => hin_lay.2.2.1)
        (hkOut := fun _ v => by
          show (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).nFunctionals = 14
          rw [rc_outcLay_verdict]
          exact hout_lay.2.2.1)
        (base := BaseU) (ps := _)
        (rIA := (IinU).pA.rows) (rIH := (IinU).pH.rows) (rOA := (OoutU).pA.rows) (rOH := (OoutU).pH.rows)
        (rBA := fun k => (BpU k).pA.rows) (rBH := fun k => (BpU k).pH.rows)
        (hps := rfl) (acc := _) (hacc := rfl)
        (A := A) (G := G) (hE := hE) (hWin := hW.1) (hWout := hW.2) (hX := fun h => hbad (Or.inl h)) (i := i) (hi := hi))

/-- **Kind 3 (`rtKAW`) alive across all 28 parts** on any accepted W16R2 Shieldstral `export_u1` run with no doomed
`rtKBW` entrant. -/
theorem shdU1_inst_KAW_al
    (hD : (RkDU).ValidW AbsU (RnU).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVU (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hB : ¬ (rtKBW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G))) :
    (rtKAW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Al
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)) := by
  have hL2 := shdU1_rtRun_parts_length Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hbl := shdU1_blks_length hR
  exact rh_hal_opAW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD (Rp.blks.length + 2)
    (by omega) (A.runLog G).2 G (A.run G) ((RnU).accept (liftH G) (A.run G).1 (A.run G).2 hE).1 hB

/-! ### 2.2 Concrete Stage Aliveness at Parts `0` and `27` (`sl`, `r0`, `r1`, `h0`, `h1`, `lu`) -/

private theorem shdU1_stage_true
    (hD : (RkDU).ValidW AbsU (RnU).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVU (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hbad : ¬ BadU A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)))
    (hA : ¬ (rtKAW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G))) :
    StgTrueAtC U key domain (fun ch => (ViU).bp (incCtx (ViU).pub ch)) 15 ((RnU).pf.off 0 + 5)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) AbsU
        (fun v ch => (vdWin ViU (v.2.take ((RnU).pf.off 0 + (PinU).pre))).bp
          (incCtx (vdWin ViU (v.2.take ((RnU).pf.off 0 + (PinU).pre))).pub ch))
        (fun v k => StageV.incElog (vdWin ViU (v.2.take ((RnU).pf.off 0 + (PinU).pre))).pub
          (vdWin ViU (v.2.take ((RnU).pf.off 0 + (PinU).pre))).geo.bLogN k)
        (stgCsv U tag (le64_of_le20 hL20) ogStage.lc ogStage.h ogStage.Q ogStage.e (IinU).pA.rows (IinU).pH.rows
          ((RnU).pf.off 0 + 5) ((RnU).pf.off 0 + 5 + 4 + 15) CsIOIU)
        (stgMsv U tag (le64_of_le20 hL20) (PinU).S ((RnU).pf.off 0 + 5 + 3))
        G (A.runLog G).2 ((RnU).tr G (A.run G))
      ∧ StgTrueAt U key domain (fun _ => (FoU (A.run G).1.verdict).bp) 2 ((RnU).pf.off 27 + 2) OutcV.bga AbsU
          (fun v _ => (vdWout FoU (v.2.take ((RnU).pf.off 27 + (PoutU).pre))).bp)
          (stgCsv U tag (le64_of_le20 hL20) ogStage.lc ogStage.h ogStage.Q ogStage.e (OoutU).pA.rows (OoutU).pH.rows
            ((RnU).pf.off 27 + 2) ((RnU).pf.off 27 + 2 + 4 + 2) CsIOOU)
          (stgMsv U tag (le64_of_le20 hL20) (PoutU).S ((RnU).pf.off 27 + 2 + 3))
          G (A.runLog G).2 ((RnU).tr G (A.run G))
      ∧ StgHostTrueAt U key domain (fun _ => (FoU (A.run G).1.verdict).bp) 2 ((RnU).pf.off 27 + 2) OutcV.bga AbsU
          (stgMsv U tag (le64_of_le20 hL20) (PoutU).S ((RnU).pf.off 27 + 2 + 3))
          G (A.runLog G).2 ((RnU).tr G (A.run G)) := by
  have hDe := shdU1_RkDU_eq_ebData U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hDe_valid : (ebData U tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn (RnU).pf
      (rxPs (BaseU) 26
        (rxDinG ogStage (RnU).pf (PinU).S 8 (IinU).pA.rows (IinU).pH.rows (IinU).nA (IinU).nH 15)
        (fun k => rxDblkG ogW16 (RnU).pf k (BpU k).S (PkU k).nFunctionals (BpU k).pA.rows (BpU k).pH.rows
          (BpU k).nA (BpU k).nH)
        (rxDoutG ogStage (RnU).pf 26 (PoutU).S 14 (OoutU).pA.rows (OoutU).pH.rows (OoutU).nA (OoutU).nH))
      (rxAcc (vdWin ViU) (vdWout FoU) PkU (RnU).pf 26)
      (rxLsc (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PkU 26) (2 ^ 26)).ValidW AbsU (RnU).pf :=
    hDe ▸ hD
  have hM' := rtKMW_dm_congr key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij hDe hD hDe_valid _ _ _ hM
  have hA' := rtKAW_dm_congr key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij hDe hD hDe_valid _ _ _ hA
  have hW := shdU1_hW_of_E Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck G (A.run G).1 (A.run G).2 hE
  have hin_lay := shdP_incLay_nums Rp embDigest embFold
  have hout_lay := shdP_outcLay_nums Rp wDigest
  have hin_S := shdP_incPart_S tag Rp embDigest embFold bInRow
  have hout_S := shdU1_outcPart_S tag Rp wDigest bOutRow
  have hL2 := shdU1_rtRun_parts_length Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hbl := shdU1_blks_length hR
  have hn : (RnU).pf.parts.length ≤ Rp.blks.length + 2 := by omega
  have hσ := shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  have hfIA : 8 * (IinU).pA.rows ≤ Lq := by
    change 8 * (incLay (shdP_incPub Rp embDigest embFold) 14).aRows ≤ Lq
    rw [hin_lay.1]; omega
  have hfIH : 8 * (IinU).pH.rows ≤ Lq := by
    change 8 * (incLay (shdP_incPub Rp embDigest embFold) 14).hRows ≤ Lq
    rw [hin_lay.2.1]; omega
  have hfOA : 8 * (OoutU).pA.rows ≤ Lq := by
    change 8 * (outcLay (shdP_outcPub Rp wDigest) 14).aRows ≤ Lq
    rw [hout_lay.1]; omega
  have hfOH : 8 * (OoutU).pH.rows ≤ Lq := by
    change 8 * (outcLay (shdP_outcPub Rp wDigest) 14).hRows ≤ Lq
    rw [hout_lay.2.1]; omega
  have hlscOut : ∀ (_ : Hdr) v, (FoU v).lay.logupSumClaim = (FoU 0).lay.logupSumClaim := fun _ v => by
    show (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).logupSumClaim
      = (outcLay (rcVerdict (shdP_outcPub Rp wDigest) 0) 14).logupSumClaim
    rw [rc_outcLay_verdict, rc_outcLay_verdict]
  have hmIn : ∀ (_ : Hdr), incHeadDraws (ViU).pub = 15 := fun _ => (shdP_incPub_logs Rp embDigest embFold).2.2.2.2
  have hkOut : ∀ (_ : Hdr) v, (FoU v).lay.nFunctionals = 14 := fun _ v => by
    show (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).nFunctionals = 14
    rw [rc_outcLay_verdict]
    exact hout_lay.2.2.1
  have hAHI := ssh_AHAtIW U hbij tag (le64_of_le20 hL20) hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28)
    PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck
    (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU IinU OoutU BpU
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ le_rfl (fun _ _ => rfl)
    ogStage ogStage_ok (by decide)
    (shdU1_Iin_pA_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Iin_pH_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Oout_pA_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_Oout_pH_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_rtBlk_pA_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdU1_rtBlk_pH_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    hfIA hfIH hfOA hfOH (fun _ => by change 8 * 2504 ≤ Lq; omega) (fun _ => by change 8 * 2606 ≤ Lq; omega)
    (vdWin ViU) (vdWout FoU) (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim 15 8 14 (fun _ => rfl) hlscOut hmIn
    BaseU abRdIn (2 ^ 26) hDe_valid (Rp.blks.length + 2) hn A G hE hW.1 hW.2 (fun h => hbad (Or.inl h)) hA' CsIOIU
  have hAHO := ssh_AHAtOW U hbij tag (le64_of_le20 hL20) hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28)
    PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck
    (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU IinU OoutU BpU
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ le_rfl (fun _ _ => rfl)
    ogStage ogStage_ok (by decide)
    (shdU1_Iin_pA_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Iin_pH_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Oout_pA_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_Oout_pH_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_rtBlk_pA_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdU1_rtBlk_pH_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    hfIA hfIH hfOA hfOH (fun _ => by change 8 * 2504 ≤ Lq; omega) (fun _ => by change 8 * 2606 ≤ Lq; omega)
    (vdWin ViU) (vdWout FoU) (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim 15 8 14 (fun _ => rfl) hlscOut hmIn
    BaseU abRdIn (2 ^ 26) hDe_valid (Rp.blks.length + 2) hn A G hE hW.1 hW.2 (fun h => hbad (Or.inl h)) hA' CsIOOU
  have hMio := ssh_MAtIOW (U := U) (hbij := hbij) (tag := tag) (h64 := le64_of_le20 hL20) (hs := hs) (hL := hL)
    (hL64 := hL64) (Lb := 26) (preA := preA) (preB := preB) (start := clsStart domain key hw)
    (inc := fun _ => ViU) (incG := fun _ => rcIncGeom (ViU) 28) (outc := fun _ v => FoU v)
    (outcG := fun _ => rcOutcGeom (FoU 0) 28) (Pk := PkU) (sgeom := shdU1_sgeom Hdr PkU)
    (check := vdChk check0) (paths := paths) (digest := digest) (bRows := fun _ => 38) (bLogN := fun _ => 14)
    (bndCheck := bndCheck) (bndOpen := shdU1_bndOpen tag 38) (R := RnU) (hv := HvU) (cx0 := rcCx0)
    (pin := PinU) (pout := PoutU) (I := IinU) (O := OoutU) (bp := BpU) (wXk := fun _ => 1 + 1 + 38)
    (gXk := fun _ => 2) (mXk := fun _ => 70) (hσ := hσ) (hLb := le_rfl) (hgeo := fun _ _ => rfl) (gS := ogStage)
    (htI := rfl) (htO := rfl) (htB := fun _ => rfl)
    (hfIM := by rw [hin_S]; omega) (hfOM := by rw [hout_S]; omega)
    (hfBM := fun _ => by change 8 * (2 * 23 + 4) ≤ Lq; omega)
    (Win := vdWin ViU) (Wout := vdWout FoU)
    (lscIn := (ViU).lay.logupSumClaim) (lscOut := (FoU 0).lay.logupSumClaim) (mIn := 15) (kIn := 8) (kOut := 14)
    (hmIn := hmIn) (hkIn := fun _ => hin_lay.2.2.1) (hkOut := hkOut)
    (base := BaseU) (rdx := abRdIn) (eL := 2 ^ 26) (hD := hDe_valid) (n := Rp.blks.length + 2) (hn := hn)
    (A := A) (G := G) (hE := hE) (hWin := hW.1) (hWout := hW.2) (hX := fun h => hbad (Or.inl h)) (hM := hM')
  have hb0 := shdU1_BaseU_0 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hb1 := shdU1_BaseU_1 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hIOI_c := ssh_trIIO_runW U hbij tag (le64_of_le20 hL20) hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28)
    PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck
    (shdU1_bndOpen tag 38) RnU HvU hw
    (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    rcCx0 PinU PoutU IinU BpU (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ (fun _ _ => rfl)
    (shdU1_Iin_pX_at U Lq hL20 tag Rp embDigest embFold bInRow) (by change 8 * 6 ≤ Lq; omega)
    PXkU (shdU1_bndPcs_at U tag 38) rfl rfl (fun _ => by change 8 * 38 ≤ Lq; omega) shdU1_zero_lt_26_run
    ViU (fun _ => rfl) (vdWout FoU) BaseU _ _ _ _ _ hb0.1 hb0.2 hb1.1 hb1.2 RkDU hD hDe
    (Rp.blks.length + 2) hn A G hE hbad hA 6 15 rfl ogStage.lc ogStage.h ogStage.Q ogStage.e
    (IinU).pA.rows (IinU).pH.rows ((RnU).pf.off 0 + 5 + 4 + 15)
  have hIOI := ssh_iosOfIOC U key domain ViU 15 ((RnU).pf.off 0 + 5) ((RnU).pf.off 0 + (PinU).pre) (hmIn (A.run G).1.hdr)
    AbsU (fun v k => StageV.incElog (vdWin ViU (v.2.take ((RnU).pf.off 0 + (PinU).pre))).pub
      (vdWin ViU (v.2.take ((RnU).pf.off 0 + (PinU).pre))).geo.bLogN k)
    (fun _ _ => rfl) _ G _ _ ((IinU).hgt (A.run G).1.hdr) (fun cx k hk => ((IinU).hgeomL (A.run G).1.hdr cx k hk).1)
    (fun cx => by rw [← (IinU).hpre (A.run G).1.hdr cx, hmIn (A.run G).1.hdr]; omega) hIOI_c
  have hIOO_c := ssh_trOIO_runW U hbij tag (le64_of_le20 hL20) hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28)
    PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck
    (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU OoutU BpU (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    hσ (fun _ _ => rfl) (shdU1_Oout_pX_at U Lq hL20 tag Rp wDigest bOutRow) (fun _ _ => rfl)
    (by change 8 * 38 ≤ Lq; omega) shdU1_zero_lt_26_run le_rfl (vdWin ViU) (vdWout FoU) BaseU _ _ _ _ _
    (fun k hk => (shdU1_BaseU_out U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck k hk).1)
    (fun k hk => (shdU1_BaseU_out U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck k hk).2)
    RkDU hD hDe (Rp.blks.length + 2) hn A G hE hW.2 hbad hA 0 0 0 XEU
    ogStage.lc ogStage.h ogStage.Q ogStage.e (OoutU).pA.rows (OoutU).pH.rows ((RnU).pf.off 27 + 2 + 4 + 2)
  have hIOO := ssh_ioOfIOCO U key domain (FoU (A.run G).1.verdict).bp ((RnU).pf.off 27 + 2)
    ((RnU).pf.off 27 + (PoutU).pre) AbsU _ G _ _ ((OoutU).hgt (A.run G).1.hdr (A.run G).1.verdict)
    (fun k hk => ((OoutU).hgeomL (A.run G).1.hdr (A.run G).1.verdict k hk).1)
    (by
      have hpreO := (OoutU).hpre (A.run G).1.hdr (A.run G).1.verdict
      change 11 + shapeLen (FoU (A.run G).1.verdict).bp 0 (FoU (A.run G).1.verdict).bp.geom.slots = (PoutU).pre at hpreO
      omega)
    hIOO_c
  have htrueI := ssh_trueAtC_of_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (ssh_readI key domain (fun _ => ViU) ViU (fun _ => rfl) (A.run G).1.hdr _ _ ((RnU).pf.off 0 + (PinU).pre) _ _ _ _ _)
    hAHI hIOI hMio.1
  have htrueO := ssh_trueAt_of_split _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (ssh_readO key domain FoU (FoU (A.run G).1.verdict).bp ((RnU).pf.off 27 + 2) ((RnU).pf.off 27 + (PoutU).pre)
      AbsU G (A.runLog G).2 ((RnU).tr G (A.run G)) (congrArg OutcV.bp hW.2)
      ((OoutU).hgt (A.run G).1.hdr (A.run G).1.verdict))
    (ssh_claimsAt_of_split _ _ _ _ _ _ _ _ _ _ _ _ hAHO hIOO) hMio.2
  have hhostO := ssh_hostAt_of_M _ _ _ _ _ _ _ _ _ _ _ _ hMio.2
  exact ⟨htrueI, htrueO, hhostO⟩

/-- **Concrete stage slot aliveness (`hsl_stg`)** for `shdU1_RkD_inst` at parts `0` and `27`. -/
theorem shdU1_inst_hal_sl_stg
    (hU : U ^ 2 = algebraMap GF K 7)
    (hD : (RkDU).ValidW AbsU (RnU).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVU (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hbad : ¬ BadU A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)))
    (hA : ¬ (rtKAW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G))) :
    allSt W1 (slotSubs U (slotsAt ((RkDU).sls 0) (A.runLog G).2)) ((RnU).tr G (A.run G))
      ∧ allSt W1 (slotSubs U (slotsAt ((RkDU).sls 27) (A.runLog G).2)) ((RnU).tr G (A.run G)) := by
  obtain ⟨htrueI, htrueO, -⟩ := shdU1_stage_true U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck hD A G hE hbad hM hA
  have hσ := shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  have hS0 := shdU1_RkD_sls_zero U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hS1 := shdU1_RkD_sls_out U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hTI := stgFR_termAtC U hbij hU key domain P0inU (fun ch => (ViU).bp (incCtx (ViU).pub ch)) 15
    ((RnU).pf.off 0 + 5) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) AbsU
    (fun v ch => (vdWin ViU (v.2.take ((RnU).pf.off 0 + (PinU).pre))).bp
      (incCtx (vdWin ViU (v.2.take ((RnU).pf.off 0 + (PinU).pre))).pub ch))
    (fun v k => StageV.incElog (vdWin ViU (v.2.take ((RnU).pf.off 0 + (PinU).pre))).pub
      (vdWin ViU (v.2.take ((RnU).pf.off 0 + (PinU).pre))).geo.bLogN k)
    (stgCsv U tag (le64_of_le20 hL20) ogStage.lc ogStage.h ogStage.Q ogStage.e (IinU).pA.rows (IinU).pH.rows
      ((RnU).pf.off 0 + 5) ((RnU).pf.off 0 + 5 + 4 + 15) CsIOIU)
    (stgMsv U tag (le64_of_le20 hL20) (PinU).S ((RnU).pf.off 0 + 5 + 3))
    (stgRv U tag (le64_of_le20 hL20) (PinU).S ((RnU).pf.off 0 + 5 + 3)) 512
    G (A.runLog G).2 ((RnU).tr G (A.run G))
    (fun _ => shdP_hPin tag Rp embDigest embFold bInRow (A.run G).1.hdr _)
    (fun _ k hk => ((IinU).hgeomL (A.run G).1.hdr _ k hk).1)
    (shdP_hNin tag Rp embDigest embFold bInRow)
    (fun _ => stg_hpolyIn (fun _ => ViU) (A.run G).1.hdr _)
    (stgCsv_value U tag (le64_of_le20 hL20) ogStage.lc ogStage.h ogStage.Q ogStage.e (IinU).pA.rows (IinU).pH.rows
      ((RnU).pf.off 0 + 5) ((RnU).pf.off 0 + 5 + 4 + 15) CsIOIU
      (csIOI_w16_value U tag (le64_of_le20 hL20) key domain hs hL 6 (PXkU 0).rows ((RnU).pf.off 0 + 2)))
    (fun v => stgMsv_mlin U tag (le64_of_le20 hL20) (PinU).S ((RnU).pf.off 0 + 5 + 3) v)
    htrueI
  have hTO := stgFR_termAt U hbij hU key domain P0outU (fun _ => (FoU (A.run G).1.verdict).bp) 2
    ((RnU).pf.off 27 + 2) OutcV.bga AbsU
    (fun v _ => (vdWout FoU (v.2.take ((RnU).pf.off 27 + (PoutU).pre))).bp)
    (stgCsv U tag (le64_of_le20 hL20) ogStage.lc ogStage.h ogStage.Q ogStage.e (OoutU).pA.rows (OoutU).pH.rows
      ((RnU).pf.off 27 + 2) ((RnU).pf.off 27 + 2 + 4 + 2) CsIOOU)
    (stgMsv U tag (le64_of_le20 hL20) (PoutU).S ((RnU).pf.off 27 + 2 + 3))
    (stgRv U tag (le64_of_le20 hL20) (PoutU).S ((RnU).pf.off 27 + 2 + 3)) 512
    G (A.runLog G).2 ((RnU).tr G (A.run G))
    (fun _ => shdU1_hPout tag Rp wDigest bOutRow (A.run G).1.hdr (A.run G).1.verdict)
    (fun _ k hk => ((OoutU).hgeomL (A.run G).1.hdr (A.run G).1.verdict k hk).1)
    (shdU1_hNout tag Rp wDigest bOutRow)
    (fun _ => stg_hpolyOut (fun _ v => FoU v) (A.run G).1.hdr (A.run G).1.verdict)
    (stgCsv_value U tag (le64_of_le20 hL20) ogStage.lc ogStage.h ogStage.Q ogStage.e (OoutU).pA.rows (OoutU).pH.rows
      ((RnU).pf.off 27 + 2) ((RnU).pf.off 27 + 2 + 4 + 2) CsIOOU
      (csIOO_w16_value U tag (le64_of_le20 hL20) (OoutU).pX.rows ((RnU).pf.off 26 + 2)))
    (fun v => stgMsv_mlin U tag (le64_of_le20 hL20) (PoutU).S ((RnU).pf.off 27 + 2 + 3) v)
    htrueO
  exact stg_hal_slV U 26 preA preB (clsStart domain key hw) (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28)
    (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28) PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest
    (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) hs hL hL64 hU (by omega) RnU HvU rcCx0 PinU PoutU
    BpU (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ IinU OoutU 15
    (fun _ => (shdP_incPub_logs Rp embDigest embFold).2.2.2.2) AbsU P0inU P0outU stgHostIn (stgHostOut P0outU)
    _ _ (shdP_hPin tag Rp embDigest embFold bInRow) (shdU1_hPout tag Rp wDigest bOutRow)
    (stg_hhIn (fun _ => ViU)) (stg_hhOut (fun _ v => FoU v) P0outU (shdU1_hPout tag Rp wDigest bOutRow))
    RkDU hS0 hS1 (A.runLog G).2 G (A.run G).1 (A.run G).2 hE hTI hTO

/-- **Concrete stage first-relation define-draw aliveness (`hR0_stg`)** for `shdU1_RkD_inst` at parts `0` and `27`. -/
theorem shdU1_inst_hal_r0_stg
    (hU : U ^ 2 = algebraMap GF K 7)
    (hD : (RkDU).ValidW AbsU (RnU).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVU (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hbad : ¬ BadU A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)))
    (hA : ¬ (rtKAW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)))
    (hsl : ¬ (rtKslW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G))) :
    (∀ sx ∈ (RkDU).r0 0, subSt W1 (sqSub U sx (A.runLog G).2) ((RnU).tr G (A.run G)))
      ∧ (∀ sx ∈ (RkDU).r0 27, subSt W1 (sqSub U sx (A.runLog G).2) ((RnU).tr G (A.run G))) := by
  obtain ⟨htrueI, htrueO, hhostO⟩ := shdU1_stage_true U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB
    Rp hR embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
    hD A G hE hbad hM hA
  have hL2 := shdU1_rtRun_parts_length Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hbl := shdU1_blks_length hR
  have hσ := shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  have hS0 := shdU1_RkD_sls_zero U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hS1 := shdU1_RkD_sls_out U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hR0 := shdU1_RkD_r0_zero U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hR1 := shdU1_RkD_r0_out U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hIOlI : VwLoc ((RnU).pf.off 0 + 5 + (7 + 15)) CsIOIU :=
    vwLoc_csIOI_w16 U tag (le64_of_le20 hL20) key domain hs hL 6 (PXkU 0).rows ((RnU).pf.off 0 + 2) _ (by omega)
      (by omega)
  have h2627 : (RnU).pf.off 26 ≤ (RnU).pf.off 27 := (RnU).pf.off_le 26
  have hIOlO : VwLoc ((RnU).pf.off 27 + 2 + (7 + 2)) CsIOOU :=
    vwLoc_csIOO_w16 U tag (le64_of_le20 hL20) (OoutU).pX.rows ((RnU).pf.off 26 + 2) _ (by omega)
  have hDI := ssh_hDICW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD tag (le64_of_le20 hL20) hU
    (Rp.blks.length + 2) (by omega) (by omega)
    (fun ch => (ViU).bp (incCtx (ViU).pub ch)) P0inU ViU ((RnU).pf.off 0 + (PinU).pre) ((RnU).pf.off 0 + 5) 15
    ogStage.lc ogStage.h ogStage.Q ogStage.e (IinU).pA.rows (IinU).pH.rows (PinU).S CsIOIU
    (fun _ => shdP_hPin tag Rp embDigest embFold bInRow (A.run G).1.hdr _)
    (fun _ => (IinU).hgt (A.run G).1.hdr)
    (fun _ k hk => ((IinU).hgeomL (A.run G).1.hdr _ k hk).1)
    (fun _ => stg_hhIn (fun _ => ViU) (A.run G).1.hdr _)
    (shdP_hNin tag Rp embDigest embFold bInRow) (shdP_hN64I tag Rp embDigest embFold bInRow)
    hIOlI G (A.runLog G).2 ((RnU).tr G (A.run G)) hS0 hsl htrueI
  have hDO := ssh_hDOW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD tag (le64_of_le20 hL20) hU
    (Rp.blks.length + 2) 27 (by omega) (by omega)
    (fun _ => (FoU (A.run G).1.verdict).bp) P0outU FoU ((RnU).pf.off 27 + (PoutU).pre) ((RnU).pf.off 27 + 2)
    ogStage.lc ogStage.h ogStage.Q ogStage.e (OoutU).pA.rows (OoutU).pH.rows (PoutU).S CsIOOU
    (fun _ => shdU1_hPout tag Rp wDigest bOutRow (A.run G).1.hdr (A.run G).1.verdict)
    (fun _ => (OoutU).hgt (A.run G).1.hdr (A.run G).1.verdict)
    (fun _ k hk => ((OoutU).hgeomL (A.run G).1.hdr (A.run G).1.verdict k hk).1)
    (fun _ => stg_hhOut (fun _ v => FoU v) P0outU (shdU1_hPout tag Rp wDigest bOutRow) (A.run G).1.hdr (A.run G).1.verdict)
    (shdU1_hNout tag Rp wDigest bOutRow) (shdU1_hN64O tag Rp wDigest bOutRow)
    hIOlO G (A.runLog G).2 ((RnU).tr G (A.run G)) hS1 hsl htrueO hhostO
  exact stg_hal_r0V U 26 preA preB (clsStart domain key hw) (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28)
    (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28) PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest
    (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU
    BpU (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ IinU OoutU 15
    (fun _ => (shdP_incPub_logs Rp embDigest embFold).2.2.2.2) AbsU P0inU P0outU _ _ sshDgI sshDgO
    (shdP_hPin tag Rp embDigest embFold bInRow) (shdU1_hPout tag Rp wDigest bOutRow)
    RkDU hR0 hR1 (A.runLog G).2 G (A.run G).1 (A.run G).2 hE hDI hDO

/-- **Stage parts `0` and `27` have empty `r1` lists** (`hR1_stg` for `shdU1_RkD_inst`). -/
theorem shdU1_inst_hal_r1_stg (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) :
    (∀ sx ∈ (RkDU).r1 0, subSt W1 (sqSub U sx lg) τ)
      ∧ (∀ sx ∈ (RkDU).r1 27, subSt W1 (sqSub U sx lg) τ) :=
  stg_hal_nil U (RkDU).r1 26
    (shdU1_RkDU_nil0 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck).1
    (shdU1_RkDU_nil27 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck).1
    lg τ

/-- **Stage parts `0` and `27` have empty `h0` lists** (`hH0_stg` for `shdU1_RkD_inst`). -/
theorem shdU1_inst_hal_h0_stg (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) :
    (∀ sx ∈ (RkDU).h0 0, subSt W1 (sqSub U sx lg) τ)
      ∧ (∀ sx ∈ (RkDU).h0 27, subSt W1 (sqSub U sx lg) τ) :=
  stg_hal_nil U (RkDU).h0 26
    (shdU1_RkDU_nil0 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck).2.1
    (shdU1_RkDU_nil27 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck).2.1
    lg τ

/-- **Stage parts `0` and `27` have empty `h1` lists** (`hH1_stg` for `shdU1_RkD_inst`). -/
theorem shdU1_inst_hal_h1_stg (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) :
    (∀ sx ∈ (RkDU).h1 0, subSt W1 (sqSub U sx lg) τ)
      ∧ (∀ sx ∈ (RkDU).h1 27, subSt W1 (sqSub U sx lg) τ) :=
  stg_hal_nil U (RkDU).h1 26
    (shdU1_RkDU_nil0 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck).2.2
    (shdU1_RkDU_nil27 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck).2.2
    lg τ

/-- **Concrete stage LogUp-head aliveness (`hLU_stg`)** for `shdU1_RkD_inst` at parts `0` and `27`, generic in
`embFold` given `hEmb`. -/
theorem shdU1_inst_hal_lu_stg_gen
    (hU : U ^ 2 = algebraMap GF K 7)
    (hV131072 : Rp.inp.V = 131072) (hinPub : Rp.inp.Valid)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin Rp.inp.V,
      ((embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (shdEpad Rp.inp v c))
          (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hD : (RkDU).ValidW AbsU (RnU).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVU (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hbad : ¬ BadU A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)))
    (hA : ¬ (rtKAW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)))
    (hsl : ¬ (rtKslW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)))
    (hR0 : ¬ (rtKR0W key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G))) :
    (∀ sx ∈ (RkDU).lu 0, subSt W1 (sqSub U sx (A.runLog G).2) ((RnU).tr G (A.run G)))
      ∧ (∀ sx ∈ (RkDU).lu 27, subSt W1 (sqSub U sx (A.runLog G).2) ((RnU).tr G (A.run G))) := by
  have hDe := shdU1_RkDU_eq_ebData U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hW := shdU1_hW_of_E Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck G (A.run G).1 (A.run G).2 hE
  have hin_lay := shdP_incLay_nums Rp embDigest embFold
  have hout_lay := shdP_outcLay_nums Rp wDigest
  have hout_logs := shdP_outcPub_logs Rp wDigest
  have hin_S := shdP_incPart_S tag Rp embDigest embFold bInRow
  have hout_S := shdU1_outcPart_S tag Rp wDigest bOutRow
  have hL2 := shdU1_rtRun_parts_length Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hbl := shdU1_blks_length hR
  have hn : (RnU).pf.parts.length ≤ Rp.blks.length + 2 := by omega
  have hσ := shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  have hfIA : 8 * (IinU).pA.rows ≤ Lq := by
    change 8 * (incLay (shdP_incPub Rp embDigest embFold) 14).aRows ≤ Lq
    rw [hin_lay.1]; omega
  have hfIH : 8 * (IinU).pH.rows ≤ Lq := by
    change 8 * (incLay (shdP_incPub Rp embDigest embFold) 14).hRows ≤ Lq
    rw [hin_lay.2.1]; omega
  have hfOA : 8 * (OoutU).pA.rows ≤ Lq := by
    change 8 * (outcLay (shdP_outcPub Rp wDigest) 14).aRows ≤ Lq
    rw [hout_lay.1]; omega
  have hfOH : 8 * (OoutU).pH.rows ≤ Lq := by
    change 8 * (outcLay (shdP_outcPub Rp wDigest) 14).hRows ≤ Lq
    rw [hout_lay.2.1]; omega
  have hrA_out : (OoutU).pA.rows = 76 := by
    change (outcLay (shdP_outcPub Rp wDigest) 14).aRows = 76
    exact hout_lay.1
  have hlscOut : ∀ (_ : Hdr) v, (FoU v).lay.logupSumClaim = (FoU 0).lay.logupSumClaim := fun _ v => by
    show (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).logupSumClaim
      = (outcLay (rcVerdict (shdP_outcPub Rp wDigest) 0) 14).logupSumClaim
    rw [rc_outcLay_verdict, rc_outcLay_verdict]
  have hmIn : ∀ (_ : Hdr), incHeadDraws (ViU).pub = 15 := fun _ => (shdP_incPub_logs Rp embDigest embFold).2.2.2.2
  have hkOut : ∀ (_ : Hdr) v, (FoU v).lay.nFunctionals = 14 := fun _ v => by
    show (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).nFunctionals = 14
    rw [rc_outcLay_verdict]
    exact hout_lay.2.2.1
  have hS0 := shdU1_RkD_sls_zero U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hS1 := shdU1_RkD_sls_out U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hR0_0 := shdU1_RkD_r0_zero U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hR0_27 := shdU1_RkD_r0_out U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hIOlI : VwLoc ((RnU).pf.off 0 + 5 + (7 + 15)) CsIOIU :=
    vwLoc_csIOI_w16 U tag (le64_of_le20 hL20) key domain hs hL 6 (PXkU 0).rows ((RnU).pf.off 0 + 2) _ (by omega)
      (by omega)
  have h2627 : (RnU).pf.off 26 ≤ (RnU).pf.off 27 := (RnU).pf.off_le 26
  have hIOlO : VwLoc ((RnU).pf.off 27 + 2 + (7 + 2)) CsIOOU :=
    vwLoc_csIOO_w16 U tag (le64_of_le20 hL20) (OoutU).pX.rows ((RnU).pf.off 26 + 2) _ (by omega)
  have hb0 := shdU1_BaseU_0 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hb1 := shdU1_BaseU_1 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
    embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  -- Stage IN-C LogUp: `shd_incSum_runW`, `shd_zs_runW`, `shd_hLI_runW`
  have hIS := shd_incSum_runW U hbij tag (le64_of_le20 hL20) hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28)
    PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck
    (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU IinU OoutU BpU
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ le_rfl (fun _ _ => rfl)
    (shdU1_Iin_pA_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Iin_pH_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Oout_pA_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_Oout_pH_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_rtBlk_pA_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdU1_rtBlk_pH_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    hfIA hfIH hfOA hfOH (fun _ => by change 8 * 2504 ≤ Lq; omega) (fun _ => by change 8 * 2606 ≤ Lq; omega)
    (vdWin ViU) (vdWout FoU) (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim 15 8 14 (fun _ => rfl) hlscOut hmIn
    BaseU abRdIn (2 ^ 26) RkDU hDe hD (Rp.blks.length + 2) hn A G hE hW.1 hW.2 (fun h => hbad (Or.inl h)) hA hU
    rfl (shdN_ti tag Rp embDigest embFold bInRow) (shdN_voc tag Rp embDigest embFold bInRow) rfl
  have hIOC := ssh_trIIO_runW U hbij tag (le64_of_le20 hL20) hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28)
    PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck
    (shdU1_bndOpen tag 38) RnU HvU hw
    (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    rcCx0 PinU PoutU IinU BpU (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ (fun _ _ => rfl)
    (shdU1_Iin_pX_at U Lq hL20 tag Rp embDigest embFold bInRow) (by change 8 * 6 ≤ Lq; omega)
    PXkU (shdU1_bndPcs_at U tag 38) rfl rfl (fun _ => by change 8 * 38 ≤ Lq; omega) shdU1_zero_lt_26_run
    ViU (fun _ => rfl) (vdWout FoU) BaseU _ _ _ _ _ hb0.1 hb0.2 hb1.1 hb1.2 RkDU hD hDe
    (Rp.blks.length + 2) hn A G hE hbad hA 6 15 rfl ogStage.lc ogStage.h ogStage.Q ogStage.e
    (IinU).pA.rows (IinU).pH.rows ((RnU).pf.off 0 + 5 + 4 + 15)
  have hZSI := shd_zs_runW U hbij tag (le64_of_le20 hL20) hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28)
    PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck
    (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU IinU OoutU BpU
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ le_rfl (fun _ _ => rfl)
    (shdU1_Iin_pA_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Iin_pH_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Oout_pA_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_Oout_pH_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_rtBlk_pA_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdU1_rtBlk_pH_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    hfIA hfIH hfOA hfOH (fun _ => by change 8 * 2504 ≤ Lq; omega) (fun _ => by change 8 * 2606 ≤ Lq; omega)
    rfl rfl (fun _ => rfl) (by rw [hin_S]; omega) (by rw [hout_S]; omega)
    (fun _ => by change 8 * (2 * 23 + 4) ≤ Lq; omega)
    (vdWin ViU) (vdWout FoU) (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim 15 8 14 (fun _ => rfl) hlscOut hmIn
    (fun _ => hin_lay.2.2.1) hkOut BaseU abRdIn (2 ^ 26) RkDU hDe hD (Rp.blks.length + 2) hn A G hE hW.1 hW.2
    (fun h => hbad (Or.inl h)) hA hM hsl hU Rp embDigest embFold bInRow (fun _ => rfl) CsIOIU hIOlI hS0 hIOC
  have hLI := shd_hLI_runW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD hU
    (Rp.blks.length + 2) (by omega) (by omega) tag (le64_of_le20 hL20) Rp.inp P0inU ViU (shdEpad Rp.inp)
    ((RnU).pf.off 0 + (PinU).pre) ((RnU).pf.off 0 + 5) ((RnU).pf.off 0 + 2)
    (IinU).pA.rows (IinU).pH.rows (PXkU 0).rows (by omega)
    (shdN_rA (Hdr := Hdr) tag Rp embDigest embFold bInRow Lq hL20) rfl CsIOIU hIOlI (fun _ _ => rfl)
    (ssh_hIO1m U hbij hU ViU 6 8 256 (PXkU 0).rows 14 280 _ _ (shdP_hwO tag Rp embDigest embFold bInRow))
    hR0_0 (shdN_P tag Rp embDigest embFold bInRow (A.run G).1.hdr)
    (fun _ => (IinU).hgt (A.run G).1.hdr) (fun _ k hk => ((IinU).hgeomL (A.run G).1.hdr _ k hk).1)
    (shdN_sl tag Rp embDigest embFold bInRow) (shdN_d1 tag Rp embDigest embFold bInRow)
    (shdN_d2 tag Rp embDigest embFold bInRow) (shdN_ti tag Rp embDigest embFold bInRow)
    (shdN_voc tag Rp embDigest embFold bInRow) (shdN_tB tag Rp embDigest embFold bInRow)
    (shdN_bIn tag Rp embDigest embFold bInRow) (shdN_Gb tag Rp embDigest embFold bInRow)
    (shdN_lt tag Rp embDigest embFold bInRow) (shdN_lc tag Rp embDigest embFold bInRow)
    (shdN_bos tag Rp embDigest embFold bInRow hinPub) (shdN_kap tag Rp embDigest embFold bInRow hinPub)
    (shdN_ns tag Rp embDigest embFold bInRow) hV131072 hEmb (shdN_v tag Rp embDigest embFold bInRow hV131072)
    hinPub.V2 (shdN_tok tag Rp embDigest embFold bInRow) (shdN_cq tag Rp embDigest embFold bInRow)
    G (A.runLog G).2 ((RnU).tr G (A.run G)) hR0 (fun hdr core ch rs hrd => ⟨hIS, hZSI hdr core ch rs hrd⟩)
  -- Stage OUT-C LogUp: `shd_outcSum_runW`, `shd_zsO_runW`, `shd_hLO_runW`
  have hOS := shd_outcSum_runW U hbij tag (le64_of_le20 hL20) hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28)
    PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck
    (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU IinU OoutU BpU
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ le_rfl (fun _ _ => rfl)
    (shdU1_Iin_pA_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Iin_pH_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Oout_pA_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_Oout_pH_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_rtBlk_pA_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdU1_rtBlk_pH_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    hfIA hfIH hfOA hfOH (fun _ => by change 8 * 2504 ≤ Lq; omega) (fun _ => by change 8 * 2606 ≤ Lq; omega)
    (vdWin ViU) (vdWout FoU) (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim 15 8 14 (fun _ => rfl) hlscOut hmIn
    BaseU abRdIn (2 ^ 26) RkDU hDe hD (Rp.blks.length + 2) hn A G hE hW.1 hW.2 (fun h => hbad (Or.inl h)) hA hU
    (shdP_outcPub Rp wDigest) rfl hout_logs.1 hout_logs.2.1 hout_logs.2.2.1 rfl
  have hIOO_c := ssh_trOIO_runW U hbij tag (le64_of_le20 hL20) hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28)
    PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck
    (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU OoutU BpU (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    hσ (fun _ _ => rfl) (shdU1_Oout_pX_at U Lq hL20 tag Rp wDigest bOutRow) (fun _ _ => rfl)
    (by change 8 * 38 ≤ Lq; omega) shdU1_zero_lt_26_run le_rfl (vdWin ViU) (vdWout FoU) BaseU _ _ _ _ _
    (fun k hk => (shdU1_BaseU_out U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck k hk).1)
    (fun k hk => (shdU1_BaseU_out U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR
      embDigest embFold bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck k hk).2)
    RkDU hD hDe (Rp.blks.length + 2) hn A G hE hW.2 hbad hA 0 0 0 XEU
    ogStage.lc ogStage.h ogStage.Q ogStage.e (OoutU).pA.rows (OoutU).pH.rows ((RnU).pf.off 27 + 2 + 4 + 2)
  have h7 : 7 < (P0outU).geom.slots.length := by
    rw [shdU1_P0out_slots tag Rp wDigest bOutRow]; decide
  have hZSO := shd_zsO_runW U hbij tag (le64_of_le20 hL20) hs hL hL64 26 preA preB (clsStart domain key hw)
    (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28)
    PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck
    (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU IinU OoutU BpU
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ le_rfl (fun _ _ => rfl)
    (shdU1_Iin_pA_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Iin_pH_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Oout_pA_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_Oout_pH_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_rtBlk_pA_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdU1_rtBlk_pH_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    hfIA hfIH hfOA hfOH (fun _ => by change 8 * 2504 ≤ Lq; omega) (fun _ => by change 8 * 2606 ≤ Lq; omega)
    rfl rfl (fun _ => rfl) (by rw [hin_S]; omega) (by rw [hout_S]; omega)
    (fun _ => by change 8 * (2 * 23 + 4) ≤ Lq; omega)
    FoU (vdWin ViU) (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim 15 8 14 (fun _ => rfl) hlscOut hmIn
    (fun _ => hin_lay.2.2.1) hkOut BaseU abRdIn (2 ^ 26) RkDU hDe hD (Rp.blks.length + 2) hn A G hE hW.1 hW.2
    (fun h => hbad (Or.inl h)) hA hM hsl hU P0outU (shdU1_hPout tag Rp wDigest bOutRow)
    (shdU1_hNout tag Rp wDigest bOutRow) (shdU1_hN64O tag Rp wDigest bOutRow) h7
    (shdP_outcPub Rp wDigest) rfl rfl rfl (by show 0 < 12; omega) CsIOOU hIOlO hS1 hIOO_c
  have hR0_27' : (RkDU).r0 27 = stgDefsV P0outU 2 ((RnU).pf.off 27 + 2) AbsU
      (sshΦO U hbij tag (le64_of_le20 hL20) P0outU FoU ((RnU).pf.off 27 + (PoutU).pre) ((RnU).pf.off 27 + 2)
        ogStage.lc ogStage.h ogStage.Q ogStage.e 76 (OoutU).pH.rows CsIOOU) sshDgO :=
    hR0_27.trans (by rw [hrA_out])
  have hLO := shd_hLO_runW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD hU
    (Rp.blks.length + 2) 26 (by omega) (by omega) tag (le64_of_le20 hL20) (shdP_outcPub Rp wDigest) P0outU FoU
    (A.run G).1.verdict ((RnU).pf.off 27 + (PoutU).pre) ((RnU).pf.off 27 + 2) (OoutU).pH.rows CsIOOU hIOlO hR0_27'
    (shdU1_hPout tag Rp wDigest bOutRow (A.run G).1.hdr (A.run G).1.verdict)
    ((OoutU).hgt (A.run G).1.hdr (A.run G).1.verdict)
    (fun k hk => ((OoutU).hgeomL (A.run G).1.hdr (A.run G).1.verdict k hk).1)
    (by rw [shdU1_P0out_slots tag Rp wDigest bOutRow]; decide)
    rfl (by show outcLay (rcVerdict (shdP_outcPub Rp wDigest) (A.run G).1.verdict) 14 = _; rw [rc_outcLay_verdict])
    hout_logs.1 hout_logs.2.1 hout_logs.2.2.1 (by show 12 ≤ 12; omega) (by show 0 < 12; omega)
    G (A.runLog G).2 ((RnU).tr G (A.run G)) hW.2 hR0 (fun hdr core ch rs hrd => ⟨hOS, hZSO hdr core ch rs hrd⟩)
  exact stg_hal_luV U 26 preA preB (clsStart domain key hw) (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28)
    (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28) PkU (shdU1_sgeom Hdr PkU) (vdChk check0) paths digest
    (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU
    BpU (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ IinU OoutU 15 hmIn AbsU shdP_eI shdP_eO ΛIU ΛOU RkDU
    (shdU1_RkDU_lu0 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    (shdU1_RkDU_lu27 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    (A.runLog G).2 G (A.run G).1 (A.run G).2 hE hLI hLO

/-! ### 2.3 Stage & Endpoint Doom Covers (`hdout`, `hdzero`) -/

/-- **Concrete stage OUT-C doom cover (`hdout`)** on `shdU1_RkD_inst`: failing `OutOkP` at the wrapped W16R2
extractor produces a doomed entrant of `rtKoW`. -/
theorem shdU1_inst_hdout
    (hU : U ^ 2 = algebraMap GF K 7)
    (houtPub : Rp.out.Valid)
    (E0b : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 (EpxSalt 6))
    (hD : (RkDU).ValidW AbsU (RnU).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVU (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (_hbad : ¬ BadU A G)
    (hnot : ¬ OutOkP Rp (A.runLog G).1.1.verdict
      ((epxE CinU (epxMk 6 1 shdP_epPlace shdP_epPos_injective shdP_epPlace_injective ClsStmt.inRoot tag)
        shdP_epPos OpsU (epxBndEW U tag Lq (le64_of_le20 hL20) key domain hs hL (RnU).pf (RnU).rd RkDU shieldDPos0
          (epxIOEW CinU shdP_epPos OpsU U tag (le64_of_le20 hL20) key domain hs hL (RnU).pf (RnU).rd RkDU shieldDPos0
            26 Rp.row E0b))) (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2)) :
    ∃ K' ∈ rtKoW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD,
      ∃ i, i < Rp.blks.length + 2 ∧ ∃ c ∈ K'.cs i (A.runLog G).2, EntD K'.RC.W c ((RnU).tr G (A.run G)) := by
  have hbl := shdU1_blks_length hR
  have hW := shdU1_hW_of_E Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck G (A.run G).1 (A.run G).2 hE
  have hv1 : (A.run G).1.verdict ≤ 1 := vdChk_le check0 _ (vd_check0_of_accept _ _ _ _ hE shdU1_zero_lt_26_run)
  have hfst : (A.runLog G).1 = A.run G := OC.runLog_fst G A
  rw [hfst, epxIOEW_outOkP CinU (epxMk 6 1 shdP_epPlace shdP_epPos_injective shdP_epPlace_injective ClsStmt.inRoot tag)
      shdP_epPos OpsU U tag (le64_of_le20 hL20) key domain hs hL (RnU).pf (RnU).rd RkDU shieldDPos0 26 Rp.row E0b
      Rp hbl rfl (A.run G).1.verdict (A.runLog G).2 (A.run G).1 (A.run G).2] at hnot
  have hnotC : ¬ OutCSat Rp.out
      (fun i => bndPlanesW U tag Lq (le64_of_le20 hL20) key domain hs hL (RnU).pf (RnU).rd RkDU shieldDPos0
        (A.runLog G).2 (A.run G) 26 (Rp.row, i)) (A.run G).1.verdict :=
    fun hsat => hnot ⟨hv1, hsat⟩
  have hout_lay := shdP_outcLay_nums Rp wDigest
  have hout_logs := shdP_outcPub_logs Rp wDigest
  have hrA : (OoutU).pA.rows = 76 := by
    change (outcLay (shdP_outcPub Rp wDigest) 14).aRows = 76
    exact hout_lay.1
  have h2627 : (RnU).pf.off 26 ≤ (RnU).pf.off 27 := (RnU).pf.off_le 26
  have hIOlO : VwLoc ((RnU).pf.off 27 + 2 + (7 + 2)) CsIOOU :=
    vwLoc_csIOO_w16 U tag (le64_of_le20 hL20) (OoutU).pX.rows ((RnU).pf.off 26 + 2) _ (by omega)
  have hgeoOut := shdU1_RkD_opX_out_geo5 U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnU).pf PkU HPkU ViU FoU (ViU).lay.logupSumClaim (FoU 0).lay.logupSumClaim PinU PoutU
    15 8 14 (IinU).pA.rows (IinU).pH.rows (IinU).pX.rows (IinU).nA (IinU).nH (IinU).nIn (IinU).nOut
    (OoutU).pA.rows (OoutU).pH.rows (OoutU).pX.rows (OoutU).nA (OoutU).nH (OoutU).nIn
    (fun j => (BpU j).S) (fun j => (BpU j).pA.rows) (fun j => (BpU j).pH.rows)
    (fun j => (BpU j).nA) (fun j => (BpU j).nH) (fun j => (BpU j).nIn) (fun j => (BpU j).nOut)
    (fun j => (PXkU j).rows) P0inU P0outU CsIOIU CsIOOU shdP_eI shdP_eO ΛIU ΛOU
  have hdoomO := shd_outc_doomAt_w16 U hbij hU key domain AbsU tag (le64_of_le20 hL20) (shdP_outcPub Rp wDigest)
    P0outU FoU (A.run G).1.verdict ((RnU).pf.off 27 + (PoutU).pre) ((RnU).pf.off 27 + 2)
    (OoutU).pA.rows (OoutU).pH.rows shdP_eO (OoutU).pX.rows ((RnU).pf.off 26 + 2) XEU hIOlO
    (ssh_hIOOm U hbij hU FoU (OoutU).pX.rows 14 280 0 0 0
      (bxUxVW16 tag Lq (le64_of_le20 hL20) (OoutU).pX.rows ((RnU).pf.off 26 + 2)) XEU
      (shdU1_hwB tag Rp wDigest bOutRow) (A.run G).1.verdict)
    (stgHostOut P0outU)
    (stgFstO U hbij tag (le64_of_le20 hL20) P0outU (vdWout FoU) ((RnU).pf.off 27 + (PoutU).pre) ((RnU).pf.off 27 + 2)
      ogStage.lc ogStage.h ogStage.Q ogStage.e (OoutU).pA.rows (OoutU).pH.rows (PoutU).S CsIOOU)
    hrA G (A.runLog G).2 ((RnU).tr G (A.run G))
    (shdU1_hPout tag Rp wDigest bOutRow (A.run G).1.hdr (A.run G).1.verdict)
    ((OoutU).hgt (A.run G).1.hdr (A.run G).1.verdict)
    (fun k hk => ((OoutU).hgeomL (A.run G).1.hdr (A.run G).1.verdict k hk).1)
    (by rw [shdU1_P0out_slots tag Rp wDigest bOutRow]; decide) hW.2 rfl
    (by show outcLay (rcVerdict (shdP_outcPub Rp wDigest) (A.run G).1.verdict) 14 = _; rw [rc_outcLay_verdict])
    hout_logs.1 hout_logs.2.1 hout_logs.2.2.2
    (shdU1_outcV_lift tag Rp wDigest bOutRow (A.run G).1.verdict)
    (shdU1_outcV_tB tag Rp wDigest bOutRow (A.run G).1.verdict)
    (shdU1_outcV_bo tag Rp wDigest bOutRow (A.run G).1.verdict)
    rfl (by show 12 ≤ 12; omega) (by show 0 < 12; omega) rfl
    Rp.out houtPub hv1 rfl rfl rfl rfl (by show 3072 ≤ 4096; norm_num)
    (le_of_eq (shdP_wDelta_length Rp.out.wΔ).symm)
    (fun i => shdP_wDelta_getD Rp.out.wΔ i.val i.isLt)
    rfl rfl rfl rfl _ hnotC
    (fun hdr core ch rs hrd => funext fun i =>
      bndPlanesW_tau U tag (le64_of_le20 hL20) key domain hs hL (RnU).pf (RnU).rd RkDU shieldDPos0
        (A.runLog G).2 (A.run G) 26 (Rp.row, i) (OoutU).pX.rows hgeoOut G _ 2 ((RnU).pf.off 27 + 2) OutcV.bga
        hdr core ch rs hrd (by omega))
  have hσ := shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  exact stg_hal_doomVW U hbij hs hL hL64 26 preA preB (clsStart domain key hw) (fun _ => ViU)
    (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28) PkU (shdU1_sgeom Hdr PkU)
    (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU
    BpU (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ IinU OoutU 15
    (fun _ => (shdP_incPub_logs Rp embDigest embFold).2.2.2.2) RkDU hD P0inU P0outU stgHostIn (stgHostOut P0outU)
    _ _ _ _ sshDgI sshDgO shdP_eI shdP_eO ΛIU ΛOU
    (shdP_hPin tag Rp embDigest embFold bInRow) (shdU1_hPout tag Rp wDigest bOutRow)
    (shdU1_RkD_sls_zero ..) (shdU1_RkD_r0_zero ..)
    (shdU1_RkDU_lu0 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    (shdU1_RkD_sls_out ..) (shdU1_RkD_r0_out ..)
    (shdU1_RkDU_lu27 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    (Rp.blks.length + 2) (by omega) (A.runLog G).2 G (A.run G).1 (A.run G).2 hE (Or.inr hdoomO)

/-- **Concrete input-endpoint zero-padding doom cover (`hdzero`)** on `shdU1_RkD_inst`: any non-zero decoded
input-endpoint word outside the 128 token positions dooms stage IN-C in `rtKoW`. -/
theorem shdU1_inst_hdzero
    (hU : U ^ 2 = algebraMap GF K 7)
    (_hV131072 : Rp.inp.V = 131072)
    (hD : (RkDU).ValidW AbsU (RnU).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVU (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (_hbad : ¬ BadU A G)
    (hnot : ¬ ∀ (k : Fin 1) (i : Fin (2 ^ 8)), (¬ ∃ t : shieldS0.Tok, shdP_epPos t = (k, i)) →
      ((CinU).decodeIn (OpsU (A.runLog G).2 (A.runLog G).1.1) 768).1 ((CinU).place k) i = 0) :
    ∃ K' ∈ rtKoW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD,
      K'.Dm (Rp.blks.length + 2) (A.runLog G).2 ((RnU).tr G (A.run G)) := by
  have hbl := shdU1_blks_length hR
  have hfst : (A.runLog G).1 = A.run G := OC.runLog_fst G A
  rw [hfst] at hnot
  push Not at hnot
  obtain ⟨k, i, hnt, hnz⟩ := hnot
  have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
  have hi_ge : 128 ≤ i.val := by
    by_contra hlt
    have hlt' : i.val < 128 := by omega
    exact hnt ⟨i.val, hlt'⟩ (Prod.ext (Fin.ext hk0.symm) (Fin.ext rfl))
  have hT : (ViU).pub.tokens ≤ k.val * 2 ^ 8 + i.val := by
    show 128 ≤ k.val * 2 ^ 8 + i.val
    omega
  have hx0_lt : k.val * 2 ^ 8 + i.val < (ViU).pub.inEpWords := by
    show k.val * 2 ^ 8 + i.val < 256
    have := i.isLt
    omega
  have hVi := shdP_hVi tag Rp embDigest embFold bInRow
  have hdoomI := shdU1_hdzW_epxOps U hbij tag (le64_of_le20 hL20) hU key domain hs hL P0inU ViU
    (fun ch => (ViU).bp (incCtx (ViU).pub ch)) (fun _ => rfl)
    ((RnU).pf.off 0 + (PinU).pre) ((RnU).pf.off 0 + 5) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e
    (IinU).pA.rows (IinU).pH.rows 6 1 shdP_epPos_injective shdP_epPlace shdP_epPlace_val
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths tag CinU rfl OpsU (fun _ _ => HEq.rfl)
    (PXkU 0).rows 14 280 (bxUxVW16 tag Lq (le64_of_le20 hL20) (PXkU 0).rows ((RnU).pf.off 0 + 2))
    stgHostIn
    (stgFstIC U hbij tag (le64_of_le20 hL20) P0inU (vdWin ViU) ((RnU).pf.off 0 + (PinU).pre) ((RnU).pf.off 0 + 5) 15
      ogStage.lc ogStage.h ogStage.Q ogStage.e (IinU).pA.rows (IinU).pH.rows (PinU).S CsIOIU)
    sshDgI shdP_eI ΛIU G (A.runLog G).2 ((RnU).tr G (A.run G)) (A.run G).1
    (fun _ => shdP_hPin tag Rp embDigest embFold bInRow (A.run G).1.hdr _)
    (fun _ k' hk' => ((IinU).hgeomL (A.run G).1.hdr _ k' hk').1)
    (fun _ => (IinU).hgt (A.run G).1.hdr)
    hVi.2.2.2 hVi.1 hVi.2.1 hVi.2.2.1
    (fun a ha => ab_rdIn_at1 hw RnU
      (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck) G (A.run G).1 (A.run G).2 hE a ha)
    k i hT hx0_lt hnz
  have hσ := shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  exact stg_hal_doomVW U hbij hs hL hL64 26 preA preB (clsStart domain key hw) (fun _ => ViU)
    (fun _ => rcIncGeom (ViU) 28) (fun _ v => FoU v) (fun _ => rcOutcGeom (FoU 0) 28) PkU (shdU1_sgeom Hdr PkU)
    (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) RnU HvU rcCx0 PinU PoutU
    BpU (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ IinU OoutU 15
    (fun _ => (shdP_incPub_logs Rp embDigest embFold).2.2.2.2) RkDU hD P0inU P0outU stgHostIn (stgHostOut P0outU)
    _ _ _ _ sshDgI sshDgO shdP_eI shdP_eO ΛIU ΛOU
    (shdP_hPin tag Rp embDigest embFold bInRow) (shdU1_hPout tag Rp wDigest bOutRow)
    (shdU1_RkD_sls_zero ..) (shdU1_RkD_r0_zero ..)
    (shdU1_RkDU_lu0 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    (shdU1_RkD_sls_out ..) (shdU1_RkD_r0_out ..)
    (shdU1_RkDU_lu27 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    (Rp.blks.length + 2) (by omega) (A.runLog G).2 G (A.run G).1 (A.run G).2 hE (Or.inl hdoomI)

/-! ### 2.4 Endpoint Column-Test Kinds (`shdU1_epKinds`) and Cover (`shdU1_inst_hX`) -/

/-- **Concrete input-endpoint column test `ebT`** built from part `0`'s closing opening of `shdU1_rtRun`. -/
noncomputable def shdU1_epT : XTest K (Fin 6) (Fin (2 ^ 8 + 256)) (Fin (IinU).nIn) 11 :=
  ebT U hbij 6 (IinU).nIn ((RnU).pf.off 0 + ((RnU).pf.part 0).oX)
    ((RnU).pf.off 0 + ((RnU).pf.part 0).oBX) (eb_ab_le (RnU).pf 0)

/-- **The two input-endpoint column-test `FirstKind` entries** `(xRunA, 2^16)` and `(xRunB, 1)` on `shdU1_rtRun`,
reading the checked extractor `(exUx, exXx)` at `(d = 11, i = 1, rows = 6)`. -/
noncomputable def shdU1_epKinds : List (FirstKind Lq (ClsStmt Hdr × ClsReceipt) × ℕ) :=
  let RCx := rtRC2 key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU
  let T := shdU1_epT U hbij Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  let Ux := fun P hdr => exUx (K := K) tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr
  let Xx := fun P hdr => exXx tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr
  [(xRunA RCx T Ux Xx (rtRCx_hw key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU _ (rt_hwin_hdr (RnU).pf).1)
      (exUx_cut tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (2 ^ 11))
      (exXx_cut tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (2 ^ 11)), 2 ^ 16),
   (xRunB RCx T Ux Xx (rtRCx_hw key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU _ (rt_hwin_hdr (RnU).pf).2)
      (exUx_cut tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (2 ^ 11))
      (exXx_cut tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (2 ^ 11)), 1)]

/-- **Chain-length bound for `shdU1_epKinds`**: both kinds have `ℓ ≤ 2^21`. -/
theorem shdU1_epKinds_ℓ :
    ∀ p ∈ shdU1_epKinds U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck, p.1.ℓ ≤ 2 ^ 21 := by
  intro p hp
  simp only [shdU1_epKinds, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hℓ : (rtRC2 key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU).ℓ ≤ 2 ^ 21 :=
    (rtRC2_ℓ key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU).le
  rcases hp with rfl | rfl
  · exact hℓ
  · exact hℓ

/-- **Linear error bound for `shdU1_epKinds`**: `q * εmax + B ≤ u126 q c` with constants `2^16` and `1`. -/
theorem shdU1_epKinds_lin (q : ℕ) :
    ∀ p ∈ shdU1_epKinds U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck,
      (q : ℝ≥0∞) * p.1.εmax + p.1.B ≤ u126 q p.2 := by
  intro p hp
  simp only [shdU1_epKinds, List.mem_cons, List.not_mem_nil, or_false] at hp
  set T := shdU1_epT U hbij Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hnums := ebT_nums U hbij 6 (IinU).nIn ((RnU).pf.off 0 + ((RnU).pf.part 0).oX)
    ((RnU).pf.off 0 + ((RnU).pf.part 0).oBX) (eb_ab_le (RnU).pf 0)
  have hK : Fintype.card K = gP ^ 2 := card_of_pairs gP (Equiv.ofBijective _ hbij)
  have hw0 : T.w0 ≤ 2 ^ 61 := by
    have h1 : (IinU).nIn = 1 := rfl
    change (IinU).nIn + 6 ≤ 2 ^ 61
    omega
  rcases hp with rfl | rfl
  · refine (xRunA_lin (rtRC2 key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU) T
      (fun P hdr => exUx (K := K) tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
      (fun P hdr => exXx tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
      (rtRCx_hw key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU _ (rt_hwin_hdr (RnU).pf).1)
      (exUx_cut tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (2 ^ 11))
      (exXx_cut tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (2 ^ 11))
      q 110 (by norm_num)
      (T.εA_ep110 gP (by show gP ≤ 2 ^ 64; unfold gP; norm_num)
        (by show 2 ^ 64 - 2 ^ 32 ≤ gP; unfold gP; norm_num) hK hw0 hnums.2.2.2.1)).trans_eq (by norm_num)
  · refine (xRunB_lin (rtRC2 key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU) T
      (fun P hdr => exUx (K := K) tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
      (fun P hdr => exXx tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
      (rtRCx_hw key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU _ (rt_hwin_hdr (RnU).pf).2)
      (exUx_cut tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (2 ^ 11))
      (exXx_cut tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (2 ^ 11))
      q 126 (by norm_num)
      (T.εB_ep hnums.1 hnums.2.1 hnums.2.2.1).2).trans_eq (by norm_num)

/-- **11-kind W16R2 `export_u1` budget compatibility** (`55,828,314 ≤ 2^26`): `rtKslW..rtKLUW` combined with
`shdU1_epKinds` and `BadEvW16`'s constant `(2^16 + 2^18) + (2^16 + 2^18)` stays below `2^26`. -/
theorem shdU1_epKinds_bud (hD : (RkDU).ValidW AbsU (RnU).pf) :
    partConst
      (kindsFK
        [(rtKslW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD, 7 + 7 * 370),
         (rtKMW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD, 3 * 2 ^ 20),
         (rtKAW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD, 2 ^ 15),
         (rtKBW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD, 2 ^ 13),
         (rtKR0W key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD, 80 + 80 * 451),
         (rtKR1W key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD, 80 + 80 * 451),
         (rtKH0W key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD, 80 + 80 * 451),
         (rtKH1W key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD, 80 + 80 * 451),
         (rtKLUW key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU U hbij RkDU hD, 50331700)]
        ++ shdU1_epKinds U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp embDigest embFold bInRow
          wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
      ((2 ^ 16 + 2 ^ 18) + (2 ^ 16 + 2 ^ 18)) ≤ 2 ^ 26 :=
  eb_bud_w16u1 _ _ _ _ _ _ _ _ _ _ _

/-- **Concrete endpoint column-test cover (`hX`)**: on any accepted W16R2 Shieldstral `export_u1` run outside
`BadEvW16`, if the checked extractor's input-endpoint matrix is not `768`-close to the base-field code, one of
`shdU1_epKinds`'s two kinds fires (so it lies in `(kindsFK KsW ++ shdU1_epKinds).map Prod.fst`). -/
theorem shdU1_inst_hX
    (hU : U ^ 2 = algebraMap GF K 7)
    (KsW : List (KindRun (rtTr key domain Lq (RnU).pf (RnU).rd) × ℕ))
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVU (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hbad : ¬ BadU A G)
    (hnc : ¬ CloseIn (LinearMap.range (encLin (Q := 256) epPts epForm)) 768
      (exX (OpsU (A.runLog G).2 (A.runLog G).1.1))
      (exU (OpsU (A.runLog G).2 (A.runLog G).1.1))) :
    ∃ K' ∈ (kindsFK KsW
        ++ shdU1_epKinds U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp embDigest embFold bInRow
          wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck).map Prod.fst,
      K'.Ev A G := by
  have hfst : (A.runLog G).1 = A.run G := OC.runLog_fst G A
  rw [hfst] at hnc
  have hgood : RtGood Lq (RnU).pf ((RnU).rd (A.run G)) :=
    ((RnU).accept (liftH G) (A.run G).1 (A.run G).2 hE).1
  have h0lt : 0 < (RnU).pf.parts.length := by
    rw [shdU1_rtRun_parts_length]
    omega
  obtain ⟨hA1, hB0, hB1⟩ := rtTr_winX key domain Lq (RnU).pf (RnU).rd HvU G (A.run G) hgood 0 h0lt
  have hσ := shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  have hσ0 : (RnU).σs[0]? = some (rtIncSeg (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) rcCx0 PinU) := by
    rw [hσ]; rfl
  have hW := shdU1_hW_of_E Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck G (A.run G).1 (A.run G).2 hE
  have h0wc := ex_hopX0C U tag (le64_of_le20 hL20) hs hL hw RnU
    (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    HvU G (A.run G).1 (A.run G).2 hE PinU (fun _ => ViU) (fun _ => rcIncGeom (ViU) 28) rcCx0 IinU hσ0
    (vdWin ViU) hW.1 ogEp ogEp_ok (by decide)
    (shdU1_Iin_pX_at U Lq hL20 tag Rp embDigest embFold bInRow)
    (fun _ => rcOutcGeom (FoU 0) 28) (shdU1_sgeom Hdr PkU) 26 A rfl (fun h => hbad (Or.inr h))
    (by change 8 * 6 ≤ Lq; omega)
  have hBal := ex_xB_alive U hU hbij tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn (rtW (RnU).pf.sqs) 6
    (IinU).nIn 1 _ ((RnU).pf.off 0 + ((RnU).pf.part 0).oX) ((RnU).pf.off 0 + ((RnU).pf.part 0).oBX) _
    (A.runLog G).2 G ((RnU).tr G (A.run G)) h0wc (eb_ab_le (RnU).pf 0)
  have hRd : (Block.absAt (((RnU).tr G (A.run G)).take ((RnU).pf.off 0 + ((RnU).pf.part 0).oX)) 1).bind abRdIn
      = some (A.run G).1.inRoot :=
    ab_rdIn_at1 hw RnU
      (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck)
      G (A.run G).1 (A.run G).2 hE _ (by
        rw [ab_off0 hw RnU (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow
          wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck) G (A.run G).1 (A.run G).2 hE]
        omega)
  have hH_eq : epxH tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) (A.runLog G).2
        (((RnU).tr G (A.run G)).take ((RnU).pf.off 0 + ((RnU).pf.part 0).oX))
      = OpsU (A.runLog G).2 (A.run G).1 :=
    funext fun j => epxHn_at_root tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (A.runLog G).2 _
      (A.run G).1.inRoot hRd j.val
  have hXr : exXx tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) (A.runLog G).2
        (((RnU).tr G (A.run G)).take ((RnU).pf.off 0 + ((RnU).pf.part 0).oX))
      = exX (OpsU (A.runLog G).2 (A.run G).1) := by
    unfold exXx
    rw [hH_eq]
  have hUr : exUx (K := K) tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) (A.runLog G).2
        (((RnU).tr G (A.run G)).take ((RnU).pf.off 0 + ((RnU).pf.part 0).oX))
      = fun i j => algebraMap GF K (exU (OpsU (A.runLog G).2 (A.run G).1) i j) := by
    unfold exUx
    rw [hH_eq]
  set T := shdU1_epT U hbij Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  have hev := xlink_of_read epPts epForm (rowFormK8 K) (rowFormK8_ext_ep K) T eb_enc_ep 768 rfl
    (rtRC2 key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU).W
    (fun P hdr => exUx (K := K) tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (fun P hdr => exXx tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (A.runLog G).2 ((RnU).tr G (A.run G)) (OpsU (A.runLog G).2 (A.run G).1) hXr hUr hA1 hB0 hB1 hBal hnc
  have hcov := xRun_cover (rtRC2 key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU)
    (rtTr key domain Lq (RnU).pf (RnU).rd) (rtRC2_chain key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU) T
    (fun P hdr => exUx (K := K) tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (fun P hdr => exXx tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU _ (rt_hwin_hdr (RnU).pf).1)
    (rtRCx_hw key domain hs Lq hL (RnU).pf (RnU).rd hL64 HvU _ (rt_hwin_hdr (RnU).pf).2)
    (exUx_cut tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (2 ^ 11))
    (exXx_cut tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 1 6 (2 ^ 11))
    A G hev
  rcases hcov with hEvA | hEvB
  · refine ⟨_, List.mem_map.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩, hEvA⟩
  · refine ⟨_, List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩, hEvB⟩

end ConcreteU1Run

/-! ## 3. Concrete `embFold := embFoldL Rp.inp` specializations (`shdU1_inst_hal_lu_stg`, `shdU1_inst_hdin_cl`) -/

section ConcreteEmbFoldU1

variable {Hdr K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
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

local notation "PkE" => shdU1_Pk0 tag ioIn ioOut checkOpening Rp
local notation "HPkE" => shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR
local notation "ViE" => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow
local notation "FoE" => shdU1_outcV tag Rp wDigest bOutRow
local notation "IinE" => shdP_Iin (Hdr := Hdr) Lq hL20 tag Rp embDigest (embFoldL Rp.inp) bInRow
local notation "OoutE" => shdU1_Oout (Hdr := Hdr) Lq hL20 tag Rp wDigest bOutRow
local notation "BpE" => shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp
local notation "PXkE" => shdU1_bndPcs (St := ClsStmt Hdr) tag 38
local notation "P0inE" => shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow
local notation "P0outE" => shdU1_P0out tag Rp wDigest bOutRow
local notation "PinE" => rcIncPart (ViE) 256 256
local notation "PoutE" => rcOutcPart (FoE 0) 256 280 1
local notation "AbsE" => Exec.Block.absOfC (chainEncB key domain hs Lq hL)
local notation "RunVE" =>
  shdU1_runV tag key domain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow PkE check0 paths digest
    bndCheck
local notation "RnE" =>
  shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "HvE" =>
  shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "CsIOIE" =>
  csIOI_w16 U tag (le64_of_le20 hL20) key domain hs hL 6 (PXkE 0).rows ((RnE).pf.off 0 + 2)
local notation "CsIOOE" =>
  csIOO_w16 U tag (le64_of_le20 hL20) (OoutE).pX.rows ((RnE).pf.off 26 + 2)
local notation "ΛIE" =>
  shd_ΛIW16 U tag (le64_of_le20 hL20) Rp.inp (shdP_incPub Rp embDigest (embFoldL Rp.inp)) (shdEpad Rp.inp)
    ((RnE).pf.off 0 + 2) ((RnE).pf.off 0 + 5)
local notation "ΛOE" =>
  shd_ΛO U tag (le64_of_le20 hL20) (shdP_outcPub Rp wDigest) ((RnE).pf.off 27 + 2)
local notation "RkDE" =>
  shdU1_RkD_inst U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest (embFoldL Rp.inp) bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
local notation "BadE" =>
  BadEvW16 tag Lq (le64_of_le20 hL20) key domain hs hL
    (fun _ => rcIncGeom (ViE) 28) (fun _ => rcOutcGeom (FoE 0) 28) (shdU1_sgeom Hdr PkE) 26
local notation "CinE" => shdP_cin Hdr tag
local notation "OpsE" =>
  epxOps (Hdr := Hdr) tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 6 (N := 2 ^ 11)

/-- **Concrete stage LogUp-head aliveness (`hLU_stg`)** for `shdU1_RkD_inst` at the concrete embedding fold
`embFoldL Rp.inp` (`hEmb` discharged via `embFoldL_hEmb`). -/
theorem shdU1_inst_hal_lu_stg
    (hU : U ^ 2 = algebraMap GF K 7)
    (hV131072 : Rp.inp.V = 131072) (hinPub : Rp.inp.Valid)
    (hD : (RkDE).ValidW AbsE (RnE).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVE (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (hbad : ¬ BadE A G)
    (hM : ¬ (rtKMW key domain hs Lq hL (RnE).pf (RnE).rd hL64 HvE U hbij RkDE hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnE).tr G (A.run G)))
    (hA : ¬ (rtKAW key domain hs Lq hL (RnE).pf (RnE).rd hL64 HvE U hbij RkDE hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnE).tr G (A.run G)))
    (hsl : ¬ (rtKslW key domain hs Lq hL (RnE).pf (RnE).rd hL64 HvE U hbij RkDE hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnE).tr G (A.run G)))
    (hR0 : ¬ (rtKR0W key domain hs Lq hL (RnE).pf (RnE).rd hL64 HvE U hbij RkDE hD).Dm
      (Rp.blks.length + 2) (A.runLog G).2 ((RnE).tr G (A.run G))) :
    (∀ sx ∈ (RkDE).lu 0, subSt W1 (sqSub U sx (A.runLog G).2) ((RnE).tr G (A.run G)))
      ∧ (∀ sx ∈ (RkDE).lu 27, subSt W1 (sqSub U sx (A.runLog G).2) ((RnE).tr G (A.run G))) :=
  shdU1_inst_hal_lu_stg_gen U hbij Lq hL20 hL64 tag key domain hs hL hw hhdrFit preA preB Rp hR
    embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
    hU hV131072 hinPub (embFoldL_hEmb U hU Rp.inp hinPub) hD A G hE hbad hM hA hsl hR0

/-- **Concrete stage IN-C doom cover (`hdin_cl`)** under input-endpoint closeness (`CloseIn`) at the concrete
embedding fold `embFoldL Rp.inp`: failing `InOkP` at the wrapped W16R2 extractor produces a doomed entrant of
`rtKoW`. -/
theorem shdU1_inst_hdin_cl
    (hU : U ^ 2 = algebraMap GF K 7)
    (hV131072 : Rp.inp.V = 131072) (hinPub : Rp.inp.Valid)
    (E0b : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 (EpxSalt 6))
    (hD : (RkDE).ValidW AbsE (RnE).pf)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE RunVE (liftH G) (A.run G).1 (A.run G).2 = .ok ())
    (_hbad : ¬ BadE A G)
    (hcl : CloseIn (LinearMap.range (encLin (Q := 256) epPts epForm)) 768
      (exX (OpsE (A.runLog G).2 (A.runLog G).1.1))
      (exU (OpsE (A.runLog G).2 (A.runLog G).1.1)))
    (hnot : ¬ InOkP Rp
      ((epxE CinE (epxMk 6 1 shdP_epPlace shdP_epPos_injective shdP_epPlace_injective ClsStmt.inRoot tag)
        shdP_epPos OpsE (epxBndEW U tag Lq (le64_of_le20 hL20) key domain hs hL (RnE).pf (RnE).rd RkDE shieldDPos0
          (epxIOEW CinE shdP_epPos OpsE U tag (le64_of_le20 hL20) key domain hs hL (RnE).pf (RnE).rd RkDE shieldDPos0
            26 Rp.row E0b))) (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2)) :
    ∃ K' ∈ rtKoW key domain hs Lq hL (RnE).pf (RnE).rd hL64 HvE U hbij RkDE hD,
      ∃ i, i < Rp.blks.length + 2 ∧ ∃ c ∈ K'.cs i (A.runLog G).2, EntD K'.RC.W c ((RnE).tr G (A.run G)) := by
  have hbl := shdU1_blks_length hR
  have hfst : (A.runLog G).1 = A.run G := OC.runLog_fst G A
  rw [hfst] at hcl hnot
  have hnotSat : ¬ InSat Rp.inp
      ((epxE CinE (epxMk 6 1 shdP_epPlace shdP_epPos_injective shdP_epPlace_injective ClsStmt.inRoot tag)
        shdP_epPos OpsE (epxBndEW U tag Lq (le64_of_le20 hL20) key domain hs hL (RnE).pf (RnE).rd RkDE shieldDPos0
          (epxIOEW CinE shdP_epPos OpsE U tag (le64_of_le20 hL20) key domain hs hL (RnE).pf (RnE).rd RkDE shieldDPos0
            26 Rp.row E0b))) (A.runLog G).2 (A.run G).1 (A.run G).2).tokW
      (((epxE CinE (epxMk 6 1 shdP_epPlace shdP_epPos_injective shdP_epPlace_injective ClsStmt.inRoot tag)
        shdP_epPos OpsE (epxBndEW U tag Lq (le64_of_le20 hL20) key domain hs hL (RnE).pf (RnE).rd RkDE shieldDPos0
          (epxIOEW CinE shdP_epPos OpsE U tag (le64_of_le20 hL20) key domain hs hL (RnE).pf (RnE).rd RkDE shieldDPos0
            26 Rp.row E0b))) (A.runLog G).2 (A.run G).1 (A.run G).2).planes 0) :=
    fun hsat => hnot ⟨hsat, epxIOEW_epW_tokW CinE
      (epxMk 6 1 shdP_epPlace shdP_epPos_injective shdP_epPlace_injective ClsStmt.inRoot tag) shdP_epPos OpsE
      U tag (le64_of_le20 hL20) key domain hs hL (RnE).pf (RnE).rd RkDE shieldDPos0 26 Rp.row E0b
      (A.runLog G).2 (A.run G).1 (A.run G).2⟩
  have hon := cl_agree CinE (OpsE (A.runLog G).2 (A.run G).1)
    (ex_hcan tag Lq (le64_of_le20 hL20) key domain hs hL abRdIn 11 6 (A.runLog G).2 (A.run G).1) 768 hcl
  have hRd : (Block.absAt ((RnE).tr G (A.run G)) 1).bind abRdIn = some (A.run G).1.inRoot := by
    have h2 := ab_rdIn_at1 hw RnE
      (shdU1_rtRun_hdr Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest
        bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
      G (A.run G).1 (A.run G).2 hE 2 (by norm_num)
    rw [ssh_absAt_take ((RnE).tr G (A.run G)) 2 1 (by norm_num)] at h2
    exact h2
  obtain ⟨x1, hx1, hr1⟩ := Option.bind_eq_some_iff.mp hRd
  have hIOlI : VwLoc ((RnE).pf.off 0 + 5 + (7 + 15)) CsIOIE :=
    vwLoc_csIOI_w16 U tag (le64_of_le20 hL20) key domain hs hL 6 (PXkE 0).rows ((RnE).pf.off 0 + 2) _ (by omega)
      (by omega)
  have hgeo0 := shdU1_RkD_opX_succ_geo5 U hbij tag shieldDPos0 Lq (le64_of_le20 hL20) hL20 key domain hs hL 26
    shdU1_zero_lt_26_run (RnE).pf PkE HPkE ViE FoE (ViE).lay.logupSumClaim (FoE 0).lay.logupSumClaim PinE PoutE
    15 8 14 (IinE).pA.rows (IinE).pH.rows (IinE).pX.rows (IinE).nA (IinE).nH (IinE).nIn (IinE).nOut
    (OoutE).pA.rows (OoutE).pH.rows (OoutE).pX.rows (OoutE).nA (OoutE).nH (OoutE).nIn
    (fun j => (BpE j).S) (fun j => (BpE j).pA.rows) (fun j => (BpE j).pH.rows)
    (fun j => (BpE j).nA) (fun j => (BpE j).nH) (fun j => (BpE j).nIn) (fun j => (BpE j).nOut)
    (fun j => (PXkE j).rows) P0inE P0outE CsIOIE CsIOOE shdP_eI shdP_eO ΛIE ΛOE 0 shdU1_zero_lt_26_run
  have hVi := shdP_hVi tag Rp embDigest (embFoldL Rp.inp) bInRow
  have hdoomI := shd_hdinX_gen_w16 key domain hs Lq hL U hbij hU tag (le64_of_le20 hL20) Rp.inp hinPub P0inE ViE
    (shdEpad Rp.inp) (shdEpad_hE Rp.inp)
    ((RnE).pf.off 0 + (PinE).pre) ((RnE).pf.off 0 + 5) ((RnE).pf.off 0 + 2)
    (IinE).pA.rows (IinE).pH.rows (PXkE 0).rows 6 (by omega)
    (shdN_rA (Hdr := Hdr) tag Rp embDigest (embFoldL Rp.inp) bInRow Lq hL20) rfl (by norm_num)
    (epUxV tag Lq (le64_of_le20 hL20) key domain hs hL 6) hIOlI
    (shdN_P tag Rp embDigest (embFoldL Rp.inp) bInRow (A.run G).1.hdr)
    (fun _ => (IinE).hgt (A.run G).1.hdr)
    (fun _ k hk => ((IinE).hgeomL (A.run G).1.hdr _ k hk).1)
    (shdN_sl tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_d0 tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_d1 tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_d2 tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_ti tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_voc tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_tB tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_bIn tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_Gb tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_lt tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_lc tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_bos tag Rp embDigest (embFoldL Rp.inp) bInRow hinPub)
    (shdN_kap tag Rp embDigest (embFoldL Rp.inp) bInRow hinPub)
    (shdN_ns tag Rp embDigest (embFoldL Rp.inp) bInRow)
    hV131072 (embFoldL_hEmb U hU Rp.inp hinPub)
    (shdN_v tag Rp embDigest (embFoldL Rp.inp) bInRow hV131072) hinPub.V2
    (shdN_tok tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_cq tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_bosP tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_TP tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (shdN_kP tag Rp embDigest (embFoldL Rp.inp) bInRow)
    hVi.2.1 hVi.2.2.1 (shdN_lw8 tag Rp embDigest (embFoldL Rp.inp) bInRow)
    stgHostIn
    (stgFstIC U hbij tag (le64_of_le20 hL20) P0inE (vdWin ViE) ((RnE).pf.off 0 + (PinE).pre) ((RnE).pf.off 0 + 5) 15
      ogStage.lc ogStage.h ogStage.Q ogStage.e (IinE).pA.rows (IinE).pH.rows (PinE).S CsIOIE)
    shdP_eI G (A.runLog G).2 ((RnE).tr G (A.run G)) _ _
    (fun t hr hc => by
      have ht : t.val < 128 := t.isLt
      exact shdU1_epxIOEW_hXI 6 1 shdP_epPos_injective shdP_epPlace
        (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
        EpxSalt.pads EpxSalt.salts EpxSalt.paths tag CinE rfl
        (epxMk 6 1 shdP_epPlace shdP_epPos_injective shdP_epPlace_injective ClsStmt.inRoot tag) shdP_epPos HEq.rfl
        U tag (le64_of_le20 hL20) key domain hs hL (RnE).pf (RnE).rd RkDE shieldDPos0 26 Rp.row E0b
        OpsE (fun _ _ => HEq.rfl)
        (A.runLog G).2 (A.run G).1 (A.run G).2 ((RnE).tr G (A.run G)) x1 (A.run G).1.inRoot hx1 hr1 rfl hon
        t ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩
        (Fin.ext (by rw [shdP_epPlace_val]; show t.val / 2 ^ 8 = 0; omega))
        (by show t.val % 2 ^ 8 = t.val; omega))
    (fun hdr core ch rs hrd p => epxIOEW_hpl CinE
      (epxMk 6 1 shdP_epPlace shdP_epPos_injective shdP_epPlace_injective ClsStmt.inRoot tag) shdP_epPos OpsE
      U tag (le64_of_le20 hL20) key domain hs hL (RnE).pf (RnE).rd RkDE 26 Rp.row E0b
      (A.runLog G).2 (A.run G).1 (A.run G).2 (A.run G) rfl hgeo0
      G (fun ch => (ViE).bp (incCtx (ViE).pub ch)) 15 ((RnE).pf.off 0 + 5) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      hdr core ch rs hrd (by omega) Rp.inp (ViE).pub (shdEpad Rp.inp) ((RnE).pf.off 0 + 5) p)
    hnotSat
  have hσ := shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest (embFoldL Rp.inp) bInRow
    wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
  exact stg_hal_doomVW U hbij hs hL hL64 26 preA preB (clsStart domain key hw) (fun _ => ViE)
    (fun _ => rcIncGeom (ViE) 28) (fun _ v => FoE v) (fun _ => rcOutcGeom (FoE 0) 28) PkE (shdU1_sgeom Hdr PkE)
    (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38) RnE HvE rcCx0 PinE PoutE
    BpE (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70) hσ IinE OoutE 15
    (fun _ => (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).2.2.2.2) RkDE hD P0inE P0outE stgHostIn
    (stgHostOut P0outE) _ _ _ _ sshDgI sshDgO shdP_eI shdP_eO ΛIE ΛOE
    (shdP_hPin tag Rp embDigest (embFoldL Rp.inp) bInRow) (shdU1_hPout tag Rp wDigest bOutRow)
    (shdU1_RkD_sls_zero ..) (shdU1_RkD_r0_zero ..)
    (shdU1_RkDU_lu0 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest (embFoldL Rp.inp)
      bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    (shdU1_RkD_sls_out ..) (shdU1_RkD_r0_out ..)
    (shdU1_RkDU_lu27 U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest (embFoldL Rp.inp)
      bInRow wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck)
    (Rp.blks.length + 2) (by omega) (A.runLog G).2 G (A.run G).1 (A.run G).2 hE (Or.inl hdoomI)

end ConcreteEmbFoldU1

end ZK60.ProtocolClassify
