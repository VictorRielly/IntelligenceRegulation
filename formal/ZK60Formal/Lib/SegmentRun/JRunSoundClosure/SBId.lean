/-
Profile J v2 (D109), the J7 bundle at S, work item 1: **the IO cover's per-outcome facts at S (`hvIO`, `hA`, `hB`)
over the endpoint matrices laid out from J's matrix**.

* `jPkR_kindIO` (slots `21`, `22` are standalone at every block of `jPkR lr …`);
* **`formAt_ioJ`**: at any committed data `D`, slots `21` (`SC_IO_IN`) and `22` (`SC_IO_OUT`) of the W16U1 program have
  `JRunChain.ioDefSchedJ`'s polynomial as their standalone unmasked sum, with the A planes `aPl … (offU1 8)` /
  `(offU1 26)` and the endpoint planes `planeZ` of `D`'s `.inp` / `.out` matrices (twin of
  `RunBlkU1Spec.formAt_ioDefSchedB_u1_of_sameAH` over any `D`, endpoints read from `D` in place of `bndPl`);
* `aInS`, `aOutS` (the A planes at the empty fourth cut, the instance's `xtE`), `bInS`, `bOutS` (the endpoint planes
  at oracle `G`'s fourth cut), `posS` (`Fin.append`);
* **`hvIOS`** (`hvIO` at S's block `k`, oracle `G`: `SBPo.jcSchedVan_of_formG` with `formAt_ioJ`),
  **`hAS`** (`hA` at `π := piB K`, definitional), **`hBS`** (`hB` with `Xc := xJ` at `G`'s fourth cut, `ix :=
  TwinJTTS.jcIxJ`: `SBIa.planeZ_row0` on the layout).

Named premises (none carries a conclusion): the installed parameter facts (proved at S), the role data's `hρA`, `hVA`,
the mask rows' `hlin`, the decoder's `h0`. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBIa`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwinJTTS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBId

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 laterChainR jPkR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4 cut4 jr4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R)
open ZK60.Exec.Block.Join (planeZ)
open ZK60.Exec.Block.Join.W16 (aPl piB)
open ZK60.Exec.Block.Join.R13H (nD)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 c0 CtU1 CwU1 offU1 xtU1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (AccTJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS bS_hsl bS_hdef bS_hNs bS_hdec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv jcs_rowIdx_eq_msbIndex)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTS (jcIxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIa (ioMat planeZ_row0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (XE4S rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk bSS jPkR_epS)

/-! ## 1. The IO slots' named identity at any committed data -/

section Form

/-- Slots `21`, `22` are standalone at every block of `jPkR lr …`. -/
theorem jPkR_kindIO (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (k : ℕ) :
    (jPkR lr tag ioIn ioOut co Rp k).kind 21 = SlotKind.standalone
      ∧ (jPkR lr tag ioIn ioOut co Rp k).kind 22 = SlotKind.standalone := by
  obtain ⟨Ly, Pb, e⟩ := SBInst.jPkR_cov lr tag ioIn ioOut co Rp k
  rw [e]
  exact ⟨rfl, rfl⟩

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **`FormAt` for `ioDefSchedJ` at the W16U1 program over any committed data `D`**: slots `21` and `22` have the
schedule's polynomial (A planes `offU1 8` / `offU1 26`, endpoint planes of `D`'s `.inp` / `.out`) as their standalone
unmasked sum. -/
theorem formAt_ioJ (U : K) (P : BlockParams) (hsl : P.geom.slots = Exec.Block.W16R2.shieldSlots)
    (hdr : P.draws = Exec.Block.W16R2.shieldDraws) (hlc : P.logCols = 14) (hep14 : P.endpointLogN = 14)
    (hk21 : P.kind 21 = SlotKind.standalone) (hk22 : P.kind 22 = SlotKind.standalone)
    (cnA cnM ioIn ioOut : ℕ) (pubs : PubTabs) (D : CmData K P)
    (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin (nD c0) → Bool) → K) (cu : Cuts3 L) (rt : RootsO)
    (haI : ∀ b, aIn cu rt b = aPl U P D (offU1 8) (nD c0) b)
    (haO : ∀ b, aOut cu rt b = aPl U P D (offU1 26) (nD c0) b)
    (hbI : ∀ b, bIn cu rt b = planeZ U (rowLog P .inp) (D.rows .inp) (D.Q .inp) (D.X .inp)
      ⟨.inp, [(0, Fp2.one)], nD c0, [], 0, 0⟩ b)
    (hbO : ∀ b, bOut cu rt b = planeZ U (rowLog P .out) (D.rows .out) (D.Q .out) (D.X .out)
      ⟨.inp, [(0, Fp2.one)], nD c0, [], 0, 0⟩ b)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) :
    ∀ s ∈ [21, 22], FormAt U P (polyS U P D (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs)
      (fun s' h => (ioDefSchedJ P (nD c0) (shieldU1_draws_21 0 0 P hdr) (shieldU1_draws_22 0 0 P hdr)
        aIn aOut bIn bOut).Φ cu rt s' h) bga rs s := by
  have hrlA : 0 < rowLog P .a := by show 0 < P.logCols; rw [hlc]; norm_num
  have hrlI : 0 < rowLog P .inp := by show 0 < P.endpointLogN; rw [hep14]; norm_num
  have hrlO : 0 < rowLog P .out := by show 0 < P.endpointLogN; rw [hep14]; norm_num
  obtain ⟨hs21, hs22⟩ := shieldW16Slots_21_22 P hsl
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · intro r df hr _
    refine Or.inl ⟨hk21, ?_⟩
    obtain ⟨ak, hk, hslot⟩ := ZK60.Exec.Block.Join.W16U1.progW16_slot (cfgU1 cnA cnM) ioIn ioOut 21 (by norm_num)
    unfold spSum
    have hc := ioR_cube U P D .inp hrlA hrlI 21 (slotShape P 21).1 (slotShape P 21).2.1 (offU1 8)
      (Exec.Block.DefW16.aDataRows (cfgU1 cnA cnM) + 2 * ak) ioIn
      (by omega) (histOf bga.1 bga.2.1 bga.2.2 (rs.take 21)) r.draws
      (pubs 21 (histOf bga.1 bga.2.1 bga.2.2 (rs.take 21)) r.draws)
      (polyS U P D (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs 21 (seenOf bga rs 21))
      (fun x => by
        rw [polyS_seenOf U P _ _ _ bga rs 21 r hr x, hslot, rawSlot21_u1]
        congr 2
        rw [hs21]
        rfl)
    rw [hc, hs21]
    unfold ioDefSchedJ
    simp only [↓reduceDIte]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [haI, hbI]
    rfl
  · intro r df hr _
    refine Or.inl ⟨hk22, ?_⟩
    obtain ⟨ak, hk, hslot⟩ := ZK60.Exec.Block.Join.W16U1.progW16_slot (cfgU1 cnA cnM) ioIn ioOut 22 (by norm_num)
    unfold spSum
    have hc := ioR_cube U P D .out hrlA hrlO 22 (slotShape P 22).1 (slotShape P 22).2.1 (offU1 26)
      (Exec.Block.DefW16.aDataRows (cfgU1 cnA cnM) + 2 * ak) ioOut
      (by omega) (histOf bga.1 bga.2.1 bga.2.2 (rs.take 22)) r.draws
      (pubs 22 (histOf bga.1 bga.2.1 bga.2.2 (rs.take 22)) r.draws)
      (polyS U P D (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs 22 (seenOf bga rs 22))
      (fun x => by
        rw [polyS_seenOf U P _ _ _ bga rs 22 r hr x, hslot, rawSlot22_u1]
        congr 2
        rw [hs22]
        rfl)
    rw [hc, hs22]
    have hne : ¬ (22 = 21) := by decide
    unfold ioDefSchedJ
    simp only [hne, ↓reduceDIte]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [haO, hbO]
    rfl

/-- An endpoint plane of a layout at a Boolean point is J's matrix at the site's plane (row log `14`). -/
theorem planeZ_layG (U : K) (P : BlockParams) (D : CmData K P) (cm : Cm) (hep : rowLog P cm = 14) (s mr : ℕ)
    (X : ℕ → K) (hR : 32 ≤ D.rows cm) (hXm : ∀ i t, D.X cm i t = ioMat X s mr (rowLog P cm) i.val t.val)
    (b : Fin (nD c0) → Bool) :
    planeZ U (rowLog P cm) (D.rows cm) (D.Q cm) (D.X cm) ⟨.inp, [(0, Fp2.one)], nD c0, [], 0, 0⟩ b
      = X (siteRow s * width + msbIndex (nD c0) b) := by
  have hle : rowLog P cm ≤ nD c0 := by rw [hep]; decide
  have hR' : 2 ^ (nD c0 - rowLog P cm) ≤ D.rows cm := by
    rw [hep]; exact hR
  rw [planeZ_row0 U _ _ _ (nD c0) hle hR' _ .inp [] 0 0 b, hXm]
  have hq : msbIndex (nD c0) b / 2 ^ rowLog P cm < 2 ^ (19 - rowLog P cm) := by
    rw [hep]
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (msbIndex_lt (nD c0) b)
      (show 2 ^ nD c0 = 2 ^ 14 * 2 ^ (19 - 14) from rfl))
  unfold ioMat
  rw [ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos _)), ite_eq_left hq, Nat.mul_comm (msbIndex (nD c0) b / _),
    Nat.div_add_mod]

variable {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

theorem jcDofS_X_inp (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (k ioIn ioOut : ℕ) (cu : Cuts3 L)
    (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) (rt : RootsO) :
    ∀ i t, (jcDof4R P hlc RD (rES ioIn ioOut) QES (XE4S P (rES ioIn ioOut) QES xJ k ioIn ioOut) cu c4 jr rt).X .inp i t
      = ioMat (xJ c4 jr) (2 * k + 1) ioIn (rowLog P .inp) i.val t.val := fun _ _ => rfl

theorem jcDofS_X_out (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (k ioIn ioOut : ℕ) (cu : Cuts3 L)
    (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) (rt : RootsO) :
    ∀ i t, (jcDof4R P hlc RD (rES ioIn ioOut) QES (XE4S P (rES ioIn ioOut) QES xJ k ioIn ioOut) cu c4 jr rt).X .out i t
      = ioMat (xJ c4 jr) (2 * (k + 1)) ioOut (rowLog P .out) i.val t.val := fun _ _ => rfl

theorem jcDofS_rows (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (k ioIn ioOut : ℕ) (cu : Cuts3 L)
    (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) (rt : RootsO) :
    (jcDof4R P hlc RD (rES ioIn ioOut) QES (XE4S P (rES ioIn ioOut) QES xJ k ioIn ioOut) cu c4 jr rt).rows .inp
        = ioIn + 2
      ∧ (jcDof4R P hlc RD (rES ioIn ioOut) QES (XE4S P (rES ioIn ioOut) QES xJ k ioIn ioOut) cu c4 jr rt).rows .out
        = ioOut + 2 := ⟨rfl, rfl⟩

end Form

/-! ## 2. The IO cover's facts at S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- The family's committed data at block `k`. -/
noncomputable abbrev DS (k : ℕ) : Cuts3 Lq → List (QB Lq × Dig) → Option (List UInt8) → RootsO →
    CmData K (jpS cfg sJ k).P :=
  jcDof4R (jpS cfg sJ k).P (jpS_hlc cfg sJ k) RD (rES cfg.P₀.ioIn cfg.P₀.ioOut) QES (XE4Sk Lq cfg sJ xJ k)

/-- The A planes `X` / `X2` at the empty fourth cut (the instance's `xtE`). -/
noncomputable abbrev aInS (k : ℕ) : Cuts3 Lq → RootsO → (Fin (nD c0) → Bool) → K :=
  fun cu rt b => aPl U (jpS cfg sJ k).P (DS Lq cfg sJ xJ RD k cu [] none rt) (offU1 8) (nD c0) b

noncomputable abbrev aOutS (k : ℕ) : Cuts3 Lq → RootsO → (Fin (nD c0) → Bool) → K :=
  fun cu rt b => aPl U (jpS cfg sJ k).P (DS Lq cfg sJ xJ RD k cu [] none rt) (offU1 26) (nD c0) b

/-- The endpoint planes at a fourth cut `c4`, root bytes `jr`. -/
noncomputable abbrev bInS (k : ℕ) (c4 : List (QB Lq × Dig)) (jr : Option (List UInt8)) :
    Cuts3 Lq → RootsO → (Fin (nD c0) → Bool) → K :=
  fun cu rt b => planeZ U (rowLog (jpS cfg sJ k).P .inp) ((DS Lq cfg sJ xJ RD k cu c4 jr rt).rows .inp)
    ((DS Lq cfg sJ xJ RD k cu c4 jr rt).Q .inp) ((DS Lq cfg sJ xJ RD k cu c4 jr rt).X .inp)
    ⟨.inp, [(0, Fp2.one)], nD c0, [], 0, 0⟩ b

noncomputable abbrev bOutS (k : ℕ) (c4 : List (QB Lq × Dig)) (jr : Option (List UInt8)) :
    Cuts3 Lq → RootsO → (Fin (nD c0) → Bool) → K :=
  fun cu rt b => planeZ U (rowLog (jpS cfg sJ k).P .out) ((DS Lq cfg sJ xJ RD k cu c4 jr rt).rows .out)
    ((DS Lq cfg sJ xJ RD k cu c4 jr rt).Q .out) ((DS Lq cfg sJ xJ RD k cu c4 jr rt).X .out)
    ⟨.inp, [(0, Fp2.one)], nD c0, [], 0, 0⟩ b

/-- The cell positions: `Fin.append`, MSB first. -/
def posS (c : CtU1 × CwU1) : Fin (nD c0) → Bool := Fin.append c.1 c.2

theorem jcIxJ_posS (c : CtU1 × CwU1) : jcIxJ c = msbIndex (nD c0) (posS c) :=
  jcs_rowIdx_eq_msbIndex _ _

/-- **`hA` at S** (`π := piB K`): the instance's IO planes are the A planes at the empty fourth cut. -/
theorem hAS (k : ℕ) :
    ∀ cu rt c, ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).xtE cu rt).X c
        = piB K (aInS Lq cfg sJ U xJ RD k cu rt (posS c))
      ∧ ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).xtE cu rt).X2 c
        = piB K (aOutS Lq cfg sJ U xJ RD k cu rt (posS c)) :=
  fun _ _ _ => ⟨rfl, rfl⟩

/-- **`hB` at S's block `k`** at a fourth cut `c4`, root bytes `jr` (`Xc := xJ c4 jr`, `ix := jcIxJ`). -/
theorem hBS (hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut) (k : ℕ) (c4 : List (QB Lq × Dig))
    (jr : Option (List UInt8)) :
    ∀ cu rt c, bInS Lq cfg sJ U xJ RD k c4 jr cu rt (posS c) = xJ c4 jr (k * width + jcIxJ c)
      ∧ bOutS Lq cfg sJ U xJ RD k c4 jr cu rt (posS c) = xJ c4 jr ((k + 1) * width + jcIxJ c) := by
  intro cu rt c
  have hepS : ∀ cm : Cm, cm = .inp ∨ cm = .out → rowLog (jpS cfg sJ k).P cm = 14 := by
    rintro cm (rfl | rfl) <;>
    · show (jpS cfg sJ k).P.endpointLogN = 14
      rw [SBPar.jpS_P]
      exact jPkR_epS lrV2 _ _ _ _ _ k
  rw [jcIxJ_posS]
  dsimp only [bInS, bOutS]
  refine ⟨?_, ?_⟩
  · rw [planeZ_layG U (jpS cfg sJ k).P _ .inp (hepS .inp (Or.inl rfl)) (2 * k + 1) cfg.P₀.ioIn (xJ c4 jr)
      (by rw [(jcDofS_rows _ _ RD xJ k cfg.P₀.ioIn cfg.P₀.ioOut cu c4 jr rt).1]; omega)
      (jcDofS_X_inp _ _ RD xJ k cfg.P₀.ioIn cfg.P₀.ioOut cu c4 jr rt)]
    rw [show siteRow (2 * k + 1) = k from show (2 * k + 1) / 2 = k by omega]
  · rw [planeZ_layG U (jpS cfg sJ k).P _ .out (hepS .out (Or.inr rfl)) (2 * (k + 1)) cfg.P₀.ioOut (xJ c4 jr)
      (by rw [(jcDofS_rows _ _ RD xJ k cfg.P₀.ioIn cfg.P₀.ioOut cu c4 jr rt).2]; omega)
      (jcDofS_X_out _ _ RD xJ k cfg.P₀.ioIn cfg.P₀.ioOut cu c4 jr rt)]
    rw [show siteRow (2 * (k + 1)) = k + 1 from show 2 * (k + 1) / 2 = k + 1 by omega]

/-- **`hvIO` at S's block `k`, oracle `G`**: on every accepting outcome of the oracle-indexed instance, the IO slots'
schedule (A planes at the empty fourth cut, endpoint planes at `G`'s fourth cut) vanishes. -/
theorem hvIOS (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq) (h0 : o0.1.1 = [])
    (hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512) (k : ℕ) (hk : k < blocks)
    (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP) (G : QB Lq → Dig) :
    ∀ bga rs acc, AccTJG U (laterChainR lrV2) cfg.key cfg.domain hs hL
        (jcJpH ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G).jp fH G) k
        ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G).hdrLen
        ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G).F
        ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G).csX
        ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G).msX
        ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G).A G bga rs acc →
      SchedVan U (jpS cfg sJ k).P
        (ioDefSchedJ (jpS cfg sJ k).P (nD c0) (shieldU1_draws_21 0 0 _ (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U jcsEv
            xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut
            msX h64 hL2 e2 k))
          (shieldU1_draws_22 0 0 _ (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U jcsEv
            xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut
            msX h64 hL2 e2 k))
          (aInS Lq cfg sJ U xJ RD k) (aOutS Lq cfg sJ U xJ RD k)
          (bInS Lq cfg sJ U xJ RD k (cut4 cfg.key cfg.domain hs hL 9
            (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G)
            (jr4 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G))
          (bOutS Lq cfg sJ U xJ RD k (cut4 cfg.key cfg.domain hs hL 9
            (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G)
            (jr4 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G)))
        (cutsOf cfg.key cfg.domain hs hL (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G)
        (rootsOf ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.run G).2) bga rs := by
  intro bga rs acc hT
  have hdr := SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k
  have hsl := bS_hsl Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k
  have hep : (jpS cfg sJ k).P.endpointLogN = 14 := by
    rw [SBPar.jpS_P]
    exact jPkR_epS lrV2 _ _ _ _ _ k
  have hkio : (jpS cfg sJ k).P.kind 21 = SlotKind.standalone ∧ (jpS cfg sJ k).P.kind 22 = SlotKind.standalone := by
    rw [SBPar.jpS_P]
    exact jPkR_kindIO lrV2 _ _ _ _ _ k
  have hT' := SBPo.jcAccTJ4_maskedG (laterChainR lrV2) U cfg.key cfg.domain hs hL k
    (ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4.jcAt4H (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k) fH G) (Rm k)
    (fun cu c4 jr rt => polyS U (jpS cfg sJ k).P (DS Lq cfg sJ xJ RD k cu c4 jr rt)
      (DefW16.progW16 (cfgU1 (jcLyJ k).cnA (jcLyJ k).cnM) cfg.P₀.ioIn cfg.P₀.ioOut)
      (ZK60.Exec.Block.Join.W16U1.Tab.pubsU1 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).Pb (jcLayJ k)
        (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).Bp (shieldShape (jcLyJ k)).nG))
    (fun _ _ _ _ => rfl) G bga rs acc hT
  have hsame : ∀ (cu : Cuts3 Lq) (c4 : List (QB Lq × Dig)) (jr : Option (List UInt8)) (rt : RootsO),
      ZK60.ProtocolClassify.SameAH (DS Lq cfg sJ xJ RD k cu [] none rt) (DS Lq cfg sJ xJ RD k cu c4 jr rt) :=
    fun cu c4 jr rt => FourCut.D4R.jcD4R_sameAH (jpS cfg sJ k).P (jpS_hlc cfg sJ k) RD (rES cfg.P₀.ioIn cfg.P₀.ioOut)
      QES (XE4Sk Lq cfg sJ xJ k [] none) (XE4Sk Lq cfg sJ xJ k c4 jr) cu rt
  exact SBPo.jcSchedVan_of_formG (laterChainR lrV2) U hU hbij cfg.key cfg.domain hs hL
    (ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4.jcAt4H (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k)
      fH G).jp k _ (Rm k) 512
    (fun cu rt => polyS U (jpS cfg sJ k).P (DS Lq cfg sJ xJ RD k cu (cut4 cfg.key cfg.domain hs hL 9
      (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G)
      (jr4 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G) rt)
      (DefW16.progW16 (cfgU1 (jcLyJ k).cnA (jcLyJ k).cnM) cfg.P₀.ioIn cfg.P₀.ioOut)
      (ZK60.Exec.Block.Join.W16U1.Tab.pubsU1 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).Pb (jcLayJ k)
        (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).Bp (shieldShape (jcLyJ k)).nG)) _ _
    (hlin k) (bS_hNs Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k)
    _ G bga rs acc hT'
    (bS_hdec Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 h0 (laterChainR lrV2) fH k G hT.1.1) _
    (formAt_ioJ U (jpS cfg sJ k).P hsl hdr (jpS_hlc cfg sJ k) hep hkio.1 hkio.2 (jcLyJ k).cnA (jcLyJ k).cnM
      cfg.P₀.ioIn cfg.P₀.ioOut _ _ _ _ _ _ _ _
      (fun b => ZK60.ProtocolClassify.aPl_congr_sameAH U _ (hsame _ _ _ _) _ _ b)
      (fun b => ZK60.ProtocolClassify.aPl_congr_sameAH U _ (hsame _ _ _ _) _ _ b)
      (fun _ => rfl) (fun _ => rfl) bga rs)

end AtS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBIa.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBIa.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBId
