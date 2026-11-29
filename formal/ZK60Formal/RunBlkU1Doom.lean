/-
D63 Item 6, Wave 2B (part 1 — `RunBlkU1Doom.lean`): **W16R2 Shieldstral `export_u1` block doom bundle
(`RdBlkU1B`, `rd_blk_doomBW`, `rd_hdblkU1B`, `rdBlkU1B_cast`, `rdBlkU1B_shield`), `ShieldU1RunAtD` projections,
concrete per-block squeeze lists (`blkR0_u1..blkLU_u1`, `blkLists_u1_rkSqOk`), and W16R2 boundary planes
(`bndPlanesW`, `epxBndEW`, `epxIOEW`, `bndPlanesW_view`, `bndPlanesW0_shdIncDataW16`, `bndPlanesW_head`,
`bndPlanesW0_head`, `bndPlanesW_tau`, `epxIOEW_hpl`, `epxIOEW_xC_tau`, `shdU1_hblkIO`, `csIOI_w16`, `csIOO_w16`).**

Companion file `RunBlkU1RkD.lean` builds the non-circular concrete `shdU1_RkD` and proves `shdU1_RkD_valid`.

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/
import ZK60Formal.RunW16Kinds
import ZK60Formal.RunBlkU1Spec
import ZK60Formal.RunStgShieldU1Alg
import ZK60Formal.RunStgShieldInXEp
import ZK60Formal.RunStgShieldOutRd
import ZK60Formal.RunStgShieldOutDoomC

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockShape BlockPublic)
open ZK60.Exec.Block (BlockParams Cm Cuts3 RootsO HdrX SlotRec SlotKind SlotS PubTabs Hist CmData
  defSqB defSqB_rbr lkSqB lkSqB_rbr defPos defOff tHistD AlgShape AlgData algSp algSp_dg algGood_of_gd
  w16r2DR w16r2DH w16r2RelKs SchedGd histOf W16Spec w16Rels_of_algGood hbr_w16_of_cover tupK W16Query
  rootsAt cuts3 cutO absAt hdrX card_K_gt dXof rowLog slotShape W16Pos defineS)
open ZK60.Exec.Block.Join.W16 (aPl piB)
open ZK60.Exec.Block.Join.R13H (LayR nD)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 c0 CtU1 CwU1 CgU1 CjU1 CdU1 CfU1 offU1 xtU1 encU1 encHtU1
  algShapeU1 dtU1 hspecU1 xcU1 pwcU1 precR_shieldU1)
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 helperU1_dg)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1 TU1 hN_u1 he_u1 hTtab_shieldU1)
open ZK60.Layout (W16Layout W16Pub W16Data W16Rels W16Lookups W16Widths)
open ZK60.RunShape (ClassifyRunPublicP RunBlock)
open ZK60.RunShape.Shield (ShieldLayer shieldCal shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (shieldExportU1 famsLogUpW16U1 famsOK_shieldU1 shieldU1_shapes_w16Widths)
open ZK60.ProtocolClassify.RunShapeP (InOkP OutOkP)
open ZK60.Out (OutCSat)

/-! ## 1. W16R2 squeeze-kind doom helpers, `rd_blk_doomBW`, `RdBlkU1B`, and `rd_hdblkU1B` -/

section DoomW16

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

section SqW

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **A squeeze run of part `i`'s define or LogUp lists with a false header state is a doomed entrant of `rtKoW`
at part `i` itself.** -/
theorem rd_some_sqW_at (i : ℕ) (hi : i < pf.parts.length) (lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (sx : SqX K Lq)
    (hsx : sx ∈ D.r0 i ∨ sx ∈ D.r1 i ∨ sx ∈ D.h0 i ∨ sx ∈ D.h1 i ∨ sx ∈ D.lu i)
    (ha : sx.a ≤ τ.length) (hn : ¬ sx.St lg (τ.take sx.a) []) :
    ∃ K' ∈ rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
      ∃ c ∈ K'.cs i lg, EntD K'.RC.W c τ := by
  have he := rd_entD_sq Lq U sx lg τ ha hn
  rcases hsx with h | h | h | h | h
  · refine ⟨rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, sqSub U sx lg, ?_, he⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))
    · show sqSub U sx lg ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r0 hD.r0).cs i lg
      rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
      exact List.mem_map_of_mem h
  · refine ⟨rtKR1W key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, sqSub U sx lg, ?_, he⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    · show sqSub U sx lg ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r1 hD.r1).cs i lg
      rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
      exact List.mem_map_of_mem h
  · refine ⟨rtKH0W key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, sqSub U sx lg, ?_, he⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · show sqSub U sx lg ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h0 hD.h0).cs i lg
      rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
      exact List.mem_map_of_mem h
  · refine ⟨rtKH1W key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, sqSub U sx lg, ?_, he⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · show sqSub U sx lg ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h1 hD.h1).cs i lg
      rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
      exact List.mem_map_of_mem h
  · refine ⟨rtKLUW key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, sqSub U sx lg, ?_, he⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)))))))
    · show sqSub U sx lg ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij D.eL (3 * D.eL) D.lu hD.lu).cs i lg
      rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
      exact List.mem_map_of_mem h

/-- Some-part (`RcSome`) wrapper of `rd_some_sqW_at`. -/
private theorem rd_some_sqW (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n) (lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (sx : SqX K Lq)
    (hsx : sx ∈ D.r0 i ∨ sx ∈ D.r1 i ∨ sx ∈ D.h0 i ∨ sx ∈ D.h1 i ∨ sx ∈ D.lu i)
    (ha : sx.a ≤ τ.length) (hn : ¬ sx.St lg (τ.take sx.a) []) :
    RcSome (rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD) n lg τ := by
  obtain ⟨K', hK', c, hc, he⟩ := rd_some_sqW_at key domain hs Lq hL pf rd hL64 hv U hbij D hD i hi lg τ sx hsx ha hn
  exact ⟨K', hK', i, hin, c, hc, he⟩

/-- **`defSqB` doom on `rtKoW` at part `i`** (W16R2 twin of `rd_defB_some`). -/
private theorem rd_defB_someW (i : ℕ) (hi : i < pf.parts.length) (lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) {P : BlockParams} {hdrLen : ℕ} {absOf : QB Lq → Option (List UInt8)}
    (Φ : Cuts3 Lq → RootsO → HdrX Lq → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K) (dg : ℕ → ℕ) (s : ℕ)
    (Gd : Cuts3 Lq → RootsO → HdrX Lq → ℕ → Hist → Prop)
    (hΦ : ∀ cu rt hx h, (∀ y, Φ cu rt hx s h y = 0) → Gd cu rt hx s h)
    (hmem : defSqB P hdrLen absOf Φ dg s ∈ D.r0 i ∨ defSqB P hdrLen absOf Φ dg s ∈ D.r1 i
      ∨ defSqB P hdrLen absOf Φ dg s ∈ D.h0 i ∨ defSqB P hdrLen absOf Φ dg s ∈ D.h1 i)
    (hlen : defPos P hdrLen s ≤ τ.length) (h : Hist) (rest : List (TItem × Dig))
    (hh : tHistD P hdrLen s (τ.take (defPos P hdrLen s)) = some (h, rest))
    (hg : ¬ Gd (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ) (hdrX absOf lg hdrLen τ) s h) :
    ∃ K' ∈ rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
      ∃ c ∈ K'.cs i lg, EntD K'.RC.W c τ := by
  have hr : rootsAt hdrLen (τ.take (defPos P hdrLen s)) = rootsAt hdrLen τ :=
    rd_rootsAt_take τ hdrLen _ (by unfold defPos; omega)
  have hhx : hdrX absOf lg hdrLen (τ.take (defPos P hdrLen s)) = hdrX absOf lg hdrLen τ :=
    rd_hdrX_take absOf lg τ hdrLen _ (by unfold defPos; omega)
  have hg' : ¬ Gd (cuts3 absOf lg (rootsAt hdrLen (τ.take (defPos P hdrLen s))))
      (rootsAt hdrLen (τ.take (defPos P hdrLen s))) (hdrX absOf lg hdrLen (τ.take (defPos P hdrLen s))) s h := by
    rw [hr, hhx]
    exact hg
  have hn : ¬ (defSqB P hdrLen absOf Φ dg s).St lg (τ.take (defPos P hdrLen s)) [] :=
    rd_defSqB_doom (dg := dg) Gd hΦ lg _ h rest hh hg'
  refine rd_some_sqW_at key domain hs Lq hL pf rd hL64 hv U hbij D hD i hi lg τ _ ?_ hlen hn
  rcases hmem with h' | h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h')))

/-- **`lkSqB` doom on `rtKoW` at part `i`** (W16R2 twin of `rd_luB_some`). -/
private theorem rd_luB_someW {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ] (i : ℕ) (hi : i < pf.parts.length)
    (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) (hdrLen : ℕ)
    (absOf : QB Lq → Option (List UInt8))
    (Alk : List (QB Lq × Dig) × Option (List UInt8) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K)
    (mlk : List (QB Lq × Dig) × Option (List UInt8) → κ → K)
    (hmem : lkSqB hdrLen absOf Alk T mlk ∈ D.lu i)
    (hlen : hdrLen + 4 ≤ τ.length)
    (hout : ∃ l, ∀ j, T j ≠ Alk (cutO absOf (absAt τ hdrLen) lg, absAt τ hdrLen) l) :
    ∃ K' ∈ rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
      ∃ c ∈ K'.cs i lg, EntD K'.RC.W c τ := by
  have hn : ¬ (lkSqB hdrLen absOf Alk T mlk).St lg (τ.take (lkSqB hdrLen absOf Alk T mlk).a) [] := by
    refine rd_lkSqB_doom hdrLen absOf Alk T mlk lg _ ?_
    show ∃ l, ∀ j, T j ≠ Alk (cutO absOf (absAt (τ.take (hdrLen + 4)) hdrLen) lg, absAt (τ.take (hdrLen + 4)) hdrLen) l
    rw [rd_absAt_take τ (hdrLen + 4) hdrLen (by omega)]
    exact hout
  exact rd_some_sqW_at key domain hs Lq hL pf rd hL64 hv U hbij D hD i hi lg τ _
    (Or.inr (Or.inr (Or.inr (Or.inr hmem)))) hlen hn

/-- **A cover from squeeze runs on `rtKoW`** (W16R2 twin of `rd_cover_of_sq`). -/
private theorem rd_cover_of_sqW (n : ℕ) (Acc Bad : OC (QB Lq) Dig α → (QB Lq → Dig) → Prop)
    (hsq : ∀ (A : OC (QB Lq) Dig α) (G : QB Lq → Dig), Acc A G → Bad A G →
      ∃ j, j < pf.parts.length ∧ j < n ∧ ∃ sx : SqX K Lq,
        (sx ∈ D.r0 j ∨ sx ∈ D.r1 j ∨ sx ∈ D.h0 j ∨ sx ∈ D.h1 j ∨ sx ∈ D.lu j)
        ∧ sx.a ≤ (rtTr key domain Lq pf rd G (A.run G)).length
        ∧ ¬ sx.St (A.runLog G).2 ((rtTr key domain Lq pf rd G (A.run G)).take sx.a) []) :
    ∀ (A : OC (QB Lq) Dig α) (G : QB Lq → Dig), Acc A G → Bad A G →
      ∃ K' ∈ rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        K'.Dm n (A.runLog G).2 (rtTr key domain Lq pf rd G (A.run G)) := by
  intro A G hacc hbad
  obtain ⟨j, hj, hjn, sx, hmem, ha, hst⟩ := hsq A G hacc hbad
  exact rd_some_sqW key domain hs Lq hL pf rd hL64 hv U hbij D hD n j hj hjn _ _ sx hmem ha hst

end SqW

section AlgW16

/-- **A failing `W16Rels` on the extracted planes is a false start claim of a relation layer**
(W16R2 twin of `rd_r13_notGd`, using `BlockAlgRels.w16Rels_of_algGood` and `algGood_of_gd`). -/
theorem rd_w16_notGd {Lq : ℕ} {S : BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
    [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
    (U : K) {P : BlockParams} (sh : AlgShape P) (dt : AlgData K Lq sh)
    (hcard : 78 < Fintype.card K) (Pb : BlockPublic S) (Lay : W16Layout S Ct Cw Cg Cj Cd Cf) (B : W16Pub S Pb Lay)
    (xtE : Cuts3 Lq → RootsO → W16Data Ct Cw Cg Cj Cd Cf)
    (enc : (k : ℕ) → (Fin (ZK60.Exec.Slot.W16R2.segLn (sh.dl k) .tau) → Bool) → W16Pos Ct Cw Cg Cj Cd Cf)
    (encHt : (Fin sh.nHt → Bool) → W16Pos Ct Cw Cg Cj Cd Cf) (hspec : W16Spec sh dt Pb Lay B xtE enc encHt)
    (hTok : Function.Surjective Lay.tok.emb) (hHd : Function.Surjective Lay.hd.emb) (cu : Cuts3 Lq) (rt : RootsO)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (hn : ¬ W16Rels S Pb Lay B (xtE cu rt)) :
    ∃ i, i < 4 ∧ ∃ s ∈ w16r2RelKs i,
      ¬ (algSp U sh dt hcard i cu rt s (histOf bga.1 bga.2.1 bga.2.2 (rs.take s))).Gd := by
  by_contra hc
  apply hn
  refine w16Rels_of_algGood sh dt Pb Lay B xtE enc encHt hspec hTok hHd cu rt bga
    (algGood_of_gd U sh dt hcard cu rt bga rs ?_)
  intro i hi s hs
  by_contra hgs
  exact hc ⟨i, hi, s, hs, hgs⟩

end AlgW16

section BlkDoomW

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **BLOCK `k`'S W16R2 DOOM ON THE RUN'S TRANSCRIPT AT PART `k + 1`** (`ValidW` / `rtKoW` twin of `rd_blk_doomB`,
calling `block_doom_w16`, `w16Rels_of_algGood`, and `hbr_w16_of_cover`). -/
theorem rd_blk_doomBW (k : ℕ) (hi : k + 1 < pf.parts.length) (lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (absOf : QB Lq → Option (List UInt8))
    {S : BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
    [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
    [DecidableEq Cf]
    (Pb : BlockPublic S) (Lay : W16Layout S Ct Cw Cg Cj Cd Cf) (B : W16Pub S Pb Lay)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : W16Widths S fams) (h24 : S.h24 = true)
    (P : BlockParams) (hdrLen : ℕ) (sh : AlgShape P) (dt : AlgData K Lq sh)
    (hcard : 78 < Fintype.card K) (xtE : Cuts3 Lq → RootsO → W16Data Ct Cw Cg Cj Cd Cf)
    (enc : (k : ℕ) → (Fin (ZK60.Exec.Slot.W16R2.segLn (sh.dl k) .tau) → Bool) → W16Pos Ct Cw Cg Cj Cd Cf)
    (encHt : (Fin sh.nHt → Bool) → W16Pos Ct Cw Cg Cj Cd Cf) (hspec : W16Spec sh dt Pb Lay B xtE enc encHt)
    (hTok : Function.Surjective Lay.tok.emb) (hHd : Function.Surjective Lay.hd.emb)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (hdefR : ∀ i, i < 4 → ∀ s ∈ w16r2RelKs i,
      RdDefAt D (k + 1) τ bga rs
        (defSqB P hdrLen absOf (fun cu rt _ s' h => (w16r2DR P (algSp U sh dt hcard) i).Φ cu rt s' h) (fun _ => 80) s)
        P hdrLen s)
    (DIO : DefSchedB K Lq P)
    (hIOΦ : ∀ cu rt hx s h, s ∈ DIO.ks → (∀ y, DIO.Φ cu rt hx s h y = 0) → DIO.Gd cu rt hx s h)
    (hdefIO : ∀ s ∈ DIO.ks, RdDefAt D (k + 1) τ bga rs (defSqB P hdrLen absOf DIO.Φ DIO.dg s) P hdrLen s)
    (Xin Xout : S.Pos → GF)
    (hIO : (∀ s ∈ DIO.ks, DIO.Gd (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ) (hdrX absOf lg hdrLen τ) s
        (histOf bga.1 bga.2.1 bga.2.2 (rs.take s))) →
      Xin = (fun p => (xtE (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ)).X (Lay.dPos p))
        ∧ Xout = (fun p => (xtE (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ)).X2 (Lay.dPos p)))
    {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ]
    (Alk : List (QB Lq × Dig) × Option (List UInt8) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K)
    (mlk : List (QB Lq × Dig) × Option (List UInt8) → κ → K)
    (hlu : lkSqB hdrLen absOf Alk T mlk ∈ D.lu (k + 1)) (hlen : hdrLen + 4 ≤ τ.length)
    (hTtab : ∀ j, ∃ t0, ZK60.Circuit.CodeTable fams Pb.exp Pb.act S.nG t0 ∧ T j = tupK t0)
    (hcov : ∀ q, W16Query Pb Lay B (xtE (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ)) q →
      ∃ l, Alk (cutO absOf (absAt τ hdrLen) lg, absAt τ hdrLen) l = tupK q) :
    ¬ BlockOn Pb Xin Xout →
      ∃ K' ∈ rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        ∃ c ∈ K'.cs (k + 1) lg, EntD K'.RC.W c τ := by
  intro hno
  by_cases hio : ∀ s ∈ DIO.ks, DIO.Gd (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ) (hdrX absOf lg hdrLen τ) s
      (histOf bga.1 bga.2.1 bga.2.2 (rs.take s))
  · obtain ⟨hin, hout⟩ := hIO hio
    refine block_doom_w16 Pb Lay B fams hF hW h24 (xtE (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ))
      Xin Xout hin hout (Op := True) (Cl := True) (fun h => absurd trivial h) (fun _ h => absurd trivial h) ?_ ?_ hno
    · intro _ _ hrel
      obtain ⟨j, hj, s, hs', hg⟩ := rd_w16_notGd U sh dt hcard Pb Lay B xtE enc encHt hspec hTok hHd
        (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ) bga rs hrel
      obtain ⟨hmem, hl, rest, hh⟩ := hdefR j hj s hs'
      exact rd_defB_someW key domain hs Lq hL pf rd hL64 hv U hbij D hD (k + 1) hi lg τ
        (fun cu rt _ s' h => (w16r2DR P (algSp U sh dt hcard) j).Φ cu rt s' h) (fun _ => 80) s
        (fun cu rt _ s' h => (w16r2DR P (algSp U sh dt hcard) j).Gd cu rt s' h)
        (fun cu' rt' _ h' hy => (algSp U sh dt hcard j cu' rt' s h').hΦ hy) hmem hl _ rest hh hg
    · intro _ _ _ hlk
      exact rd_luB_someW key domain hs Lq hL pf rd hL64 hv U hbij D hD (k + 1) hi lg τ hdrLen absOf Alk T mlk
        hlu hlen (hbr_w16_of_cover (Alk (cutO absOf (absAt τ hdrLen) lg, absAt τ hdrLen)) T hTtab hcov hlk)
  · obtain ⟨s, hs', hg⟩ : ∃ s ∈ DIO.ks, ¬ DIO.Gd (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ)
        (hdrX absOf lg hdrLen τ) s (histOf bga.1 bga.2.1 bga.2.2 (rs.take s)) := by
      by_contra hc
      exact hio (fun s hs' => by
        by_contra hg
        exact hc ⟨s, hs', hg⟩)
    obtain ⟨hmem, hl, rest, hh⟩ := hdefIO s hs'
    exact rd_defB_someW key domain hs Lq hL pf rd hL64 hv U hbij D hD (k + 1) hi lg τ DIO.Φ DIO.dg s DIO.Gd
      (fun cu' rt' hx' h' hy => hIOΦ cu' rt' hx' s h' hs' hy) hmem hl _ rest hh hg

end BlkDoomW

section HdblkU1B

/-- **Block `k`'s W16R2 objects and links at one outcome, over `defSqB`, `DefSchedB`, and `lkSqB`**
(W16R2 twin of `RdBlkR13B`). -/
structure RdBlkU1B {Lq : ℕ} (U : K) (D : RtKData K Lq) (k : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (absOf : QB Lq → Option (List UInt8)) (hcard : 78 < Fintype.card K) {S : BlockShape} (Pb : BlockPublic S)
    (Xin Xout : S.Pos → GF) : Type 1 where
  Ct : Type
  Cw : Type
  Cg : Type
  Cj : Type
  Cd : Type
  Cf : Type
  [fCt : Fintype Ct]
  [fCw : Fintype Cw]
  [fCg : Fintype Cg]
  [fCj : Fintype Cj]
  [fCd : Fintype Cd]
  [fCf : Fintype Cf]
  [dCt : DecidableEq Ct]
  [dCw : DecidableEq Cw]
  [dCg : DecidableEq Cg]
  [dCj : DecidableEq Cj]
  [dCd : DecidableEq Cd]
  [dCf : DecidableEq Cf]
  fams : List (ℕ × ℕ)
  hF : ZK60.Circuit.FamsOK fams
  hW : W16Widths S fams
  Lay : W16Layout S Ct Cw Cg Cj Cd Cf
  B : W16Pub S Pb Lay
  h24 : S.h24 = true
  P : BlockParams
  hdrLen : ℕ
  sh : AlgShape P
  dt : AlgData K Lq sh
  xtE : Cuts3 Lq → RootsO → W16Data Ct Cw Cg Cj Cd Cf
  enc : (j : ℕ) → (Fin (ZK60.Exec.Slot.W16R2.segLn (sh.dl j) .tau) → Bool) → W16Pos Ct Cw Cg Cj Cd Cf
  encHt : (Fin sh.nHt → Bool) → W16Pos Ct Cw Cg Cj Cd Cf
  hspec : W16Spec sh dt Pb Lay B xtE enc encHt
  hTok : Function.Surjective Lay.tok.emb
  hHd : Function.Surjective Lay.hd.emb
  bga : Fp2 × Fp2 × Fp2
  rs : List SlotRec
  hdefR : ∀ i, i < 4 → ∀ s ∈ w16r2RelKs i,
    RdDefAt D (k + 1) τ bga rs
      (defSqB P hdrLen absOf (fun cu rt _ s' h => (w16r2DR P (algSp U sh dt hcard) i).Φ cu rt s' h) (fun _ => 80) s)
      P hdrLen s
  DIO : DefSchedB K Lq P
  hIOΦ : ∀ cu rt hx s h, s ∈ DIO.ks → (∀ y, DIO.Φ cu rt hx s h y = 0) → DIO.Gd cu rt hx s h
  hdefIO : ∀ s ∈ DIO.ks, RdDefAt D (k + 1) τ bga rs (defSqB P hdrLen absOf DIO.Φ DIO.dg s) P hdrLen s
  hIO : (∀ s ∈ DIO.ks, DIO.Gd (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ) (hdrX absOf lg hdrLen τ) s
      (histOf bga.1 bga.2.1 bga.2.2 (rs.take s))) →
    Xin = (fun p => (xtE (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ)).X (Lay.dPos p))
      ∧ Xout = (fun p => (xtE (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ)).X2 (Lay.dPos p))
  ι : Type
  π : Type
  κ : Type
  [fι : Fintype ι]
  [fπ : Fintype π]
  [fκ : Fintype κ]
  Alk : List (QB Lq × Dig) × Option (List UInt8) → ι ⊕ (π ⊕ π) → Tup K
  T : κ → Tup K
  mlk : List (QB Lq × Dig) × Option (List UInt8) → κ → K
  hlu : lkSqB hdrLen absOf Alk T mlk ∈ D.lu (k + 1)
  hlen : hdrLen + 4 ≤ τ.length
  hTtab : ∀ j, ∃ t0, ZK60.Circuit.CodeTable fams Pb.exp Pb.act S.nG t0 ∧ T j = tupK t0
  hcov : ∀ q, W16Query Pb Lay B (xtE (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ)) q →
    ∃ l, Alk (cutO absOf (absAt τ hdrLen) lg, absAt τ hdrLen) l = tupK q

attribute [local instance] RdBlkU1B.fCt RdBlkU1B.fCw RdBlkU1B.fCg RdBlkU1B.fCj RdBlkU1B.fCd RdBlkU1B.fCf
  RdBlkU1B.dCt RdBlkU1B.dCw RdBlkU1B.dCg RdBlkU1B.dCj RdBlkU1B.dCd RdBlkU1B.dCf RdBlkU1B.fι RdBlkU1B.fπ
  RdBlkU1B.fκ

/-- **Transport `RdBlkU1B` across equal `BlockShape`s and `HEq` public / boundary data.** -/
def rdBlkU1B_cast {Lq : ℕ}
    (U : K) (D : RtKData K Lq) (k : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (absOf : QB Lq → Option (List UInt8)) (hcard : 78 < Fintype.card K)
    {S1 S2 : BlockShape} (hS : S1 = S2)
    {Pb1 : BlockPublic S1} {Pb2 : BlockPublic S2} (hPb : HEq Pb1 Pb2)
    {Xin1 Xout1 : S1.Pos → GF} {Xin2 Xout2 : S2.Pos → GF}
    (hXin : HEq Xin1 Xin2) (hXout : HEq Xout1 Xout2)
    (bd : RdBlkU1B U D k lg τ absOf hcard Pb1 Xin1 Xout1) :
    RdBlkU1B U D k lg τ absOf hcard Pb2 Xin2 Xout2 := by
  subst hS
  cases hPb
  cases hXin
  cases hXout
  exact bd

/-- **Block `k`'s W16R2 doom from its `RdBlkU1B` bundle at part `k + 1`.** -/
theorem rd_blk_doomBW_of (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
    (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
    (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (k : ℕ) (hi : k + 1 < pf.parts.length) (lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (absOf : QB Lq → Option (List UInt8)) (hcard : 78 < Fintype.card K) {S : BlockShape}
    (Pb : BlockPublic S) (Xin Xout : S.Pos → GF) (bd : RdBlkU1B U D k lg τ absOf hcard Pb Xin Xout) :
    ¬ BlockOn Pb Xin Xout →
      ∃ K' ∈ rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        ∃ c ∈ K'.cs (k + 1) lg, EntD K'.RC.W c τ :=
  rd_blk_doomBW key domain hs Lq hL pf rd hL64 hv U hbij D hD k hi lg τ absOf Pb bd.Lay bd.B bd.fams bd.hF bd.hW
    bd.h24 bd.P bd.hdrLen bd.sh bd.dt hcard bd.xtE bd.enc bd.encHt bd.hspec bd.hTok bd.hHd bd.bga bd.rs bd.hdefR bd.DIO
    bd.hIOΦ bd.hdefIO Xin Xout bd.hIO bd.Alk bd.T bd.mlk bd.hlu bd.hlen bd.hTtab bd.hcov

/-- **`hdblk` for W16R2 `export_u1` at part `k + 1`** (`ValidW` / `rtKoW` twin of `rd_hdblkB`). -/
theorem rd_hdblkU1B (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
    (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
    (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    {S : BlockShape} (Rp : ClassifyRunPublicP S) (hnp : pf.parts.length = Rp.blks.length + 2)
    (absOf : QB Lq → Option (List UInt8)) (hcard : 78 < Fintype.card K)
    (Acc : OC (QB Lq) Dig α → (QB Lq → Dig) → Prop) (pl : OC (QB Lq) Dig α → (QB Lq → Dig) → ℕ → S.Pos → GF)
    (hlink : ∀ (A : OC (QB Lq) Dig α) (G : QB Lq → Dig) (k : ℕ) (hk : k < Rp.blks.length), Acc A G →
      Nonempty (RdBlkU1B U D k (A.runLog G).2 (rtTr key domain Lq pf rd G (A.run G)) absOf hcard Rp.blks[k].pub
        (pl A G k) (pl A G (k + 1)))) :
    ∀ (A : OC (QB Lq) Dig α) (G : QB Lq → Dig) (k : ℕ) (hk : k < Rp.blks.length), Acc A G →
      ¬ BlockOn Rp.blks[k].pub (pl A G k) (pl A G (k + 1)) →
      ∃ K' ∈ rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        ∃ c ∈ K'.cs (k + 1) (A.runLog G).2, EntD K'.RC.W c (rtTr key domain Lq pf rd G (A.run G)) := by
  intro A G k hk hacc hno
  obtain ⟨bd⟩ := hlink A G k hk hacc
  exact rd_blk_doomBW_of key domain hs Lq hL pf rd hL64 hv U hbij D hD k (by omega)
    _ _ absOf hcard _ _ _ bd hno

/-- Some-part (`∃ i < Rp.blks.length + 2`) form of `rd_hdblkU1B`. -/
theorem rd_hdblkU1B_some (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
    (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
    (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    {S : BlockShape} (Rp : ClassifyRunPublicP S) (hnp : pf.parts.length = Rp.blks.length + 2)
    (absOf : QB Lq → Option (List UInt8)) (hcard : 78 < Fintype.card K)
    (Acc : OC (QB Lq) Dig α → (QB Lq → Dig) → Prop) (pl : OC (QB Lq) Dig α → (QB Lq → Dig) → ℕ → S.Pos → GF)
    (hlink : ∀ (A : OC (QB Lq) Dig α) (G : QB Lq → Dig) (k : ℕ) (hk : k < Rp.blks.length), Acc A G →
      Nonempty (RdBlkU1B U D k (A.runLog G).2 (rtTr key domain Lq pf rd G (A.run G)) absOf hcard Rp.blks[k].pub
        (pl A G k) (pl A G (k + 1)))) :
    ∀ (A : OC (QB Lq) Dig α) (G : QB Lq → Dig) (k : ℕ) (hk : k < Rp.blks.length), Acc A G →
      ¬ BlockOn Rp.blks[k].pub (pl A G k) (pl A G (k + 1)) →
      ∃ K' ∈ rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD, ∃ i, i < Rp.blks.length + 2
        ∧ ∃ c ∈ K'.cs i (A.runLog G).2, EntD K'.RC.W c (rtTr key domain Lq pf rd G (A.run G)) := by
  intro A G k hk hacc hno
  obtain ⟨K', hK', c, hc, he⟩ := rd_hdblkU1B key domain hs Lq hL pf rd hL64 hv U hbij D hD Rp hnp absOf hcard Acc pl
    hlink A G k hk hacc hno
  exact ⟨K', hK', k + 1, by omega, c, hc, he⟩

/-- **Concrete `RdBlkU1B` instance at any W16U1 Shieldstral layer `Ly ∈ shieldExportU1`**
(mirroring `RunBlkShieldInst.rdBlkR13B_shield`). -/
noncomputable def rdBlkU1B_shield {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (Ly : ShieldLayer) (hLy : Ly ∈ shieldExportU1)
    (U : K) (D : RtKData K Lq) (k : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (absOf : QB Lq → Option (List UInt8)) (hcard : 78 < Fintype.card K)
    (P : BlockParams) (tag : MTag) (rowsOf : Cm → ℕ) (hP : IsShieldW16 P tag rowsOf)
    (hlc : P.logCols = 14) (hdrLen : ℕ)
    (rE QE : Cm → ℕ) (XE : Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay) (hLay : LayR (c := c0) Lay)
    (bIn bOut : HdrX Lq → (Fin (nD c0) → Bool) → K)
    (Xin Xout : (shieldShape Ly).Pos → GF)
    (hXin : ∀ p, Xin p = piB K (bIn (hdrX absOf lg hdrLen τ) (Fin.append (Lay.dPos p).1 (Lay.dPos p).2)))
    (hXout : ∀ p, Xout p = piB K (bOut (hdrX absOf lg hdrLen τ) (Fin.append (Lay.dPos p).1 (Lay.dPos p).2)))
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (hdefR : ∀ i, i < 4 → ∀ s ∈ w16r2RelKs i,
      RdDefAt D (k + 1) τ bga rs
        (defSqB P hdrLen absOf
          (fun cu rt _ s' h =>
            (w16r2DR P (algSp U (algShapeU1 P hP.hdr)
              (dtU1 Pb Lay B P hP.hdr
                (fun cu' rt' => xtU1 U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt'))
                (xcU1 U P (fun cu' rt' => dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt') Pb Lay B)
                (pwcU1 U P (fun cu' rt' => dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt') Pb Lay B))
              hcard) i).Φ cu rt s' h)
          (fun _ => 80) s)
        P hdrLen s)
    (hdefIO : ∀ s ∈ [21, 22],
      RdDefAt D (k + 1) τ bga rs
        (defSqB P hdrLen absOf
          (ioDefSchedB P (nD c0)
            (shieldU1_draws_21 0 0 P hP.hdr) (shieldU1_draws_22 0 0 P hP.hdr)
            (fun cu' rt' b => aPl U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt')
              (offU1 8) (nD c0) b)
            (fun cu' rt' b => aPl U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt')
              (offU1 26) (nD c0) b)
            bIn bOut).Φ
          (fun _ => 1) s)
        P hdrLen s)
    (hlu : lkSqB hdrLen absOf
      (AlkU1B U P Pb Lay B (dofAU1B tag hL20 P hlc rE QE XE))
      (TU1 (K := K) Pb (shieldShape Ly).nG)
      (mlkU1B U P (dofAU1B tag hL20 P hlc rE QE XE)) ∈ D.lu (k + 1))
    (hlen : hdrLen + 4 ≤ τ.length) :
    RdBlkU1B U D k lg τ absOf hcard Pb Xin Xout where
  Ct := CtU1
  Cw := CwU1
  Cg := CgU1
  Cj := CjU1
  Cd := CdU1
  Cf := CfU1
  fams := famsLogUpW16U1
  hF := famsOK_shieldU1
  hW := shieldU1_shapes_w16Widths Ly hLy
  Lay := Lay
  B := B
  h24 := rfl
  P := P
  hdrLen := hdrLen
  sh := algShapeU1 P hP.hdr
  dt := dtU1 Pb Lay B P hP.hdr
    (fun cu' rt' => xtU1 U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt'))
    (xcU1 U P (fun cu' rt' => dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt') Pb Lay B)
    (pwcU1 U P (fun cu' rt' => dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt') Pb Lay B)
  xtE := fun cu' rt' => xtU1 U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt')
  enc := encU1
  encHt := encHtU1
  hspec := hspecU1 Pb Lay B P hP.hdr
    (fun cu' rt' => xtU1 U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt'))
    (xcU1 U P (fun cu' rt' => dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt') Pb Lay B)
    (pwcU1 U P (fun cu' rt' => dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt') Pb Lay B)
  hTok := hLay.tok
  hHd := hLay.hd
  bga := bga
  rs := rs
  hdefR := hdefR
  DIO := ioDefSchedB P (nD c0)
    (shieldU1_draws_21 0 0 P hP.hdr) (shieldU1_draws_22 0 0 P hP.hdr)
    (fun cu' rt' b => aPl U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt') (offU1 8) (nD c0) b)
    (fun cu' rt' b => aPl U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt') (offU1 26) (nD c0) b)
    bIn bOut
  hIOΦ := ioDefSchedB_hIOΦ P (nD c0)
    (shieldU1_draws_21 0 0 P hP.hdr) (shieldU1_draws_22 0 0 P hP.hdr)
    (fun cu' rt' b => aPl U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt') (offU1 8) (nD c0) b)
    (fun cu' rt' b => aPl U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt') (offU1 26) (nD c0) b)
    bIn bOut
  hdefIO := hdefIO
  hIO := fun hgd =>
    ioDefSchedB_u1_hIO U P
      (fun cu' rt' => dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu' rt')
      (shieldU1_draws_21 0 0 P hP.hdr) (shieldU1_draws_22 0 0 P hP.hdr)
      bIn bOut Lay
      (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ) (hdrX absOf lg hdrLen τ)
      (histOf bga.1 bga.2.1 bga.2.2 (rs.take 21)) (histOf bga.1 bga.2.1 bga.2.2 (rs.take 22))
      Xin Xout hXin hXout
      (hgd 21 (by simp [ioDefSchedB])) (hgd 22 (by simp [ioDefSchedB]))
  ι := SgIxU1
  π := PrIxU1
  κ := TbIxU1
  Alk := AlkU1B U P Pb Lay B (dofAU1B tag hL20 P hlc rE QE XE)
  T := TU1 (K := K) Pb (shieldShape Ly).nG
  mlk := mlkU1B U P (dofAU1B tag hL20 P hlc rE QE XE)
  hlu := hlu
  hlen := hlen
  hTtab := hTtab_shieldU1 Ly hLy Pb
  hcov := fun q hq =>
    hcov_shieldU1B Ly hLy U tag hL20 P hlc rE QE XE Pb Lay B
      (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ) q hq

/-- **Runtime transcript-reading bundle for block `k` of a W16U1 Shieldstral classifier run** (`shieldS0` carrier). -/
structure ShieldU1BlkRunData {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (Pk : ℕ → BlockParams)
    (U : K) (D : RtKData K Lq) (k : ℕ) (hk : k < Rp.blks.length)
    (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (absOf : QB Lq → Option (List UInt8))
    (Xin Xout : shieldS0.Pos → GF) : Prop where
  exists_layer :
    ∃ (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (tag : MTag) (rowsOf : Cm → ℕ)
      (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
      (B : W16Pub (shieldShape Ly) Pb Lay)
      (hP : IsShieldW16 (Pk k) tag rowsOf)
      (hlc : (Pk k).logCols = 14)
      (hdrLen : ℕ) (rE QE : Cm → ℕ)
      (XE : Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog (Pk k) cm + QE cm) → K)
      (bIn bOut : HdrX Lq → (Fin (nD c0) → Bool) → K)
      (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec),
      Ly ∈ shieldExportU1
        ∧ Rp.blks[k].cal = shieldCal Ly
        ∧ HEq Pb Rp.blks[k].pub
        ∧ LayR (c := c0) Lay
        ∧ (∀ p, Xin p = piB K (bIn (hdrX absOf lg hdrLen τ) (Fin.append (Lay.dPos p).1 (Lay.dPos p).2)))
        ∧ (∀ p, Xout p = piB K (bOut (hdrX absOf lg hdrLen τ) (Fin.append (Lay.dPos p).1 (Lay.dPos p).2)))
        ∧ (∀ i, i < 4 → ∀ s ∈ w16r2RelKs i,
            RdDefAt D (k + 1) τ bga rs
              (defSqB (Pk k) hdrLen absOf
                (fun cu rt _ s' h =>
                  (w16r2DR (Pk k) (algSp U (algShapeU1 (Pk k) hP.hdr)
                    (dtU1 Pb Lay B (Pk k) hP.hdr
                      (fun cu' rt' => xtU1 U (Pk k) (dXof tag hL20 (Pk k) hlc 15 280 8052 2504 2606 rE QE XE cu' rt'))
                      (xcU1 U (Pk k) (fun cu' rt' => dXof tag hL20 (Pk k) hlc 15 280 8052 2504 2606 rE QE XE cu' rt') Pb Lay B)
                      (pwcU1 U (Pk k) (fun cu' rt' => dXof tag hL20 (Pk k) hlc 15 280 8052 2504 2606 rE QE XE cu' rt') Pb Lay B))
                    (card_K_gt K)) i).Φ cu rt s' h)
                (fun _ => 80) s)
              (Pk k) hdrLen s)
        ∧ (∀ s ∈ [21, 22],
            RdDefAt D (k + 1) τ bga rs
              (defSqB (Pk k) hdrLen absOf
                (ioDefSchedB (Pk k) (nD c0)
                  (shieldU1_draws_21 0 0 (Pk k) hP.hdr) (shieldU1_draws_22 0 0 (Pk k) hP.hdr)
                  (fun cu' rt' b => aPl U (Pk k) (dXof tag hL20 (Pk k) hlc 15 280 8052 2504 2606 rE QE XE cu' rt')
                    (offU1 8) (nD c0) b)
                  (fun cu' rt' b => aPl U (Pk k) (dXof tag hL20 (Pk k) hlc 15 280 8052 2504 2606 rE QE XE cu' rt')
                    (offU1 26) (nD c0) b)
                  bIn bOut).Φ
                (fun _ => 1) s)
              (Pk k) hdrLen s)
        ∧ lkSqB hdrLen absOf
            (AlkU1B U (Pk k) Pb Lay B (dofAU1B tag hL20 (Pk k) hlc rE QE XE))
            (TU1 (K := K) Pb (shieldShape Ly).nG)
            (mlkU1B U (Pk k) (dofAU1B tag hL20 (Pk k) hlc rE QE XE)) ∈ D.lu (k + 1)
        ∧ hdrLen + 4 ≤ τ.length

/-- **`ShieldU1BlkRunData` produces `Nonempty (RdBlkU1B ... Rp.blks[k].pub Xin Xout)`.** -/
theorem nonempty_rdBlkU1B_of_shieldU1BlkRunData {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (Pk : ℕ → BlockParams)
    (U : K) (D : RtKData K Lq) (k : ℕ) (hk : k < Rp.blks.length)
    (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (absOf : QB Lq → Option (List UInt8))
    (Xin Xout : shieldS0.Pos → GF)
    (hsd : ShieldU1BlkRunData hL20 Rp Pk U D k hk lg τ absOf Xin Xout) :
    Nonempty (RdBlkU1B U D k lg τ absOf (card_K_gt K) Rp.blks[k].pub Xin Xout) := by
  obtain ⟨Ly, Pb, tag, rowsOf, Lay, B, hP, hlc, hdrLen, rE, QE, XE, bIn, bOut, bga, rs,
    hLy, hcal, hPb, hLay, hXin, hXout, hdefR, hdefIO, hlu, hlen⟩ := hsd.exists_layer
  have hS : shieldShape Ly = Rp.blks[k].cal.over shieldS0 := by
    unfold shieldShape
    rw [hcal]
  exact ⟨rdBlkU1B_cast U D k lg τ absOf (card_K_gt K) hS hPb HEq.rfl HEq.rfl
    (rdBlkU1B_shield hL20 Ly hLy U D k lg τ absOf (card_K_gt K) (Pk k) tag rowsOf hP hlc hdrLen rE QE XE
      Pb Lay B hLay bIn bOut Xin Xout hXin hXout bga rs hdefR hdefIO hlu hlen)⟩

end HdblkU1B

end DoomW16

/-! ## 2. `ShieldU1RunAtD` projections and direct program/public-table synthesis -/

section ShieldU1Proj

variable {tag : MTag} {dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool)}
  {S0 : BlockShape} {Pk : ℕ → BlockParams} {blks : List (RunBlock S0)} {Lb : ℕ}

noncomputable def shieldU1LyD (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) : ShieldLayer :=
  Classical.choose (h k hk)

noncomputable def shieldU1BlkD (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) : RunBlock S0 :=
  Classical.choose (Classical.choose_spec (h k hk))

noncomputable def shieldU1PbD (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) :
    BlockPublic (shieldShape (shieldU1LyD h k hk)) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (h k hk)))

theorem shieldU1RunAtD_spec (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) :
    shieldExportU1[k]? = some (shieldU1LyD h k hk)
      ∧ blks[k]? = some (shieldU1BlkD h k hk)
      ∧ (shieldU1BlkD h k hk).cal = shieldCal (shieldU1LyD h k hk)
      ∧ HEq (shieldU1PbD h k hk) (shieldU1BlkD h k hk).pub
      ∧ ShieldU1BlkAtD tag dPos0 (Pk k) (shieldU1LyD h k hk) (shieldU1PbD h k hk) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h k hk)))

theorem shieldU1LyD_mem (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) :
    shieldU1LyD h k hk ∈ shieldExportU1 :=
  List.mem_of_getElem? (shieldU1RunAtD_spec h k hk).1

noncomputable def shieldU1RowsOfD (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) : Cm → ℕ :=
  Classical.choose (shieldU1RunAtD_spec h k hk).2.2.2.2

noncomputable def shieldU1LayD (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) :
    W16Layout (shieldShape (shieldU1LyD h k hk)) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1 :=
  Classical.choose (Classical.choose_spec (shieldU1RunAtD_spec h k hk).2.2.2.2)

noncomputable def shieldU1BD (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) :
    W16Pub (shieldShape (shieldU1LyD h k hk)) (shieldU1PbD h k hk) (shieldU1LayD h k hk) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (shieldU1RunAtD_spec h k hk).2.2.2.2))

noncomputable def shieldU1IoInD (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (shieldU1RunAtD_spec h k hk).2.2.2.2)))

noncomputable def shieldU1IoOutD (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (shieldU1RunAtD_spec h k hk).2.2.2.2))))

theorem shieldU1BlkAtD_spec (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) (hk : k < Lb) :
    IsShieldW16 (Pk k) tag (shieldU1RowsOfD h k hk)
      ∧ (Pk k).define = defineS
          (Exec.Block.DefW16.progW16 (cfgU1 (shieldU1LyD h k hk).cnA (shieldU1LyD h k hk).cnM)
            (shieldU1IoInD h k hk) (shieldU1IoOutD h k hk))
          (Exec.Block.Join.W16U1.Tab.pubsU1 (shieldU1PbD h k hk) (shieldU1LayD h k hk)
            (shieldU1BD h k hk) (shieldShape (shieldU1LyD h k hk)).nG)
      ∧ (Pk k).logCols = 14 ∧ (Pk k).endpointLogN = 14
      ∧ (Pk k).kind 3 = SlotKind.standalone ∧ (Pk k).kind 19 = SlotKind.standalone ∧ (Pk k).kind 20 = SlotKind.standalone
      ∧ (Pk k).kind 21 = SlotKind.standalone ∧ (Pk k).kind 22 = SlotKind.standalone
      ∧ (Pk k).logupSumClaim = Exec.Block.DefW16.logupSumW16 (cfgU1 (shieldU1LyD h k hk).cnA (shieldU1LyD h k hk).cnM)
      ∧ LayR (c := c0) (shieldU1LayD h k hk)
      ∧ (shieldU1LayD h k hk).dPos = dPos0 :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (shieldU1RunAtD_spec h k hk).2.2.2.2))))

theorem ShieldU1RunAtD.logCols (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) :
    ∀ k, k < Lb → (Pk k).logCols = 14 :=
  fun k hk => (shieldU1BlkAtD_spec h k hk).2.2.1

theorem ShieldU1RunAtD.ep14 (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) :
    ∀ k, k < Lb → (Pk k).endpointLogN = 14 :=
  fun k hk => (shieldU1BlkAtD_spec h k hk).2.2.2.1

/-- Direct W16U1 slot program for block `k < Lb`, reusing `shieldU1LyD`/`shieldU1IoInD`/`shieldU1IoOutD` with no
second choice. -/
noncomputable def shieldU1RunProg (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) : List SlotS :=
  if hk : k < Lb then
    Exec.Block.DefW16.progW16 (cfgU1 (shieldU1LyD h k hk).cnA (shieldU1LyD h k hk).cnM)
      (shieldU1IoInD h k hk) (shieldU1IoOutD h k hk)
  else []

/-- Direct W16U1 public tables for block `k < Lb`, reusing `shieldU1PbD`/`shieldU1LayD`/`shieldU1BD`. -/
noncomputable def shieldU1RunPubs (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) (k : ℕ) : PubTabs :=
  if hk : k < Lb then
    Exec.Block.Join.W16U1.Tab.pubsU1 (shieldU1PbD h k hk) (shieldU1LayD h k hk)
      (shieldU1BD h k hk) (shieldShape (shieldU1LyD h k hk)).nG
  else fun _ _ _ _ => []

theorem shieldU1Run_hdef (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) :
    ∀ k, k < Lb → (Pk k).define = defineS (shieldU1RunProg h k) (shieldU1RunPubs h k) := by
  intro k hk
  simp only [shieldU1RunProg, shieldU1RunPubs, dite_eq_left hk]
  exact (shieldU1BlkAtD_spec h k hk).2.1

theorem shieldU1Run_hprog (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) :
    ∀ k, k < Lb → Exec.Block.progOKb (rowLog (Pk k)) (shieldU1RunProg h k) (Pk k).geom.slots = true := by
  intro k hk
  obtain ⟨hP, -, hlc, hep, -⟩ := shieldU1BlkAtD_spec h k hk
  simp only [shieldU1RunProg, dite_eq_left hk]
  exact Exec.Block.DefW16.progW16_shieldU1_okP (Pk k) hP.hsl (by omega) (by omega) _ _ _ _

theorem shieldU1Run_hN (h : ShieldU1RunAtD tag dPos0 Pk blks Lb) :
    ∀ k, k < Lb → ∀ j, j < (Pk k).geom.slots.length →
      0 < (slotShape (Pk k) j).1 + (slotShape (Pk k) j).2.1
        ∧ ((slotShape (Pk k) j).1 + (slotShape (Pk k) j).2.1) * (slotShape (Pk k) j).2.2 + 2 ≤ 512 := by
  intro k hk j hj
  have hsl := (shieldU1BlkAtD_spec h k hk).1.hsl
  have hlen : (Pk k).geom.slots.length = 23 := by rw [hsl]; rfl
  rw [hlen] at hj
  have hf := Exec.Block.r13_shield_mask_facts j hj
  simp only [slotShape, hsl]
  exact hf.2

end ShieldU1Proj

/-! ## 3. Concrete W16U1 per-block squeeze lists (`blkR0_u1..blkLU_u1`) and `RkSqOk` certificates -/

section BlkSqueezeListsU1

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {Lq : ℕ}

noncomputable def blkDof_u1 (tag : MTag) (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (hlc : P.logCols = 14) :
    Cuts3 Lq → RootsO → CmData K P :=
  fun cu rt => dXof tag hL20 P hlc 15 280 8052 2504 2606 rE0 QE0 XE0 cu rt

noncomputable def blkAlgDt_u1 (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay) :
    AlgData K Lq (algShapeU1 P hdr) :=
  dtU1 Pb Lay B P hdr
    (fun cu' rt' => xtU1 U P (blkDof_u1 tag hL20 P hlc cu' rt'))
    (xcU1 U P (blkDof_u1 tag hL20 P hlc) Pb Lay B)
    (pwcU1 U P (blkDof_u1 tag hL20 P hlc) Pb Lay B)

noncomputable def blkRelSq_u1 (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay)
    (hdrLen : ℕ) (absOf : QB Lq → Option (List UInt8)) (i s : ℕ) : SqX K Lq :=
  defSqB P hdrLen absOf
    (fun cu rt _ s' h =>
      (w16r2DR P (algSp U (algShapeU1 P hdr) (blkAlgDt_u1 U tag hL20 Ly P hdr hlc Pb Lay B) (card_K_gt K)) i).Φ
        cu rt s' h)
    (fun _ => 80) s

noncomputable def blkHelpSq_u1 (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay)
    (hdrLen : ℕ) (absOf : QB Lq → Option (List UInt8)) (s : ℕ) : SqX K Lq :=
  defSqB P hdrLen absOf
    (fun cu rt _ s' h =>
      (w16r2DH P (spHU1 U (card_K_gt K) P hdr (algShapeU1 P hdr)
        (blkAlgDt_u1 U tag hL20 Ly P hdr hlc Pb Lay B)
        (blkDof_u1 tag hL20 P hlc) Pb (shieldShape Ly).nG) 0).Φ cu rt s' h)
    (fun _ => 80) s

noncomputable def blkIoSq_u1 (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws) (hlc : P.logCols = 14)
    (oI oO : RtOpen K Lq) (pi po hdrLen : ℕ) (absOf : QB Lq → Option (List UInt8)) (s : ℕ) : SqX K Lq :=
  defSqB P hdrLen absOf
    (ioDefSchedB P (nD c0)
      (shieldU1_draws_21 0 0 P hdr) (shieldU1_draws_22 0 0 P hdr)
      (fun cu' rt' b => aPl U P (blkDof_u1 tag hL20 P hlc cu' rt') (offU1 8) (nD c0) b)
      (fun cu' rt' b => aPl U P (blkDof_u1 tag hL20 P hlc cu' rt') (offU1 26) (nD c0) b)
      (bndPl U tag Lq h64 oI pi (nD c0))
      (bndPl U tag Lq h64 oO po (nD c0))).Φ
    (fun _ => 1) s

/-- **Concrete W16U1 `r0` list for block `k + 1`**: `w16r2RelKs 0` (`[2, 3, 14..20]`) followed by `[21, 22]`
(`ioDefSchedB`). -/
noncomputable def blkR0_u1 (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay)
    (oI oO : RtOpen K Lq) (pi po hdrLen : ℕ) (absOf : QB Lq → Option (List UInt8)) : List (SqX K Lq) :=
  (w16r2RelKs 0).map (blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf 0)
    ++ [21, 22].map (blkIoSq_u1 U tag h64 hL20 P hdr hlc oI oO pi po hdrLen absOf)

/-- **Concrete W16U1 `r1` list for block `k + 1`**: `w16r2RelKs 1` (`[0, 1, 4..13]`). -/
noncomputable def blkR1_u1 (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay)
    (hdrLen : ℕ) (absOf : QB Lq → Option (List UInt8)) : List (SqX K Lq) :=
  (w16r2RelKs 1).map (blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf 1)

/-- **Concrete W16U1 `h0` list for block `k + 1`**: `w16r2RelKs 2` (`[5, 11]`) and `w16r2RelKs 3` (`[5]`), ordered by
window `[5 (layer 2), 5 (layer 3), 11 (layer 2)]`. -/
noncomputable def blkH0_u1 (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay)
    (hdrLen : ℕ) (absOf : QB Lq → Option (List UInt8)) : List (SqX K Lq) :=
  [blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf 2 5,
    blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf 3 5,
    blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf 2 11]

/-- **Concrete W16U1 `h1` list for block `k + 1`**: `w16r2DH` (`w16r2RelKs 0` on `spHU1`). -/
noncomputable def blkH1_u1 (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay)
    (hdrLen : ℕ) (absOf : QB Lq → Option (List UInt8)) : List (SqX K Lq) :=
  (w16r2RelKs 0).map (blkHelpSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf)

/-- **Concrete W16U1 `lu` list for block `k + 1`**: `[lkSqB hdrLen absOf AlkU1B TU1 mlkU1B]`. -/
noncomputable def blkLU_u1 (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay)
    (hdrLen : ℕ) (absOf : QB Lq → Option (List UInt8)) : List (SqX K Lq) :=
  [lkSqB hdrLen absOf
    (AlkU1B U P Pb Lay B (dofAU1B tag hL20 P hlc rE0 QE0 XE0))
    (TU1 (K := K) Pb (shieldShape Ly).nG)
    (mlkU1B U P (dofAU1B tag hL20 P hlc rE0 QE0 XE0))]

omit [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] in
theorem shieldDraws_u1_le_451 : ∀ s, s < 23 → Exec.Block.W16R2.shieldDraws s ≤ 451 := by decide

theorem blkRelSq_u1_valid (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws)
    (hsl : P.geom.slots = Exec.Block.W16R2.shieldSlots) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay)
    (lo hi hdrLen : ℕ) (hlo : lo + 5 = hdrLen) (hhi : hdrLen + 10 + shapeLen P 0 P.geom.slots ≤ hi)
    (absOf : QB Lq → Option (List UInt8)) (i : ℕ) (hi4 : i < 4) (s : ℕ) (hs : s ∈ w16r2RelKs i) :
    SqCut absOf (blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf i s)
      ∧ (blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf i s).Rbr
      ∧ (blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf i s).e ≤ 80
      ∧ (blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf i s).n
          * (blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf i s).e ≤ 80 * 451
      ∧ lo ≤ (blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf i s).a
      ∧ (blkRelSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf i s).a ≤ hi := by
  have hs23 : s < 23 := (Exec.Block.w16r2RelKs_facts i hi4).2 s hs
  have hslen : P.geom.slots.length = 23 := by rw [hsl]; rfl
  have hoff := defOff_le_shapeLen P s (by omega)
  refine ⟨defSqB_cut P hdrLen absOf _ _ s, defSqB_rbr P hdrLen absOf _ _ s (fun cu rt _ h => ?_),
    le_rfl, ?_, ?_, ?_⟩
  · show IndDegLE 80 ((algSp U _ _ (card_K_gt K) i cu rt s h).Φ)
    exact IndDegLE.mono (algSp U _ _ (card_K_gt K) i cu rt s h).hdeg (algSp_dg U _ _ (card_K_gt K) i hi4 cu rt s h hs)
  · show P.draws s * 80 ≤ 80 * 451
    have hd : P.draws s ≤ 451 := by rw [hdr]; exact shieldDraws_u1_le_451 s hs23
    omega
  · show lo ≤ hdrLen + 10 + defOff P 0 s
    omega
  · show hdrLen + 10 + defOff P 0 s ≤ hi
    omega

theorem blkIoSq_u1_valid (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws)
    (hsl : P.geom.slots = Exec.Block.W16R2.shieldSlots) (hlc : P.logCols = 14)
    (oI oO : RtOpen K Lq) (pi po lo hi hdrLen : ℕ) (hlo : lo + 5 = hdrLen)
    (hhi : hdrLen + 10 + shapeLen P 0 P.geom.slots ≤ hi)
    (absOf : QB Lq → Option (List UInt8)) (s : ℕ) (hs : s ∈ [21, 22]) :
    SqCut absOf (blkIoSq_u1 U tag h64 hL20 P hdr hlc oI oO pi po hdrLen absOf s)
      ∧ (blkIoSq_u1 U tag h64 hL20 P hdr hlc oI oO pi po hdrLen absOf s).Rbr
      ∧ (blkIoSq_u1 U tag h64 hL20 P hdr hlc oI oO pi po hdrLen absOf s).e ≤ 80
      ∧ (blkIoSq_u1 U tag h64 hL20 P hdr hlc oI oO pi po hdrLen absOf s).n
          * (blkIoSq_u1 U tag h64 hL20 P hdr hlc oI oO pi po hdrLen absOf s).e ≤ 80 * 451
      ∧ lo ≤ (blkIoSq_u1 U tag h64 hL20 P hdr hlc oI oO pi po hdrLen absOf s).a
      ∧ (blkIoSq_u1 U tag h64 hL20 P hdr hlc oI oO pi po hdrLen absOf s).a ≤ hi := by
  have hs23 : s < 23 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega
  have hslen : P.geom.slots.length = 23 := by rw [hsl]; rfl
  have hoff := defOff_le_shapeLen P s (by omega)
  refine ⟨defSqB_cut P hdrLen absOf _ _ s,
    defSqB_rbr P hdrLen absOf _ _ s (fun cu rt hx h => ioDefSchedB_indDeg P _ _ _ _ _ _ _ cu rt hx s h),
    show 1 ≤ 80 by norm_num, ?_, by show lo ≤ hdrLen + 10 + defOff P 0 s; omega,
    by show hdrLen + 10 + defOff P 0 s ≤ hi; omega⟩
  show P.draws s * 1 ≤ 80 * 451
  have hd : P.draws s ≤ 451 := by rw [hdr]; exact shieldDraws_u1_le_451 s hs23
  omega

theorem blkHelpSq_u1_valid (U : K) (tag : MTag) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws)
    (hsl : P.geom.slots = Exec.Block.W16R2.shieldSlots) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay)
    (lo hi hdrLen : ℕ) (hlo : lo + 5 = hdrLen) (hhi : hdrLen + 10 + shapeLen P 0 P.geom.slots ≤ hi)
    (absOf : QB Lq → Option (List UInt8)) (s : ℕ) (hs : s ∈ w16r2RelKs 0) :
    SqCut absOf (blkHelpSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf s)
      ∧ (blkHelpSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf s).Rbr
      ∧ (blkHelpSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf s).e ≤ 80
      ∧ (blkHelpSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf s).n
          * (blkHelpSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf s).e ≤ 80 * 451
      ∧ lo ≤ (blkHelpSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf s).a
      ∧ (blkHelpSq_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf s).a ≤ hi := by
  have hs23 : s < 23 := (Exec.Block.w16r2RelKs_facts 0 (by norm_num)).2 s hs
  have hslen : P.geom.slots.length = 23 := by rw [hsl]; rfl
  have hoff := defOff_le_shapeLen P s (by omega)
  refine ⟨defSqB_cut P hdrLen absOf _ _ s, defSqB_rbr P hdrLen absOf _ _ s (fun cu rt _ h => ?_),
    le_rfl, ?_, by show lo ≤ hdrLen + 10 + defOff P 0 s; omega,
    by show hdrLen + 10 + defOff P 0 s ≤ hi; omega⟩
  · show IndDegLE 80 ((spHU1 U (card_K_gt K) P hdr (algShapeU1 P hdr)
      (blkAlgDt_u1 U tag hL20 Ly P hdr hlc Pb Lay B)
      (blkDof_u1 tag hL20 P hlc) Pb (shieldShape Ly).nG cu rt s h).Φ)
    exact IndDegLE.mono (spHU1 U (card_K_gt K) P hdr (algShapeU1 P hdr) _ _ Pb _ cu rt s h).hdeg
      (helperU1_dg U (card_K_gt K) P hdr (algShapeU1 P hdr) _ _ Pb _ cu rt s h hs)
  · show P.draws s * 80 ≤ 80 * 451
    have hd : P.draws s ≤ 451 := by rw [hdr]; exact shieldDraws_u1_le_451 s hs23
    omega

/-- **Full six-conjunct `RkSqOk` certificates for all five W16U1 block squeeze lists (`r0`, `r1`, `h0`, `h1`, `lu`)
at `eL = 2^26`** (`hN_u1` and `he_u1 : 35,422,208 ≤ 2^26`). -/
theorem blkLists_u1_rkSqOk (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq) (Ly : ShieldLayer)
    (P : BlockParams) (hdr : P.draws = Exec.Block.W16R2.shieldDraws)
    (hsl : P.geom.slots = Exec.Block.W16R2.shieldSlots) (hlc : P.logCols = 14)
    (Pb : BlockPublic (shieldShape Ly))
    (Lay : W16Layout (shieldShape Ly) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (B : W16Pub (shieldShape Ly) Pb Lay)
    (oI oO : RtOpen K Lq) (pi po lo hi hdrLen : ℕ) (hlo : lo + 5 = hdrLen)
    (hhi : hdrLen + 10 + shapeLen P 0 P.geom.slots ≤ hi)
    (absOf : QB Lq → Option (List UInt8)) :
    RkSqOk absOf lo hi 80 (80 * 451) (blkR0_u1 U tag h64 hL20 Ly P hdr hlc Pb Lay B oI oO pi po hdrLen absOf)
      ∧ RkSqOk absOf lo hi 80 (80 * 451) (blkR1_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf)
      ∧ RkSqOk absOf lo hi 80 (80 * 451) (blkH0_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf)
      ∧ RkSqOk absOf lo hi 80 (80 * 451) (blkH1_u1 U tag hL20 Ly P hdr hlc Pb Lay B hdrLen absOf)
      ∧ RkSqOk absOf lo hi (2 ^ 26) (3 * 2 ^ 26) (blkLU_u1 U tag hL20 Ly P hlc Pb Lay B hdrLen absOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun sx hsx => ?_, ?_⟩
    · rcases List.mem_append.mp hsx with h0 | hio
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h0
        exact blkRelSq_u1_valid U tag hL20 Ly P hdr hsl hlc Pb Lay B lo hi hdrLen hlo hhi absOf 0 (by norm_num) s hs
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hio
        exact blkIoSq_u1_valid U tag h64 hL20 P hdr hsl hlc oI oO pi po lo hi hdrLen hlo hhi absOf s hs
    · unfold blkR0_u1
      rw [List.pairwise_append]
      refine ⟨pairwise_map_defPos P hdrLen (w16r2RelKs 0) _ (fun _ => rfl) (by decide),
        pairwise_map_defPos P hdrLen [21, 22] _ (fun _ => rfl) (by decide), fun a ha b hb => ?_⟩
      obtain ⟨s1, hs1, rfl⟩ := List.mem_map.mp ha
      obtain ⟨s2, hs2, rfl⟩ := List.mem_map.mp hb
      have h1 : s1 ≤ 20 := by
        simp only [w16r2RelKs, List.mem_cons, List.not_mem_nil, or_false] at hs1
        omega
      have h2 : 21 ≤ s2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
        omega
      exact defPos_mono P hdrLen (by omega)
  · refine ⟨fun sx hsx => ?_,
      pairwise_map_defPos P hdrLen (w16r2RelKs 1) _ (fun _ => rfl) (by decide)⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsx
    exact blkRelSq_u1_valid U tag hL20 Ly P hdr hsl hlc Pb Lay B lo hi hdrLen hlo hhi absOf 1 (by norm_num) s hs
  · refine ⟨fun sx hsx => ?_, ?_⟩
    · simp only [blkH0_u1, List.mem_cons, List.not_mem_nil, or_false] at hsx
      rcases hsx with rfl | rfl | rfl
      · exact blkRelSq_u1_valid U tag hL20 Ly P hdr hsl hlc Pb Lay B lo hi hdrLen hlo hhi absOf 2 (by norm_num) 5 (by decide)
      · exact blkRelSq_u1_valid U tag hL20 Ly P hdr hsl hlc Pb Lay B lo hi hdrLen hlo hhi absOf 3 (by norm_num) 5 (by decide)
      · exact blkRelSq_u1_valid U tag hL20 Ly P hdr hsl hlc Pb Lay B lo hi hdrLen hlo hhi absOf 2 (by norm_num) 11 (by decide)
    · unfold blkH0_u1
      have h5_11 : defPos P hdrLen 5 ≤ defPos P hdrLen 11 := defPos_mono P hdrLen (by omega)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨?_, ?_, fun _ h => False.elim h, List.Pairwise.nil⟩
      · rintro _ (rfl | rfl)
        · exact le_rfl
        · exact h5_11
      · rintro _ rfl
        exact h5_11
  · refine ⟨fun sx hsx => ?_,
      pairwise_map_defPos P hdrLen (w16r2RelKs 0) _ (fun _ => rfl) (by decide)⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsx
    exact blkHelpSq_u1_valid U tag hL20 Ly P hdr hsl hlc Pb Lay B lo hi hdrLen hlo hhi absOf s hs
  · refine ⟨fun sx hsx => ?_, List.pairwise_singleton _ _⟩
    simp only [blkLU_u1, List.mem_singleton] at hsx
    subst hsx
    have he := he_u1 (K := K) (TU1 (K := K) Pb (shieldShape Ly).nG)
    refine ⟨lkSqB_cut hdrLen absOf _ _ _, lkSqB_rbr hdrLen absOf _ _ _ (hN_u1 (K := K)),
      he, Nat.mul_le_mul_left 3 he, ?_, ?_⟩
    · show lo ≤ hdrLen + 4
      omega
    · show hdrLen + 4 ≤ hi
      omega

end BlkSqueezeListsU1

/-! ## 4. W16R2 boundary planes (`bndPlanesW`, `epxBndEW`, `epxIOEW`), plane identities, and `shdU1_hblkIO` -/

section BoundaryW16

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}

/-- **Oracle-free extracted boundary planes `0 .. Lb` (W16R2)** (`abbrev` of `bndPlanes`, which delegates directly
to `D.opX (j + 1)`'s geometry — `(h=15, lc=14, Q=280, e=8052)` at W16R2 — preserving `rfl` compatibility with all
`bndPlanes`/`epxBndE`/`epxIOE` lemmas). -/
noncomputable abbrev bndPlanesW (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
    (D : RtKData K Lq) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (lg : List (QB Lq × Dig)) (o : α) (j : ℕ) (p : shieldS0.Pos) : GF :=
  bndPlanes U tag Lq h64 key domain hs hL pf rd D dPos0 lg o j p

/-- **Run extractor wrapper setting `.planes := bndPlanesW ...`** (`abbrev` of `epxBndE`). -/
noncomputable abbrev epxBndEW {Hdr Salt : Type}
    (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf)
    (rd : ClsStmt Hdr × ClsReceipt → List Op × List RtData)
    (D : RtKData K Lq) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (E0 : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt) :
    List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt :=
  epxBndE U tag Lq h64 key domain hs hL pf rd D dPos0 E0

theorem epxE_epxBndEW_planes {Hdr Salt : Type}
    (C : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt) (mk : C.SaltMk)
    (pos : shieldS0.Tok → Fin C.dR × Fin C.n)
    (ops : List (QB Lq × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf)
    (rd : ClsStmt Hdr × ClsReceipt → List Op × List RtData)
    (D : RtKData K Lq) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (E0 : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt)
    (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) :
    (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0 E0) lg s rc).planes
      = bndPlanesW U tag Lq h64 key domain hs hL pf rd D dPos0 lg (s, rc) :=
  rfl

/-- **Run extractor wrapper pinning `tokW` (decoded `E_in` at `ogEp.e = 768`) and `xC` (boundary plane `Lb` at
`(row, ·)`) by construction** (`abbrev` of `epxIOE`). -/
noncomputable abbrev epxIOEW {Hdr Salt : Type}
    (C : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt)
    (pos : shieldS0.Tok → Fin C.dR × Fin C.n)
    (ops : List (QB Lq × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf)
    (rd : ClsStmt Hdr × ClsReceipt → List Op × List RtData)
    (D : RtKData K Lq) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool)) (Lb : ℕ) (row : shieldS0.Tok)
    (E0 : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt) :
    List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt :=
  epxIOE C pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0

section EpxIOEWLemmas

variable {Hdr Salt : Type}
  (C : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt) (mk : C.SaltMk)
  (pos : shieldS0.Tok → Fin C.dR × Fin C.n)
  (ops : List (QB Lq × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
  (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ Lq) (pf : RtProf)
  (rd : ClsStmt Hdr × ClsReceipt → List Op × List RtData)
  (D : RtKData K Lq) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool)) (Lb : ℕ) (row : shieldS0.Tok)
  (E0 : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt)

theorem epxIOEW_inOkP (R : ClassifyRunPublicP shieldS0) (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) :
    InOkP R (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0)) lg s rc)
      ↔ InSat R.inp (fun t => (C.decodeIn (ops lg s) 768).1 (C.place (pos t).1) (pos t).2)
          (bndPlanesW U tag Lq h64 key domain hs hL pf rd D dPos0 lg (s, rc) 0) :=
  epxIO_inOkP C mk pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0 R lg s rc

theorem epxIOEW_outOkP (R : ClassifyRunPublicP shieldS0) (hLb : R.blks.length = Lb) (hrow : R.row = row) (b : ℕ)
    (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) :
    OutOkP R b (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0)) lg s rc)
      ↔ b ≤ 1 ∧ OutCSat R.out
          (fun i => bndPlanesW U tag Lq h64 key domain hs hL pf rd D dPos0 lg (s, rc) Lb (row, i)) b :=
  epxIO_outOkP C mk pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0 R hLb hrow b lg s rc

theorem epxIOEW_tokW (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) :
    (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0)) lg s rc).tokW
      = fun t => (C.decodeIn (ops lg s) 768).1 (C.place (pos t).1) (pos t).2 :=
  rfl

theorem epxIOEW_planes (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) :
    (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0)) lg s rc).planes
      = bndPlanesW U tag Lq h64 key domain hs hL pf rd D dPos0 lg (s, rc) :=
  rfl

theorem epxIOEW_xC (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) :
    (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0)) lg s rc).xC
      = fun i => bndPlanesW U tag Lq h64 key domain hs hL pf rd D dPos0 lg (s, rc) Lb (row, i) :=
  rfl

theorem epxIOEW_epW_tokW (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) (t : shieldS0.Tok) :
    (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0)) lg s rc).epW t
      = (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0)) lg s rc).tokW t :=
  rfl

theorem epxIOEW_xC_planes (R : ClassifyRunPublicP shieldS0) (hLb : R.blks.length = Lb) (hrow : R.row = row)
    (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) (i : Fin shieldS0.d) :
    (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0)) lg s rc).xC i
      = (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D dPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0)) lg s rc).planes R.blks.length
          (R.row, i) :=
  epxIO_xC_planes C mk pos ops U tag h64 key domain hs hL pf rd D dPos0 Lb row E0 R hLb hrow lg s rc i

end EpxIOEWLemmas

/-- **THE W16R2 PLANE IDENTITY**: the extracted boundary plane `j` is `piB` of the W16R2 plane reader on the stage
view's `bxUxVW16` at position `off j + 2`, when the closing opening `D.opX (j + 1)` has W16R2's code geometry
`(h=15, lc=14, Q=280, e=8052)` with `R` rows and the view's header shows the run's root at `off j + 2`. -/
theorem bndPlanesW_view (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
    (D : RtKData K Lq) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (lg : List (QB Lq × Dig)) (o : α) (j : ℕ) (p : shieldS0.Pos) (R : ℕ)
    (hg : (D.opX (j + 1)).h = 15 ∧ (D.opX (j + 1)).lc = 14 ∧ (D.opX (j + 1)).Q = 280
      ∧ (D.opX (j + 1)).e = 8052 ∧ (D.opX (j + 1)).rows = R)
    (hdr : List (TItem × Dig))
    (habs : absAt (rtTr key domain Lq pf rd (fun _ => zeroDig) o) (pf.off j + 2)
      = absAt hdr (pf.off j + 2)) :
    bndPlanesW U tag Lq h64 key domain hs hL pf rd D dPos0 lg o j p
      = piB K (Exec.Block.Join.planeZ U 14 R 280
          (bxUxVW16 tag Lq h64 R (pf.off j + 2) (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg hdr))
          ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩ (Fin.append (dPos0 p).1 (dPos0 p).2)) := by
  unfold bndPlanesW bndPlanes bndPl
  rw [hdrX_at_lt _ lg _ _ (pf.off j + 2) (by omega), habs]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  generalize D.opX (j + 1) = o' at h1 h2 h3 h4 h5 ⊢
  cases o'
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

/-- **Plane `0` is `shd_ΛIW16`'s `B_in` reading** at `dPos0 := shieldDPos0` (rows `38`, position `off 0 + 2`). -/
theorem bndPlanesW0_shdIncDataW16 (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
    (D : RtKData K Lq) (lg : List (QB Lq × Dig)) (o : α)
    (hg : (D.opX 1).h = 15 ∧ (D.opX 1).lc = 14 ∧ (D.opX 1).Q = 280 ∧ (D.opX 1).e = 8052 ∧ (D.opX 1).rows = 38)
    (hdr : List (TItem × Dig))
    (habs : absAt (rtTr key domain Lq pf rd (fun _ => zeroDig) o) (pf.off 0 + 2)
      = absAt hdr (pf.off 0 + 2))
    (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ)
    (t : shieldS0.Tok) (i : shieldS0.Wid) :
    bndPlanesW U tag Lq h64 key domain hs hL pf rd D shieldDPos0 lg o 0 (t, i)
      = (shdIncDataW16 U tag h64 P I Epad (pf.off 0 + 2) iA
          (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg hdr)).X t (msbBits 12 i.val) := by
  rw [bndPlanesW_view U tag h64 key domain hs hL pf rd D shieldDPos0 lg o 0 (t, i) 38 hg hdr habs,
    shdIncDataW16_X]
  rfl

/-- **The W16R2 plane identity at the head view of a stage reading on the run's transcript.** -/
theorem bndPlanesW_head (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
    (D : RtKData K Lq) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (lg : List (QB Lq × Dig)) (o : α) (j : ℕ) (p : shieldS0.Pos) (R : ℕ)
    (hg : (D.opX (j + 1)).h = 15 ∧ (D.opX (j + 1)).lc = 14 ∧ (D.opX (j + 1)).Q = 280
      ∧ (D.opX (j + 1)).e = 8052 ∧ (D.opX (j + 1)).rows = R)
    (G : QB Lq → Dig) (Pof : List Fp2 → BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hdr : List Op) (core : Exec.Block.Core) (ch : List Fp2) (rs : List SlotRec)
    (hrd : StgRd key domain Lq Pof m hdrLen bgaOf G (rtTr key domain Lq pf rd G o) hdr core ch rs)
    (hj : pf.off j + 2 < hdrLen + 4) :
    bndPlanesW U tag Lq h64 key domain hs hL pf rd D dPos0 lg o j p
      = piB K (Exec.Block.Join.planeZ U 14 R 280
          (bxUxVW16 tag Lq h64 R (pf.off j + 2) (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
            (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Exec.Block.rootOpsA (Pof ch) core))))
          ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩ (Fin.append (dPos0 p).1 (dPos0 p).2)) :=
  bndPlanesW_view U tag h64 key domain hs hL pf rd D dPos0 lg o j p R hg _
    (rd_head_absAt_rtTr key domain pf rd o G _ Pof m hdrLen bgaOf hdr core ch rs hrd _ hj)

/-- **Plane `0` at the head view of a stage reading on the run's transcript is `shd_ΛIW16`'s `B_in` reading there.** -/
theorem bndPlanesW0_head (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
    (D : RtKData K Lq) (lg : List (QB Lq × Dig)) (o : α)
    (hg : (D.opX 1).h = 15 ∧ (D.opX 1).lc = 14 ∧ (D.opX 1).Q = 280 ∧ (D.opX 1).e = 8052 ∧ (D.opX 1).rows = 38)
    (G : QB Lq → Dig) (Pof : List Fp2 → BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hdr : List Op) (core : Exec.Block.Core) (ch : List Fp2) (rs : List SlotRec)
    (hrd : StgRd key domain Lq Pof m hdrLen bgaOf G (rtTr key domain Lq pf rd G o) hdr core ch rs)
    (hj : pf.off 0 + 2 < hdrLen + 4)
    (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ)
    (t : shieldS0.Tok) (i : shieldS0.Wid) :
    bndPlanesW U tag Lq h64 key domain hs hL pf rd D shieldDPos0 lg o 0 (t, i)
      = (shdIncDataW16 U tag h64 P I Epad (pf.off 0 + 2) iA
          (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
            (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Exec.Block.rootOpsA (Pof ch) core)))).X t
          (msbBits 12 i.val) :=
  bndPlanesW0_shdIncDataW16 U tag h64 key domain hs hL pf rd D lg o hg _
    (rd_head_absAt_rtTr key domain pf rd o G _ Pof m hdrLen bgaOf hdr core ch rs hrd _ hj) P I Epad iA t i

/-- **The W16R2 plane identity at `τ`'s view**: the extracted boundary plane `j` is `piB` of `bxUxVW16`'s W16R2
plane reader at the run's transcript view, at a stage reading whose head lies past `off j + 2`. -/
theorem bndPlanesW_tau (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
    (D : RtKData K Lq) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (lg : List (QB Lq × Dig)) (o : α) (j : ℕ) (p : shieldS0.Pos) (R : ℕ)
    (hg : (D.opX (j + 1)).h = 15 ∧ (D.opX (j + 1)).lc = 14 ∧ (D.opX (j + 1)).Q = 280
      ∧ (D.opX (j + 1)).e = 8052 ∧ (D.opX (j + 1)).rows = R)
    (G : QB Lq → Dig) (Pof : List Fp2 → BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hdr : List Op) (core : Exec.Block.Core) (ch : List Fp2) (rs : List SlotRec)
    (hrd : StgRd key domain Lq Pof m hdrLen bgaOf G (rtTr key domain Lq pf rd G o) hdr core ch rs)
    (hj : pf.off j + 2 < hdrLen + 4) :
    bndPlanesW U tag Lq h64 key domain hs hL pf rd D dPos0 lg o j p
      = piB K (Exec.Block.Join.planeZ U 14 R 280
          (bxUxVW16 tag Lq h64 R (pf.off j + 2) (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
            (rtTr key domain Lq pf rd G o)))
          ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩ (Fin.append (dPos0 p).1 (dPos0 p).2)) := by
  rw [bndPlanesW_head U tag h64 key domain hs hL pf rd D dPos0 lg o j p R hg G Pof m hdrLen bgaOf hdr core ch rs hrd hj]
  obtain ⟨h1, -⟩ := stg_rd_head key domain Pof m hdrLen bgaOf G _ hdr core ch rs hrd
  rw [← h1, vw_take (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg (hdrLen + 4) (hdrLen + 4) le_rfl _
    (vwLoc_bxUxVW16 tag Lq h64 R (pf.off j + 2) (hdrLen + 4) hj) _]

/-- **`hpl` at the wrapped W16R2 extractor**: plane `0` at a position is `shdIncDataW16`'s `B_in` plane at a reading's
head view. -/
theorem epxIOEW_hpl {Hdr Salt : Type} (C : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt) (mk : C.SaltMk)
    (pos : shieldS0.Tok → Fin C.dR × Fin C.n)
    (ops : List (QB Lq × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf)
    (rd : ClsStmt Hdr × ClsReceipt → List Op × List RtData)
    (D : RtKData K Lq) (Lb : ℕ) (prow : shieldS0.Tok)
    (E0 : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt)
    (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) (o : ClsStmt Hdr × ClsReceipt) (ho : (s, rc) = o)
    (hg : (D.opX 1).h = 15 ∧ (D.opX 1).lc = 14 ∧ (D.opX 1).Q = 280 ∧ (D.opX 1).e = 8052 ∧ (D.opX 1).rows = 38)
    (G : QB Lq → Dig) (Pof : List Fp2 → BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hdr : List Op) (core : Exec.Block.Core) (ch : List Fp2) (rs : List SlotRec)
    (hrd : StgRd key domain Lq Pof m hdrLen bgaOf G (rtTr key domain Lq pf rd G o) hdr core ch rs)
    (hj : pf.off 0 + 2 < hdrLen + 4)
    (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ) (p : shieldS0.Pos) :
    ((epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D shieldDPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D shieldDPos0 Lb prow E0)) lg s rc).planes 0) p
      = (shdIncDataW16 U tag h64 P I Epad (pf.off 0 + 2) iA
          (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
            (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Exec.Block.rootOpsA (Pof ch) core)))).X p.1
          (msbBits 12 p.2.val) := by
  subst ho
  rw [epxIOEW_planes]
  exact bndPlanesW0_head U tag h64 key domain hs hL pf rd D lg (s, rc) hg G Pof m hdrLen bgaOf hdr core ch rs hrd hj
    P I Epad iA p.1 p.2

/-- **The W16R2 tie to `xC`**: the wrapped extractor's `xC` is `B_out`'s verdict row read by `bxUxVW16` at the run's
transcript view (matching `(shdOutcDataW16 ...).bout (msbBits 12 i.val)` by `rfl`). -/
theorem epxIOEW_xC_tau {Hdr Salt : Type} (C : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt) (mk : C.SaltMk)
    (pos : shieldS0.Tok → Fin C.dR × Fin C.n)
    (ops : List (QB Lq × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf)
    (rd : ClsStmt Hdr × ClsReceipt → List Op × List RtData)
    (D : RtKData K Lq) (Lb : ℕ) (prow : shieldS0.Tok)
    (E0 : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt)
    (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) (R : ℕ)
    (hg : (D.opX (Lb + 1)).h = 15 ∧ (D.opX (Lb + 1)).lc = 14 ∧ (D.opX (Lb + 1)).Q = 280
      ∧ (D.opX (Lb + 1)).e = 8052 ∧ (D.opX (Lb + 1)).rows = R)
    (G : QB Lq → Dig) (Pof : List Fp2 → BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hdr : List Op) (core : Exec.Block.Core) (ch : List Fp2) (rs : List SlotRec)
    (hrd : StgRd key domain Lq Pof m hdrLen bgaOf G (rtTr key domain Lq pf rd G (s, rc)) hdr core ch rs)
    (hj : pf.off Lb + 2 < hdrLen + 4) :
    (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D shieldDPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D shieldDPos0 Lb prow E0)) lg s rc).xC
      = fun i => piB K (Exec.Block.Join.planeZ U 14 R 280
          (bxUxVW16 tag Lq h64 R (pf.off Lb + 2) (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
            (rtTr key domain Lq pf rd G (s, rc))))
          ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩ (Fin.append (msbBits 7 prow.val) (msbBits 12 i.val))) := by
  rw [epxIOEW_xC]
  funext i
  exact bndPlanesW_tau U tag h64 key domain hs hL pf rd D shieldDPos0 lg (s, rc) Lb (prow, i) R hg G Pof m hdrLen bgaOf
    hdr core ch rs hrd hj

/-- **`epxIOEW_xC_tau` directly in `shdOutcDataW16.bout` form.** -/
theorem epxIOEW_xC_shdOutcDataW16 {Hdr Salt : Type} (C : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt)
    (mk : C.SaltMk) (pos : shieldS0.Tok → Fin C.dR × Fin C.n)
    (ops : List (QB Lq × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (pf : RtProf)
    (rd : ClsStmt Hdr × ClsReceipt → List Op × List RtData)
    (D : RtKData K Lq) (Lb : ℕ) (prow : shieldS0.Tok)
    (E0 : List (QB Lq × Dig) → ClsStmt Hdr → ClsReceipt → RunExt shieldS0 Salt)
    (lg : List (QB Lq × Dig)) (s : ClsStmt Hdr) (rc : ClsReceipt) (R : ℕ)
    (hg : (D.opX (Lb + 1)).h = 15 ∧ (D.opX (Lb + 1)).lc = 14 ∧ (D.opX (Lb + 1)).Q = 280
      ∧ (D.opX (Lb + 1)).e = 8052 ∧ (D.opX (Lb + 1)).rows = R)
    (G : QB Lq → Dig) (Pof : List Fp2 → BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hdr : List Op) (core : Exec.Block.Core) (ch : List Fp2) (rs : List SlotRec)
    (hrd : StgRd key domain Lq Pof m hdrLen bgaOf G (rtTr key domain Lq pf rd G (s, rc)) hdr core ch rs)
    (hj : pf.off Lb + 2 < hdrLen + 4) (O : OutcPub) (iA : ℕ) :
    (epxE C mk pos ops (epxBndEW U tag Lq h64 key domain hs hL pf rd D shieldDPos0
        (epxIOEW C pos ops U tag h64 key domain hs hL pf rd D shieldDPos0 Lb prow E0)) lg s rc).xC
      = fun i => (shdOutcDataW16 U tag h64 O iA R (pf.off Lb + 2) prow.val
          (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
            (rtTr key domain Lq pf rd G (s, rc)))).bout (msbBits 12 i.val) :=
  epxIOEW_xC_tau C mk pos ops U tag h64 key domain hs hL pf rd D Lb prow E0 lg s rc R hg G Pof m hdrLen bgaOf
    hdr core ch rs hrd hj

/-- **Block-boundary IO tie for `ShieldU1RunAtD`** (W16U1 twin of `ShieldBlkIO_D`). -/
def ShieldU1BlkIO_D (h64 : 64 ≤ Lq) (U : K) (tag : MTag)
    (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool)) (Lb : ℕ)
    {Pk : ℕ → BlockParams} {blks : List (RunBlock shieldS0)}
    (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb) (D : RtKData K Lq) (pf : RtProf)
    (k : ℕ) (hk : k < Lb) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (absOf : QB Lq → Option (List UInt8)) (Xin Xout : shieldS0.Pos → GF) : Prop :=
  (∀ p, Xin p = piB K (bndPl U tag Lq h64 (D.opX (k + 1)) (pf.off k + 2) (nD c0)
    (hdrX absOf lg (pf.off (k + 1) + 5) τ)
    (Fin.append ((shieldU1LayD hPkD k hk).dPos p).1 ((shieldU1LayD hPkD k hk).dPos p).2)))
  ∧ (∀ p, Xout p = piB K (bndPl U tag Lq h64 (D.opX (k + 1 + 1)) (pf.off (k + 1) + 2) (nD c0)
    (hdrX absOf lg (pf.off (k + 1) + 5) τ)
    (Fin.append ((shieldU1LayD hPkD k hk).dPos p).1 ((shieldU1LayD hPkD k hk).dPos p).2)))

/-- **`ShieldU1BlkIO_D` holds by construction on `bndPlanesW` (`epxBndEW`)** for every `D`, every block `k < Lb`,
and every oracle `G` (W16U1 twin of `shd_hblkIO`). -/
theorem shdU1_hblkIO (h64 : 64 ≤ Lq) (U : K) (tag : MTag)
    (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool)) (Lb : ℕ)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
    {Pk : ℕ → BlockParams} {blks : List (RunBlock shieldS0)}
    (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb) (D : RtKData K Lq)
    (k : ℕ) (hk : k < Lb) (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (o : α) :
    ShieldU1BlkIO_D h64 U tag dPos0 Lb hPkD D pf k hk lg (rtTr key domain Lq pf rd G o)
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (bndPlanesW U tag Lq h64 key domain hs hL pf rd D dPos0 lg o k)
      (bndPlanesW U tag Lq h64 key domain hs hL pf rd D dPos0 lg o (k + 1)) := by
  have hdPos : (shieldU1LayD hPkD k hk).dPos = dPos0 := (shieldU1BlkAtD_spec hPkD k hk).2.2.2.2.2.2.2.2.2.2.2
  have hnD : nD c0 = 19 := rfl
  have hoff_k : pf.off k ≤ pf.off (k + 1) := pf.off_le k
  refine ⟨fun p => ?_, fun p => ?_⟩
  · unfold bndPlanesW bndPlanes
    refine congrArg (piB K) (bndPl_congr_at U tag Lq h64 (D.opX (k + 1)) (pf.off k + 2) hnD.symm ?_ _ _ ?_)
    · exact hdrX_rtTr_at_lt key domain Lq _ lg pf rd (fun _ => zeroDig) G o
        (pf.off k + 3) (pf.off (k + 1) + 5) (pf.off k + 2) (by omega) (by omega)
    · rw [hdPos]; exact HEq.rfl
  · unfold bndPlanesW bndPlanes
    refine congrArg (piB K) (bndPl_congr_at U tag Lq h64 (D.opX (k + 1 + 1)) (pf.off (k + 1) + 2) hnD.symm ?_ _ _ ?_)
    · exact hdrX_rtTr_at_lt key domain Lq _ lg pf rd (fun _ => zeroDig) G o
        (pf.off (k + 1) + 3) (pf.off (k + 1) + 5) (pf.off (k + 1) + 2) (by omega) (by omega)
    · rw [hdPos]; exact HEq.rfl

/-- **Stage IN-C IO claim semantics at W16R2**: `.inp` is `epUxV` (`ogEp`, `lc = 8, Q = 256`), `.out` is
`bxUxVW16` (`ogW16`, `lc = 14, Q = 280`). -/
noncomputable abbrev csIOI_w16 (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (rI rB iposB : ℕ) :
    StgVw Lq → Cm → Exec.Block.ZClaim → K :=
  stgCsIOm U rI 8 256 rB 14 280
    (epUxV tag Lq h64 key domain hs hL rI)
    (bxUxVW16 tag Lq h64 rB iposB)

/-- **Stage OUT-C IO claim semantics at W16R2**: `.inp` is `bxUxVW16` (`ogW16`, `lc = 14, Q = 280`), `.out` is empty. -/
noncomputable abbrev csIOO_w16 (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (rX iposX : ℕ) :
    StgVw Lq → Cm → Exec.Block.ZClaim → K :=
  stgCsIOm U rX 14 280 0 0 0
    (bxUxVW16 tag Lq h64 rX iposX)
    (fun _ _ _ => 0)

theorem csIOI_w16_value (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (rI rB iposB : ℕ) :
    ∀ v (cm : Cm) (z : Exec.Block.ZClaim) (a : Fp2),
      csIOI_w16 U tag h64 key domain hs hL rI rB iposB v cm { z with value := a }
        = csIOI_w16 U tag h64 key domain hs hL rI rB iposB v cm z :=
  stgCsIOm_value U rI 8 256 rB 14 280 _ _

theorem csIOO_w16_value (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (rX iposX : ℕ) :
    ∀ v (cm : Cm) (z : Exec.Block.ZClaim) (a : Fp2),
      csIOO_w16 U tag h64 rX iposX v cm { z with value := a }
        = csIOO_w16 U tag h64 rX iposX v cm z :=
  stgCsIOm_value U rX 14 280 0 0 0 _ _

theorem vwLoc_csIOI_w16 (U : K) (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (rI rB iposB n : ℕ) (h1 : 1 < n) (hB : iposB < n) :
    VwLoc n (csIOI_w16 U tag h64 key domain hs hL rI rB iposB) :=
  vwLoc_stgCsIOm U rI 8 256 rB 14 280 n _ _
    (vwLoc_epUxV tag Lq h64 key domain hs hL rI n h1)
    (vwLoc_bxUxVW16 tag Lq h64 rB iposB n hB)

theorem vwLoc_csIOO_w16 (U : K) (tag : MTag) (h64 : 64 ≤ Lq) (rX iposX n : ℕ) (hX : iposX < n) :
    VwLoc n (csIOO_w16 U tag h64 rX iposX) :=
  vwLoc_stgCsIOm U rX 14 280 0 0 0 n _ _
    (vwLoc_bxUxVW16 tag Lq h64 rX iposX n hX)
    (fun _ _ _ _ => rfl)

theorem hCsIO_w16 (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (h64 : 64 ≤ Lq)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq)
    (Vi : IncV) (F : ℕ → OutcV) (rI rB iposB rX iposX : ℕ)
    (hEp : Vi.pub.epLogN ≤ 8) (hBi : Vi.geo.bLogN ≤ 14) (hBo : ∀ b, (F b).geo.bLogN ≤ 14) :
    StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub) (csIOI_w16 U tag h64 key domain hs hL rI rB iposB)
      ∧ StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) (csIOI_w16 U tag h64 key domain hs hL rI rB iposB)
      ∧ ∀ b, StgCsIODeg U hbij (F b).geo.bLogN (OutcPrivIO (F b).pub) (csIOO_w16 U tag h64 rX iposX) :=
  ⟨ssh_hIO0m U hbij hU Vi rI 8 256 rB 14 280 _ _ hEp,
   ssh_hIO1m U hbij hU Vi rI 8 256 rB 14 280 _ _ hBi,
   ssh_hIOOm U hbij hU F rX 14 280 0 0 0 _ _ hBo⟩

end BoundaryW16

end ZK60.ProtocolClassify
