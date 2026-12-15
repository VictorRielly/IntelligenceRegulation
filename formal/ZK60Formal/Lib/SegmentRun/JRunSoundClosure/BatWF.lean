/-
D108, the S bundle's window system (the J7 instance lane): **every window of the final family is `WinOK`, and O's
fields `he`, `hround`, `hstab`, `hℓ` at the final family** `HdisJ.wdB gSF (gBF .. gTL) hi` (S's forest and steps at
the PIN `7 / 69 / 551`, `rsLat laterV2`).

* **`εTL`**, **`nTL`**: the tower kinds' caps (`capB j · uJ`) and heads bounds (`.first`: `nHS`; `.bind`: `nBtS k`;
  `.later`: the later reader's item cap `SolLatHeadsS.itemCap`); **`εBF`**, **`nBF`**: the block kinds'
  (`WdBlkJ.εRunJ` / `nRunJ` at `εTL` / `nTL`);
* **`hBok_L`**: every block kind of `gBF .. gTL` is `WinOK` (`BatOkS.hBok_S` with `BatOkF.hTfOk_L`,
  `BatOkT.hTbOk_L` and the `.later` window's `WinOK` at `capB .later · uJ` / `itemCap`, a NAMED input `hTl`: the
  later cover's round, stability and coverage facts at its state `csL` and skeleton `skL`, owned with them);
* **`wdF_ok`**: every window of the final family is `WinOK` (`BatWS.wdS_ok`, bind cut `BatOkT.hnb_L`);
* **`he_F`** (at `εJ`: `GsJ.gSJ_cap`, `BatOkS.hBcap_S`), **`hround_F`**, **`hstab_F`**, **`hℓ_F`** (at
  `ℓ := RDLn.NRS` on the per-window listing `CBFor2.chsW`: every heads bound is at most `NRS`, `nF_le_NRS`).

Named premises (none carrying a conclusion): the public pins `hU`, `hVV`, `hnI`, `hhf`; `hTl` (the `.later` window's
`WinOK`, the census lane's fact with `csL`, `skL`; satisfiable: its heads bound holds on every output by
`HpfxTJ.rungHdG_bnd`, and its round and stability facts are those of `CBTw.winOK_lj`'s form). No probability bound;
the caps are `ConstJ.εJ`'s, the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatWS`'s (the census family meets `wdS_ok`'s premises; failure
control: a cap-`1` census component misses the cap premise).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOkF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosRunS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosStageS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosBindS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatWF

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ εJ capB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS MS NOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkS (fSF stpSF nSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (εOfJ nOfJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open scoped ENNReal

/-! ## 1. The caps and heads bounds -/

section Num

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (sJ0 : ClsStmt Hdr)

/-- The tower kinds' caps. -/
noncomputable def εTL (j : JBW8) : ℝ≥0∞ := (capB j : ℝ≥0∞) * uJ

/-- Block `k`'s `.first` rung parameters at the PIN. -/
noncomputable abbrev pFS (k : Fin blocks) :=
  BatSI.jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (RDRn.cntBS cfg k.1) 69 551

/-- The tower kinds' heads bounds. -/
noncomputable def nTL (k : Fin blocks) : JBW8 → ℕ
  | .first => BatHgG.nHS (pFS cfg sJ0 k)
  | .bind => BatTk.nBtS cfg sJ0 k.1
  | .later => SolLatHeadsS.itemCap
  | _ => 0

theorem nHS_pF (k : Fin blocks) : BatHgG.nHS (pFS cfg sJ0 k) = 1199 := by
  unfold BatHgG.nHS pFS
  rw [BatHgS.gk7]
  rfl

/-- **Every tower heads bound is at most `NRS`.** -/
theorem nTL_le_NRS (k : Fin blocks) (j : JBW8) : nTL cfg sJ0 k j ≤ RDLn.NRS := by
  cases j
  · show BatHgG.nHS (pFS cfg sJ0 k) ≤ RDLn.NRS
    rw [nHS_pF, RDLn.NRS_eq]
    decide
  · exact SolPosBindS.bind_cut_le_NRS cfg sJ0 k
  · exact SolLatHeadsS.cap_le_NRS
  all_goals exact Nat.zero_le _

/-- The block kinds' heads bounds. -/
noncomputable def nBF (k : Fin blocks) (j : JBW8) : ℕ := WdBlkJ.nRunJ (RedHk.eIS cfg sJ0 k) (nTL cfg sJ0 k) j

/-- **Every window's heads bound is at most `NRS`.** -/
theorem nF_le_NRS : ∀ w, nOfJ (nSS R cfg sJ0) (nBF cfg sJ0) w ≤ RDLn.NRS
  | .inl .census => Nat.zero_le _
  | .inl .inLk => SolPosStageS.MS_le_NRS cfg
  | .inl .inSd => SolPosStageS.MS_le_NRS cfg
  | .inl .outLk => SolPosStageS.NOS_le_NRS cfg sJ0
  | .inl .outSd => SolPosStageS.NOS_le_NRS cfg sJ0
  | .inr (k, j) => by
    show WdBlkJ.nRunJ (RedHk.eIS cfg sJ0 k) (nTL cfg sJ0 k) j ≤ RDLn.NRS
    cases j
    · exact nTL_le_NRS cfg sJ0 k .first
    · exact nTL_le_NRS cfg sJ0 k .bind
    · exact nTL_le_NRS cfg sJ0 k .later
    all_goals exact SolPosRunS.eIS_le_NRS cfg sJ0 k

end Num

/-! ## 2. The final family -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)
  (hTl : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (BatGTL.wLS Lq R cfg sJ0 o0 csL skL k)
    ((capB .later : ℝ≥0∞) * uJ) SolLatHeadsS.itemCap ())
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

/-- The final family's block kinds' caps. -/
noncomputable def εBF (k : Fin blocks) (j : JBW8) : ℝ≥0∞ :=
  WdBlkJ.εRunJ (K := K) (SBHs2.prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) εTL j

include hK hTl in
/-- **Every block kind of `gBF .. gTL` is `WinOK`** (module header). -/
theorem hBok_L : ∀ k j, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL) k j)
      (εBF R cfg sJ0 (K := K) k j) (nBF cfg sJ0 k j) () :=
  BatOkS.hBok_S Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR _ εTL (nTL cfg sJ0)
    (fun k => BatOkF.hTfOk_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL k)
    (fun k => BatOkT.hTbOk_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL k)
    hTl

include hK hTl in
/-- **EVERY WINDOW OF THE FINAL FAMILY IS `WinOK`** (module header). -/
theorem wdF_ok (hU : U ^ 2 = algebraMap GF K 7) (hVV : cfg.P₀.statement.inp.V = 131072) (hnI : nI ≤ 32) :
    ∀ w, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL))
        (SBRg.hiSJ Lq hL20 cfg hhf sJ0))
      (εOfJ GsJ.εSJ (εBF R cfg sJ0 (K := K)) w) (nOfJ (nSS R cfg sJ0) (nBF cfg sJ0) w) w :=
  BatWS.wdS_ok h64 cfg.key cfg.P₀.blockKey cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BatWX.hkeyS cfg sJ0)
    (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) (SWDry3.hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg)) _ _ _ GsJ.εSJ (εBF R cfg sJ0 (K := K)) (nSS R cfg sJ0) (nBF cfg sJ0)
    (BatOkS.hSok_S Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A nI hU hVV hnI)
    (hBok_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hTl)
    (fun k => BatOkT.hnb_L Lq hL20 R cfg sJ0 hhf k)

/-- **The final family** (O's `Wd`): `HdisJ.wdB gSF (gBF .. gTL) (hiSJ ..)`. -/
noncomputable abbrev WdF :=
  wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
      (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL))
    (SBRg.hiSJ Lq hL20 cfg hhf sJ0)

variable (hU : U ^ 2 = algebraMap GF K 7) (hVV : cfg.P₀.statement.inp.V = 131072) (hnI : nI ≤ 32)

include hK hTl hU hVV hnI in
/-- **O's `he`** at `εJ` (module header). -/
theorem he_F : ∀ w τ it,
    (WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).e w τ it ≤ εJ w := by
  intro w τ it
  refine ((wdF_ok Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hTl hhf hU hVV hnI w).e τ it).trans ?_
  rcases w with s | ⟨k, j⟩
  · exact GsJ.gSJ_cap s
  · exact BatOkS.hBcap_S (R := R) (hK := hK) (cfg := cfg) (sJ0 := sJ0) (εT := εTL) (k := k) (hTf := le_rfl) (hTb := le_rfl)
      (hTl := le_rfl) j

include hK hTl hU hVV hnI in
/-- **O's `hround`** (module header). -/
theorem hround_F : ∀ w P τ it,
    (WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).inW w (τ.map Prod.fst) →
    (∃ hs' : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq),
      τ.map Prod.fst = hs'.flatMap (stpSF Lq R cfg).items) →
    ¬ (WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).St w P τ →
    (PMF.uniformOfFintype (Fin ((stpSF Lq R cfg).wd it) → Dig)).toOuterMeasure
      {b | (WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).St w P
        (τ ++ (stpSF Lq R cfg).ents it (List.ofFn b))}
      ≤ (WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).e w τ it :=
  CBWd.wd_round _ _ _ _ _ (wdF_ok Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hTl hhf hU hVV hnI)

include hK hTl hU hVV hnI in
/-- **O's `hstab`** (module header). -/
theorem hstab_F : ∀ w (H : QB Lq → Dig) (P P' : List (QB Lq × Dig))
    (τ : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq × Dig)) (qs : List (QB Lq)),
    ((fSF Lq hL20 R cfg hdom h64 sJ0).toEnc
      ((WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).root w)).Chain H τ qs →
    (WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).inW w (τ.map Prod.fst) →
    (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
    ((WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).St w P τ ↔
      (WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).St w P' τ) ∧
    ∀ (it : ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (ds : List Dig),
      ((WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).St w P
          (τ ++ (stpSF Lq R cfg).ents it ds) ↔
        (WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf).St w P'
          (τ ++ (stpSF Lq R cfg).ents it ds)) :=
  CBWd.wd_stab _ _ _ _ _ (wdF_ok Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hTl hhf hU hVV hnI)

include hK hTl hU hVV hnI in
/-- **O's `hℓ`** at `ℓ := NRS` on the per-window listing (module header). -/
theorem hℓ_F : ∀ o, ∀ q ∈ CBFor2.chsW (WdF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hhf) o,
    (q.2.flatMap (stpSF Lq R cfg).items).length ≤ RDLn.NRS :=
  CBFor2.chsW_hℓ _ (stpSF Lq R cfg) (nOfJ (nSS R cfg sJ0) (nBF cfg sJ0)) RDLn.NRS (nF_le_NRS cfg sJ0)
    (fun w o => (wdF_ok Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hTl hhf hU hVV hnI w).hh o)

end AtS

/-! ## Non-vacuity -/

/-- `BatWS`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatWS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatWS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatWF
