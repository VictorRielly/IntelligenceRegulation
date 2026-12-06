/-
D102 step 7, lane J7 closure (coordinator ruling 12:40:27Z on closure B's FINDING 14, and FINDING 16 `CBSegL`
1x `c_T` charging): **`FinJ4.jrun_JH4`'s twin over the twin single pass `VSingF.vOCJsF`**, wired with `CBSegL`
(`run_chain_sound_LFR`, `wdCT`, `eSupJ`, `hBRL_J_CT`), `CBSeg` (`sgJB`), `RunFSLog.ctInW` / `ctInW_disj`, `CBChs`,
`RunHd`, `CBStg`, `CBOut`, `FirstCtBat.hbat_jB`, `LaterEvW.hcLater_jB`, `LaterRbrJ.ljCsF_rbr`, and D105's numeric
bounds (`ConstJ.constJ_le`, `ConstJ.rhsJ_le`). `FinJ4.lean` stays as gated.

* port lemmas (generic): `posN_port`, `hrep_port`, `wF`, `runF_proj`, `evWin_port`, `evWin_portJ`;
* `CBSegL` `WinsL` engine: `run_sound_coverLR` (using `CBSegL.run_chain_sound_LFR`, no `hdisj` on `rep`),
  `jrun_rel_inst5H4L` (using `CBSegL.wdCT`, `CBSegL.eFL_wdCT_le`, `CBSeg.sgJB`, `CBSegL.eSupJ`);
* D105 numeric checks under `CBSegL` 1x `c_T` charging: `sumSg_sgJB_le_sumRB`, `bFst_bLat_le_sumT`, `emaxJ_CBSegL_le`,
  `constJ_CBSegL_le` (`≤ 2^-95`), `rhsJ_CBSegL_le` (`≤ qa·2^-100 + 2^-95`);
* **`jrun_JH4F`**: THE J STATEMENT over `runP Adv vOCJsF`, using `CBSegL.wdCT` + `CBSeg.sgJB` + `CBSegL.eSupJ`
  (1x `c_T` charging);
* **`jrun_JH4F_d105`**: plugs `ConstJ.εJ`, `CBSegL.hBRL_J_CT` on `RepJ.repJ`, `RunFSLog.ctInW`/`ctInW_disj`,
  `FirstCtOrd.guessJ_prob_le`, and `rhsJ_CBSegL_le` (`≤ qa·2^-100 + 2^-95`);
* **Wired covers & run-head prefixes**: `later_winOK_of_ljCsF` (`CBTw.winOK_lj` + `LaterRbrJ.ljCsF_rbr`),
  `hcLater_of_facts_jB` (`LaterEvW.hcLater_jB`), `hcFirst_of_bat_jB` (`FirstCtAsm.hcFirst_jB` + `FirstCtBat.hbat_jB`),
  `hpfx_of_runHd_rb` (`CBChs.headsRB_pfx` + `CBChs.items_runHd_pfx` + `RunHd.hdsR_items`),
  `hcInLk_of_cbStg` (`CBStg.cbStLk_cover`), `hcOutLk_of_cbOut` (`CBOut.cbOutLk_cover`), and **`jrun_JH4F_wired`**
  (which plugs `CBStg.cbCen_cover`, `CBSegL.hBRL_J_CT` on `RepJ.repJ`, `RunFSLog.ctInW`, `FirstCtOrd.guessJ_prob_le`,
  and `rhsJ_CBSegL_le` into `jrun_JH4F`, accepting `.later` `WinOK`, `hFirstSub`, and `hLaterSub` instantiated by
  `later_winOK_of_ljCsF`, `hcFirst_of_bat_jB`, and `hcLater_of_facts_jB`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VLogF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBSegL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBSeg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBChs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunHd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBStg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBOut
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRbrJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterEvW
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtBat
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtAsm
import ZK60Formal.Lib.SegmentRun.JTowerSound.RunFSLog
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBTw
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock Role BlockCfg)
open ZK60.ProtocolClassify (RtPart RtInc ClsHdrW ClsStmt prH_mono)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (wvW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv (jcProver)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD jwGood iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstB (jwGood_of_goodB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (prH_orR_le prH_exists_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4 jwGoodB_of_good4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5 jwGood5 jwin5_card cb5_first_cover jwGood4_of_good5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ sgJ sumRB sumT onT capJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg sumSg_cR_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT wdCT_inW_imp eSupJ eFL_wdCT_le_eSupJ eFL_wdCT_le
  run_chain_sound_LFR hBL_pfx hBRL_J_CT ctInW_wdCT_disj fxCT_ok fxCT_fail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB capS capN εJ budN sideN emaxJ_units constJ_le rhsJ_le
  budJ_eq collJ_le u33 sumRB_le sumT_eq sumRBn_capN sumTn_capN fxConstJ_fail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH JChainD jcEvB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4 xc4J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW cbHcsIOW cbW_runLog cbW_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN XpOf hpos_of_posN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (vOCJs bVJ vOCJs_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH verifyReceiptH_adapt fxAt_some
  fxConst_fail fxStmtW)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin evWin_hEv bndOf bindJ_cover)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (WinsL eFL vTotFL ctInW ctInW_disj ctInW_cov)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ guessJ_prob_le)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4 haccJH4 jcBrHAt_of_base jrelD_b4_iff
  jrelD_of_good5At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (ocBind_assoc vOCJsF_log vOCJsF_bounded runPF_proj runPF_run)

/-! ## 1. Ports through the log equality -/

section Port

variable {ι It W α β : Type} {L : ℕ}

/-- **`hposN` ports to any replay with the same log at every oracle.** -/
theorem posN_port (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It) (rep : (QB L → Dig) → List (ι × List It)) (n : ℕ)
    (Adv : OC (QB L) Dig (List (List UInt8))) (vOC : List (List UInt8) → OC (QB L) Dig α)
    (vOCF : List (List UInt8) → OC (QB L) Dig β)
    (hlog : ∀ G segs, ((vOCF segs).runLog G).2 = ((vOC segs).runLog G).2)
    (h : ∀ G, PosN C Stp G (rep G) n (Adv.runLog G).2 ((vOC (Adv.run G)).runLog G).2) :
    ∀ G, PosN C Stp G (rep G) n (Adv.runLog G).2 ((vOCF (Adv.run G)).runLog G).2 := fun G => by
  rw [hlog]
  exact h G

/-- **`hrep` ports to any replay with the same log at every oracle.** -/
theorem hrep_port (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It) (rep : (QB L → Dig) → List (ι × List It))
    (Adv : OC (QB L) Dig (List (List UInt8))) (vOC : List (List UInt8) → OC (QB L) Dig α)
    (vOCF : List (List UInt8) → OC (QB L) Dig β)
    (hlog : ∀ G segs, ((vOCF segs).runLog G).2 = ((vOC segs).runLog G).2)
    (h : ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((Adv.runLog G).2 ++ ((vOC (Adv.run G)).runLog G).2).map Prod.fst) :
    ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((Adv.runLog G).2 ++ ((vOCF (Adv.run G)).runLog G).2).map Prod.fst := fun G => by
  rw [hlog]
  exact h G

/-- **A window family read through `f`**: the same roots, ranges, states, starts and errors; the heads of `f o`. -/
def wF {Q D : Type} (f : β → α) (Wd : Wins W ι It Q D α) : Wins W ι It Q D β where
  root := Wd.root
  inW := Wd.inW
  St := Wd.St
  s := Wd.s
  heads w o := Wd.heads w (f o)
  e := Wd.e

/-- The run with the forest after a projected prover is the run with the projected listing. -/
theorem runF_proj {Q D : Type} (C : ChainEncF ι It Q D) (Stp : Steps It) (A : OC Q D β) (f : β → α)
    (chs : α → List (ι × List It)) :
    runF C Stp (A.bind fun o => OC.ret (f o)) chs = runF C Stp A (fun o => chs (f o)) := by
  unfold runF
  rw [ocBind_assoc]
  rfl

/-- **THE WINDOW EVENT PORTS THROUGH A PROJECTION**: at `A.bind (ret ∘ f)` with `Wd`, `chs` it IS the event at `A`
with `wF f Wd`, `chs ∘ f`. -/
theorem evWin_port {Q D : Type} (C : ChainEncF ι It Q D) (Stp : Steps It) (Wd : Wins W ι It Q D α) (A : OC Q D β)
    (f : β → α) (chs : α → List (ι × List It)) (w : W) (G : Q → D) :
    evWin C Stp Wd (A.bind fun o => OC.ret (f o)) chs w G ↔ evWin C Stp (wF f Wd) A (fun o => chs (f o)) w G := by
  unfold evWin
  rw [runF_proj, OC.run_bind]
  exact Iff.rfl

end Port

/-! ## 1b. `CBSegL` `WinsL` / `wdCT` Run Soundness Engine and D105 Numeric Checks -/

section EngineL

/-- **J's run soundness by log-reading windows with the refined charge, side events, and no `hdisj`**
(twin of `RelInstR.run_sound_coverR` backed by `CBSegL.run_chain_sound_LFR`). -/
theorem run_sound_coverLR {W ι It Q D α β : Type} [Fintype W] [Fintype Q] [DecidableEq Q]
    [Fintype D] [Nonempty D] [DecidableEq D]
    (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (heSup : ∀ P c τ it, eFL Wd P c τ it ≤ eSup c τ it)
    (εmax : ℝ≥0∞) (hF : ∀ P c τ it, eFL Wd P c τ it ≤ εmax)
    (hround : ∀ w P τ it, Wd.inW w P τ → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))}
        ≤ Wd.e w τ it)
    (hstab : ∀ w (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w P τ → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List D),
          (Wd.St w P (τ ++ S.ents it ds) ↔ Wd.St w P' (τ ++ S.ents it ds)))
    (chs : α → List (ι × List It)) (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen S (chs o) ≤ nV)
    (qa bV : ℕ) (A : OC Q D β) (hA : A.Bounded qa) (V : β → OC Q D α) (hV : ∀ b, (V b).Bounded bV)
    (rep : (Q → D) → List (ι × List It)) (hℓr : ∀ H, ∀ p ∈ rep H, (p.2.flatMap S.items).length ≤ ℓ)
    (X : (Q → D) → Finset ℕ) (nX : ℕ) (hX : ∀ H, (X H).card ≤ nX)
    (hpos : ∀ H t e, ((V (A.run H)).runLog H).2[t]? = some e → C.ldec e.1 = none ∨ t ∈ X H
      ∨ RepAt C S H (rep H) ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2.take t) e.1)
    (hrep : ∀ H, ∀ q ∈ rep H, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)),
      z ∈ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2).map Prod.fst)
    (B : ℝ≥0∞) (hB : ∀ H : Q → D, vTotFL C S eSup H [] (rep H ++ chs ((A.bind V).run H)) ≤ B)
    (Xg : (Q → D) → Prop)
    (hcov : ∀ w H P τ qs pre it post,
      ¬ Xg H → NoCollL (OC.runLog H (runF C S (A.bind V) chs)).2 →
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.heads w (OC.run H (A.bind V)) = pre ++ it :: post →
      Wd.s w ≤ pre.length → τ = (C.toEnc (Wd.root w)).chainFrom H [] (pre.flatMap S.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: (OC.runLog H (runF C S (A.bind V) chs)).2 →
      Wd.inW w P τ)
    (Acc : (Q → D) → Prop) (GoodW Ev Xw : W → (Q → D) → Prop)
    (hEv : ∀ w H, Ev w H →
      ¬ Wd.St w ((runF C S (runP A V) chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H []
            (((Wd.heads w ((runP A V).run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w ((runF C S (runP A V) chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w ((runP A V).run H)).flatMap S.items)))
    (hacc : ∀ w H, Acc H → ¬ GoodW w H → Ev w H ∨ Xw w H) :
    prH (fun H => Acc H ∧ ¬ ∀ w, GoodW w H)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + B + collBound (qa + bV + nV) D
        + collBound (qa + bV + nV + 1) D + ∑ w, prH (Xw w) + prH Xg := by
  classical
  have hrep' : ∀ H, ∀ q ∈ rep H, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)),
      z ∈ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2).map Prod.fst := fun H => hrep H
  have hmain := run_chain_sound_LFR C S Wd eSup heSup εmax hF hround hstab chs hwin ℓ hℓ nV hnV qa bV A hA V hV
    rep hℓr X nX hX hpos hrep' B hB Xg hcov
  have hsub : prH (fun H => Acc H ∧ ¬ ∀ w, GoodW w H)
      ≤ prH (fun H =>
          ((¬ Xg H ∧ ∃ w,
              ¬ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
                  ((C.toEnc (Wd.root w)).chainFrom H []
                    (((Wd.heads w (OC.run H (A.bind V))).take (Wd.s w)).flatMap S.items))
                ∧ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
                  ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (OC.run H (A.bind V))).flatMap S.items)))
            ∨ ∃ w, Xw w H) ∨ Xg H) := by
    refine prH_mono (fun H hH => ?_)
    by_cases hxg : Xg H
    · exact Or.inr hxg
    · obtain ⟨hac, hng⟩ := hH
      obtain ⟨w, hw⟩ := not_forall.mp hng
      rcases hacc w H hac hw with he | hx
      · exact Or.inl (Or.inl ⟨hxg, w, hEv w H he⟩)
      · exact Or.inl (Or.inr ⟨w, hx⟩)
  refine hsub.trans ((prH_orR_le _ _).trans (add_le_add ?_ le_rfl))
  exact (prH_orR_le _ _).trans (add_le_add hmain (prH_exists_le Xw))

section InstL

variable {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's run soundness over a four-cut family under `CBSegL` (`wdCT`, `eSupJ`, `sgJB`, 1x `c_T` charging)**
(twin of `FinJ4.jrun_rel_inst5H4`). -/
theorem jrun_rel_inst5H4L (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (eH : (HIn → Dig) → Entry (Layout PB)) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    {ι It α : Type} [DecidableEq ι] (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It) (Wd : Wins JWin5 ι It (QB L) Dig α)
    (cR cT : ι) (hRT : cR ≠ cT) (hroot : ∀ w, Wd.root w = rtJ cR cT w) (ε : JWin5 → ℝ≥0∞)
    (he : ∀ w τ it, Wd.e w τ it ≤ ε w)
    (hdis : ∀ (τ : List (It × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR → sgJB w = some a →
      sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (ctP : Fin blocks → List (QB L × Dig) → List (It × Dig) → Prop)
    (hdisj : ∀ k₁ k₂ P τ, ctP k₁ P τ → ctP k₂ P τ → k₁ = k₂)
    (bFst bLat : ℝ≥0∞) (hFst : ∀ k : Fin blocks, ε (.inr (k, .first)) ≤ bFst)
    (hLat : ∀ k : Fin blocks, ε (.inr (k, .later)) ≤ bLat)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap Stp.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (Stp.wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ Stp.ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (It × Dig)) (qs : List (QB L)),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List Dig),
          (Wd.St w P (τ ++ Stp.ents it ds) ↔ Wd.St w P' (τ ++ Stp.ents it ds)))
    (chs : α → List (ι × List It))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap Stp.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen Stp (chs o) ≤ nV)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (vOC : List (List UInt8) → OC (QB L) Dig α) (bV : ℕ) (hv : ∀ b, (vOC b).Bounded bV)
    (rep : (QB L → Dig) → List (ι × List It)) (hℓr : ∀ G, ∀ q ∈ rep G, (q.2.flatMap Stp.items).length ≤ ℓ)
    (Xp : (QB L → Dig) → Finset ℕ) (nX : ℕ) (hX : ∀ G, (Xp G).card ≤ nX)
    (hpos : ∀ G t e, ((vOC (Adv.run G)).runLog G).2[t]? = some e → C.ldec e.1 = none ∨ t ∈ Xp G
      ∨ RepAt C Stp G (rep G) ((Adv.runLog G).2 ++ ((vOC (Adv.run G)).runLog G).2.take t) e.1)
    (hrep : ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((Adv.runLog G).2 ++ ((vOC (Adv.run G)).runLog G).2).map Prod.fst)
    (Bv : ℝ≥0∞) (hB : ∀ G : QB L → Dig,
      vTotFL C Stp (eSupJ Wd cR cT) G [] (rep G ++ chs ((Adv.bind vOC).run G)) ≤ Bv)
    (Xg : (QB L → Dig) → Prop)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ Xg H → NoCollL (OC.runLog H (runF C Stp (Adv.bind vOC) chs)).2 →
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.heads w (OC.run H (Adv.bind vOC)) = pre ++ it :: post →
      Wd.s w ≤ pre.length → τ = (C.toEnc (Wd.root w)).chainFrom H [] (pre.flatMap Stp.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: (OC.runLog H (runF C Stp (Adv.bind vOC) chs)).2 →
      (wdCT Wd ctP).inW w P τ)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop) (bnd : ℕ → (QB L → Dig) → Prop)
    (hBr : JcBrH key domain (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G)
      (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X b4)
    (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP Adv vOC).run G)).take (Wd.s w)).flatMap Stp.items))
        ∧ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP Adv vOC).run G)).flatMap Stp.items)))
    (hacc : ∀ w G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut bnd w G → Ev w G ∨ Xw w G) :
    let εmax := max (sumSg (rtJ cR cT) sgJB ε cR) (bFst + bLat)
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V eH (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
          (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w) + prH Xg := by
  intro εmax
  refine (RelInst.prH_rel_le (fun G : QB L → Dig => verifyReceiptH (liftH G) V eH (Adv.run G) = some ())
      (JRelD U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        (jb4Base b4) InSat OutSat π ix)
      (fun w G => jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut bnd w G)
      (fun G hv hg => (jrelD_b4_iff U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X b4 InSat OutSat π ix G).mp
        (jrelD_of_good5At U hU key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
          (fun G => Adv.run G) ev X (jb4At key domain hs hL b4 G) fH fams InSat OutSat π ix hlp lkIn lkOut bnd G
          (jcBrHAt_of_base key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
            (fun G => Adv.run G) b4 fH hBr G)
          (hcsIO G) hFm hW h24 (verifyReceiptH_adapt V eH Ic (fun G => Adv.run G) G hv) hg))).trans ?_
  exact run_sound_coverLR C Stp (wdCT Wd ctP) (eSupJ Wd cR cT)
    (eFL_wdCT_le_eSupJ cR cT hRT Wd hroot ctP hdisj) εmax
    (eFL_wdCT_le cR cT hRT Wd hroot ctP hdisj ε he hdis bFst bLat hFst hLat)
    (fun w P τ it hin => hround w P τ it (wdCT_inW_imp Wd ctP w P τ hin))
    (fun w H P P' τ qs hc hin => hstab w H P P' τ qs hc (wdCT_inW_imp Wd ctP w P τ hin))
    chs hwin ℓ hℓ nV hnV qa bV Adv hA vOC hv rep hℓr Xp nX hX hpos hrep Bv hB Xg hcovL
    (fun G => verifyReceiptH (liftH G) V eH (Adv.run G) = some ())
    (fun w G => jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut bnd w G)
    Ev Xw hEv (fun w G h hg => hacc w G (verifyReceiptH_adapt V eH Ic (fun G => Adv.run G) G h) hg)

end InstL

/-! ## D105 Numeric Checks Under `CBSegL` 1x `c_T` Charging -/

section D105Check

/-- **`sumSg` over `sgJB` at `ConstJ.εJ` is at most `41545237 · uJ ≤ sumRB εJ`.** -/
theorem sumSg_εJ_cR_le {ι : Type} [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT) :
    sumSg (rtJ cR cT) sgJB εJ cR ≤ ((41545237 : ℕ) : ℝ≥0∞) * uJ := by
  have hε : εJ = capJ (fun s => (capS s : ℝ≥0∞) * uJ) (fun j => (capB j : ℝ≥0∞) * uJ) := by
    funext w
    rcases w with s | ⟨k, j⟩ <;> rfl
  rw [hε]
  refine (sumSg_cR_le cR cT hRT _ _).trans ?_
  have h524 : ((capS .census : ℝ≥0∞) * uJ + (capS .inLk : ℝ≥0∞) * uJ + (capS .inSd : ℝ≥0∞) * uJ)
      = ((524298 : ℕ) : ℝ≥0∞) * uJ := by
    simp only [capS, ← add_mul]; norm_num
  have hblk : ((capB .bind : ℝ≥0∞) * uJ + (capB .m : ℝ≥0∞) * uJ + (capB .sc : ℝ≥0∞) * uJ
      + (capB .rel : ℝ≥0∞) * uJ + (capB .lk : ℝ≥0∞) * uJ + (capB .io : ℝ≥0∞) * uJ)
      = ((41020939 : ℕ) : ℝ≥0∞) * uJ := by
    simp only [capB, ← add_mul]; norm_num
  have hout : ((capS .outLk : ℝ≥0∞) * uJ + (capS .outSd : ℝ≥0∞) * uJ)
      = ((65562 : ℕ) : ℝ≥0∞) * uJ := by
    simp only [capS, ← add_mul]; norm_num
  rw [h524, hblk, hout, max_eq_left (mul_le_mul_left (Nat.cast_le.mpr (by decide)) uJ), ← add_mul]
  norm_cast

/-- Under `CBSegL`, `bFst + bLat` (`1x` `.first` + `1x` `.later`) is at most `sumT εJ = 61341748 · uJ`. -/
theorem bFst_bLat_le_sumT :
    ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ) ≤ sumT εJ := by
  have h1 : (capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ = ((2359298 : ℕ) : ℝ≥0∞) * uJ := by
    simp only [capB]; norm_num; rw [← add_mul]; norm_cast
  have h2 : sumT εJ = ((61341748 : ℕ) : ℝ≥0∞) * uJ := by
    have h := sumT_eq capN
    rw [sumTn_capN] at h
    exact h
  rw [h1, h2]
  exact mul_le_mul_left (Nat.cast_le.mpr (by decide)) uJ

/-- **The per-query maximum under `CBSegL` `1x c_T` charging fits `≤ 2^-100`** (in fact `≤ 41545237 · 2^-128`). -/
theorem emaxJ_CBSegL_le {ι : Type} [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT) :
    max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      ≤ (2⁻¹ : ℝ≥0∞) ^ 100 := by
  have hsum : sumSg (rtJ cR cT) sgJB εJ cR ≤ ((61341748 : ℕ) : ℝ≥0∞) * uJ :=
    (sumSg_εJ_cR_le cR cT hRT).trans (mul_le_mul_left (Nat.cast_le.mpr (by decide)) uJ)
  have hb : (capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ ≤ ((61341748 : ℕ) : ℝ≥0∞) * uJ := by
    have h1 : (capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ = ((2359298 : ℕ) : ℝ≥0∞) * uJ := by
      simp only [capB]; norm_num; rw [← add_mul]; norm_cast
    rw [h1]
    exact mul_le_mul_left (Nat.cast_le.mpr (by decide)) uJ
  exact (max_le hsum hb).trans (by
    rw [← ConstJ.u28]
    exact mul_le_mul_left (Nat.cast_le.mpr (by decide)) uJ)

/-- **D105 constant floor check under `CBSegL` `1x c_T` charging (with `guessTgtJ` term `εXg ≤ uJ`)**:
at `εmax := max (sumSg sgJB εJ cR) (bFst + bLat)`, `56·εmax + Bv + collBound n + collBound (n + 1) + Sx + εXg ≤ 2^-95`. -/
theorem constJ_CBSegL_le {ι : Type} [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT)
    (Bv : ℝ≥0∞) (hBv : Bv ≤ ∑ w, (budN w : ℝ≥0∞) * uJ) (n : ℕ) (hn : n + 1 ≤ 2 ^ 64)
    (Sx : ℝ≥0∞) (hSx : Sx ≤ (sideN : ℝ≥0∞) * uJ) (εXg : ℝ≥0∞) (hXg : εXg ≤ uJ) :
    let εmax := max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
    ((56 : ℕ) : ℝ≥0∞) * εmax + Bv + collBound n Dig + collBound (n + 1) Dig + Sx + εXg ≤ (2⁻¹ : ℝ≥0∞) ^ 95 := by
  intro εmax
  have hemax : εmax ≤ ((41545237 : ℕ) : ℝ≥0∞) * uJ := by
    refine max_le (sumSg_εJ_cR_le cR cT hRT) ?_
    have h1 : (capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ = ((2359298 : ℕ) : ℝ≥0∞) * uJ := by
      simp only [capB]; norm_num; rw [← add_mul]; norm_cast
    rw [h1]
    exact mul_le_mul_left (Nat.cast_le.mpr (by decide)) uJ
  rw [budJ_eq] at hBv
  have hc1 := collJ_le ((Nat.le_succ n).trans hn)
  have hc2 := collJ_le hn
  have hXg' : εXg ≤ ((1 : ℕ) : ℝ≥0∞) * uJ := by simpa using hXg
  calc ((56 : ℕ) : ℝ≥0∞) * εmax + Bv + collBound n Dig + collBound (n + 1) Dig + Sx + εXg
      ≤ ((56 : ℕ) : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ) + ((3902934374 : ℕ) : ℝ≥0∞) * uJ
          + ((1 : ℕ) : ℝ≥0∞) * uJ + ((1 : ℕ) : ℝ≥0∞) * uJ + (sideN : ℝ≥0∞) * uJ + ((1 : ℕ) : ℝ≥0∞) * uJ :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_right hemax _) hBv) hc1) hc2) hSx) hXg'
    _ = ((56 * 41545237 + 3902934374 + 1 + 1 + sideN + 1 : ℕ) : ℝ≥0∞) * uJ := by push_cast; ring
    _ ≤ ((2 ^ 33 : ℕ) : ℝ≥0∞) * uJ := mul_le_mul_left (Nat.cast_le.mpr (by norm_num [sideN])) uJ
    _ = (2⁻¹ : ℝ≥0∞) ^ 95 := u33

/-- **D105 total bound check under `CBSegL` `1x c_T` charging**: `≤ qa·2^-100 + 2^-95`. -/
theorem rhsJ_CBSegL_le {ι : Type} [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT)
    (qa bV nV : ℕ) (hq : qa + bV + nV + 1 ≤ 2 ^ 64) (Bv : ℝ≥0∞)
    (hBv : Bv ≤ ∑ w, (budN w : ℝ≥0∞) * uJ) (Sx : ℝ≥0∞) (hSx : Sx ≤ (sideN : ℝ≥0∞) * uJ)
    (εXg : ℝ≥0∞) (hXg : εXg ≤ uJ) :
    let εmax := max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
    (qa : ℝ≥0∞) * εmax + ((56 : ℕ) : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + Sx + εXg
      ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  intro εmax
  have hc := constJ_CBSegL_le cR cT hRT Bv hBv (qa + bV + nV) hq Sx hSx εXg hXg
  calc (qa : ℝ≥0∞) * εmax + ((56 : ℕ) : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + Sx + εXg
      = (qa : ℝ≥0∞) * εmax + (((56 : ℕ) : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + Sx + εXg) := by ring
    _ ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 :=
        add_le_add (mul_le_mul_right (emaxJ_CBSegL_le cR cT hRT) _) hc

end D105Check

end EngineL

/-! ## 2. The twin at `vOCJsF` -/

section Inst

variable {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **Every window event at `runP Adv vOCJs` is the event at `runP Adv vOCJsF` with the windows read through
`Prod.fst`** (closure B's, the tower lane's and the later lane's gated covers port by this rewrite). -/
theorem evWin_portJ {ι It : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (cx0 : IncCtx)
    (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj) (o0 : JOut)
    (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It)
    (Wd : Wins JWin5 ι It (QB L) Dig (List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (chs : (List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) → List (ι × List It))
    (Adv : OC (QB L) Dig (List (List UInt8))) (w : JWin5) (G : QB L → Dig) :
    evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs w G
      ↔ evWin C Stp (wF Prod.fst Wd) (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0))
        (fun o => chs o.1) w G := by
  rw [← runPF_proj]
  exact evWin_port C Stp Wd _ Prod.fst chs w G

/-- **J'S RUN SOUNDNESS OVER THE TWIN SINGLE PASS WITH `CBSegL` `1x c_T` CHARGING**
(`FinJ4.jrun_JH4`'s twin upgraded to `CBSegL.run_chain_sound_LFR` / `wdCT` / `eSupJ` / `CBSeg.sgJB`):
run prover `runP Adv vOCJsF`, `hposN` / `hrep` at `vOCJs`'s log, block-disjoint `ctP` on `c_T`, and `1x` per-block
`bFst + bLat` charging on `c_T`. -/
theorem jrun_JH4F (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) {Hdr : Type} (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    -- the installed record's oracle-replay components
    (hdr : List Op) (cx0 : IncCtx) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut)
    -- the forest data
    {ι It : Type} [DecidableEq ι] (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It)
    (Wd : Wins JWin5 ι It (QB L) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op))
    (cR cT : ι) (hRT : cR ≠ cT) (hroot : ∀ w, Wd.root w = rtJ cR cT w) (ε : JWin5 → ℝ≥0∞)
    (he : ∀ w τ it, Wd.e w τ it ≤ ε w)
    (hdis : ∀ (τ : List (It × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR → sgJB w = some a →
      sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (ctP : Fin blocks → List (QB L × Dig) → List (It × Dig) → Prop)
    (hdisj : ∀ k₁ k₂ P τ, ctP k₁ P τ → ctP k₂ P τ → k₁ = k₂)
    (bFst bLat : ℝ≥0∞) (hFst : ∀ k : Fin blocks, ε (.inr (k, .first)) ≤ bFst)
    (hLat : ∀ k : Fin blocks, ε (.inr (k, .later)) ≤ bLat)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap Stp.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (Stp.wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ Stp.ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (It × Dig)) (qs : List (QB L)),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List Dig),
          (Wd.St w P (τ ++ Stp.ents it ds) ↔ Wd.St w P' (τ ++ Stp.ents it ds)))
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      → List (ι × List It))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap Stp.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen Stp (chs o) ≤ nV)
    -- the adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    -- the replay listing
    (rep : (QB L → Dig) → List (ι × List It)) (hℓr : ∀ G, ∀ q ∈ rep G, (q.2.flatMap Stp.items).length ≤ ℓ)
    (hposN : ∀ G, PosN C Stp G (rep G) 56 (Adv.runLog G).2
      ((vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((Adv.runLog G).2
        ++ ((vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2).map Prod.fst)
    (Bv : ℝ≥0∞) (hB : ∀ G : QB L → Dig,
      vTotFL C Stp (eSupJ Wd cR cT) G []
        (rep G ++ chs ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G))
        ≤ Bv)
    (Xg : (QB L → Dig) → Prop)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ Xg H →
      NoCollL (OC.runLog H (runF C Stp (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      (C.toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0))) = pre ++ it :: post →
      Wd.s w ≤ pre.length → τ = (C.toEnc (Wd.root w)).chainFrom H [] (pre.flatMap Stp.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF C Stp (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      (wdCT Wd ctP).inW w P τ)
    -- J's relation's data: the four-cut family
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    -- the bridge (at the base) and the IO claims (at the oracle)
    (hBr : JcBrH key domain (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
      blocks (fun G => Adv.run G) ev X b4)
    -- the side events and the per-kind covers (at `Ev := evWin C Stp Wd (runP Adv vOCJsF …) chs`)
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (hcCen : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .census) G
        ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkIn G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkOut G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) k.1 G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    let εmax := max (sumSg (rtJ cR cT) sgJB ε cR) (bFst + bLat)
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V (entryAt base domain key hw s) (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
          blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + ((56 : ℕ) : ℝ≥0∞) * εmax + Bv
        + collBound (qa + bVJ hdr p V J nB cfg F + nV) Dig
        + collBound (qa + bVJ hdr p V J nB cfg F + nV + 1) Dig + ∑ w, prH (Xw w) + prH Xg := by
  have hposF := posN_port C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)
    (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)
    (fun G segs => vOCJsF_log domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 G segs) hposN
  have hrepF := hrep_port C Stp rep Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)
    (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)
    (fun G segs => vOCJsF_log domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 G segs) hrep
  exact
    jrun_rel_inst5H4L U hU key domain hs hL V (entryAt base domain key hw s) Ic C Stp Wd cR cT hRT hroot ε he hdis
      ctP hdisj bFst bLat hFst hLat hround hstab chs hwin ℓ hℓ nV hnV Adv qa hA
      (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) (bVJ hdr p V J nB cfg F)
      (vOCJsF_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) rep hℓr
      (XpOf C Stp rep 56 Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposF) 56
      (hpos_of_posN C Stp rep 56 Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposF).1
      (hpos_of_posN C Stp rep 56 Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposF).2
      hrepF Bv hB Xg hcovL ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut
      (bndOf (evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)) hBr hcsIO
      (evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) Xw
      (fun w G h => evWin_hEv C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs w G h)
      (haccJH4 U key domain hs hL V (entryAt base domain key hw s) Ic Adv ev X fams b4 fH InSat OutSat π ix hlp lkIn
        lkOut (evWin C Stp Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) Xw
        hcCen hcInLk hcInSd hcOutLk hcOutSd hcFirst hcLater hcM hcSc hcRel hcLk hcIO)

open Classical in
/-- **`jrun_JH4F` wired with `CBSegL.hBRL_J_CT`, `CBSegL.hBL_pfx`, `FirstCtOrd.guessJ_prob_le`, and D105 numeric
bounds (`rhsJ_CBSegL_le`)**: under `ConstJ.εJ`, `repJ` budgets (`hRw`/`hTwF`/`hTwL`), side budget `≤ sideN · uJ`, and
`qa + bVJ + nV + 1 ≤ 2^64`, the probability of `verifyReceiptH` accepting while `JRelD` fails is at most
`qa · 2^-100 + 2^-95`. -/
theorem jrun_JH4F_d105 {K' : Type} [Field K'] [Algebra GF K'] (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) {Hdr : Type} (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (hdr : List Op) (cx0 : IncCtx) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut)
    {ι : Type} [DecidableEq ι] (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : Wins JWin5 ι (ForestJ.ItF R Ks L) (QB L) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op))
    (cR cT cA cP : ι) (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hroot : ∀ w, Wd.root w = rtJ cR cT w)
    (he : ∀ w τ it, Wd.e w τ it ≤ εJ w)
    (hdis : ∀ (τ : List (ForestJ.ItF R Ks L × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
      sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (iP iA f : ℕ) (lbl : List UInt8) (cr : Fin blocks → ι) (hcr : Function.Injective cr)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs' : List (ForestJ.ItF R Ks L), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((WinSt.stepsF R Ks L off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ForestJ.ItF R Ks L × Dig)) (qs : List (QB L)),
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF R Ks L) (ds : List Dig),
        (Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds) ↔
          Wd.St w P' (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds)))
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      → List (ι × List (ForestJ.ItF R Ks L)))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen (WinSt.stepsF R Ks L off Wf hWf hW64) (chs o) ≤ nV)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (hq64 : qa + bVJ hdr p V J nB cfg F + nV + 1 ≤ 2 ^ 64)
    (hR_hd : (QB L → Dig) → List (ForestJ.ItF R Ks L))
    (hT_hd hA_hd hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF R Ks L))
    (hpfx : ∀ G q, q ∈ chs ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G) →
      ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items <+:
          r.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)
    (hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (hposN : ∀ G, PosN (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) G
      (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
      ((vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      ∀ z ∈ OC.queries G (((ForestJ.forestJ R Ks L st hinj hst).toEnc q.1).chainOC
        (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)),
      z ∈ ((Adv.runLog G).2
        ++ ((vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2).map Prod.fst)
    (eFst eLat : List (ForestJ.ItF R Ks L × Dig) → ForestJ.ItF R Ks L → ℝ≥0∞)
    (heFst : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ G w, Wd.root w = cR →
      cW (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budN w : ℝ≥0∞) * uJ)
    (hTwF : ∀ G, ∀ k < blocks,
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eFst G []
        ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ)
    (hTwL : ∀ G, ∀ k < blocks,
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eLat G []
        ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ FreshHitQ (guessTgtJ R Ks st hinj hst)
        (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
          (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      NoCollL (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0))) = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom H []
        (pre.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      (wdCT Wd (fun k => ctInW (ForestJ.forestJ R Ks L st hinj hst) (toTFK R Ks L off) iP iA f lbl (cr k))).inW w P τ)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K') (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    (hBr : JcBrH key domain (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
      blocks (fun G => Adv.run G) ev X b4)
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (hSide : ∑ w, prH (Xw w) ≤ (sideN : ℝ≥0∞) * uJ)
    (hcCen : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .census) G
        ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V (entryAt base domain key hw s) (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
          blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  let C := ForestJ.forestJ R Ks L st hinj hst
  let Stp := WinSt.stepsF R Ks L off Wf hWf hW64
  let vF := vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0
  let ctP : Fin blocks → List (QB L × Dig) → List (ForestJ.ItF R Ks L × Dig) → Prop :=
    fun k => ctInW C (toTFK R Ks L off) iP iA f lbl (cr k)
  let Cm := runF C Stp (Adv.bind vF) chs
  let Xg : (QB L → Dig) → Prop := fun G => FreshHitQ (guessTgtJ R Ks st hinj hst) (Cm.runLog G).2
  have hdisj : ∀ k₁ k₂ P τ, ctP k₁ P τ → ctP k₂ P τ → k₁ = k₂ :=
    fun k₁ k₂ P τ h₁ h₂ => ctInW_wdCT_disj C (toTFK R Ks L off) iP iA f lbl cr hcr k₁ k₂ P τ h₁ h₂
  have hTwF' : ∀ G, ∀ k < blocks, (C.toEnc cT).vSumFrom eFst G [] ((hT_hd G k).flatMap Stp.items)
      ≤ (budB .first : ℝ≥0∞) * uJ := by
    intro G k hk
    refine (hTwF G k hk).trans (le_of_eq ?_)
    simp only [capB, budB]; norm_num
  have hB : ∀ G : QB L → Dig,
      vTotFL C Stp (eSupJ Wd cR cT) G [] (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks ++
        chs ((Adv.bind vF).run G)) ≤ ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ :=
    hBL_pfx C Stp (eSupJ Wd cR cT)
      (fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) chs
      (fun G => (Adv.bind vF).run G) (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) hpfx
      (fun G => hBRL_J_CT C Stp Wd G cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks (le_refl _)
        hRT hAR hAT hPR hPT hroot eFst eLat heFst heLat bR (hRw G) hRbud (hTwF' G) (hTwL G))
  have hCmB : Cm.Bounded (qa + bVJ hdr p V J nB cfg F + nV) :=
    ((hA.bind (vOCJsF_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).bind
      (fun o => (forestOC_bounded C Stp (chs o)).mono (hnV o))).mono (by omega)
  have hXgB : prH Xg ≤ uJ := by
    refine (guessJ_prob_le R Ks st hinj hst Cm (qa + bVJ hdr p V J nB cfg F + nV) hCmB).trans ?_
    have hD : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
    unfold uJ
    rw [hD, inv_two_pow_eq]
    refine natCast_div_le_div (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero) ?_
    let T := qa + bVJ hdr p V J nB cfg F + nV
    have hT : T ≤ 2 ^ 64 := by omega
    have hT1 : T + 1 ≤ 2 ^ 64 := by omega
    calc T * (T + 1) * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hT hT1)
      _ = 1 * 2 ^ 256 := by norm_num
  have hmain := jrun_JH4F (K := K') U hU key domain hs hL V base hw s Ic hdr cx0 J nB d0 tags cfg F o0
    C Stp Wd cR cT hRT hroot εJ he hdis ctP hdisj ((capB .first : ℝ≥0∞) * uJ) ((capB .later : ℝ≥0∞) * uJ)
    (fun _ => le_rfl) (fun _ => le_rfl) hround hstab chs hwin ℓ hℓ nV hnV Adv qa hA
    (fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) hℓr hposN hrep
    (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) hB Xg hcovL ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut
    hBr hcsIO Xw hcCen hcInLk hcInSd hcOutLk hcOutSd hcFirst hcLater hcM hcSc hcRel hcLk hcIO
  exact hmain.trans (rhsJ_CBSegL_le cR cT hRT qa (bVJ hdr p V J nB cfg F) nV hq64
    (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) le_rfl (∑ w, prH (Xw w)) hSide (prH Xg) hXgB)

end Inst

/-! ## 3. Wired D105 J Statement (`LaterRbrJ` + `LaterEvW` + `FirstCtBat` + `FirstCtAsm` + `CBStg` + `CBChs`/`RunHd`) -/

section Wired

set_option maxHeartbeats 800000

open ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.StageX
open Code (MinDist MCA CAOn)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ (ljEncB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (ljCsF_rbr)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFactsE badLater_jb4At hcLater_jB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A W2GoodA)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (xLat xLatU xPair0)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide (XwL xwL_bound)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL layX)
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ (jfI)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.FirstVJ (firstVJ)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (batCt csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtBat (hbat_jB)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm (XwF GdLen BindHd MsgIn hcFirst_jB bad_jb4At)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw (winOK_lj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStLkWin EvStLkJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (BSh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (wRunJ BsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg (cbCen_cover cbStLk_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut (cbOutLk_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (headsRB_pfx items_runHd_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunHd (hdsR hdsR_items)

/-- **Later-rungs `WinOK` wired via `CBTw.winOK_lj` and `LaterRbrJ.ljCsF_rbr`**: proves `round`, `stab`,
and `e` for any `IsLWinK2` later-rungs window (in particular `.inr (k, .later)`). -/
theorem later_winOK_of_ljCsF
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
    (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
    (tsOf : SxF × (Qc → K) → List WTerm)
    (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
    (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
    (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
    (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
    (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
    {L : ℕ} {γ : Type} (Adv : OC (QB L) Dig γ)
    (xVr : List (QB L × Dig) → Dig → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
    (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
    (xur : List (QB L × Dig) → Dig → Fin (2 ^ s2.codeLog) → K) (dur : Fin (2 ^ s2.codeLog) → K)
    (xVn : List (QB L × Dig) → Dig → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (xun : List (QB L × Dig) → Dig → Fin (2 ^ s3.codeLog) → K) (dun : Fin (2 ^ s3.codeLog) → K)
    (xDn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dDn : Fin (2 ^ sB.codeLog) → K)
    (xMn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dMn : Fin (2 ^ sB.codeLog) → K)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
    {εmax : ℝ≥0∞} {sHd : ℕ} {Wd : Wins W ι (ForestJ.ItF R Ks L) (QB L) Dig α}
    {hd : α → List (ForestJ.ItF R Ks L)} {w : W}
    (hh2 : s2.codeLog ≤ 64) {d2 : ℕ} (henc2 : Function.Injective (ljEncB (K := K) s2 hn2))
    (hd2 : MinDist (LinearMap.range (ljEncB (K := K) s2 hn2)) d2) (h22 : 2 * e2 < d2)
    (hmca2 : MCA (LinearMap.range (ljEncB (K := K) s2 hn2)) e2 B2)
    (hh3 : s3.codeLog ≤ 64) {d3 : ℕ} (henc3 : Function.Injective (ljEncB (K := K) s3 hn3))
    (hd3 : MinDist (LinearMap.range (ljEncB (K := K) s3 hn3)) d3) (h23 : 2 * e3 < d3)
    (hmca3 : MCA (LinearMap.range (ljEncB (K := K) s3 hn3)) e3 B3)
    (hhB : sB.codeLog ≤ 64) {dB : ℕ} (hA : 1 ≤ A)
    (hcaB : CAOn Unit (LinearMap.range (ljEncB (K := K) sB hnB)) eB A)
    (hencB : Function.Injective (ljEncB (K := K) sB hnB))
    (hdB : MinDist (LinearMap.range (ljEncB (K := K) sB hnB)) dB) (h2B : 2 * eB < dB) (heBA : eB = eA)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true)
    (hs0 : 0 < sHd) (hsh : HdShape hd (WinSt.stepsF R Ks L off Wf hW hW64) sHd (a2 - 1)) (n : ℕ)
    (hhb : ∀ a, ((hd a).flatMap (WinSt.stepsF R Ks L off Wf hW hW64).items).length ≤ n)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
        eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)
      ((ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
        eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn []).map
          CSub.sk)
      εmax sHd (a2 - 1) Wd hd w) :
    WinOK (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64) Wd εmax n w :=
  winOK_lj U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
    eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn
    R Ks off st hinj hst hW hW64
    (fun P => ljCsF_rbr U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
      kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn
      hh2 henc2 hd2 h22 hmca2 hh3 henc3 hd3 h23 hmca3 hhB hA hcaB hencB hdB h2B heBA P)
    ho0 ho1 ho2 ho3 ho4 hcap ha2 hM0 hs0 hsh n hhb hw

/-- **Block-`k` `hcLater` wired via `LaterEvW.hcLater_jB` and `LaterEvW.badLater_jb4At`** in `FinJ4F.jrun_JH4F`'s
exact cover signature. -/
theorem hcLater_of_facts_jB
    {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
    (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
    (tsOf : SxF × (Qc → K) → List WTerm)
    (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
    (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
    (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
    (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
    (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
    {β : Type} (tags : Role → MTag) (h64 : 64 ≤ L)
    (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
    (dur : Fin (2 ^ s2.codeLog) → K)
    (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (dun : Fin (2 ^ s3.codeLog) → K)
    (dDn : Fin (2 ^ sB.codeLog) → K)
    (dMn : Fin (2 ^ sB.codeLog) → K)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
    [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
    [DecidableEq Cf]
    {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
    {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) {Hdr : Type} (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (stStmt : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (hdr : List Op) (cx0 : IncCtx) (Jp : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (kB : Option Dig) (sk : List CSk) (εmax : ℝ≥0∞) (sHd : ℕ)
    (Wd : Wins JWin5 ι (ForestJ.ItF R Ks L) (QB L) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op))
    (hd : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op) →
      List (ForestJ.ItF R Ks L))
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op) →
      List (ι × List (ForestJ.ItF R Ks L)))
    (fk : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op) → JOut)
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (k : Fin blocks)
    (hbiA : (b4 k.1).A = (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).bind (fun o => OC.ret (fk o)))
    (hLat : (b4 k.1).jp.cfg.later = ⟨s2, s3, sB⟩) (hTgs : (b4 k.1).jp.tags = tags)
    (hNtt : (b4 k.1).jp.cfg.nttLog = nttLog)
    (hW2 : ∀ G, (b4 k.1).W2Good G ↔ W2GoodA tags h64 key domain { (b4 k.1).jp with first := fH (liftH G) }
      (b4 k.1).A U s2.role s2.codeLog s2.rowVars s2.rows (encLin (ptsK s2.codeLog) (coefForm hn2)) e2
      (rowBits s2.rowVars) (ljCol s2.width s2.pads hn2) G)
    (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars) (hmw2 : s2.maskWords ≤ s2.width) (h642 : s2.width < 2 ^ 64)
    (hgeo3 : s3.codeLog ≤ nttLog ∧ s3.width + s3.pads + s3.maskWords + s3.pads ≤ sB.rows * sB.width)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars) (hmw3 : s3.maskWords ≤ s3.width) (h643 : s3.width < 2 ^ 64)
    (hBr : sB.rows = 1) (hc2 : 0 < s2.checks) (hc3 : 0 < s3.checks) (hcB : 0 < sB.checks)
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets")
    (hmP0 : hmP 0 = true) (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hL2 : 8 * s2.lanes ≤ L) (hL3 : 8 * s3.lanes ≤ L) (hLB : 8 * sB.lanes ≤ L)
    (hLm : 8 * (sB.withRole .baseMask).lanes ≤ L)
    (hwin : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P' => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP (b4 k.1).A
        (xLat tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows) dVr (xLatU tags L h64 U s2.role s2.codeLog s2.rows) dur
        (xLat tags L h64 U s3.role s3.codeLog s3.rowVars s3.rows) dVn (xLatU tags L h64 U s3.role s3.codeLog s3.rows) dun
        (xPair0 tags L h64 U sB.role sB.codeLog) dDn (xPair0 tags L h64 U .baseMask sB.codeLog) dMn P')
      sk εmax sHd (a2 - 1) Wd hd (.inr (k, .later)))
    (hsh : HdShape hd (WinSt.stepsF R Ks L off Wf hW hW64) sHd (a2 - 1))
    (Vf : JOut → OC (QB L) Dig β) (rW r3f rBf rMf : JOut → Dig) (Xo : (QB L → Dig) → Prop)
    (hF : ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ Xo G →
      ∀ w2Root b2 tail b3 bB terminal ptarget2 ptarget3 gens2 gens3,
        replay (liftH G) tags nttLog ⟨s2, s3⟩ w2Root b2 tail.second = some b3 →
        replay (liftH G) tags nttLog ⟨s3, sB⟩ tail.second.nextRoot b3 tail.third = some bB →
        verifyBase (liftH G) tags sB tail.third.nextRoot bB tail.base = some terminal →
        Nonempty (LaterFactsE J a₃F labF nttLog s mw tsOf s2 s3 sB L R Ks off st hinj hst Wf hW hW64 tags h64 kB kk a2
          b2a a3 b3a aB aP Wd (.inr (k, .later)) ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G)
          (b4 k.1).A Vf rW r3f rBf rMf w2Root b2 tail b3 bB ptarget2 ptarget3 gens2 gens3 G)) :
    ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ (Xo G ∨ XwL tags L h64 s2 s3 sB (b4 k.1).A rW r3f rBf rMf Vf G) := by
  exact hcLater_jB U hU hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
    kk eB hqB A eA aB aP hasMsgB labB relB hmP labP tags h64 dVr dur dVn dun dDn dMn R Ks off st hinj hst hW hW64
    key domain hs hL kB sk εmax sHd Wd hd
    (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs fk (b4 k.1) fH k
    hbiA hLat hTgs hNtt hW2 hgeo2 hrows2 hmw2 h642 hgeo3 hrows3 hmw3 h643 hBr hc2 hc3 hcB hp heF hm2 ht0
    hM0 hl0 hmP0 hlP hL2 hL3 hLB hLm hwin hsh Vf rW r3f rBf rMf
    (RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G))
    (fun G => evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G)
    Xo (fun G h => badLater_jb4At key domain hs hL b4 fH k.1 G h) hF

/-- **Block-`k` `hcFirst` wired via `FirstCtAsm.hcFirst_jB`, `FirstCtAsm.bad_jb4At`, and `FirstCtBat.hbat_jB`**:
discharges both `hcFirst` and the internal `hbat` (`rdAlive ... (batCt ...)`) directly from the first-rung batched
witness data and `LaterChainA.batChain_JVA` premises! -/
theorem hcFirst_of_bat_jB
    {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (tags : Role → MTag) (h64 : 64 ≤ L)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
    {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
    [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
    [DecidableEq Cf]
    {SrcC : Type} {S : ℕ → ZK60.Block.BlockShape}
    {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
    (V : PublicInstance PB) {Hdr : Type} (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (stStmt : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (hdr : List Op) (cx0 : IncCtx) (Jp : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (k : Fin blocks)
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FirstRungP (S k) (Lay k)) (pr : JMProf (b4 k.1).jp)
    (P : JSegP) (o : JHd) (n : ℕ)
    (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    {μ : Type} (ro : Role) (dep kv rw2 : ℕ) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
    (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
    (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads)
    (hkeyP : P.key = key)
    (hPeq : (b4 k.1).jp.P = jPk tag ioIn ioOut checkOpening Rp k.1)
    {Wd : Wins JWin5 ι (ForestJ.ItF R Ks L) (QB L) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)}
    {hdw hdB : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op) →
      List (ForestJ.ItF R Ks L)}
    {εmax εB : ℝ≥0∞} {sHd sEnt sHdB : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}
    (iP iA f aT a₃ : ℕ) (lbl : List UInt8)
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op) →
      List (ι × List (ForestJ.ItF R Ks L)))
    (hsT : sEnt < aT) (haT : aT ≤ a₃) (ha : 0 < i0J pr o)
    (hwT : IsLWinK2 R Ks st kT domT hLT off Wf
      (csT (jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o) (n1J pr P o + 1)
        (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
          (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
        tag ioIn ioOut checkOpening Rp tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
        P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
        (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2)) rA rH Q hle k.1)
        R Ks off st hinj hst (runF (ForestJ.forestJ R Ks L st hinj hst)
          (WinSt.stepsF R Ks L off Wf hW hW64)
          (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs)
        iP iA f lbl aT a₃ (jfBatLab (some P.kOpen)))
      (skT (jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o) (n1J pr P o + 1)
        (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
          (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
        tag ioIn ioOut checkOpening Rp tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
        P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
        (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2)) rA rH Q hle k.1)
        aT a₃ (jfBatLab (some P.kOpen)))
      εmax sHd sEnt Wd hdw (.inr (k, .first)))
    (hwB : IsLWinK2 R Ks st key domain hL off Wf
      (bindCs (jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o) (n1J pr P o + 1)
        (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
          (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
        tag ioIn ioOut checkOpening Rp tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
        P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
        (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2)) rA rH Q hle k.1))
      [⟨i0J pr o, (jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o)
        (n1J pr P o + 1) (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
          (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
        tag ioIn ioOut checkOpening Rp tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
        P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
        (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2)) rA rH Q hle k.1).R₁,
        (jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o) (n1J pr P o + 1)
          (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
            (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
          tag ioIn ioOut checkOpening Rp tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
          P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
          (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2)) rA rH Q hle k.1).errB⟩]
      εB sHdB (i0J pr o - 1) Wd hdB (.inr (k, .bind)))
    (hshT : HdShape hdw (WinSt.stepsF R Ks L off Wf hW hW64) sHd sEnt)
    (hshB : HdShape hdB (WinSt.stepsF R Ks L off Wf hW hW64) sHdB (i0J pr o - 1))
    (hwin : ∀ w o', ∃ hd, (Wd.root w, hd) ∈ chs o' ∧ Wd.heads w o' <+: hd)
    (fH : (HIn → Dig) → SrcC → FirstBlock FirstRungP)
    (encG : (Fin (P.G.a.width + P.G.a.pads) → GF) →ₗ[GF] (Fin (2 ^ P.G.a.codeLog) → GF))
    (hcode : ExtCode (jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o)
      (n1J pr P o + 1) (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
        (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
      tag ioIn ioOut checkOpening Rp tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
      P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
      (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2)) rA rH Q hle k.1).enc encG e)
    (htie : ∀ c4 jr, CsTieR (FourCut.AHJ4.jcCoefJ U rA rH 14 Q (layX hle (FourCut.LayJ4.jcLayA P.G.k Q))
        (layX hle (FourCut.LayJ4.jcLayH P.G.k Q)))
      (isAJ P.G.k P.G.a.lanes) encG e (VxAJ tags L h64 P.G.a.lanes P.G.a.codeLog P.G.h.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (VxHJ tags L h64 P.G.a.lanes P.G.a.codeLog P.G.h.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (fun cu rt => (b4 k.1).csX4 cu c4 jr rt))
    (fk : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op) → JOut)
    (hbiA : (b4 k.1).A = (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).bind (fun a => OC.ret (fk a)))
    (hn' : ∀ G, ∀ bga rs acc, JAccW key domain { (b4 k.1).jp with first := fH (liftH G) } k.1 (b4 k.1).hdrLen G
      ((b4 k.1).A.run G) bga rs acc → (towerClaims (b4 k.1).jp.P acc).length ≤ P.wT)
    (X0 : (QB L → Dig) → Prop)
    (wB : JWin5)
    (hgl : ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
        Wd (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs) k.1 G →
      ¬ XwF R Ks st hinj hst Wf hW hW64 off (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs X0 G →
      GdLen R Ks st hinj hst Wf hW hW64 (i0J pr o) key off Wd (.inr (k, .first)) (.inr (k, .bind))
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) sEnt aT a₃ kT G)
    (hbh : ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
        Wd (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs) k.1 G →
      ¬ XwF R Ks st hinj hst Wf hW hW64 off (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs X0 G →
      BindHd R Ks Wf (i0J pr o) key off (b4 k.1) pr Wd (.inr (k, .bind))
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) G)
    (hmsg : ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
        Wd (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs) k.1 G →
      ¬ XwF R Ks st hinj hst Wf hW hW64 off (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs X0 G →
      MsgIn R Ks st hinj hst Wf hW hW64 (i0J pr o) off (b4 k.1) Wd (.inr (k, .first)) (.inr (k, .bind))
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs iP iA f aT lbl G)
    (hBatData : ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
        Wd (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs) k.1 G →
      ¬ XwF R Ks st hinj hst Wf hW hW64 off (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs X0 G →
      ∃ d : ℕ, ∃ (_hwinB : ∃ hd, (Wd.root wB, hd) ∈ chs ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G)
        ∧ Wd.heads wB ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G) <+: hd)
        (_hrootB : st (Wd.root wB) = (P.key, ⟨startMsg domain, hL⟩)) (rB : List (NItB R L))
        (_hFvB : (Wd.heads wB ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G)).map Subtype.val
          = nHeads R L P.key 0 (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) ++ rB)
        (s0 : ℕ) (_hsa : s0 ≤ i0J pr o) (_hiA : (b4 k.1).hdrLen < s0) (_hiH : (b4 k.1).hdrLen + 10 < s0)
        (_hlS : s0 ≤ ((Wd.heads wB ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G)).flatMap
          (WinSt.stepsF R Ks L off Wf hW hW64).items).length)
        (_hfr : ((Wd.heads wB ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G)).flatMap
          (WinSt.stepsF R Ks L off Wf hW hW64).items).length + 1 ≤ f)
        (_hpl : ∀ m, ctMsg lbl (((((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root (.inr (k, .first)))).chainFrom G []
            ((Wd.heads (.inr (k, .first)) ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G)).flatMap
              (WinSt.stepsF R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off))).take aT) = some m →
          ∃ (cp ca : ι) (τp τa : List (ForestJ.ItF R Ks L × Dig)) (qsp qsa : List (QB L)),
            ((ForestJ.forestJ R Ks L st hinj hst).toEnc cp).Chain G τp qsp
            ∧ ((ForestJ.forestJ R Ks L st hinj hst).toEnc ca).Chain G τa qsa
            ∧ (∀ y ∈ qsp, y ∈ ((runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
              (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs).runLog G).2.map Prod.fst)
            ∧ (∀ y ∈ qsa, y ∈ ((runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
              (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs).runLog G).2.map Prod.fst)
            ∧ absAtR (τp.map (toTE (toTFK R Ks L off))) iP = some (((ForestJ.forestJ R Ks L st hinj hst).toEnc ca).lastD G τa)
            ∧ absAtR (τa.map (toTE (toTFK R Ks L off))) iA = some (((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).lastD G
              (((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
                ((Wd.heads wB ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G)).flatMap
                  (WinSt.stepsF R Ks L off Wf hW hW64).items)))
            ∧ digOf? m = some (((ForestJ.forestJ R Ks L st hinj hst).toEnc cp).lastD G τp)
            ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f)
        (_hdrop : (cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off Wf hW hW64) G
            (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off Wf hW hW64) G
              (nxtOf (stepsK R L off Wf hW hW64) (fun o' τ => segProg (segsJ R L pr P o') τ)) o n [])).drop d
          = (((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root (.inr (k, .first)))).chainFrom G []
            ((Wd.heads (.inr (k, .first)) ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G)).flatMap
              (WinSt.stepsF R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off)))
        (_hdl : d ≤ (cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off Wf hW hW64) G
            (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off Wf hW hW64) G
              (nxtOf (stepsK R L off Wf hW hW64) (fun o' τ => segProg (segsJ R L pr P o') τ)) o n [])).length)
        (_hd0 : tRem Wf ((cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off Wf hW hW64) G
            (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off Wf hW hW64) G
              (nxtOf (stepsK R L off Wf hW hW64) (fun o' τ => segProg (segsJ R L pr P o') τ)) o n [])).take d) = some 0)
        (_ha₂ : n1J pr P o + 1 = d + aT) (_ha₃ : n1J pr P o + n2J P o + P.wB = d + a₃)
        (m0 : List UInt8)
        (_hm0 : ctMsg lbl (((((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root (.inr (k, .first)))).chainFrom G []
            ((Wd.heads (.inr (k, .first)) ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G)).flatMap
              (WinSt.stepsF R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off))).take aT) = some m0),
        P.G.a.width = BlockSources.shieldA.width ∧
        ∃ (fR : SrcC → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc),
          (b4 k.1).A.run G = o.jo
          ∧ JAccW P.key domain { (b4 k.1).jp with first := fR } k.1 (b4 k.1).hdrLen G o.jo bga rs acc
          ∧ BlockSources.mapShieldClaims acc.claims.a acc.claims.h (jPk tag ioIn ioOut checkOpening Rp k.1).logupSumClaim = some o.src
          ∧ 2502 ≤ rA ∧ 2604 ≤ rH ∧ 76 ≤ 2 ^ P.G.k
          ∧ (towerClaims (jPk tag ioIn ioOut checkOpening Rp k.1) acc).length ≤ P.wT
          ∧ P.G.a.rows = 36 ∧ P.G.uWords ≤ P.G.a.width ∧ 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads
          ∧ P.G.a.width < 2 ^ 64 ∧ P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width
          ∧ (b4 k.1).jp.P.maskVerify = maskField pr.tag pr.S
          ∧ (∀ i, i < o.jo.2.slots.length → 1 ≤ (slotShape (b4 k.1).jp.P i).2.2)
          ∧ ∃ (C : BlockCfg) (nttLog : ℕ) (E : BridgeH.First.FirstExpandOC L) (scJ : SrcC),
              (b4 k.1).jp.srcEval acc.claims.a acc.claims.h (b4 k.1).jp.P.logupSumClaim = some scJ
              ∧ fR scJ = firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src (E.expandH (liftH G))
              ∧ (b4 k.1).jp.tags = tags ∧ (b4 k.1).jp.cfg = C ∧ o.jo.2.aRoot = o.aRoot ∧ o.jo.2.hRoot = o.hRoot
              ∧ acc.claims.a.map Block.ZClaim.value = o.va ∧ acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh
              ∧ C.kOpen = P.kOpen ∧ C.later = P.Gg ∧ C.allowZero = P.zB ∧ P.wT = o.va.length + o.vh.length
              ∧ ∃ pk : Dig, P.key = some pk
                ∧ (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt
                ∧ (anchorPre (liftH G) P.kOpen pk).state = o.prevA
                ∧ (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC
                ∧ (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF
                ∧ (∀ bytes, o.jo.1.2 = some bytes → ∀ fp tail,
                    decodeTower C.later (E.expandH (liftH G) o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
                ∧ P.m2 = idxCnt P.G.a.checks P.G.a.checks ∧ P.wB = 1 + 2 * o.rung.cols.length
                ∧ Link.StpOK (fun c => Wf (c + off P.key)) 0 (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))
                ∧ (∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))), NIt.Fits R L (.std P.key it))
                ∧ NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state"))
                ∧ NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent"))
                ∧ NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent"))
                ∧ (∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]), NIt.Fits R L (.std (some P.kOpen) it))
                ∧ (∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)), NIt.Fits R L (.std (some P.kOpen) it))
                ∧ (∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it))
                ∧ (∀ x, Link.StpOK (fun c => Wf (c + off (some P.kOpen))) 0 (s2 P o x))
                ∧ (∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it))
                ∧ (∀ pt gens, Link.StpOK (fun c => Wf (c + off (some P.kOpen)))
                    (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps pt gens ++ batStps P.wB))
                ∧ (∀ pt gens, ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
                    (Link.stpsOps (t3Stps pt gens ++ batStps P.wB)), NIt.Fits R L (.std (some P.kOpen) it))
                ∧ (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off Wf hW hW64) G (segsJ R L pr P o) []).length ≤ n
                ∧ W2GoodA tags h64 P.key domain { (b4 k.1).jp with first := fR } (b4 k.1).A U ro dep kv rw2
                    enc eW rowOf colOf G
                ∧ P.G.a.role = .a ∧ P.G.h.role = .h ∧ 8 * P.G.a.lanes ≤ L ∧ 8 * P.G.h.lanes ≤ L
                ∧ P.G.a.rows + P.G.h.rows ≤ 2 ^ P.G.k
                ∧ ¬ EvFirstAH (Link.merkleEncV (tags .a) L h64) (Link.merkleEncV (tags .h) L h64)
                    (absDigC (chainEncB P.key domain hs L hL)) (b4 k.1).A (fun o' => o'.2.aRoot) (fun o' => o'.2.hRoot)
                    (firstVJ tags L h64 C.later E P.G.a.checks P.G.a.codeLog P.G.h.codeLog) G) :
    ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs) k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ XwF R Ks st hinj hst Wf hW hW64 off (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs X0 G := by
  subst hkeyP
  have hwT' : IsLWinK2 R Ks st kT domT hLT off Wf
      (csT (jfJL U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o) (n1J pr P o + 1)
        (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
          (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
        tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
        P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
        (FourCut.AHJ4.jcCoefJ U rA rH 14 Q (layX hle (FourCut.LayJ4.jcLayA P.G.k Q))
          (layX hle (FourCut.LayJ4.jcLayH P.G.k Q)))
        (b4 k.1).jp.P
        (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2)))
        R Ks off st hinj hst (runF (ForestJ.forestJ R Ks L st hinj hst)
          (WinSt.stepsF R Ks L off Wf hW hW64)
          (Adv.bind (vOCJsF domain P.key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs)
        iP iA f lbl aT a₃ (jfBatLab (some P.kOpen)))
      (skT (jfJL U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o) (n1J pr P o + 1)
        (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
          (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
        tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
        P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
        (FourCut.AHJ4.jcCoefJ U rA rH 14 Q (layX hle (FourCut.LayJ4.jcLayA P.G.k Q))
          (layX hle (FourCut.LayJ4.jcLayH P.G.k Q)))
        (b4 k.1).jp.P
        (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2)))
        aT a₃ (jfBatLab (some P.kOpen)))
      εmax sHd sEnt Wd hdw (.inr (k, .first)) := by
    rw [hPeq]; exact hwT
  have hwB' : IsLWinK2 R Ks st P.key domain hL off Wf
      (bindCs (jfJL U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o) (n1J pr P o + 1)
        (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
          (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
        tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
        P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
        (FourCut.AHJ4.jcCoefJ U rA rH 14 Q (layX hle (FourCut.LayJ4.jcLayA P.G.k Q))
          (layX hle (FourCut.LayJ4.jcLayH P.G.k Q)))
        (b4 k.1).jp.P
        (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2))))
      [⟨i0J pr o, (jfJL U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o) (n1J pr P o + 1)
        (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
          (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
        tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
        P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
        (FourCut.AHJ4.jcCoefJ U rA rH 14 Q (layX hle (FourCut.LayJ4.jcLayA P.G.k Q))
          (layX hle (FourCut.LayJ4.jcLayH P.G.k Q)))
        (b4 k.1).jp.P
        (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2))).R₁,
        (jfJL U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o) (n1J pr P o + 1)
          (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
            (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
          tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
          P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
          (FourCut.AHJ4.jcCoefJ U rA rH 14 Q (layX hle (FourCut.LayJ4.jcLayA P.G.k Q))
            (layX hle (FourCut.LayJ4.jcLayH P.G.k Q)))
          (b4 k.1).jp.P
          (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2))).errB⟩]
      εB sHdB (i0J pr o - 1) Wd hdB (.inr (k, .bind)) := by
    rw [hPeq]; exact hwB
  have hcode' : ExtCode (jfJL U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf (i0J pr o) (n1J pr P o + 1)
      (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
        (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen))
      tags h64 (b4 k.1).A (absDigC (chainEncB P.key domain hs L hL))
      P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
      (FourCut.AHJ4.jcCoefJ U rA rH 14 Q (layX hle (FourCut.LayJ4.jcLayA P.G.k Q))
        (layX hle (FourCut.LayJ4.jcLayH P.G.k Q)))
      (b4 k.1).jp.P
      (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2))).enc encG e := by
    rw [hPeq]; exact hcode
  refine hcFirst_jB U hbij R Ks st hinj hst tags h64 P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf hW hW64
    (i0J pr o) (n1J pr P o + 1) (some P.kOpen) P.key domain hs hL off (b4 k.1) pr
    P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
    (FourCut.AHJ4.jcCoefJ U rA rH 14 Q (layX hle (FourCut.LayJ4.jcLayA P.G.k Q))
      (layX hle (FourCut.LayJ4.jcLayH P.G.k Q)))
    (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64 U ro dep kv rw2))
    k iP iA f aT a₃ lbl (jfBatLab (some P.kOpen))
    (Adv.bind (vOCJsF domain P.key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs hsT haT ha hwT' hwB' hshT hshB
    hwin fH encG hcode' htie fk hbiA hn'
    (RunAcc (iEH (entryAt base domain P.key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G))
    (fun G => evFirst U P.key domain hs hL k.1 (jcAtH (jb4At P.key domain hs hL b4 G k.1) fH G) G)
    X0 (fun G h => bad_jb4At U P.key domain hs hL b4 fH k.1 G h) hgl hbh hmsg ?_
  intro G hAcc hBad hNbd hNx
  rw [hPeq]
  have hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst)
      ((runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
        (Adv.bind (vOCJsF domain P.key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs).runLog G).2 :=
    fun h => hNx (Or.inl h)
  have hnc : NoCollL ((runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64)
      (Adv.bind (vOCJsF domain P.key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs).runLog G).2 :=
    Classical.byContradiction fun h => hNx (Or.inr (Or.inl h))
  obtain ⟨d, hwinB, hrootB, rB, hFvB, s0, hsa, hiA, hiH, hlS, hfr, hpl, hdrop, hdl, hd0, ha₂, ha₃, m0, hm0,
    hsw, fR, bga, rs, acc, hAo, hWa, hsrc, hrA, hrH, hkr, hnw, hrows, hmw, hu2, h64a, hfit, hPm, hd1,
    C, nttLog, E, scJ, hse, hf, htg, hcf, hoA, hoH, hva, hvh, hkO, hGg, hzB, hwT', pk, hpk, hsq, hpA, hpC, hpF,
    hdec, hm2, hwB', h1ok, h1fit, hfA, hfC, hfF, hcnt, hctx, hgeo, h2ok, h2fit, h3ok, h3fit, hl, hW2,
    hra, hrh, hLa, hLh, hrowsK, hXAH⟩ := hBatData G hAcc hBad hNbd hNx
  have := hbat_jB U hU hbij R Ks off st hinj hst Wf hW hW64 domain hs hL (b4 k.1) pr P o n hn hnQ e B
    tag ioIn ioOut checkOpening Rp tags h64 ro dep kv rw2 enc eW rowOf colOf rA rH Q hle k.1
    Wd (.inr (k, .first)) wB (Adv.bind (vOCJsF domain P.key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs
    G iP iA f aT a₃ d lbl fk hbiA hng hnc hwinB hrootB rB hFvB s0 hsa hiA hiH hlS hfr hpl
    hdrop hdl hd0 ha₂ ha₃ haT m0 hm0 hsw fR bga rs acc hAo hWa hPeq hsrc hrA hrH hkr hnw hrows hmw hu2 h64a hfit
    hPm hd1 C nttLog E scJ hse hf htg hcf hoA hoH hva hvh hkO hGg hzB hwT' pk hpk hsq hpA hpC hpF
    hdec hm2 hwB' h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit h3ok h3fit hl hW2 hra hrh hLa hLh hrowsK hXAH
  exact this

/-- **Block window head items are prefixes of `RunHd.hdsR` operation items** (`CBChs.headsRB_pfx` +
`CBChs.items_runHd_pfx` + `RunHd.hdsR_items`). -/
theorem hpfx_of_runHd_rb {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
    (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kB = o) (Wf : UInt64 → ℕ)
    (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH sI eI : ℕ) (jo : JOut)
    (ops : List Op)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Zh jo ++ CBBR.ownStps pr jo))
    (hpre : Link.stpsOps (Zh jo ++ CBBR.ownStps pr jo) <+: ops)
    (hpar : ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK (fun c => Wf (c + o)) 0 Z)
    (hfit : ∀ t ∈ opItems 0 ops, (NIt.std kB t).Fits R L) :
    ((CBBRB.headsRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo).flatMap
        (WinSt.stepsF R Ks L off Wf hW hW64).items).map (fun y => y.1.1)
      <+: (opItems 0 ops).map (NIt.std kB) := by
  have h1 := items_runHd_pfx R Ks L (WinSt.stepsF R Ks L off Wf hW hW64) kB hk (fun c => Wf (c + o)) ops
    (headsRB_pfx R Ks L pr kB hk off o Wf hW hW64 Zh sH sI eI jo ops hok hpre)
  obtain ⟨Z, hZ, hokZ⟩ := hpar
  have hLp : CBChs.lpParse (fun c => Wf (c + o)) ops = Z := by
    have hp1 : Z <+: CBChs.lpParse (fun c => Wf (c + o)) ops :=
      CBChs.lp_pfx (fun c => Wf (c + o)) ops Z hokZ (by rw [hZ])
    have hp2 : CBChs.lpParse (fun c => Wf (c + o)) ops <+: Z :=
      CBChs.stpOK_pfx (fun c => Wf (c + o)) 0 _ Z (CBChs.lpParse_ok _ _) hokZ
        (by rw [hZ]; exact CBChs.lpParse_ops _ _)
    exact List.IsPrefix.eq_of_length hp2 (Nat.le_antisymm hp2.length_le hp1.length_le)
  have hPr : CBHdr.parseR (fun c => Wf (c + off kB)) ops = Z :=
    CBHdr.parseR_eq (fun c => Wf (c + off kB)) ops Z hZ (by rw [hoff]; exact hokZ)
  have hHd : CBChs.runHd R Ks L kB hk (fun c => Wf (c + o)) ops = hdsR R Ks L off Wf kB hk ops := by
    simp only [CBChs.runHd, hdsR, hLp, hPr]
  rw [hHd] at h1
  rw [← hdsR_items R Ks L off Wf hW hW64 kB hk ops ⟨Z, hZ, by rw [hoff]; exact hokZ⟩ hfit]
  exact h1.map _

/-- **IN-C LogUp cover wired via `CBStg.cbStLk_cover`**. -/
theorem hcInLk_of_cbStg {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool)
    (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
    {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
    (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Pof : List Fp2 → Block.BlockParams)
    (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (s0 emax : ℕ) (hL64 : L < 2 ^ 64) (hoff : off kS = o) (hws : s0 < hdrLen + 4)
    {W α β : Type} {Wd : Wins W ι (ForestJ.ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → β}
    {ops : β → List Op} {w : W}
    (hw : IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax Wd Ap f ops w)
    (chs : α → List (ι × List (ForestJ.ItF R Ks L))) (Pre Xw : (QB L → Dig) → Prop) :
    ∀ G, Pre G → EvStLkJ U R kS domain hs hL o Wf Pof m hdrLen bgaOf e Λ s0 (Ap.bind (fun a => OC.ret (f a))) ops G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hW hW64) Wd Ap chs w G ∨ Xw G :=
  cbStLk_cover U R Ks st hinj hst kS hk domain hs hL off o Wf hW hW64 Pof m hdrLen bgaOf e Λ s0 emax
    hL64 hoff hws hw chs Pre Xw

/-- **OUT-C LogUp cover wired via `CBOut.cbOutLk_cover`**. -/
theorem hcOutLk_of_cbOut {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K]
    {L : ℕ} (hL64 : L < 2 ^ 64) (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (hoff : off kS = 0)
    (cIn gO : ℕ) (tl : List ℕ)
    (hW : ∀ k, 0 < wRunJ cIn (List.replicate gO 1 ++ tl) k)
    (hW64 : ∀ k, wRunJ cIn (List.replicate gO 1 ++ tl) k ≤ 2 ^ 64)
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) (sH sI N emax : ℕ)
    (hws : sI < hdrLen + 4)
    {W α β : Type} {Wd : Wins W ι (ForestJ.ItF R Ks L) (QB L) Dig α}
    (Ap : OC (QB L) Dig α) (f : α → β) (ops : β → List Op) (w : W)
    (hw : CBOut.IsOutLkWin U R Ks st kS hk domain hs hL off 0 (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64
      m hdrLen e Λ sH sI N emax Wd Ap f ops w)
    (chs : α → List (ι × List (ForestJ.ItF R Ks L)))
    (Xw : (QB L → Dig) → Prop) (G : QB L → Dig)
    (P0 : List Op) (bs : List BSh) (post : List Op)
    (hP0 : Link.sqN P0 = cIn) (hbsLen : bs.length = 26) (hbs : BsJ bs)
    (hpostSq : Link.sqN post ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (hsI : sI = (P0 ++ bs.flatMap (BSh.ops 23)).length)
    (hsH : sH = (CBOut.zhOut P0 bs).length)
    (hopsEq : ops (f (OC.run G Ap)) = P0 ++ bs.flatMap (BSh.ops 23) ++ post)
    (hfit : ∀ op ∈ ops (f (OC.run G Ap)), op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (ops (f (OC.run G Ap))), ¬ rekeyShaped R t)
    (hN : ((WinSt.liftF R Ks L kS hk (Link.stpHeads 0
      (CBHdr.parseR (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) (ops (f (OC.run G Ap)))))).flatMap
        (WinSt.stepsF R Ks L off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64).items).length ≤ N)
    (hev : EvStLkJ U R kS domain hs hL 0 (fun _ => 1) Pof m hdrLen bgaOf e Λ sI
      (Ap.bind fun a => OC.ret (f a)) ops G) :
    evWin (ForestJ.forestJ R Ks L st hinj hst)
        (WinSt.stepsF R Ks L off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64) Wd Ap chs w G ∨ Xw G :=
  cbOutLk_cover hL64 U R Ks st hinj hst kS hk domain hs hL off hoff cIn gO tl hW hW64
    Pof m hdrLen bgaOf e Λ sH sI N emax hws Ap f ops w hw chs Xw G P0 bs post hP0 hbsLen hbs hpostSq h64c
    hsI hsH hopsEq hfit hnr hN hev

open Classical in
/-- **THE WIRED J STATEMENT (`jrun_JH4F` + D105 + `CBStg.cbCen_cover`)**: plugs `cbCen_cover` directly for
`hcCen`, `hBRL_J_CT` on `RepJ.repJ`, `RunFSLog.ctInW`, `FirstCtOrd.guessJ_prob_le`, and `rhsJ_CBSegL_le` (`2^-95`),
while accepting `.later` `WinOK` (`later_winOK_of_ljCsF`), `hFirstSub` (`hcFirst_of_bat_jB`), and `hLaterSub`
(`hcLater_of_facts_jB`) directly. -/
theorem jrun_JH4F_wired
    {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
    {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K']
    (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
    [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
    [DecidableEq Cf]
    {SrcC : Type} {S : ℕ → ZK60.Block.BlockShape}
    {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) {Hdr : Type} (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (stStmt : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (hdr : List Op) (cx0 : IncCtx) (Jp : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut)
    {ι : Type} [DecidableEq ι] (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : Wins JWin5 ι (ForestJ.ItF R Ks L) (QB L) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op))
    (cR cT cA cP : ι) (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hroot : ∀ w, Wd.root w = rtJ cR cT w)
    (he_other : ∀ w, (∀ k : Fin blocks, w ≠ .inr (k, .later)) → ∀ τ it, Wd.e w τ it ≤ εJ w)
    (hdis : ∀ (τ : List (ForestJ.ItF R Ks L × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
      sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (iP iA f : ℕ) (lbl : List UInt8) (cr : Fin blocks → ι) (hcr : Function.Injective cr)
    (hround_other : ∀ w, (∀ k : Fin blocks, w ≠ .inr (k, .later)) → ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs' : List (ForestJ.ItF R Ks L), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((WinSt.stepsF R Ks L off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab_other : ∀ w, (∀ k : Fin blocks, w ≠ .inr (k, .later)) →
      ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ForestJ.ItF R Ks L × Dig)) (qs : List (QB L)),
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF R Ks L) (ds : List Dig),
        (Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds) ↔
          Wd.St w P' (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds)))
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      → List (ι × List (ForestJ.ItF R Ks L)))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen (WinSt.stepsF R Ks L off Wf hWf hW64) (chs o) ≤ nV)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (hq64 : qa + bVJ hdr p V Jp nB cfg F + nV + 1 ≤ 2 ^ 64)
    (hR_hd : (QB L → Dig) → List (ForestJ.ItF R Ks L))
    (hT_hd hA_hd hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF R Ks L))
    (hpfx : ∀ G q, q ∈ chs ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).run G) →
      ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items <+:
          r.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)
    (hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (hposN : ∀ G, PosN (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) G
      (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
      ((vOCJs domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0 (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      ∀ z ∈ OC.queries G (((ForestJ.forestJ R Ks L st hinj hst).toEnc q.1).chainOC
        (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)),
      z ∈ ((Adv.runLog G).2
        ++ ((vOCJs domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0 (Adv.run G)).runLog G).2).map Prod.fst)
    (eFst eLat : List (ForestJ.ItF R Ks L × Dig) → ForestJ.ItF R Ks L → ℝ≥0∞)
    (heFst : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ G w, Wd.root w = cR →
      cW (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budN w : ℝ≥0∞) * uJ)
    (hTwF : ∀ G, ∀ k < blocks,
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eFst G []
        ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ)
    (hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eLat G []
      ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ FreshHitQ (guessTgtJ R Ks st hinj hst)
        (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
          (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs)).2 →
      NoCollL (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs)).2 →
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0))) = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom H []
        (pre.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs)).2 →
      (wdCT Wd (fun k => ctInW (ForestJ.forestJ R Ks L st hinj hst) (toTFK R Ks L off) iP iA f lbl (cr k))).inW w P τ)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K') (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K' L SrcC FirstRungP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FirstRungP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    (hBr : JcBrH key domain (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
      blocks (fun G => Adv.run G) ev X b4)
    -- Wired per-block `.later` `WinOK` (`LaterRbrJ.ljCsF_rbr`) and `hcLater` (`LaterEvW.hcLater_jB`) + `hcFirst` (`FirstCtAsm` + `FirstCtBat`)
    (hLaterOK : ∀ k : Fin blocks, WinOK (ForestJ.forestJ R Ks L st hinj hst)
      (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (εJ (.inr (k, .later))) ℓ (.inr (k, .later)))
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (εCen : ℝ≥0∞)
    (hCen : prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G
      ∧ ¬ CensusOK (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G) ≤ εCen)
    (hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hFirstSub : ∀ (k : Fin blocks) G,
      RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs) k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hLaterSub : ∀ (k : Fin blocks) G,
      RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (runP Adv (vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V (entryAt base domain key hw stStmt) (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
          blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + εCen := by
  let C := ForestJ.forestJ R Ks L st hinj hst
  let Stp := WinSt.stepsF R Ks L off Wf hWf hW64
  let vF := vOCJsF domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0
  let ctP : Fin blocks → List (QB L × Dig) → List (ForestJ.ItF R Ks L × Dig) → Prop :=
    fun k => ctInW C (toTFK R Ks L off) iP iA f lbl (cr k)
  let Cm := runF C Stp (Adv.bind vF) chs
  let Xg : (QB L → Dig) → Prop := fun G => FreshHitQ (guessTgtJ R Ks st hinj hst) (Cm.runLog G).2
  let CenBad : (QB L → Dig) → Prop := fun G =>
    RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) G
    ∧ ¬ CensusOK (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) U ev X G
  let Xw' : JWin5 → (QB L → Dig) → Prop := fun w G =>
    if w = (.inl .census : JWin5) then CenBad G else Xw w G
  have heAll : ∀ w τ it, Wd.e w τ it ≤ εJ w := by
    intro w τ it
    by_cases hwL : ∃ k : Fin blocks, w = .inr (k, .later)
    · obtain ⟨k, rfl⟩ := hwL
      exact (hLaterOK k).e τ it
    · exact he_other w (fun k hk => hwL ⟨k, hk⟩) τ it
  have hroundAll : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs' : List (ForestJ.ItF R Ks L), τ.map Prod.fst = hs'.flatMap Stp.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (Stp.wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ Stp.ents it (List.ofFn b))} ≤ Wd.e w τ it := by
    intro w P τ it hin hhs hnSt
    by_cases hwL : ∃ k : Fin blocks, w = .inr (k, .later)
    · obtain ⟨k, rfl⟩ := hwL
      exact (hLaterOK k).round P τ it hin hhs hnSt
    · exact hround_other w (fun k hk => hwL ⟨k, hk⟩) P τ it hin hhs hnSt
  have hstabAll : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ForestJ.ItF R Ks L × Dig)) (qs : List (QB L)),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF R Ks L) (ds : List Dig),
        (Wd.St w P (τ ++ Stp.ents it ds) ↔ Wd.St w P' (τ ++ Stp.ents it ds)) := by
    intro w H P P' τ qs hch hin hqs hpp heq
    by_cases hwL : ∃ k : Fin blocks, w = .inr (k, .later)
    · obtain ⟨k, rfl⟩ := hwL
      exact (hLaterOK k).stab H P P' τ qs hch hin hqs hpp heq
    · exact hstab_other w (fun k hk => hwL ⟨k, hk⟩) H P P' τ qs hch hin hqs hpp heq
  have hdisj : ∀ k₁ k₂ P τ, ctP k₁ P τ → ctP k₂ P τ → k₁ = k₂ :=
    fun k₁ k₂ P τ h₁ h₂ => ctInW_wdCT_disj C (toTFK R Ks L off) iP iA f lbl cr hcr k₁ k₂ P τ h₁ h₂
  have hTwF' : ∀ G, ∀ k < blocks, (C.toEnc cT).vSumFrom eFst G [] ((hT_hd G k).flatMap Stp.items)
      ≤ (budB .first : ℝ≥0∞) * uJ := by
    intro G k hk
    refine (hTwF G k hk).trans (le_of_eq ?_)
    simp only [capB, budB]; norm_num
  have hB : ∀ G : QB L → Dig,
      vTotFL C Stp (eSupJ Wd cR cT) G [] (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks ++
        chs ((Adv.bind vF).run G)) ≤ ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ :=
    hBL_pfx C Stp (eSupJ Wd cR cT)
      (fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) chs
      (fun G => (Adv.bind vF).run G) (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) hpfx
      (fun G => hBRL_J_CT C Stp Wd G cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks (le_refl _)
        hRT hAR hAT hPR hPT hroot eFst eLat heFst heLat bR (hRw G) hRbud (hTwF' G) (hTwL G))
  have hCmB : Cm.Bounded (qa + bVJ hdr p V Jp nB cfg F + nV) :=
    ((hA.bind (vOCJsF_bounded domain key hdr Vi p cx0 V Jp nB d0 tags cfg F o0)).bind
      (fun o => (forestOC_bounded C Stp (chs o)).mono (hnV o))).mono (by omega)
  have hXgB : prH Xg ≤ uJ := by
    refine (guessJ_prob_le R Ks st hinj hst Cm (qa + bVJ hdr p V Jp nB cfg F + nV) hCmB).trans ?_
    have hD : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
    unfold uJ
    rw [hD, inv_two_pow_eq]
    refine natCast_div_le_div (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero) ?_
    let T := qa + bVJ hdr p V Jp nB cfg F + nV
    have hT : T ≤ 2 ^ 64 := by omega
    have hT1 : T + 1 ≤ 2 ^ 64 := by omega
    calc T * (T + 1) * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hT hT1)
      _ = 1 * 2 ^ 256 := by norm_num
  have hXw_eq : ∀ w : JWin5, w ≠ .inl .census → Xw' w = Xw w := by
    intro w hw'
    funext G
    simp only [Xw', ite_eq_right_iff]
    intro h
    exact False.elim (hw' h)
  have hcCen' : ∀ G, RunAcc (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) G →
      ¬ CensusOK (iEH (entryAt base domain key hw stStmt)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      evWin C Stp Wd (runP Adv vF) chs (.inl .census) G ∨ Xw' (.inl .census) G := by
    intro G hacc hnc
    simpa only [Xw', ↓reduceIte] using cbCen_cover C Stp (runP Adv vF) chs _ _ G hacc hacc hnc
  have hmain := jrun_JH4F (K := K') U hU key domain hs hL V base hw stStmt Ic hdr cx0 Jp nB d0 tags cfg F o0
    C Stp Wd cR cT hRT hroot εJ heAll hdis ctP hdisj ((capB .first : ℝ≥0∞) * uJ) ((capB .later : ℝ≥0∞) * uJ)
    (fun _ => le_rfl) (fun _ => le_rfl) hroundAll hstabAll chs hwin ℓ hℓ nV hnV Adv qa hA
    (fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) hℓr hposN hrep
    (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) hB Xg hcovL ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut
    hBr hcsIO Xw' hcCen'
    (fun G hacc hlk => by rw [hXw_eq _ (by decide)]; exact hcInLk G hacc hlk)
    (fun G hacc hcn hni hnl => by rw [hXw_eq _ (by decide)]; exact hcInSd G hacc hcn hni hnl)
    (fun G hacc hlk => by rw [hXw_eq _ (by decide)]; exact hcOutLk G hacc hlk)
    (fun G hacc hcn hno hnl => by rw [hXw_eq _ (by decide)]; exact hcOutSd G hacc hcn hno hnl)
    (fun k G hacc hfe hnb => by rw [hXw_eq _ (fun h => by cases h)]; exact hFirstSub k G hacc hfe hnb)
    (fun k G hacc hle => by rw [hXw_eq _ (fun h => by cases h)]; exact hLaterSub k G hacc hle)
    (fun k G hacc hme => by rw [hXw_eq _ (fun h => by cases h)]; exact hcM k G hacc hme)
    (fun k G hacc hse => by rw [hXw_eq _ (fun h => by cases h)]; exact hcSc k G hacc hse)
    (fun k G hacc hre => by rw [hXw_eq _ (fun h => by cases h)]; exact hcRel k G hacc hre)
    (fun k G hacc hle hnl => by rw [hXw_eq _ (fun h => by cases h)]; exact hcLk k G hacc hle hnl)
    (fun k G hacc hie => by rw [hXw_eq _ (fun h => by cases h)]; exact hcIO k G hacc hie)
  have hrhs := rhsJ_CBSegL_le cR cT hRT qa (bVJ hdr p V Jp nB cfg F) nV hq64
    (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) le_rfl
    ((Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)))
    (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun w hw' => ?_))) hSide
      rw [hXw_eq w (Finset.ne_of_mem_erase hw')])
    (prH Xg) hXgB
  have hsplit : (qa : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ
      + collBound (qa + bVJ hdr p V Jp nB cfg F + nV) Dig
      + collBound (qa + bVJ hdr p V Jp nB cfg F + nV + 1) Dig
      + ∑ w : JWin5, prH (Xw' w)
      + prH Xg
    ≤ (qa : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ
      + collBound (qa + bVJ hdr p V Jp nB cfg F + nV) Dig
      + collBound (qa + bVJ hdr p V Jp nB cfg F + nV + 1) Dig
      + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w))
      + prH Xg + εCen := by
    rw [← Finset.add_sum_erase Finset.univ (fun w => prH (Xw' w)) (Finset.mem_univ (.inl .census))]
    have hcen0 : prH (Xw' (.inl .census)) ≤ εCen := by
      simpa only [Xw', ↓reduceIte] using hCen
    calc _ + (prH (Xw' (.inl .census)) + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)))
          + prH Xg
        = (_ + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)) + prH Xg)
          + prH (Xw' (.inl .census)) := by ring
      _ ≤ (_ + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)) + prH Xg) + εCen :=
        add_le_add_right hcen0 _
  exact hmain.trans (hsplit.trans (add_le_add_left hrhs εCen))

end Wired

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's window family on pairs of lists: heads the first list. -/
def fxWd2 : Wins Unit Unit Bool Unit Unit (List Bool) where
  root _ := ()
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ o := o
  e _ _ _ := 0

/-- **Witness**: read through `Prod.fst`, the window's heads are the first component's. -/
theorem fxWF_heads : (wF Prod.fst fxWd2).heads () ([true], [false]) = [true] := rfl

/-- **Failure fixture**: read through `Prod.snd`, the heads differ. -/
theorem fxWF_ne : (wF Prod.snd fxWd2).heads () ([true], [false]) ≠ [true] := by decide

/-- **Witness**: D105 `rhsJ_CBSegL_le` at `qa = 0` evaluates strictly below `1` (`(2⁻¹)^95 < 1`). -/
theorem fxD105_CBSegL_lt_one :
    let εmax := max (sumSg (rtJ true false) sgJB εJ true) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
    (0 : ℝ≥0∞) * εmax + ((56 : ℕ) : ℝ≥0∞) * εmax + (∑ w, (budN w : ℝ≥0∞) * uJ) + collBound 0 Dig
        + collBound (0 + 1) Dig + (sideN : ℝ≥0∞) * uJ + uJ < 1 := by
  simpa using (rhsJ_CBSegL_le true false (by decide) 0 0 0 (by norm_num) (∑ w, (budN w : ℝ≥0∞) * uJ) le_rfl
    ((sideN : ℝ≥0∞) * uJ) le_rfl uJ le_rfl).trans_lt (by
    rw [Nat.cast_zero, zero_mul, zero_add, ZK60.Sound.inv_two_pow_eq]
    exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num))

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (wF Prod.fst fxWd2).heads () ([true], [false]) = [true]
    ∧ ¬ (56 * 61341748 + 2 * 3902934374 + 1 + 1 + sideN ≤ 2 ^ 33)
  honestAccepts _ := (wF Prod.snd fxWd2).heads () ([true], [false]) ≠ [true]
    ∧ (let εmax := max (sumSg (rtJ true false) sgJB εJ true)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      (0 : ℝ≥0∞) * εmax + ((56 : ℕ) : ℝ≥0∞) * εmax + (∑ w, (budN w : ℝ≥0∞) * uJ) + collBound 0 Dig
        + collBound (0 + 1) Dig + (sideN : ℝ≥0∞) * uJ + uJ < 1)
    ∧ sumSg (rtJ true false) sgJB εJ true ≤ ((41545237 : ℕ) : ℝ≥0∞) * uJ

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fxWF_heads, fxConstJ_fail⟩, fxWF_ne, fxD105_CBSegL_lt_one, sumSg_εJ_cR_le true false (by decide)⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F
