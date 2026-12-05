/-
D102 step 7, lane J7 closure, the FINAL ASSEMBLY SKELETON AT THE DEPLOYED VERIFIER (FINDING 10 ruled (a-additive), the
worker lane's caution): `FinJ.jrun_J` restated about **`WireVerifyH.verifyReceiptH` with the entry computed at the
oracle, `entryAt base domain key hw s`** (the deployed `st.transcript()`), not about `verifyReceipt` with a public
constant entry. `FinJ.lean` stays as gated.

* **`jrun_rel_inst5H`**: the twin of `CBBind.jrun_rel_inst5` at an entry family `eH` computed at the oracle: the event
  is `verifyReceiptH (liftH G) V eH (Adv.run G) = some ()` and J's relation is read at `iEH eH`; the proof is
  `jrun_rel_inst5`'s with `WireVerifyH.verifyReceiptH_adapt` in place of `AccT.verifyReceipt_adapt`; `hacc` and the
  covers take J's `RunAcc` at `iEH eH` in place of `InstAcc` (which reads `V.entry`);
* **`haccJH`**: `FinJ.haccJ`'s twin (the covers at `iEH eH`);
* **`jrun_JH`**: `FinJ.jrun_J`'s twin at `eH := entryAt base domain key hw s`: the same plug-ins (`FinJ.vOCJs`,
  `FinJ.bVJ`, `56` positions from `hposN`, `CBForest.hF_JB`, `BindEvJ.evWin` / `bndOf` / `bindJ_cover`) and the same
  named premises, with `hBr` / `hcsIO` / the covers at `iEH (entryAt …)`, where `WireVerifyH.jRtI` meets `JRt.hstart`
  at every oracle.

No premise is added beyond `FinJ.jrun_J`'s (the acceptance premise of the covers is `RunAcc` at the computed entry, the
form `verifyReceiptH_adapt` gives). Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `Fintype.card JWin5 = 213`, the
entry computed at the oracle carries the deployed start at every oracle (`WireVerifyH.fxAt_some`), the bound's engine
at `RelInstR`'s fixture (an event member at `RunFS.tfH`, evaluated bound `19/64 < 1`); failure fixture: no constant
transcript equals the deployed start at every oracle (`WireVerifyH.fxConst_fail`), so the statement at a constant
entry (`FinJ.jrun_J`) is not the deployed verifier's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WireVerifyH

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinJH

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (run_sound_coverR fxEvR fxCoverR_member fxCoverR_bound_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5 jwGood5 jwin5_card cb5_first_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ sgJ sumRB sumT hF_JB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH JcCsIOD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN XpOf hpos_of_posN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (vOCJs bVJ vOCJs_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH verifyReceiptH_adapt fxAt_some
  fxConst_fail fxStmtW)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin evWin_hEv bndOf bindJ_cover)
open scoped ENNReal

section Inst

variable {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's run soundness at an entry computed at the oracle** (`CBBind.jrun_rel_inst5`'s twin): the event is
`verifyReceiptH`'s acceptance, J's relation and the covers are read at `iEH eH`. -/
theorem jrun_rel_inst5H (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (eH : (HIn → Dig) → Entry (Layout PB)) (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    {ι It α : Type} (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It) (Wd : Wins JWin5 ι It (QB L) Dig α)
    (εmax : ℝ≥0∞) (hF : ∀ c τ it, eF Wd c τ it ≤ εmax)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap Stp.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (Stp.wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ Stp.ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (It × Dig)) (qs : List (QB L)),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List Dig),
          (Wd.St w P (τ ++ Stp.ents it ds) ↔ Wd.St w P' (τ ++ Stp.ents it ds)))
    (hcov : ∀ w o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap Stp.items))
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
    (Bv : ℝ≥0∞) (hB : ∀ G : QB L → Dig, vTotF C Stp Wd G [] (rep G ++ chs ((Adv.bind vOC).run G)) ≤ Bv)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop) (bnd : ℕ → (QB L → Dig) → Prop)
    (hBr : JcBrH key domain (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) bi fH)
    (hcsIO : JcCsIOD U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X bi)
    (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP Adv vOC).run G)).take (Wd.s w)).flatMap Stp.items))
        ∧ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP Adv vOC).run G)).flatMap Stp.items)))
    (hacc : ∀ w G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd w G → Ev w G ∨ Xw w G) :
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V eH (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
          bi InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w) :=
  (RelInst.prH_rel_le (fun G : QB L → Dig => verifyReceiptH (liftH G) V eH (Adv.run G) = some ())
      (JRelD U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        bi InSat OutSat π ix)
      (jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd)
      (fun G hv hg => CBBind.jrelD_of_good5 U hU key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd hBr hcsIO hFm hW h24 G
        (verifyReceiptH_adapt V eH Ic (fun G => Adv.run G) G hv) hg)).trans
    (run_sound_coverR C Stp Wd εmax hF hround hstab hcov chs hwin ℓ hℓ nV hnV qa bV Adv hA vOC hv rep hℓr Xp nX hX
      hpos hrep Bv hB (fun G => verifyReceiptH (liftH G) V eH (Adv.run G) = some ())
      (jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd) Ev Xw hEv
      (fun w G h hg => hacc w G (verifyReceiptH_adapt V eH Ic (fun G => Adv.run G) G h) hg))


/-- **THE COVERS AT J, entry computed at the oracle** (`FinJ.haccJ`'s twin): `jrun_rel_inst5H`'s `hacc` at
`bnd := bndOf Ev`, from the bind windows' cover (`BindEvJ.bindJ_cover`) and twelve per-kind covers, each at its window's
own failure, on J's `RunAcc` at `iEH eH`. -/
theorem haccJH (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (eH : (HIn → Dig) → Entry (Layout PB)) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop) (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hcCen : ∀ G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ CensusOK (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      Ev (.inl .census) G ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G → lkIn G → Ev (.inl .inLk) G ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      CensusOK (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G → Ev (.inl .inSd) G ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G → lkOut G → Ev (.inl .outLk) G ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      CensusOK (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G → Ev (.inl .outSd) G ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G → ¬ bndOf Ev k.1 G →
      Ev (.inr (k, .first)) G ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (bi k.1) fH G) G → Ev (.inr (k, .later)) G ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G → Ev (.inr (k, .m)) G ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G → Ev (.inr (k, .sc)) G ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G ∧ ¬ hlp k.1 G) →
      Ev (.inr (k, .rel)) G ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (bi k.1) fH G) G → ¬ hlp k.1 G →
      Ev (.inr (k, .lk)) G ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (bi k.1) fH G) (X G) G → Ev (.inr (k, .io)) G ∨ Xw (.inr (k, .io)) G) :
    ∀ w G, RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ jwGood5 U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut (bndOf Ev) w G → Ev w G ∨ Xw w G := by
  intro w G hA hg
  rcases w with s | ⟨k, j⟩
  · cases s with
    | census =>
      have h' := Classical.not_imp.mp hg
      exact hcCen G hA h'.1 h'.2
    | inLk => exact hcInLk G hA (not_not.mp hg).2
    | inSd =>
      have h' := not_not.mp hg
      exact hcInSd G hA h'.1.1 h'.1.2.1 h'.1.2.2 h'.2
    | outLk => exact hcOutLk G hA (not_not.mp hg).2
    | outSd =>
      have h' := not_not.mp hg
      exact hcOutSd G hA h'.1.1 h'.1.2.1 h'.1.2.2 h'.2
  · cases j with
    | first =>
      have h' := cb5_first_cover U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut (bndOf Ev) G k hg
      exact hcFirst k G hA h'.1 h'.2
    | bind =>
      exact bindJ_cover U key domain hs hL (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut Ev Xw G k hg
    | later => exact hcLater k G hA (not_not.mp hg)
    | m => exact hcM k G hA (not_not.mp hg)
    | sc => exact hcSc k G hA (not_not.mp hg)
    | rel => exact hcRel k G hA hg
    | lk =>
      have h' := not_not.mp hg
      exact hcLk k G hA h'.1 h'.2
    | io =>
      have h' := Classical.not_imp.mp hg
      exact hcIO k G hA h'.1 (not_not.mp h'.2)

/-- **J'S RUN SOUNDNESS AT THE DEPLOYED RECEIPT VERIFIER (`verifyReceiptH` at `entryAt base domain key hw s`), the
final assembly skeleton**: `jrun_rel_inst5H` at
J's oracle replay `vOCJs` (budget `bVJ`), `56` counted positions from `hposN`, `εmax := max (sumRB ε) (sumT ε)`
(`CBForest.hF_JB`), the event family `evWin`, the split `bndOf`, the covers `haccJ`. Every remaining input is named. -/
theorem jrun_JH (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) {Hdr : Type} (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    -- the installed record's oracle-replay components
    (hdr : List Op) (cx0 : IncCtx) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut)
    -- the forest data
    {ι It : Type} [DecidableEq ι] (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It)
    (Wd : Wins JWin5 ι It (QB L) Dig (List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (cR cT : ι) (hRT : cR ≠ cT) (hroot : ∀ w, Wd.root w = rtJ cR cT w) (ε : JWin5 → ℝ≥0∞)
    (he : ∀ w τ it, Wd.e w τ it ≤ ε w)
    (hdis : ∀ (τ : List (It × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR → sgJ w = some a →
      sgJ w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap Stp.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (Stp.wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ Stp.ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (It × Dig)) (qs : List (QB L)),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List Dig),
          (Wd.St w P (τ ++ Stp.ents it ds) ↔ Wd.St w P' (τ ++ Stp.ents it ds)))
    (hcov : ∀ w o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap Stp.items))
    (chs : (List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) → List (ι × List It))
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
      vTotF C Stp Wd G [] (rep G ++ chs ((Adv.bind (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G))
        ≤ Bv)
    -- J's relation's data
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    -- the bridge and the IO claims
    (hBr : JcBrH key domain (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) bi fH)
    (hcsIO : JcCsIOD U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X bi)
    -- the side events and the per-kind covers (at `Ev := evWin C Stp Wd (runP Adv vOCJs …) chs`)
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (hcCen : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .census) G
        ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G → lkIn G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G → lkOut G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G →
      ¬ bndOf (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) k.1 G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (bi k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (bi k.1) fH G) G → ¬ hlp k.1 G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (bi k.1) fH G) (X G) G →
      evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V (entryAt base domain key hw s) (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
          bi InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * max (sumRB ε) (sumT ε) + ((56 : ℕ) : ℝ≥0∞) * max (sumRB ε) (sumT ε) + Bv
        + collBound (qa + bVJ hdr p V J nB cfg F + nV) Dig
        + collBound (qa + bVJ hdr p V J nB cfg F + nV + 1) Dig + ∑ w, prH (Xw w) :=
  jrun_rel_inst5H U hU key domain hs hL V (entryAt base domain key hw s) Ic C Stp Wd (max (sumRB ε) (sumT ε))
    (hF_JB Wd cR cT hRT hroot ε he hdis) hround hstab hcov chs hwin ℓ hℓ nV hnV Adv qa hA
    (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) (bVJ hdr p V J nB cfg F)
    (vOCJs_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) rep hℓr
    (XpOf C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposN) 56
    (hpos_of_posN C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposN).1
    (hpos_of_posN C Stp rep 56 Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) hposN).2
    hrep Bv hB ev X fams hFm hW h24 bi fH InSat OutSat π ix hlp lkIn lkOut
    (bndOf (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)) hBr hcsIO
    (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) Xw
    (fun w G h => evWin_hEv C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs w G h)
    (haccJH U key domain hs hL V (entryAt base domain key hw s) Ic Adv ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
      (evWin C Stp Wd (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) Xw
      hcCen hcInLk hcInSd hcOutLk hcOutSd hcFirst hcLater hcM hcSc hcRel hcLk hcIO)

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): the 213 windows; the entry computed at the oracle carries the
deployed start at every oracle and no constant transcript does (`WireVerifyH`'s fixtures); the bound's engine at
`RelInstR`'s fixture (an event member at `RunFS.tfH`, evaluated bound `19/64 < 1`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := Fintype.card JWin5 = 213
    ∧ (∀ (base : Entry (Layout Unit)) (H' : HIn → Dig),
      (entryAt base [] none id fxStmtW H').transcript = some (ZK60.ProtocolClassify.clsStart [] none id H' fxStmtW))
    ∧ (∀ t : Tr, ¬ ∀ d : Dig, t = ZK60.ProtocolClassify.clsStart [] none id (fun _ => d) fxStmtW)
    ∧ (True ∧ ¬ ∀ w, ¬ fxEvR w H)
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) + ∑ _w : Bool, prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => False) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, WinRun.wv_hF, jwin5_card, fxAt_some, fxConst_fail, fxCoverR_member, fxCoverR_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinJH
