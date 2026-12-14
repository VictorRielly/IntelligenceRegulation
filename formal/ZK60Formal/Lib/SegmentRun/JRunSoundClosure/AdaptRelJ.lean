/-
Profile J (`w16b6j-dev-v1`) run soundness for an ADAPTIVELY CHOSEN statement, step 1: **J's relation layer over
oracle-indexed families**.

`FinJ4F.jrun_rel_inst5H4L` fixes the public instance `V` and the entry `eH`, so the statement is chosen before the
oracle is sampled. Everything it uses below the deployed receipt verifier is already pointwise in the oracle `G`:
`RunAcc`, `JRelD`, `jwGood5`, `JcBrH`, `JcCsIO4` and `FinJ4.jrelD_of_good5At` take families `E R B I BT JT segs`
indexed by `G` and read them at `G` only; `FinJ4F.run_sound_coverLR` is generic in the prover's output type and the
verifier. This file states that layer for arbitrary families:

* `hacc5_gen`: `FinJ4.haccJH4`'s case split over any families (the per-kind covers give the window covers);
* **`jrun_rel_genL`**: `jrun_rel_inst5H4L` for any families, any acceptance event `Acc` that implies `RunAcc`, any
  prover `A : OC _ _ β` and verifier `vOC : β → OC _ _ α`;
* the adaptive families: for a prover `A` returning a statement `σ` and frames, `aE aR aB aI aBT aJT aSegs` read the
  statement `(A.run G).1` at each oracle (`aE A eHs G = iEH (eHs (A.run G).1) G`, ...), and `aAcc` is the deployed
  receipt verifier at that statement; `aRunAcc_of_acc` is `verifyReceiptH_adapt` at each oracle.

At a prover that always returns the same statement the adaptive families ARE the fixed ones
(`aE_const`, `aR_const`): the adaptive statement generalises the fixed one.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `QRangeJ`'s numeric fixture (the run bound strictly below `1` at
`qa = 2^70`, at least `1` at `qa = 2^100`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4F
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QRangeJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock Role BlockCfg)
open ZK60.ProtocolClassify (RtPart RtInc ClsHdrW ClsStmt prH_mono)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5 jwGood5 cb5_first_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT wdCT_inW_imp eSupJ eFL_wdCT_le_eSupJ eFL_wdCT_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4 jrelD_of_good5At jcBrHAt_of_base
  jrelD_b4_iff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F (run_sound_coverLR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH iEH verifyReceiptH_adapt)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (bndOf bindJ_cover)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (WinsL vTotFL)
open scoped ENNReal

/-! ## 1. J's relation layer over arbitrary families -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig} (U : K) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
  (segs : (QB L → Dig) → List Sg.Bytes)

/-- **The covers at any families** (`FinJ4.haccJH4`'s case split with the families free): one acceptance premise per
cover; block events at `jcAtH (jb4At … G k) fH G`, the slots' event at `(jcAt4H (b4 k) fH G).atG … G`. -/
theorem hacc5_gen
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop) (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hcCen : ∀ G, RunAcc E R B I BT JT blocks segs G →
      ¬ CensusOK E R B I BT JT blocks segs U ev X G → Ev (.inl .census) G ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, RunAcc E R B I BT JT blocks segs G → lkIn G → Ev (.inl .inLk) G ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc E R B I BT JT blocks segs G → CensusOK E R B I BT JT blocks segs U ev X G →
      ¬ InSat G → ¬ lkIn G → Ev (.inl .inSd) G ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc E R B I BT JT blocks segs G → lkOut G → Ev (.inl .outLk) G ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc E R B I BT JT blocks segs G → CensusOK E R B I BT JT blocks segs U ev X G →
      ¬ OutSat G → ¬ lkOut G → Ev (.inl .outSd) G ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks segs G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ bndOf Ev k.1 G →
      Ev (.inr (k, .first)) G ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks segs G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      Ev (.inr (k, .later)) G ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks segs G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      Ev (.inr (k, .m)) G ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks segs G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      Ev (.inr (k, .sc)) G ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks segs G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      Ev (.inr (k, .rel)) G ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks segs G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      Ev (.inr (k, .lk)) G ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks segs G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      Ev (.inr (k, .io)) G ∨ Xw (.inr (k, .io)) G) :
    ∀ w G, RunAcc E R B I BT JT blocks segs G →
      ¬ jwGood5 U key domain hs hL E R B I BT JT blocks segs ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat
        π ix hlp lkIn lkOut (bndOf Ev) w G → Ev w G ∨ Xw w G := by
  intro w G hA hg
  rcases w with s | ⟨k, j⟩
  · cases s with
    | census => exact hcCen G hA (Classical.not_imp.mp hg).2
    | inLk => exact hcInLk G hA (not_not.mp hg).2
    | inSd =>
      have h' := not_not.mp hg
      exact hcInSd G hA h'.1.2.1 h'.1.2.2 h'.2
    | outLk => exact hcOutLk G hA (not_not.mp hg).2
    | outSd =>
      have h' := not_not.mp hg
      exact hcOutSd G hA h'.1.2.1 h'.1.2.2 h'.2
  · cases j with
    | first =>
      have h' := cb5_first_cover U key domain hs hL E R B I BT JT blocks segs ev X fams
        (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut (bndOf Ev) G k hg
      exact hcFirst k G hA h'.1 h'.2
    | bind =>
      exact bindJ_cover U key domain hs hL E R B I BT JT blocks segs ev X fams (jb4At key domain hs hL b4 G) fH
        InSat OutSat π ix hlp lkIn lkOut Ev Xw G k hg
    | later => exact hcLater k G hA (not_not.mp hg)
    | m => exact hcM k G hA (not_not.mp hg)
    | sc => exact hcSc k G hA (not_not.mp hg)
    | rel => exact hcRel k G hA hg
    | lk =>
      have h' := not_not.mp hg
      exact hcLk k G hA h'.1 h'.2
    | io =>
      have h' := Classical.not_imp.mp hg
      exact hcIO k G hA (not_not.mp h'.2)

/-- **J'S RUN SOUNDNESS OVER ANY FAMILIES** (`FinJ4F.jrun_rel_inst5H4L` with the families, the acceptance event, the
prover's output type and the verifier free): if `Acc` implies `RunAcc` at every oracle, `Pr[Acc ∧ ¬ JRelD]` has
`run_sound_coverLR`'s bound. -/
theorem jrun_rel_genL (hU : U ^ 2 = algebraMap GF K 7)
    (Acc : (QB L → Dig) → Prop) (hAcc : ∀ G, Acc G → RunAcc E R B I BT JT blocks segs G)
    {ι It α β : Type} [DecidableEq ι] (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It)
    (Wd : Wins JWin5 ι It (QB L) Dig α)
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
    (A : OC (QB L) Dig β) (qa : ℕ) (hA : A.Bounded qa)
    (vOC : β → OC (QB L) Dig α) (bV : ℕ) (hv : ∀ b, (vOC b).Bounded bV)
    (rep : (QB L → Dig) → List (ι × List It)) (hℓr : ∀ G, ∀ q ∈ rep G, (q.2.flatMap Stp.items).length ≤ ℓ)
    (Xp : (QB L → Dig) → Finset ℕ) (nX : ℕ) (hX : ∀ G, (Xp G).card ≤ nX)
    (hpos : ∀ G t e, ((vOC (A.run G)).runLog G).2[t]? = some e → C.ldec e.1 = none ∨ t ∈ Xp G
      ∨ RepAt C Stp G (rep G) ((A.runLog G).2 ++ ((vOC (A.run G)).runLog G).2.take t) e.1)
    (hrep : ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((A.runLog G).2 ++ ((vOC (A.run G)).runLog G).2).map Prod.fst)
    (Bv : ℝ≥0∞) (hB : ∀ G : QB L → Dig,
      vTotFL C Stp (eSupJ Wd cR cT) G [] (rep G ++ chs ((A.bind vOC).run G)) ≤ Bv)
    (Xg : (QB L → Dig) → Prop)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ Xg H → NoCollL (OC.runLog H (runF C Stp (A.bind vOC) chs)).2 →
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.heads w (OC.run H (A.bind vOC)) = pre ++ it :: post →
      Wd.s w ≤ pre.length → τ = (C.toEnc (Wd.root w)).chainFrom H [] (pre.flatMap Stp.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: (OC.runLog H (runF C Stp (A.bind vOC) chs)).2 →
      (wdCT Wd ctP).inW w P τ)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop) (bnd : ℕ → (QB L → Dig) → Prop)
    (hBr : JcBrH key domain E R B I BT JT blocks segs (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL E R B I BT JT blocks segs ev X b4)
    (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C Stp (runP A vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP A vOC).run G)).take (Wd.s w)).flatMap Stp.items))
        ∧ Wd.St w ((runF C Stp (runP A vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP A vOC).run G)).flatMap Stp.items)))
    (hacc : ∀ w G, RunAcc E R B I BT JT blocks segs G →
      ¬ jwGood5 U key domain hs hL E R B I BT JT blocks segs ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat
        π ix hlp lkIn lkOut bnd w G → Ev w G ∨ Xw w G) :
    let εmax := max (sumSg (rtJ cR cT) sgJB ε cR) (bFst + bLat)
    prH (fun G : QB L → Dig => Acc G
        ∧ ¬ JRelD U key domain hs hL E R B I BT JT blocks segs ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w) + prH Xg := by
  intro εmax
  refine (RelInst.prH_rel_le Acc
      (JRelD U key domain hs hL E R B I BT JT blocks segs ev X (jb4Base b4) InSat OutSat π ix)
      (fun w G => jwGood5 U key domain hs hL E R B I BT JT blocks segs ev X fams (jb4At key domain hs hL b4 G) fH
        InSat OutSat π ix hlp lkIn lkOut bnd w G)
      (fun G hv hg => (jrelD_b4_iff U key domain hs hL E R B I BT JT blocks segs ev X b4 InSat OutSat π ix G).mp
        (jrelD_of_good5At U hU key domain hs hL E R B I BT JT blocks segs ev X (jb4At key domain hs hL b4 G) fH fams
          InSat OutSat π ix hlp lkIn lkOut bnd G
          (jcBrHAt_of_base key domain hs hL E R B I BT JT blocks segs b4 fH hBr G)
          (hcsIO G) hFm hW h24 (hAcc G hv) hg))).trans ?_
  exact run_sound_coverLR C Stp (wdCT Wd ctP) (eSupJ Wd cR cT)
    (eFL_wdCT_le_eSupJ cR cT hRT Wd hroot ctP hdisj) εmax
    (eFL_wdCT_le cR cT hRT Wd hroot ctP hdisj ε he hdis bFst bLat hFst hLat)
    (fun w P τ it hin => hround w P τ it (wdCT_inW_imp Wd ctP w P τ hin))
    (fun w H P P' τ qs hc hin => hstab w H P P' τ qs hc (wdCT_inW_imp Wd ctP w P τ hin))
    chs hwin ℓ hℓ nV hnV qa bV A hA vOC hv rep hℓr Xp nX hX hpos hrep Bv hB Xg hcovL Acc
    (fun w G => jwGood5 U key domain hs hL E R B I BT JT blocks segs ev X fams (jb4At key domain hs hL b4 G) fH
      InSat OutSat π ix hlp lkIn lkOut bnd w G)
    Ev Xw hEv (fun w G h hg => hacc w G (hAcc G h) hg)

end Gen

/-! ## 2. The adaptive families -/

section Adapt

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {σ : Type}
  (Vs : σ → PublicInstance PB) (eHs : σ → (HIn → Dig) → Entry (Layout PB))
  (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
  (A : OC (QB L) Dig (σ × List (List UInt8)))

/-- The entry at the prover's statement, read at the oracle. -/
def aE : (QB L → Dig) → Entry (SigJ PB Vi p) := fun G => iEH (Vi := Vi) (p := p) (eHs (A.run G).1) G

/-- The run record at the prover's statement. -/
def aR : (QB L → Dig) → RunSteps (SigJ PB Vi p) := fun G => iR (Vs (A.run G).1) (Ics (A.run G).1) G

/-- The block record at the prover's statement. -/
def aB : (QB L → Dig) → BlockSteps (SigJ PB Vi p) := fun G => iB (Vi := Vi) (p := p) (Vs (A.run G).1) G

/-- The stage record at the prover's statement. -/
def aI : (QB L → Dig) → StageSteps (SigJ PB Vi p) := fun G => iI (Vi := Vi) (p := p) (Vs (A.run G).1) G

/-- The block tower at the prover's statement. -/
def aBT : (QB L → Dig) → ZK60.B6b.BlockTowerIface (SigJ PB Vi p).TS (SigJ PB Vi p).CS (SigJ PB Vi p).Dig
    (SigJ PB Vi p).SrcClaims (SigJ PB Vi p).TowerProof :=
  fun G => iBT (Vi := Vi) (p := p) (Vs (A.run G).1) G

/-- The joint tower at the prover's statement. -/
def aJT : (QB L → Dig) → ZK60.B6b.TowerIface (SigJ PB Vi p).TS (SigJ PB Vi p).CS (SigJ PB Vi p).Dig
    (SigJ PB Vi p).WideClaims (SigJ PB Vi p).JointProof :=
  fun G => iJT (Vi := Vi) (p := p) (Vs (A.run G).1) G

/-- The prover's frames. -/
def aSegs : (QB L → Dig) → List (List UInt8) := fun G => (A.run G).2

/-- **The deployed receipt verifier at the prover's own statement** accepts its frames. -/
def aAcc (G : QB L → Dig) : Prop :=
  verifyReceiptH (liftH G) (Vs (A.run G).1) (eHs (A.run G).1) (A.run G).2 = some ()

/-- **Acceptance at the prover's statement is `RunAcc` at the adaptive families** (`verifyReceiptH_adapt` at each
oracle, at the statement read there). -/
theorem aRunAcc_of_acc (G : QB L → Dig) (h : aAcc Vs eHs A G) :
    RunAcc (aE eHs A) (aR Vs Ics A) (aB (Vi := Vi) (p := p) Vs A) (aI (Vi := Vi) (p := p) Vs A)
      (aBT (Vi := Vi) (p := p) Vs A) (aJT (Vi := Vi) (p := p) Vs A) blocks (aSegs A) G :=
  verifyReceiptH_adapt (Vs (A.run G).1) (eHs (A.run G).1) (Ics (A.run G).1) (aSegs A) G h

/-- **At a constant statement the adaptive entry family is the fixed one.** -/
theorem aE_const (s0 : σ) (Adv : OC (QB L) Dig (List (List UInt8))) :
    aE (Vi := Vi) (p := p) eHs (Adv.bind fun fs => OC.ret (s0, fs)) = iEH (eHs s0) := by
  funext G
  unfold aE
  rw [OC.run_bind]
  rfl

/-- **At a constant statement the adaptive run family is the fixed one.** -/
theorem aR_const (s0 : σ) (Adv : OC (QB L) Dig (List (List UInt8))) :
    aR Vs Ics (Adv.bind fun fs => OC.ret (s0, fs)) = iR (Vs s0) (Ics s0) := by
  funext G
  unfold aR
  rw [OC.run_bind]
  rfl

end Adapt

/-! ## Non-vacuity -/

/-- The component's non-vacuity is the run bound's numeric fixture (`QRangeJ.nonVacuitySpec`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := QRangeJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := QRangeJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ
