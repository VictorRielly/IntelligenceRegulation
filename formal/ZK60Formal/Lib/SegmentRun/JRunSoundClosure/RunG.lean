/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108; D109: J v2 changes only the Merkle leaf): **the closed J7 run
bound generic in the verifier families and in the oracle replay pass**.

`FinJ4F.jrun_rel_inst5H4L`, `FinJ4.haccJH4` and `KnowJTB.jrun_JH4F_closed_cen_unitsB` are stated at J v1's installed
records `iEH eH`, `iR V Ic`, `iB V`, `iI V`, `iBT V`, `iJT V`, the acceptance `verifyReceiptH`, and the replay pass
`vOCJsF`. Their proofs read none of these beyond (i) acceptance implies `RunAcc` at the records (`verifyReceiptH_adapt`)
and (ii) the pass's query bound. This file states them over ANY signature `Sg`, ANY families `E R B I BT JT`, ANY
acceptance `Acc` with `hAcc : Acc G → RunAcc …`, and ANY pass `vOC` with a query bound `bV`, so that a verifier with a
different leaf rule (D109) and a pass with a richer output (the tower-record twin) instantiate the same chain:

* `haccJG`: the per-window covers give the window event or the side event (`haccJH4`'s case split, generic);
* `jrunRelG`: `Pr[Acc ∧ ¬ JRelD]` at the run engine's bound (`jrun_rel_inst5H4L`, generic);
* **`jrunClosedG`**: the closed run bound at J's numbers, with the census term left EXPLICIT:
  `Pr[Acc ∧ ¬ JRelD] ≤ qa·runQ·2^-128 + runCB Bd·2^-128 + Pr[RunAcc ∧ ¬ CensusOK]`
  (`KnowJTB.jrun_JH4F_closed_cen_unitsB` with `εCen := Pr[RunAcc ∧ ¬ CensusOK]`, so no premise states a bound).
* `εCenJ`, **`jrunClosedG_le`**: with a census bound `≤ εCenJ qa` (J v1's census part, `ConstJB.totJB_le`), the
  total is `ConstJB.εJB Bd qa`; at `Bd = 3909225842` that is J's constant (`7034763766·2^-128 + qa·totQ·2^-128`).

No premise carries a conclusion: `hAcc` is a fact of the verifier's deterministic computation; the census bound of
`jrunClosedG_le` is an argument of a corollary, not a field. Constant unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `qa = 0` the total `εJB 3909225842 0` is below `1`; failure control:
the D105 profile `εJ95` is at least `1` at `2^100` queries.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4F
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwinJTB
import ZK60Formal.Lib.SegmentRun.JTowerSound.CtInWR
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunG

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock Role BlockCfg)
open ZK60.ProtocolClassify (RtPart RtInc ClsHdrW ClsStmt prH_mono)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5 jwGood5 cb5_first_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT wdCT_inW_imp eSupJ eFL_wdCT_le_eSupJ eFL_wdCT_le hBL_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB εJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ capLJ bLJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (runCB rhsJ_unitsB hBRL_J_CTB εJB totJB_le εJB_NC_le_d105)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN XpOf hpos_of_posN)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin evWin_hEv bndOf bindJ_cover)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (vTotFL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ guessJ_prob_le)
open ZK60.Lib.SegmentRun.JTowerSound.CtInWR (ctInWR ctInWR_wdCT_disj)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4 jcBrHAt_of_base jrelD_b4_iff
  jrelD_of_good5At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F (run_sound_coverLR)
open scoped ENNReal

section G

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig}

/-! ## 1. The covers, generic in the families -/

/-- **`FinJ4.haccJH4` at any families**: the per-window covers give, on an accepted run with window `w` not good, the
window event or the side event. -/
theorem haccJG (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
    (Adv : OC (QB L) Dig (List Sg.Bytes))
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop) (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hcCen : ∀ G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      ¬ CensusOK E R B I BT JT blocks (fun G => Adv.run G) U ev X G →
      Ev (.inl .census) G ∨ Xw (.inl .census) G)
    (hcInLk : ∀ G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G → lkIn G →
      Ev (.inl .inLk) G ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      CensusOK E R B I BT JT blocks (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G → Ev (.inl .inSd) G ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G → lkOut G →
      Ev (.inl .outLk) G ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      CensusOK E R B I BT JT blocks (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G → Ev (.inl .outSd) G ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ bndOf Ev k.1 G →
      Ev (.inr (k, .first)) G ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      Ev (.inr (k, .later)) G ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      Ev (.inr (k, .m)) G ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      Ev (.inr (k, .sc)) G ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      Ev (.inr (k, .rel)) G ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      Ev (.inr (k, .lk)) G ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      Ev (.inr (k, .io)) G ∨ Xw (.inr (k, .io)) G) :
    ∀ w G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      ¬ jwGood5 U key domain hs hL E R B I BT JT blocks (fun G => Adv.run G) ev X
        fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut (bndOf Ev) w G → Ev w G ∨ Xw w G := by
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
      have h' := cb5_first_cover U key domain hs hL E R B I BT JT blocks
        (fun G => Adv.run G) ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut (bndOf Ev) G k
        hg
      exact hcFirst k G hA h'.1 h'.2
    | bind =>
      exact bindJ_cover U key domain hs hL E R B I BT JT blocks
        (fun G => Adv.run G) ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut Ev Xw G k hg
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

/-! ## 2. The run engine, generic in the families and the acceptance -/

/-- **`FinJ4F.jrun_rel_inst5H4L` at any families and any acceptance `Acc` that implies `RunAcc`**: the probability
that `Acc` holds while J's relation fails is at most the run engine's bound. -/
theorem jrunRelG (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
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
    (Adv : OC (QB L) Dig (List Sg.Bytes)) (qa : ℕ) (hA : Adv.Bounded qa)
    (vOC : List Sg.Bytes → OC (QB L) Dig α) (bV : ℕ) (hv : ∀ b, (vOC b).Bounded bV)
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
    (hBr : JcBrH key domain E R B I BT JT blocks (fun G => Adv.run G) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL E R B I BT JT blocks (fun G => Adv.run G) ev X b4)
    (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP Adv vOC).run G)).take (Wd.s w)).flatMap Stp.items))
        ∧ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP Adv vOC).run G)).flatMap Stp.items)))
    (hacc : ∀ w G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      ¬ jwGood5 U key domain hs hL E R B I BT JT blocks (fun G => Adv.run G) ev X
        fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut bnd w G → Ev w G ∨ Xw w G)
    (Acc : (QB L → Dig) → Prop) (hAcc : ∀ G, Acc G → RunAcc E R B I BT JT blocks (fun G => Adv.run G) G) :
    let εmax := max (sumSg (rtJ cR cT) sgJB ε cR) (bFst + bLat)
    prH (fun G : QB L → Dig => Acc G
        ∧ ¬ JRelD U key domain hs hL E R B I BT JT blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w) + prH Xg := by
  intro εmax
  refine (RelInst.prH_rel_le (fun G : QB L → Dig => Acc G)
      (JRelD U key domain hs hL E R B I BT JT blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix)
      (fun w G => jwGood5 U key domain hs hL E R B I BT JT blocks
        (fun G => Adv.run G) ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut bnd w G)
      (fun G hv hg => (jrelD_b4_iff U key domain hs hL E R B I BT JT blocks
        (fun G => Adv.run G) ev X b4 InSat OutSat π ix G).mp
        (jrelD_of_good5At U hU key domain hs hL E R B I BT JT blocks
          (fun G => Adv.run G) ev X (jb4At key domain hs hL b4 G) fH fams InSat OutSat π ix hlp lkIn lkOut bnd G
          (jcBrHAt_of_base key domain hs hL E R B I BT JT blocks (fun G => Adv.run G) b4 fH hBr G)
          (hcsIO G) hFm hW h24 (hAcc G hv) hg))).trans ?_
  exact run_sound_coverLR C Stp (wdCT Wd ctP) (eSupJ Wd cR cT)
    (eFL_wdCT_le_eSupJ cR cT hRT Wd hroot ctP hdisj) εmax
    (eFL_wdCT_le cR cT hRT Wd hroot ctP hdisj ε he hdis bFst bLat hFst hLat)
    (fun w P τ it hin => hround w P τ it (wdCT_inW_imp Wd ctP w P τ hin))
    (fun w H P P' τ qs hc hin => hstab w H P P' τ qs hc (wdCT_inW_imp Wd ctP w P τ hin))
    chs hwin ℓ hℓ nV hnV qa bV Adv hA vOC hv rep hℓr Xp nX hX hpos hrep Bv hB Xg hcovL
    (fun G => Acc G)
    (fun w G => jwGood5 U key domain hs hL E R B I BT JT blocks
      (fun G => Adv.run G) ev X fams (jb4At key domain hs hL b4 G) fH InSat OutSat π ix hlp lkIn lkOut bnd w G)
    Ev Xw hEv (fun w G h hg => hacc w G (hAcc G h) hg)

end G

/-! ## 3. The closed run bound at J's numbers, census term explicit -/

section C

variable {K' : Type} [Field K'] [Algebra GF K'] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig}

open Classical in
/-- **THE CLOSED J7 RUN BOUND, GENERIC IN THE VERIFIER FAMILIES AND THE REPLAY PASS**
(`KnowJTB.jrun_JH4F_closed_cen_unitsB` over any `E R B I BT JT`, any acceptance `Acc` implying `RunAcc`, any pass
`vOC` with query bound `bV`): at most `qa·runQ·2^-128 + runCB Bd·2^-128 + Pr[RunAcc ∧ ¬ CensusOK]`. -/
theorem jrunClosedG (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    (Rm : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
    {α : Type} (vOC : List Sg.Bytes → OC (QB L) Dig α) (bV : ℕ) (hv : ∀ b, (vOC b).Bounded bV)
    {ι : Type} [DecidableEq ι] (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : RunFS.Wins JWin5 ι (ForestJ.ItF Rm Ks L) (QB L) Dig α)
    (cR cT cA cP : ι) (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hroot : ∀ w, Wd.root w = CBForest.rtJ cR cT w)
    (he : ∀ w τ it, Wd.e w τ it ≤ εJ w)
    (hdis : ∀ (τ : List (ForestJ.ItF Rm Ks L × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
      sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (iP iA f : ℕ) (lbl : List UInt8) (lo hi : ℕ → ℕ) (hrg : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs' : List (ForestJ.ItF Rm Ks L), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((WinSt.stepsF Rm Ks L off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (WinSt.stepsF Rm Ks L off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ForestJ.ItF Rm Ks L × Dig)) (qs : List (QB L)),
      ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF Rm Ks L) (ds : List Dig),
        (Wd.St w P (τ ++ (WinSt.stepsF Rm Ks L off Wf hWf hW64).ents it ds) ↔
          Wd.St w P' (τ ++ (WinSt.stepsF Rm Ks L off Wf hWf hW64).ents it ds)))
    (chs : α → List (ι × List (ForestJ.ItF Rm Ks L)))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, RunFS.fLen (WinSt.stepsF Rm Ks L off Wf hWf hW64) (chs o) ≤ nV)
    (Adv : OC (QB L) Dig (List Sg.Bytes)) (qa : ℕ) (hA : Adv.Bounded qa)
    (hq64 : qa + bV + nV + 1 ≤ 2 ^ 64)
    (hR_hd : (QB L → Dig) → List (ForestJ.ItF Rm Ks L))
    (hT_hd hA_hd hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF Rm Ks L))
    (hpfx : ∀ G q, q ∈ chs ((Adv.bind vOC).run G) →
      ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items <+:
          r.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items)
    (hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      (q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (hposN : ∀ G, PosN (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64) G
      (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
      ((vOC (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      ∀ z ∈ OC.queries G (((ForestJ.forestJ Rm Ks L st hinj hst).toEnc q.1).chainOC
        (q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items)),
      z ∈ ((Adv.runLog G).2 ++ ((vOC (Adv.run G)).runLog G).2).map Prod.fst)
    (eFst eLat : List (ForestJ.ItF Rm Ks L × Dig) → ForestJ.ItF Rm Ks L → ℝ≥0∞)
    (heFst : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ G w, Wd.root w = cR →
      cW (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w)
    (bud : JWin5 → ℕ) (Bd : ℕ) (hbud : ∑ w, bud w ≤ Bd)
    (hbT : ∀ k : Fin blocks, bud (.inr (k, .first)) = budB .first ∧ bud (.inr (k, .later)) = budB .later)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (bud w : ℝ≥0∞) * uJ)
    (hTwF : ∀ G, ∀ k < blocks,
      ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc cT).vSumFrom eFst G []
        ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ)
    (hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc cT).vSumFrom eLat G []
      ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst)
        (OC.runLog H (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
          (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog H (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
      ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (Adv.bind vOC)) = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc (Wd.root w)).chainFrom H []
        (pre.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
      (wdCT Wd (fun k => ctInWR (ForestJ.forestJ Rm Ks L st hinj hst)
        (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK Rm Ks L off) iP iA f lbl cR lo hi k.1)).inW w P τ)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K') (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    (hBr : JcBrH key domain E R B I BT JT blocks (fun G => Adv.run G) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL E R B I BT JT blocks (fun G => Adv.run G) ev X b4)
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ)
    (hcInLk : ∀ G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G → lkIn G →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inl .inLk) G ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      CensusOK E R B I BT JT blocks (fun G => Adv.run G) U ev X G → ¬ InSat G → ¬ lkIn G →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inl .inSd) G ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G → lkOut G →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inl .outLk) G ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      CensusOK E R B I BT JT blocks (fun G => Adv.run G) U ev X G → ¬ OutSat G → ¬ lkOut G →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inl .outSd) G ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs) k.1 G →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inr (k, .first)) G ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inr (k, .later)) G ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inr (k, .m)) G ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inr (k, .sc)) G ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inr (k, .rel)) G ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inr (k, .lk)) G ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        Wd (runP Adv vOC) chs (.inr (k, .io)) G ∨ Xw (.inr (k, .io)) G)
    (Acc : (QB L → Dig) → Prop) (hAcc : ∀ G, Acc G → RunAcc E R B I BT JT blocks (fun G => Adv.run G) G) :
    prH (fun G : QB L → Dig => Acc G
        ∧ ¬ JRelD U key domain hs hL E R B I BT JT blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB Bd : ℕ) : ℝ≥0∞) * uJ
        + prH (fun G : QB L → Dig => RunAcc E R B I BT JT blocks (fun G => Adv.run G) G
          ∧ ¬ CensusOK E R B I BT JT blocks (fun G => Adv.run G) U ev X G) := by
  let C := ForestJ.forestJ Rm Ks L st hinj hst
  let Stp := WinSt.stepsF Rm Ks L off Wf hWf hW64
  let ctP : Fin blocks → List (QB L × Dig) → List (ForestJ.ItF Rm Ks L × Dig) → Prop :=
    fun k => ctInWR C (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK Rm Ks L off) iP iA f lbl cR lo hi k.1
  let Cm := runF C Stp (Adv.bind vOC) chs
  let Xg : (QB L → Dig) → Prop := fun G => FreshHitQ (guessTgtJ Rm Ks st hinj hst) (Cm.runLog G).2
  let CenBad : (QB L → Dig) → Prop := fun G =>
    RunAcc E R B I BT JT blocks (fun G => Adv.run G) G
    ∧ ¬ CensusOK E R B I BT JT blocks (fun G => Adv.run G) U ev X G
  let Xw' : JWin5 → (QB L → Dig) → Prop := fun w G =>
    if w = (.inl .census : JWin5) then CenBad G else Xw w G
  let rep : (QB L → Dig) → List (ι × List (ForestJ.ItF Rm Ks L)) :=
    fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks
  let Ev := evWin C Stp Wd (runP Adv vOC) chs
  have hdisj : ∀ k₁ k₂ P τ, ctP k₁ P τ → ctP k₂ P τ → k₁ = k₂ :=
    fun k₁ k₂ P τ h₁ h₂ => ctInWR_wdCT_disj C _ iP iA f lbl cR lo hi hrg k₁ k₂ P τ h₁ h₂
  have hTwF' : ∀ G, ∀ k < blocks, (C.toEnc cT).vSumFrom eFst G [] ((hT_hd G k).flatMap Stp.items)
      ≤ (budB .first : ℝ≥0∞) * uJ := by
    intro G k hk
    refine (hTwF G k hk).trans (le_of_eq ?_)
    simp only [capB, budB]; norm_num
  have hB : ∀ G : QB L → Dig,
      vTotFL C Stp (eSupJ Wd cR cT) G [] (rep G ++ chs ((Adv.bind vOC).run G)) ≤ ∑ w : JWin5, (bud w : ℝ≥0∞) * uJ :=
    hBL_pfx C Stp (eSupJ Wd cR cT) rep chs
      (fun G => (Adv.bind vOC).run G) (∑ w : JWin5, (bud w : ℝ≥0∞) * uJ) hpfx
      (fun G => hBRL_J_CTB C Stp Wd G cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks (le_refl _)
        hRT hAR hAT hPR hPT hroot eFst eLat heFst heLat bR (hRw G) bud hbT hRbud (hTwF' G) (hTwL G))
  have hCmB : Cm.Bounded (qa + bV + nV) :=
    ((hA.bind hv).bind (fun o => (forestOC_bounded C Stp (chs o)).mono (hnV o))).mono (by omega)
  have hXgB : prH Xg ≤ uJ := by
    refine (guessJ_prob_le Rm Ks st hinj hst Cm (qa + bV + nV) hCmB).trans ?_
    have hD : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
    unfold uJ
    rw [hD, inv_two_pow_eq]
    refine natCast_div_le_div (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero) ?_
    let T := qa + bV + nV
    have hT : T ≤ 2 ^ 64 := by omega
    have hT1 : T + 1 ≤ 2 ^ 64 := by omega
    calc T * (T + 1) * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hT hT1)
      _ = 1 * 2 ^ 256 := by norm_num
  have hXw_eq : ∀ w : JWin5, w ≠ .inl .census → Xw' w = Xw w := by
    intro w hw
    funext G
    simp only [Xw', ite_eq_right_iff]
    intro h
    exact False.elim (hw h)
  have hcCen' : ∀ G, RunAcc E R B I BT JT blocks (fun G => Adv.run G) G →
      ¬ CensusOK E R B I BT JT blocks (fun G => Adv.run G) U ev X G →
      Ev (.inl .census) G ∨ Xw' (.inl .census) G := by
    intro G hacc hnc
    simpa only [Xw', ↓reduceIte] using
      CBStg.cbCen_cover C Stp (runP Adv vOC) chs _ _ G hacc hacc hnc
  have hpp := hpos_of_posN C Stp rep 56 Adv vOC hposN
  have hacc := haccJG U key domain hs hL E R B I BT JT Adv ev X fams b4 fH InSat OutSat π ix hlp lkIn lkOut Ev Xw'
    hcCen'
    (fun G hacc hlk => by rw [hXw_eq _ (by decide)]; exact hcInLk G hacc hlk)
    (fun G hacc hcn hni hnl => by rw [hXw_eq _ (by decide)]; exact hcInSd G hacc hcn hni hnl)
    (fun G hacc hlk => by rw [hXw_eq _ (by decide)]; exact hcOutLk G hacc hlk)
    (fun G hacc hcn hno hnl => by rw [hXw_eq _ (by decide)]; exact hcOutSd G hacc hcn hno hnl)
    (fun k G hacc hfe hnb => by rw [hXw_eq _ (fun h => by cases h)]; exact hcFirst k G hacc hfe hnb)
    (fun k G hacc hle => by rw [hXw_eq _ (fun h => by cases h)]; exact hcLater k G hacc hle)
    (fun k G hacc hme => by rw [hXw_eq _ (fun h => by cases h)]; exact hcM k G hacc hme)
    (fun k G hacc hse => by rw [hXw_eq _ (fun h => by cases h)]; exact hcSc k G hacc hse)
    (fun k G hacc hre => by rw [hXw_eq _ (fun h => by cases h)]; exact hcRel k G hacc hre)
    (fun k G hacc hle hnl => by rw [hXw_eq _ (fun h => by cases h)]; exact hcLk k G hacc hle hnl)
    (fun k G hacc hie => by rw [hXw_eq _ (fun h => by cases h)]; exact hcIO k G hacc hie)
  have hmain := jrunRelG U hU key domain hs hL E R B I BT JT C Stp Wd cR cT hRT hroot εJ he hdis ctP hdisj
    ((capB .first : ℝ≥0∞) * uJ) ((capB .later : ℝ≥0∞) * uJ) (fun _ => le_rfl) (fun _ => le_rfl) hround hstab
    chs hwin ℓ hℓ nV hnV Adv qa hA vOC bV hv rep hℓr (XpOf C Stp rep 56 Adv vOC hposN) 56 hpp.1 hpp.2 hrep
    (∑ w : JWin5, (bud w : ℝ≥0∞) * uJ) hB Xg hcovL ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut
    (bndOf Ev) hBr hcsIO Ev Xw' (fun w G h => evWin_hEv C Stp Wd (runP Adv vOC) chs w G h) hacc Acc hAcc
  have hrhs := rhsJ_unitsB bud Bd hbud cR cT hRT qa bV nV hq64
    (∑ w : JWin5, (bud w : ℝ≥0∞) * uJ) le_rfl
    ((Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)))
    (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun w hw => ?_))) hSide
      rw [hXw_eq w (Finset.ne_of_mem_erase hw)])
    (prH Xg) hXgB
  have hsplit : (qa : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ∑ w : JWin5, (bud w : ℝ≥0∞) * uJ
      + collBound (qa + bV + nV) Dig
      + collBound (qa + bV + nV + 1) Dig
      + ∑ w : JWin5, prH (Xw' w)
      + prH Xg
    ≤ (qa : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ∑ w : JWin5, (bud w : ℝ≥0∞) * uJ
      + collBound (qa + bV + nV) Dig
      + collBound (qa + bV + nV + 1) Dig
      + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w))
      + prH Xg + prH CenBad := by
    rw [← Finset.add_sum_erase Finset.univ (fun w => prH (Xw' w)) (Finset.mem_univ (.inl .census))]
    have hcen0 : prH (Xw' (.inl .census)) ≤ prH CenBad := by
      simp only [Xw', ↓reduceIte]; exact le_rfl
    calc _ + (prH (Xw' (.inl .census)) + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)))
          + prH Xg
        = (_ + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)) + prH Xg)
          + prH (Xw' (.inl .census)) := by ring
      _ ≤ (_ + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)) + prH Xg) + prH CenBad :=
        add_le_add_right hcen0 _
  exact hmain.trans (hsplit.trans (add_le_add_left hrhs (prH CenBad)))

/-- **J v1's census part** (`ConstJB.totJB_le` at `qaL = qa`, no side event): the first joint rung's
`qa·fjQ + fjC` and the later rungs' `qa·capLJ + bLJ + 18`, in units of `2^-128`. -/
noncomputable def εCenJ (q : ℕ) : ℝ≥0∞ :=
  (q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ
    + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ)

/-- **The run part plus the census part is `εJB Bd`.** -/
theorem runCen_le_εJB (Bd qa : ℕ) :
    (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB Bd : ℕ) : ℝ≥0∞) * uJ + εCenJ qa ≤ εJB Bd qa := by
  have h := totJB_le Bd qa qa le_rfl 0
  rw [add_zero, add_zero] at h
  unfold εCenJ
  exact h

end C

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): at `qa = 0` the generic chain's total at J's corrected budget is
below `1`; failure control: D105's profile bound is at least `1` at `2^100` queries. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 0
  honestAccepts q := εJB 3909225842 q < 1 ∧ 1 ≤ TwinJT.εJ95 (2 ^ 100)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, (TwinJTB.εJB_NC_le_εJ95 le_rfl).trans_lt TwinJT.εJ95_lt_one, TwinJT.one_le_εJ95_of_ge le_rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunG
