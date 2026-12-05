/-
D102 step 7, J7 closure (the coordinator's ruling on the window-cores lane's FINDING 7, option (a)): **J's window
family with TWO windows per stage** (a LogUp window and a slots + define draws union window, IN-C and OUT-C), the
composition to J's relation, and J's run soundness at the installed receipt verifier over the 187 windows.
`RelInst.lean`, `RelInstR.lean` and `RelInstB.lean` stay as gated.

The run-level windows grow from `RelInst.JStW` (census, IN-C, OUT-C) to `JStW4` (census, IN-C LogUp, IN-C slots +
define, OUT-C LogUp, OUT-C slots + define); with block `k`'s seven windows, `JWin4 := JStW4 ⊕ (Fin blocks × JBW)`
has `5 + 26 · 7 = 187` windows (`jwin4_card`). The good predicates follow the window-cores lane's per-window form
(`WinCvStL.stSplit_good`): with `StRefIn` the refused IN-C relation on an accepted run with a true census
(`RunAcc ∧ CensusOK ∧ ¬ InSat`) and `lkIn` the IN-C LogUp window's event (at assembly `WinStL.EvStLkJ` at IN-C's
LogUp start),

* `jwGood4 (.inl .inLk) := ¬ (StRefIn ∧ lkIn)`, `jwGood4 (.inl .inSd) := ¬ (StRefIn ∧ ¬ lkIn)` (OUT-C the same with
  `StRefOut`, `lkOut`); the census window as `RelInst.jwGood`; block windows as `RelInstB.jwGoodB hlp` (option (b)
  of FINDING 5);
* **`jwGoodB_of_good4`**: every window of the 187 good gives every window of `RelInstB`'s 185 good (the two stage
  windows give the stage's original good predicate by `WinCvStL.stSplit_good`), for ANY `lkIn`, `lkOut`, `hlp`;
* **`jrelD_of_good4`**: on an accepted run, every window good gives `JRelD`, every conjunct (through
  `RelInstB.jrelD_of_goodB`);
* the stage windows' cover shapes: `cb4_lk_cover` (the LogUp window not good gives its event; side event `False`),
  `cb4_sd_cover` (the union window not good gives the refused relation without the LogUp event: the input of
  `WinCvStL.stInSDCover` / `stOutSDCover`, whose side event is the stage's opening failure, charged once per stage);
* **`jrun_rel_inst4`**: `RelInstB.jrun_rel_instB` over `JWin4`: `Pr[verifyReceipt accepts ∧ ¬ JRelD]` is at most
  `qa·εmax + nX·εmax + B + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w)`, the
  per-window covers `hacc` at `jwGood4`.

No premise is added: `lkIn`, `lkOut`, `hlp` are any predicates (the composition holds for every one).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the stage split holds for every `Ref`, `Lk` (`WinCvStL.stSplit_good`);
failure fixture `fxSplit4`: at `Ref = Lk = True` the union window is good while `Ref` holds and the LogUp window is
not (so the LogUp window is needed and the union of the two still covers the case); the bound's engine
`RelInstR.run_sound_coverR` at `RelInstR`'s fixture: its event has a member at `RunFS.tfH` and the evaluated bound is
`19/64 < 1` (`RelInstR.fxCoverR_member`, `RelInstR.fxCoverR_bound_lt_one`); and `Fintype.card JWin4 = 187`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RelInstB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStL
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (prH_mono)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance verifyReceipt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (wvW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP InstAcc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AccT (verifyReceipt_adapt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JWin JStW JBW jwGood JRelD prH_rel_le iE iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstB (jwGoodB jrelD_of_goodB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (run_sound_coverR fxEvR fxCoverR_member fxCoverR_bound_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL (stSplit_good)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH JcCsIOD)
open scoped ENNReal

/-! ## 1. The window family with two windows per stage -/

/-- **The run-level windows, two per stage**: the census, IN-C's LogUp window, IN-C's slots + define draws union
window, OUT-C's LogUp window, OUT-C's slots + define draws union window. -/
inductive JStW4
  | census
  | inLk
  | inSd
  | outLk
  | outSd
  deriving DecidableEq

instance : Fintype JStW4 :=
  Fintype.ofList [.census, .inLk, .inSd, .outLk, .outSd] (fun w => by cases w <;> decide)

/-- **J's windows, two per stage**: the run-level ones and seven per block. -/
abbrev JWin4 := JStW4 ⊕ (Fin blocks × JBW)

/-- `5 + 26 · 7 = 187` windows. -/
theorem jwin4_card : Fintype.card JWin4 = 187 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rfl

/-! ## 2. The good predicates and the composition -/

section Comp

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig} (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
  (fams : List (ℕ × ℕ)) (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k))
  (fH : (HIn → Dig) → SrcC → FirstBlock FP) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ)
  (hlp : ℕ → (QB L → Dig) → Prop) (lkIn lkOut : (QB L → Dig) → Prop)

/-- **IN-C's refused relation**: the run accepts, the census is true and IN-C's relation fails (the negation of
`RelInst.jwGood (.inl .inS)`). -/
def StRefIn (G : QB L → Dig) : Prop :=
  RunAcc E R B I BT JT l segs G ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G

/-- **OUT-C's refused relation**: the run accepts, the census is true and OUT-C's relation fails. -/
def StRefOut (G : QB L → Dig) : Prop :=
  RunAcc E R B I BT JT l segs G ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G

/-- **Window `w` of the 187 is good at `G`**: the census as `RelInst.jwGood`; each stage's LogUp window excludes the
refused relation WITH its LogUp event, its slots + define union window the refused relation WITHOUT it; block windows
as `RelInstB.jwGoodB hlp`. -/
def jwGood4 : JWin4 → (QB L → Dig) → Prop
  | .inl .census, G => jwGood U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inl .census) G
  | .inl .inLk, G => ¬ (StRefIn U E R B I BT JT l segs ev X InSat G ∧ lkIn G)
  | .inl .inSd, G => ¬ (StRefIn U E R B I BT JT l segs ev X InSat G ∧ ¬ lkIn G)
  | .inl .outLk, G => ¬ (StRefOut U E R B I BT JT l segs ev X OutSat G ∧ lkOut G)
  | .inl .outSd, G => ¬ (StRefOut U E R B I BT JT l segs ev X OutSat G ∧ ¬ lkOut G)
  | .inr kw, G => jwGoodB U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp (.inr kw) G

/-- **Every window of the 187 good gives every window of `RelInstB`'s 185 good**, for any `lkIn`, `lkOut`, `hlp`: the
two windows of a stage give the stage's original good predicate (`WinCvStL.stSplit_good`). -/
theorem jwGoodB_of_good4 (G : QB L → Dig)
    (hg : ∀ w, jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut w G) :
    ∀ w : JWin, jwGoodB U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp w G := by
  rintro (c | kw)
  · cases c with
    | census => exact hg (.inl .census)
    | inS =>
      intro hacc hc
      by_contra hn
      exact stSplit_good (hg (.inl .inSd)) (hg (.inl .inLk)) ⟨hacc, hc, hn⟩
    | outS =>
      intro hacc hc
      by_contra hn
      exact stSplit_good (hg (.inl .outSd)) (hg (.inl .outLk)) ⟨hacc, hc, hn⟩
  · exact hg (.inr kw)

include hU in
/-- **THE COMPOSITION, two windows per stage**: on an accepted run, every window of the 187 good gives J's relation,
every conjunct (`RelInstB.jrelD_of_goodB`). -/
theorem jrelD_of_good4 (hBr : JcBrH key domain E R B I BT JT l segs bi fH)
    (hcsIO : JcCsIOD U key domain hs hL E R B I BT JT l segs ev X bi)
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (G : QB L → Dig) (hacc : RunAcc E R B I BT JT l segs G)
    (hg : ∀ w, jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut w G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X bi InSat OutSat π ix G :=
  jrelD_of_goodB U hU key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp hBr hcsIO hF hW h24
    G hacc (jwGoodB_of_good4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
      G hg)

/-- **The LogUp windows' covers** (side event `False`): IN-C's (resp. OUT-C's) LogUp window not good gives its
LogUp event. -/
theorem cb4_lk_cover (G : QB L → Dig) :
    (¬ jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
        (.inl .inLk) G → lkIn G)
      ∧ (¬ jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
        (.inl .outLk) G → lkOut G) :=
  ⟨fun h => (not_not.mp h).2, fun h => (not_not.mp h).2⟩

/-- **The union windows' cover inputs**: IN-C's (resp. OUT-C's) slots + define window not good gives the refused
relation (accepted, census true, relation false) without the LogUp event: the hypotheses `hnot` / `hnl` of
`WinCvStL.stInSDCover` / `stOutSDCover`. -/
theorem cb4_sd_cover (G : QB L → Dig) :
    (¬ jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
        (.inl .inSd) G →
      RunAcc E R B I BT JT l segs G ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G ∧ ¬ lkIn G)
      ∧ (¬ jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
        (.inl .outSd) G →
      RunAcc E R B I BT JT l segs G ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G ∧ ¬ lkOut G) :=
  ⟨fun h => let h' := not_not.mp h; ⟨h'.1.1, h'.1.2.1, h'.1.2.2, h'.2⟩,
   fun h => let h' := not_not.mp h; ⟨h'.1.1, h'.1.2.1, h'.1.2.2, h'.2⟩⟩

end Comp

/-! ## 3. At J's installed receipt verifier, event "J's relation fails", 187 windows -/

section Inst

variable {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart} {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's RUN SOUNDNESS AT THE INSTALLED RECEIPT VERIFIER, 187 windows**: `RelInstB.jrun_rel_instB` with the window
family `JWin4` (two windows per stage) and the per-window covers at `jwGood4 hlp lkIn lkOut`. -/
theorem jrun_rel_inst4 (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    {ι It α : Type} (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It) (Wd : Wins JWin4 ι It (QB L) Dig α)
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
    (lkIn lkOut : (QB L → Dig) → Prop)
    (hBr : JcBrH key domain (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) bi fH)
    (hcsIO : JcCsIOD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X bi)
    (Ev Xw : JWin4 → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP Adv vOC).run G)).take (Wd.s w)).flatMap Stp.items))
        ∧ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP Adv vOC).run G)).flatMap Stp.items)))
    (hacc : ∀ w G, InstAcc V Ic (Adv.run G) G →
      ¬ jwGood4 U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut w G → Ev w G ∨ Xw w G) :
    prH (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
          bi InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w) :=
  (prH_rel_le (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ())
      (JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        bi InSat OutSat π ix)
      (jwGood4 U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut)
      (fun G hv hg => jrelD_of_good4 U hU key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut hBr hcsIO hFm hW h24 G
        (verifyReceipt_adapt (liftH G) V Ic (Adv.run G) hv) hg)).trans
    (run_sound_coverR C Stp Wd εmax hF hround hstab hcov chs hwin ℓ hℓ nV hnV qa bV Adv hA vOC hv rep hℓr Xp nX hX
      hpos hrep Bv hB (fun G => verifyReceipt (liftH G) V (Adv.run G) = some ())
      (jwGood4 U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut) Ev Xw hEv
      (fun w G h hg => hacc w G (verifyReceipt_adapt (liftH G) V Ic (Adv.run G) h) hg))

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture (the LogUp window is needed)**: at `Ref = Lk = True` the union window's predicate
`¬ (Ref ∧ ¬ Lk)` holds while `Ref` holds, and the LogUp window's predicate `¬ (Ref ∧ Lk)` fails. -/
theorem fxSplit4 : ¬ (True ∧ ¬ True) ∧ True ∧ ¬ ¬ (True ∧ True) :=
  ⟨fun h => h.2 trivial, trivial, fun h => h ⟨trivial, trivial⟩⟩

/-- The component's non-vacuity (gate convention): the stage split for every `Ref`, `Lk`; the fixture where only the
LogUp window catches the refused relation; the 187 windows; the bound's engine at `RelInstR`'s fixture (an event
member at `RunFS.tfH`, evaluated bound `19/64 < 1`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := (∀ r l : Prop, ¬ (r ∧ ¬ l) → ¬ (r ∧ l) → ¬ r)
    ∧ (¬ (True ∧ ¬ True) ∧ True ∧ ¬ ¬ (True ∧ True))
    ∧ Fintype.card JWin4 = 187
    ∧ (True ∧ ¬ ∀ w, ¬ fxEvR w H)
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) + ∑ _w : Bool, prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => False) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, WinRun.wv_hF, fun _ _ => stSplit_good, fxSplit4, jwin4_card, fxCoverR_member, fxCoverR_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW
