/-
D102 step 7, J7 closure: **J's run soundness at the installed receipt verifier with the refined charge**
(`ChgJ.run_chain_sound_FR`) **and per-window side events** (the window-cores lane's finding on covers whose J6 bound
has an extraction or decoder side term, recommended option (a)). `AsmInst.lean` and `RelInst.lean` stay as gated.

* **`run_sound_coverR`** (generic): `AsmInst.run_sound_cover` at the run prover `runP A V` with the refined charge
  (the component's queries cost `εmax` only at its `nX` counted positions; replayed steps once inside `B`) and with
  each window's cover landing in its window event OR its side event `Xw w` (`hacc`); the bound adds `∑ w, prH (Xw w)`
  (each `Xw w` bounded by its own lemma, e.g. `JBlockM.extract_fail_jm` for `M`'s extraction).
* **`jrun_rel_instR`**: `RelInst.jrun_rel_inst` restated: `Pr[verifyReceipt accepts ∧ ¬ JRelD]` is at most
  `qa·εmax + nX·εmax + B + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w)`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `run_sound_coverR` at `ChgJ`'s fixture (`RunFS.tf`, `WinRun`'s
overlapping windows, prover `tfA` then the empty component) with acceptance `True`, the window events themselves and
no side event (`fxCoverR`); the event (some window fires) has a member at `RunFS.tfH` (`fxCoverR_member`) and the
evaluated bound is `19/64 < 1` (`fxCoverR_bound_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChgJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RelInst

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (prH_mono)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance verifyReceipt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (wvW wv_hF wv_round wv_hcov wv_hwin wv_hB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt run_chain_sound_FR fxR_event fxR_bound_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP InstAcc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AccT (verifyReceipt_adapt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JWin jwGood JRelD jrelD_of_good prH_rel_le iE iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH JcCsIOD)
open ZK60.Lib (oneSteps)
open scoped ENNReal

/-! ## 1. Generic -/

section Core

variable {W ι It Q D α β : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

theorem prH_orR_le (P R : (Q → D) → Prop) : prH (fun H => P H ∨ R H) ≤ prH P + prH R := by
  unfold prH
  exact MeasureTheory.measure_union_le {H | P H} {H | R H}

theorem prH_exists_le (Xw : W → (Q → D) → Prop) : prH (fun H => ∃ w, Xw w H) ≤ ∑ w, prH (Xw w) := by
  unfold prH
  calc (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | ∃ w, Xw w H}
      ≤ (PMF.uniformOfFintype (Q → D)).toOuterMeasure (⋃ w, {H | Xw w H}) :=
        MeasureTheory.measure_mono (fun H ⟨w, h⟩ => Set.mem_iUnion.mpr ⟨w, h⟩)
    _ ≤ ∑ w, (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | Xw w H} :=
        MeasureTheory.measure_iUnion_fintype_le _ _

/-- **J's run soundness by windows with the refined charge and side events (generic).** -/
theorem run_sound_coverR (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))}
        ≤ Wd.e w τ it)
    (hstab : ∀ w (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List D),
          (Wd.St w P (τ ++ S.ents it ds) ↔ Wd.St w P' (τ ++ S.ents it ds)))
    (hcov : ∀ w o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap S.items))
    (chs : α → List (ι × List It))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen S (chs o) ≤ nV)
    (qa bV : ℕ) (A : OC Q D β) (hA : A.Bounded qa) (V : β → OC Q D α) (hV : ∀ b, (V b).Bounded bV)
    (rep : (Q → D) → List (ι × List It)) (hℓr : ∀ H, ∀ p ∈ rep H, (p.2.flatMap S.items).length ≤ ℓ)
    (X : (Q → D) → Finset ℕ) (nX : ℕ) (hX : ∀ H, (X H).card ≤ nX)
    (hpos : ∀ H t e, ((V (A.run H)).runLog H).2[t]? = some e → C.ldec e.1 = none ∨ t ∈ X H
      ∨ RepAt C S H (rep H) ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2.take t) e.1)
    (hrep : ∀ H, ∀ q ∈ rep H, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)),
      z ∈ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2).map Prod.fst)
    (B : ℝ≥0∞) (hB : ∀ H : Q → D, vTotF C S Wd H [] (rep H ++ chs ((A.bind V).run H)) ≤ B)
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
        + collBound (qa + bV + nV + 1) D + ∑ w, prH (Xw w) := by
  classical
  have hmain := run_chain_sound_FR C S Wd εmax hF hround hstab hcov chs hwin ℓ hℓ nV hnV qa bV A hA V hV rep hℓr
    X nX hX hpos hrep B hB
  calc prH (fun H => Acc H ∧ ¬ ∀ w, GoodW w H)
      ≤ prH (fun H => (∃ w, ¬ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
            ((C.toEnc (Wd.root w)).chainFrom H []
              (((Wd.heads w ((A.bind V).run H)).take (Wd.s w)).flatMap S.items))
          ∧ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
            ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w ((A.bind V).run H)).flatMap S.items)))
          ∨ ∃ w, Xw w H) := prH_mono (fun H hH => by
        obtain ⟨hac, hng⟩ := hH
        obtain ⟨w, hw⟩ := not_forall.mp hng
        rcases hacc w H hac hw with he | hx
        · exact Or.inl ⟨w, hEv w H he⟩
        · exact Or.inr ⟨w, hx⟩)
    _ ≤ _ := (prH_orR_le _ _).trans (add_le_add hmain (prH_exists_le Xw))

end Core

/-! ## 2. At J's installed receipt verifier, event "J's relation fails" -/

section Inst

variable {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart} {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's RUN SOUNDNESS AT THE INSTALLED RECEIPT VERIFIER, refined charge and side events**: the probability that
`WireVerify.verifyReceipt` accepts the run adversary's frames while J's relation `JRelD` fails is at most
`qa·εmax + nX·εmax + B + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w)`. -/
theorem jrun_rel_instR (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    {ι It α : Type} (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It) (Wd : Wins JWin ι It (QB L) Dig α)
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
    -- the refined charge (`ChgJ.run_chain_sound_FR`)
    (rep : (QB L → Dig) → List (ι × List It)) (hℓr : ∀ G, ∀ q ∈ rep G, (q.2.flatMap Stp.items).length ≤ ℓ)
    (Xp : (QB L → Dig) → Finset ℕ) (nX : ℕ) (hX : ∀ G, (Xp G).card ≤ nX)
    (hpos : ∀ G t e, ((vOC (Adv.run G)).runLog G).2[t]? = some e → C.ldec e.1 = none ∨ t ∈ Xp G
      ∨ RepAt C Stp G (rep G) ((Adv.runLog G).2 ++ ((vOC (Adv.run G)).runLog G).2.take t) e.1)
    (hrep : ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((Adv.runLog G).2 ++ ((vOC (Adv.run G)).runLog G).2).map Prod.fst)
    (Bv : ℝ≥0∞) (hB : ∀ G : QB L → Dig, vTotF C Stp Wd G [] (rep G ++ chs ((Adv.bind vOC).run G)) ≤ Bv)
    -- J's relation and its windows (`jrun_knowledge_H`'s data)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ)
    (hBr : JcBrH key domain (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) bi fH)
    (hcsIO : JcCsIOD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X bi)
    -- the window events, the side events and the per-window covers
    (Ev Xw : JWin → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP Adv vOC).run G)).take (Wd.s w)).flatMap Stp.items))
        ∧ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP Adv vOC).run G)).flatMap Stp.items)))
    (hacc : ∀ w G, InstAcc V Ic (Adv.run G) G →
      ¬ jwGood U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix w G → Ev w G ∨ Xw w G) :
    prH (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
          bi InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w) :=
  (prH_rel_le (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ())
      (JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        bi InSat OutSat π ix)
      (jwGood U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix)
      (fun G hv hg => jrelD_of_good U hU key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams bi fH InSat OutSat π ix hBr hcsIO hFm hW h24 G
        (verifyReceipt_adapt (liftH G) V Ic (Adv.run G) hv) hg)).trans
    (run_sound_coverR C Stp Wd εmax hF hround hstab hcov chs hwin ℓ hℓ nV hnV qa bV Adv hA vOC hv rep hℓr Xp nX hX
      hpos hrep Bv hB (fun G => verifyReceipt (liftH G) V (Adv.run G) = some ())
      (jwGood U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix) Ev Xw hEv
      (fun w G h hg => hacc w G (verifyReceipt_adapt (liftH G) V Ic (Adv.run G) h) hg))

end Inst

/-! ## 3. Non-vacuity -/

section Fix

/-- The fixture's window event (as `ChgJ`'s): window `w` doomed after its start, alive at its end. -/
def fxEvR (w : Bool) (H : Bool ⊕ (Fin 64 × Bool) → Fin 64) : Prop :=
  ¬ wvW.St w ((runF tf (oneSteps Bool) (runP tfA fun o => OC.ret o) tfChs).runLog H).2
      ((tf.toEnc (wvW.root w)).chainFrom H []
        (((wvW.heads w ((runP tfA fun o => OC.ret o).run H)).take (wvW.s w)).flatMap (oneSteps Bool).items))
    ∧ wvW.St w ((runF tf (oneSteps Bool) (runP tfA fun o => OC.ret o) tfChs).runLog H).2
      ((tf.toEnc (wvW.root w)).chainFrom H []
        ((wvW.heads w ((runP tfA fun o => OC.ret o).run H)).flatMap (oneSteps Bool).items))

/-- **`run_sound_coverR` at the fixture**: acceptance `True`, good = the window event does not fire, no side event. -/
theorem fxCoverR :
    prH (fun H => True ∧ ¬ ∀ w, ¬ fxEvR w H)
      ≤ ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
        + collBound (1 + 0 + 3 + 1) (Fin 64) + ∑ _w : Bool, prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => False) :=
  run_sound_coverR tf (oneSteps Bool) wvW tfE wv_hF
    (fun w P τ it _ _ hns => wv_round w P τ it hns)
    (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩) wv_hcov tfChs wv_hwin 2 tf_hℓ 3 tf_hnV
    1 0 tfA tfA_bounded (fun o => OC.ret o) (fun _ => trivial) (fun _ => []) (fun _ _ hp => absurd hp (by simp))
    (fun _ => ∅) 0 (fun _ => le_rfl)
    (fun H t e he => absurd he (by simp [OC.runLog]))
    (fun _ _ hq => absurd hq (by simp))
    (tfE + tfE) (fun H => by rw [List.nil_append]; exact wv_hB H _)
    (fun _ => True) (fun w H => ¬ fxEvR w H) fxEvR (fun _ _ => False) (fun _ _ h => h)
    (fun w H _ hg => Or.inl (not_not.mp hg))

/-- **The event has a member** at `RunFS.tfH` (window `true` fires, `ChgJ.fxR_event`). -/
theorem fxCoverR_member : True ∧ ¬ ∀ w, ¬ fxEvR w tfH := by
  refine ⟨trivial, fun h => ?_⟩
  obtain ⟨w, hw⟩ := fxR_event
  exact h w hw

/-- **The evaluated bound is below `1`**: the side-event sum is `0`, the rest `19/64`. -/
theorem fxCoverR_bound_lt_one :
    ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) + ∑ _w : Bool, prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => False)
      < 1 := by
  have h0 : ∀ w : Bool, prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => False) = 0 := fun _ => by
    unfold prH
    rw [Set.ofPred_false]
    exact MeasureTheory.measure_empty
  rw [Finset.sum_congr rfl (fun w _ => h0 w), Finset.sum_const_zero, add_zero]
  exact fxR_bound_lt_one

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := (True ∧ ¬ ∀ w, ¬ fxEvR w H)
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) + ∑ _w : Bool, prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => False) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, wv_hF, fxCoverR_member, fxCoverR_bound_lt_one⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR
