/-
D102 step 7, J7 closure (Neon's ruling, option (b) on the window-cores lane's FINDING 5): **J's window family with the
helper define layers moved into the relation window**, the composition to J's relation, and J's run soundness at the
installed receipt verifier with it. `RelInst.lean` and `RelInstR.lean` stay as gated.

J's lookup event `evLk` splits into the helper define layers (which start after the H root's cut) and LogUp's own
rounds (before it); one window has one start. Option (b): the relation window also covers the helper event `hlp k`
(at assembly the window-cores lane's `EvHlpJ` at block `k`), the lookup window only the lookup event without it:

* **`jwGoodB hlp`**: as `RelInst.jwGood`, except `rel := ¬ evRel ∧ ¬ hlp k` and `lk := ¬ (evLk ∧ ¬ hlp k)`;
* `goodB_split` (`¬ r ∧ ¬ h` and `¬ (l ∧ ¬ h)` give `¬ r ∧ ¬ l`), **`jwGood_of_goodB`** (every narrowed window good
  gives every original window good, for ANY `hlp`), **`jrelD_of_goodB`** (on an accepted run, every narrowed window
  good gives `JRelD`, every conjunct, through `RelInst.jrelD_of_good`);
* **`jrun_rel_instB`**: `RelInstR.jrun_rel_instR` with the narrowed family: `Pr[verifyReceipt accepts ∧ ¬ JRelD]` is at
  most `qa·εmax + nX·εmax + B + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w)`,
  the per-window covers `hacc` now at `jwGoodB hlp`.

No premise is added: `hlp` is any predicate (the composition holds for every one); the covers that need it are the
window-cores lane's (`WinCvH.relHCover`, `lkLCover`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the split holds for every `r l h` (`goodB_split`); failure fixture
`fxNarrow`: at `l = h = True` the narrowed lookup window is good while the original one is not, and the narrowed
relation window is not good (the case moves to the relation window, so the narrowing is real and the union still
covers it); the bound's engine `RelInstR.run_sound_coverR` at `RelInstR`'s fixture: its event has a member at
`RunFS.tfH` and the evaluated bound is `19/64 < 1` (`RelInstR.fxCoverR_member`, `RelInstR.fxCoverR_bound_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RelInstR
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstB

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JWin JStW JBW jwGood JRelD jrelD_of_good prH_rel_le iE iR iB iI
  iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (run_sound_coverR fxEvR fxCoverR_member fxCoverR_bound_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH JcCsIOD)
open ZK60.Lib (oneSteps)
open scoped ENNReal

/-! ## 1. The narrowed window family and the composition -/

/-- **The split**: `¬ r ∧ ¬ h` and `¬ (l ∧ ¬ h)` give `¬ r ∧ ¬ l`. -/
theorem goodB_split {r l h : Prop} (hr : ¬ r ∧ ¬ h) (hl : ¬ (l ∧ ¬ h)) : ¬ r ∧ ¬ l :=
  ⟨hr.1, fun hl' => hl ⟨hl', hr.2⟩⟩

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
  (hlp : ℕ → (QB L → Dig) → Prop)

/-- **Window `w` is good at `G`, option (b)**: as `RelInst.jwGood`, except block `k`'s relation window also excludes
the helper event `hlp k` and its lookup window only the lookup event without it. -/
def jwGoodB : JWin → (QB L → Dig) → Prop
  | .inl c, G => jwGood U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix (.inl c) G
  | .inr (k, .first), G => jwGood U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inr (k, .first)) G
  | .inr (k, .later), G => jwGood U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inr (k, .later)) G
  | .inr (k, .m), G => jwGood U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inr (k, .m)) G
  | .inr (k, .sc), G => jwGood U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inr (k, .sc)) G
  | .inr (k, .rel), G => ¬ evRel U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G ∧ ¬ hlp k.1 G
  | .inr (k, .lk), G => ¬ (evLk U key domain hs hL fams k.1 (jcAtH (bi k.1) fH G) G ∧ ¬ hlp k.1 G)
  | .inr (k, .io), G => jwGood U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inr (k, .io)) G

/-- **Every narrowed window good gives every original window good**, for any helper event. -/
theorem jwGood_of_goodB (G : QB L → Dig)
    (hg : ∀ w, jwGoodB U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp w G) :
    ∀ w, jwGood U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix w G := by
  rintro (c | ⟨k, w⟩)
  · exact hg (.inl c)
  · cases w with
    | first => exact hg (.inr (k, .first))
    | later => exact hg (.inr (k, .later))
    | m => exact hg (.inr (k, .m))
    | sc => exact hg (.inr (k, .sc))
    | rel => exact (goodB_split (hg (.inr (k, .rel))) (hg (.inr (k, .lk)))).1
    | lk => exact (goodB_split (hg (.inr (k, .rel))) (hg (.inr (k, .lk)))).2
    | io => exact hg (.inr (k, .io))

include hU in
/-- **THE COMPOSITION, option (b)**: on an accepted run, every narrowed window good gives J's relation, every
conjunct (`RelInst.jrelD_of_good`). -/
theorem jrelD_of_goodB (hBr : JcBrH key domain E R B I BT JT l segs bi fH)
    (hcsIO : JcCsIOD U key domain hs hL E R B I BT JT l segs ev X bi)
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (G : QB L → Dig) (hacc : RunAcc E R B I BT JT l segs G)
    (hg : ∀ w, jwGoodB U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp w G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X bi InSat OutSat π ix G :=
  jrelD_of_good U hU key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hBr hcsIO hF hW h24 G
    hacc (jwGood_of_goodB U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp G hg)

end Comp

/-! ## 2. At J's installed receipt verifier, event "J's relation fails" -/

section Inst

variable {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart} {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's RUN SOUNDNESS AT THE INSTALLED RECEIPT VERIFIER, option (b) windows**: `RelInstR.jrun_rel_instR` with the
per-window covers at the narrowed good predicates `jwGoodB hlp`. -/
theorem jrun_rel_instB (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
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
    (hBr : JcBrH key domain (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) bi fH)
    (hcsIO : JcCsIOD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X bi)
    (Ev Xw : JWin → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP Adv vOC).run G)).take (Wd.s w)).flatMap Stp.items))
        ∧ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP Adv vOC).run G)).flatMap Stp.items)))
    (hacc : ∀ w G, InstAcc V Ic (Adv.run G) G →
      ¬ jwGoodB U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp w G → Ev w G ∨ Xw w G) :
    prH (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
          bi InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w) :=
  (prH_rel_le (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ())
      (JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        bi InSat OutSat π ix)
      (jwGoodB U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp)
      (fun G hv hg => jrelD_of_goodB U hU key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams bi fH InSat OutSat π ix hlp hBr hcsIO hFm hW h24 G
        (verifyReceipt_adapt (liftH G) V Ic (Adv.run G) hv) hg)).trans
    (run_sound_coverR C Stp Wd εmax hF hround hstab hcov chs hwin ℓ hℓ nV hnV qa bV Adv hA vOC hv rep hℓr Xp nX hX
      hpos hrep Bv hB (fun G => verifyReceipt (liftH G) V (Adv.run G) = some ())
      (jwGoodB U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp) Ev Xw hEv
      (fun w G h hg => hacc w G (verifyReceipt_adapt (liftH G) V Ic (Adv.run G) h) hg))

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture (the narrowing is real)**: at `l = h = True` the narrowed lookup window is good while the
original one is not, and the narrowed relation window is not good. -/
theorem fxNarrow : ¬ (True ∧ ¬ True) ∧ ¬ ¬ True ∧ ¬ (¬ False ∧ ¬ True) :=
  ⟨fun h => h.2 trivial, fun h => h trivial, fun h => h.2 trivial⟩

/-- The component's non-vacuity (gate convention): the split for every `r l h`; the narrowing fixture; the bound's
engine at `RelInstR`'s fixture (an event member at `RunFS.tfH`, evaluated bound `19/64 < 1`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := (∀ r l h : Prop, ¬ r ∧ ¬ h → ¬ (l ∧ ¬ h) → ¬ r ∧ ¬ l)
    ∧ (¬ (True ∧ ¬ True) ∧ ¬ ¬ True ∧ ¬ (¬ False ∧ ¬ True))
    ∧ (True ∧ ¬ ∀ w, ¬ fxEvR w H)
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) + ∑ _w : Bool, prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => False) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, WinRun.wv_hF, fun _ _ _ => goodB_split, fxNarrow, fxCoverR_member, fxCoverR_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstB
