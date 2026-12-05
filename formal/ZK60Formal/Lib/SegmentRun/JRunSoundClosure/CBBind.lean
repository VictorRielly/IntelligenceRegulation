/-
D102 step 7, J7 closure (the tower lane's finding on the first-rung window, option (a) as proposed: the first-rung
kind splits per block into a BIND window on the block root, whose four absorbs and draws are run-chain steps there,
and the first-rung window on the tower root `c_T`): **J's window family with a bind kind per block**, the composition
to J's relation, and J's run soundness at the installed receipt verifier over the 213 windows. `CBStW.lean` stays as
gated (187 windows); this file adds the bind kind without changing it.

Block `k`'s windows grow from `RelInst.JBW` (seven kinds) to `JBW8` (first rung, BIND, later rungs, `M`, `Sc`, `Rel`,
`Lk`, IO); `JWin5 := CBStW.JStW4 ⊕ (Fin blocks × JBW8)` has `5 + 26 · 8 = 213` windows (`jwin5_card`). The first-rung
failure (the negation of `CBStW.jwGood4 (.inr (k, .first))`, i.e. J6's `evFirst` at block `k`) is split by ANY
predicate `bnd k` (at assembly the bind window's event at block `k`), the pattern of the stage split:

* `jwGood5 (.inr (k, .first)) := ¬ (FirstFails ∧ ¬ bnd k)`, `jwGood5 (.inr (k, .bind)) := ¬ (FirstFails ∧ bnd k)`; every
  other window as `CBStW.jwGood4`;
* **`jwGood4_of_good5`**: every window of the 213 good gives every window of the 187 good (`WinCvStL.stSplit_good`),
  for ANY `bnd`; **`jrelD_of_good5`**: on an accepted run, every window good gives `JRelD`, every conjunct;
* the cover shapes `cb5_bind_cover` (the bind window not good: the first-rung failure WITH `bnd`, which lands in
  `bnd`), `cb5_first_cover` (the first-rung window not good: the first-rung failure WITHOUT `bnd`; its event is
  `evFirst` at block `k`, `cb5_first_iff`);
* **`jrun_rel_inst5`**: `CBStW.jrun_rel_inst4` over `JWin5`: `Pr[verifyReceipt accepts ∧ ¬ JRelD]` is at most
  `qa·εmax + nX·εmax + B + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w)`, the
  per-window covers `hacc` at `jwGood5`.

No premise is added: `bnd`, `lkIn`, `lkOut`, `hlp` are any predicates. At `bnd := fun _ _ => False` the bind windows
are always good (their covers vacuous) and the first-rung windows are `jwGood4`'s.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the split for every `r`, `b` (`WinCvStL.stSplit_good`); failure fixture
`fxSplit5`: with the first rung failing and `bnd` true, the first-rung window is good while the failure holds and the
bind window is not good (the bind window is needed); `Fintype.card JWin5 = 213`; the bound's engine
`RelInstR.run_sound_coverR` at `RelInstR`'s fixture (an event member at `RunFS.tfH`, evaluated bound `19/64 < 1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBStW

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JBW JRelD prH_rel_le iE iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (run_sound_coverR fxEvR fxCoverR_member fxCoverR_bound_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL (stSplit_good)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4 JWin4 jwGood4 jrelD_of_good4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH JcCsIOD)
open scoped ENNReal

/-! ## 1. The window family with a bind kind per block -/

/-- **Block `k`'s windows with the bind split off the first rung**: the first rung (on the tower root), the bind (on the
block root), the later rungs, `M`, the slots' sum-checks, the relations, the lookups, the IO slots. -/
inductive JBW8
  | first
  | bind
  | later
  | m
  | sc
  | rel
  | lk
  | io
  deriving DecidableEq

instance : Fintype JBW8 :=
  Fintype.ofList [.first, .bind, .later, .m, .sc, .rel, .lk, .io] (fun w => by cases w <;> decide)

/-- **J's windows, two per stage and eight per block.** -/
abbrev JWin5 := JStW4 ⊕ (Fin blocks × JBW8)

/-- `5 + 26 · 8 = 213` windows. -/
theorem jwin5_card : Fintype.card JWin5 = 213 := by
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
  (hlp : ℕ → (QB L → Dig) → Prop) (lkIn lkOut : (QB L → Dig) → Prop) (bnd : ℕ → (QB L → Dig) → Prop)

/-- **Window `w` of the 213 is good at `G`**: block `k`'s first-rung window excludes the first-rung failure WITHOUT
`bnd k`, its bind window the first-rung failure WITH it; every other window as `CBStW.jwGood4`. -/
def jwGood5 : JWin5 → (QB L → Dig) → Prop
  | .inl s, G => jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
      (.inl s) G
  | .inr (k, .first), G => ¬ (¬ jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp
      lkIn lkOut (.inr (k, .first)) G ∧ ¬ bnd k.1 G)
  | .inr (k, .bind), G => ¬ (¬ jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp
      lkIn lkOut (.inr (k, .first)) G ∧ bnd k.1 G)
  | .inr (k, .later), G => jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .later)) G
  | .inr (k, .m), G => jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .m)) G
  | .inr (k, .sc), G => jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .sc)) G
  | .inr (k, .rel), G => jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .rel)) G
  | .inr (k, .lk), G => jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .lk)) G
  | .inr (k, .io), G => jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .io)) G

/-- **Every window of the 213 good gives every window of the 187 good**, for any `bnd` (`WinCvStL.stSplit_good` on
the first rung's two windows). -/
theorem jwGood4_of_good5 (G : QB L → Dig)
    (hg : ∀ w, jwGood5 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
      w G) :
    ∀ w : JWin4, jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut w G
  := by
  rintro (s | ⟨k, w⟩)
  · exact hg (.inl s)
  · cases w with
    | first => exact not_not.mp (stSplit_good (hg (.inr (k, .first))) (hg (.inr (k, .bind))))
    | later => exact hg (.inr (k, .later))
    | m => exact hg (.inr (k, .m))
    | sc => exact hg (.inr (k, .sc))
    | rel => exact hg (.inr (k, .rel))
    | lk => exact hg (.inr (k, .lk))
    | io => exact hg (.inr (k, .io))

include hU in
/-- **THE COMPOSITION, a bind kind per block**: on an accepted run, every window of the 213 good gives J's relation,
every conjunct (`CBStW.jrelD_of_good4`). -/
theorem jrelD_of_good5 (hBr : JcBrH key domain E R B I BT JT l segs bi fH)
    (hcsIO : JcCsIOD U key domain hs hL E R B I BT JT l segs ev X bi)
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (G : QB L → Dig) (hacc : RunAcc E R B I BT JT l segs G)
    (hg : ∀ w, jwGood5 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
      w G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X bi InSat OutSat π ix G :=
  jrelD_of_good4 U hU key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut hBr hcsIO
    hF hW h24 G hacc (jwGood4_of_good5 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp
      lkIn lkOut bnd G hg)

/-- **The first-rung failure is J6's first-rung event** at block `k` (the oracle-indexed first rung). -/
theorem cb5_first_iff (G : QB L → Dig) (k : Fin blocks) :
    ¬ jwGood4 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
        (.inr (k, .first)) G
      ↔ evFirst U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G :=
  not_not

/-- **The bind window's cover shape**: block `k`'s bind window not good gives the first-rung event and `bnd k`. -/
theorem cb5_bind_cover (G : QB L → Dig) (k : Fin blocks)
    (h : ¬ jwGood5 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
      (.inr (k, .bind)) G) :
    evFirst U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G ∧ bnd k.1 G :=
  let h' := not_not.mp h; ⟨not_not.mp h'.1, h'.2⟩

/-- **The first-rung window's cover shape**: block `k`'s first-rung window not good gives the first-rung event
without `bnd k`. -/
theorem cb5_first_cover (G : QB L → Dig) (k : Fin blocks)
    (h : ¬ jwGood5 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
      (.inr (k, .first)) G) :
    evFirst U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G ∧ ¬ bnd k.1 G :=
  let h' := not_not.mp h; ⟨not_not.mp h'.1, h'.2⟩

end Comp

/-! ## 3. At J's installed receipt verifier, event "J's relation fails", 213 windows -/

section Inst

variable {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart} {L : ℕ}
variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's RUN SOUNDNESS AT THE INSTALLED RECEIPT VERIFIER, 213 windows**: `CBStW.jrun_rel_inst4` with the window family
`JWin5` (a bind kind per block) and the per-window covers at `jwGood5 hlp lkIn lkOut bnd`. -/
theorem jrun_rel_inst5 (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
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
    (hBr : JcBrH key domain (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) bi fH)
    (hcsIO : JcCsIOD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X bi)
    (Ev Xw : JWin5 → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP Adv vOC).run G)).take (Wd.s w)).flatMap Stp.items))
        ∧ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP Adv vOC).run G)).flatMap Stp.items)))
    (hacc : ∀ w G, InstAcc V Ic (Adv.run G) G →
      ¬ jwGood5 U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd w G → Ev w G ∨ Xw w G) :
    prH (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
          bi InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + Bv + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig + ∑ w, prH (Xw w) :=
  (prH_rel_le (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ())
      (JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        bi InSat OutSat π ix)
      (jwGood5 U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd)
      (fun G hv hg => jrelD_of_good5 U hU key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd hBr hcsIO hFm hW h24 G
        (verifyReceipt_adapt (liftH G) V Ic (Adv.run G) hv) hg)).trans
    (run_sound_coverR C Stp Wd εmax hF hround hstab hcov chs hwin ℓ hℓ nV hnV qa bV Adv hA vOC hv rep hℓr Xp nX hX
      hpos hrep Bv hB (fun G => verifyReceipt (liftH G) V (Adv.run G) = some ())
      (jwGood5 U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd) Ev Xw hEv
      (fun w G h hg => hacc w G (verifyReceipt_adapt (liftH G) V Ic (Adv.run G) h) hg))

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture (the bind window is needed)**: with the first rung failing (`f = True`) and `bnd` true, the
first-rung window's predicate `¬ (f ∧ ¬ b)` holds while the failure holds, and the bind window's `¬ (f ∧ b)` fails. -/
theorem fxSplit5 : ¬ (True ∧ ¬ True) ∧ True ∧ ¬ ¬ (True ∧ True) :=
  ⟨fun h => h.2 trivial, trivial, fun h => h ⟨trivial, trivial⟩⟩

/-- The component's non-vacuity (gate convention): the first-rung split for every `f`, `b`; the fixture where only the
bind window catches the failure; the 213 windows; the bound's engine at `RelInstR`'s fixture (an event member at
`RunFS.tfH`, evaluated bound `19/64 < 1`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := (∀ f b : Prop, ¬ (f ∧ ¬ b) → ¬ (f ∧ b) → ¬ f)
    ∧ (¬ (True ∧ ¬ True) ∧ True ∧ ¬ ¬ (True ∧ True))
    ∧ Fintype.card JWin5 = 213
    ∧ (True ∧ ¬ ∀ w, ¬ fxEvR w H)
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) + ∑ _w : Bool, prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => False) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, WinRun.wv_hF, fun _ _ => stSplit_good, fxSplit5, jwin5_card, fxCoverR_member, fxCoverR_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind
