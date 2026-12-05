/-
D102 step 7, lane J7 closure, session 19, item 2 (Neon 2026-12-05T07:33:00Z, ruling (b) on the closure lane's
07:30:17Z finding): **the re-assembly skeleton of J's run soundness at the INSTALLED receipt verifier**, through the
run-level Fiat–Shamir theorem `WinRun.run_chain_sound_F`. No replay log is read: every window is read on the traced
chains of the run log.

* `runP A vOC` (the run prover: the adversary `A`, then the verifier's oracle-reading components `vOC` on its
  output, so their queries are LOGGED and charged once as queries), `runP_bounded` (`qa + bV`);
* **`run_sound_cover`** (generic): the run_chain_sound_F premises (passed through unchanged), per-window bad events
  `Ev` with their WINDOW CORE `hEv` (`Ev w H` implies window `w` starts not escaped and ends escaped on the run log:
  `WinM.mW_event`'s shape), and the per-window cover `hacc` (acceptance and window `w`'s claim failing give `Ev w`)
  bound `Pr[Acc ∧ ¬ ∀ w, GoodW w]` by
  `qa·εmax + (bV·εmax + B) + collBound (qa + bV + nV) D + collBound (qa + bV + nV + 1) D`;
  per-query coefficient `εmax`, constant term `bV·εmax + B` (`B` the verifier's chain recomputations, `bV` its
  position-tag and decoder queries), and the two collision terms (`collBound n D = n(n-1)/2 / |D|`);
* `InstAcc V Ic frames G` (the SigAd-adapted record's acceptance at `G`), **`jrun_sound_inst`**: the event is J's REAL
  verifier accepting, `WireVerify.verifyReceipt (liftH G) V (Adv.run G) = some ()`, with `¬ ∀ w, GoodW w G`; the
  per-window covers `hacc` are stated at the adapted record and reached through `AccT.verifyReceipt_adapt`;
* `M`'s window plugged in (`WinM`): `IsMWin` (data equations only: window `w` IS block `k`'s `M` window at the run
  prover's block projection `f`), `mPlug_round` (`hround`), `mPlug_stab` (`hstab`), `mPlug_cov` (`hcov`), `mPlug_e`
  (cap `maskEps`), **`mPlug_ev`** (`hEv` at `Ev := EvMJ … (Ap.bind (ret ∘ f))`, on the run log of `runF`), and
  `jrun_sound_inst_M` (every window an `M` window: only `hF`, `hwin`, `hB` and the covers `hacc` remain).

Named inputs (window cores, by owner): `hF` (per-root cap sums: `WinF.hF_of_kinds`), `hround`, `hstab`, `hcov`,
`hwin`, `hB`, `Ev`/`hEv`, `GoodW`/`hacc` (the window-cores, tower and later-rung lanes); `vOC`/`bV`/`hv` (the
verifier's components: `RepOC.jcRepOC_bounded` sums `PosOC.posOC_bounded`, `DecIO.decInOC_bounded`,
`DecOC.decFrameOC_bounded`; `DecIO.decOutOC_bounded`). None carries the conclusion: each is a per-window or
per-component fact, and the bound is `run_chain_sound_F`'s.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `run_sound_cover` at `WinRun`'s two OVERLAPPING windows on
`RunFS.tf` (`fxSound`: one-query prover `RunFS.tfA`, `qa = 1`, components `ret` with `bV = 0`, `nV = 3`,
`B = 2/64`, `Acc` true, `GoodW w := ¬ Ev w`, `Ev w` the window event); its event has a member at `RunFS.tfH`
(`fx_member`, window `true`) and the evaluated bound is `19/64 < 1` (`fx_bound_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AccT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinM
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinRun
import ZK60Formal.AssembleClassify
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (prH_mono)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstRungP)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance verifyReceipt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (run_chain_sound_F wvW wv_hF wv_round wv_hcov wv_hwin wv_hB
  wv_event)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub stageStepsPub wireBlockTowerPub wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ adaptE adaptR adaptI adaptJT jDecInI gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AccT (verifyReceipt_adapt)
open ZK60.Lib (oneSteps)
open scoped ENNReal
open Finset

/-! ## 1. The generic cover through `run_chain_sound_F` -/

section Core

variable {W ι It Q D α β : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **The run prover**: the adversary, then the verifier's oracle-reading components on its output (their queries
logged, charged once each). -/
abbrev runP (A : OC Q D β) (vOC : β → OC Q D α) : OC Q D α := A.bind vOC

theorem runP_bounded {A : OC Q D β} {vOC : β → OC Q D α} {qa bV : ℕ} (hA : A.Bounded qa)
    (hv : ∀ b, (vOC b).Bounded bV) : (runP A vOC).Bounded (qa + bV) :=
  hA.bind hv

/-- **J's run soundness by windows (generic)**: `run_chain_sound_F` at the run prover `runP A vOC`, with each
window's bad event `Ev w` a window event (`hEv`, the window core) and each window's claim covered by acceptance
(`hacc`). The bound is symbolic in `qa`: per-query coefficient `εmax`, constant `bV·εmax + B`, two collision terms. -/
theorem run_sound_cover (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (εmax : ℝ≥0∞)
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
    (B : ℝ≥0∞) (hB : ∀ (H : Q → D) (o : α), vTotF C S Wd H [] (chs o) ≤ B)
    (A : OC Q D β) (qa : ℕ) (hA : A.Bounded qa) (vOC : β → OC Q D α) (bV : ℕ) (hv : ∀ b, (vOC b).Bounded bV)
    (Acc : (Q → D) → Prop) (GoodW : W → (Q → D) → Prop) (Ev : W → (Q → D) → Prop)
    (hEv : ∀ w H, Ev w H →
      ¬ Wd.St w ((runF C S (runP A vOC) chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H []
            (((Wd.heads w ((runP A vOC).run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w ((runF C S (runP A vOC) chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w ((runP A vOC).run H)).flatMap S.items)))
    (hacc : ∀ w H, Acc H → ¬ GoodW w H → Ev w H) :
    prH (fun H => Acc H ∧ ¬ ∀ w, GoodW w H)
      ≤ (qa : ℝ≥0∞) * εmax + ((bV : ℝ≥0∞) * εmax + B) + collBound (qa + bV + nV) D
        + collBound (qa + bV + nV + 1) D := by
  classical
  have hmain := run_chain_sound_F C S Wd εmax hF hround hstab hcov chs hwin ℓ hℓ nV hnV B hB (qa + bV)
    (runP A vOC) (runP_bounded hA hv)
  refine (prH_mono (fun H hH => ?_)).trans (hmain.trans (le_of_eq ?_))
  · obtain ⟨hac, hng⟩ := hH
    obtain ⟨w, hw⟩ := not_forall.mp hng
    exact ⟨w, hEv w H (hacc w H hac hw)⟩
  · push_cast
    ring

end Core

/-! ## 2. At J's installed receipt verifier -/

section Inst

variable {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart} {L : ℕ}

/-- **The SigAd-adapted record's acceptance at the oracle `G`** (the statement's acceptance, AccT's target). -/
def InstAcc (V : PublicInstance PB) (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (frames : List (List UInt8)) (G : QB L → Dig) : Prop :=
  Accepts (adaptE V.entry) (adaptR (runStepsPub (liftH G) V) (jDecInI (liftH G) V Ic))
    (jBlockSteps (Bytes := List UInt8) (InSeg := JInSeg Vi p) (OutSeg := StageSeg) (Blk := PB)
      (WideClaims := List SiteJ) (JointProof := List UInt8) (liftH G) V.blocksAt)
    (adaptI (stageStepsPub (liftH G) V)) (wireBlockTowerPub (liftH G) V)
    (adaptJT OutWire.shield3bOutJointGeo (wireJointTowerPub (liftH G) V)) blocks frames

/-- **J's run soundness at the INSTALLED receipt verifier** (ruling (b)): the probability that
`WireVerify.verifyReceipt` accepts the run adversary's frames while some window's claim fails is at most
`qa·εmax + (bV·εmax + B) + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig`. The window cores and
the per-window covers (stated at the adapted record, `InstAcc`) are the named inputs. -/
theorem jrun_sound_inst {W ι It α : Type} [Fintype W] (V : PublicInstance PB)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (C : ChainEncF ι It (QB L) Dig) (S : Steps It) (Wd : Wins W ι It (QB L) Dig α) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → Dig)).toOuterMeasure {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))}
        ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (It × Dig)) (qs : List (QB L)),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List Dig),
          (Wd.St w P (τ ++ S.ents it ds) ↔ Wd.St w P' (τ ++ S.ents it ds)))
    (hcov : ∀ w o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap S.items))
    (chs : α → List (ι × List It))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen S (chs o) ≤ nV)
    (B : ℝ≥0∞) (hB : ∀ (H : QB L → Dig) (o : α), vTotF C S Wd H [] (chs o) ≤ B)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (vOC : List (List UInt8) → OC (QB L) Dig α) (bV : ℕ) (hv : ∀ b, (vOC b).Bounded bV)
    (GoodW : W → (QB L → Dig) → Prop) (Ev : W → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C S (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP Adv vOC).run G)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w ((runF C S (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP Adv vOC).run G)).flatMap S.items)))
    (hacc : ∀ w G, InstAcc V Ic (Adv.run G) G → ¬ GoodW w G → Ev w G) :
    prH (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some () ∧ ¬ ∀ w, GoodW w G)
      ≤ (qa : ℝ≥0∞) * εmax + ((bV : ℝ≥0∞) * εmax + B) + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig :=
  run_sound_cover C S Wd εmax hF hround hstab hcov chs hwin ℓ hℓ nV hnV B hB Adv qa hA vOC bV hv
    (fun G => verifyReceipt (liftH G) V (Adv.run G) = some ()) GoodW Ev hEv
    (fun w G h hg => hacc w G (verifyReceipt_adapt (liftH G) V Ic (Adv.run G) h) hg)

end Inst

/-! ## 3. `M`'s window plugged in -/

section MPlug

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (csIn csSt csE csW_cov)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mCs mSk mW_round mW_stab mW_e_le mW_event mW_proverLog)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {W ι α : Type}

/-- **Window `w` IS block `k`'s `M` window** (data equations only), at the run prover `Ap` and the projection `f` of
its output to the block prover's (`Ap.bind (ret ∘ f)`). -/
structure IsMWin (C : ChainEncF ι (ItB L) (QB L) Dig) (Wd : Wins W ι (ItB L) (QB L) Dig α) (Ap : OC (QB L) Dig α)
    (f : α → JOut) (w : W) : Prop where
  root_eq : C.toEnc (Wd.root w) = chainEncB key domain hs L hL
  inW_eq : Wd.inW w = csIn (pr.hdrLen + 8)
  St_eq : Wd.St w = csSt pr.W (mCs U hbij pr L h64 key domain hs hL (Ap.bind (fun o => OC.ret (f o))))
    (fun it : ItB L => it.1)
  s_eq : Wd.s w = pr.hdrLen + 8
  heads_eq : Wd.heads w = fun o => headsJ pr L (f o)
  e_eq : Wd.e w = csE pr.W (mSk U hbij pr L h64 key domain hs hL) (maskEps (K := K) J.P.nFunctionals pr.S)
    (fun it : ItB L => it.1)

variable {U hbij pr L h64 key domain hs hL}
variable {C : ChainEncF ι (ItB L) (QB L) Dig} {Wd : Wins W ι (ItB L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
  {f : α → JOut} {w : W}

/-- **`hround` at an `M` window** (`WinM.mW_round`). -/
theorem mPlug_round (hk : 0 < J.P.nFunctionals) (hw : IsMWin U hbij pr L h64 key domain hs hL C Wd Ap f w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List (ItB L), τ.map Prod.fst = hs.flatMap (stBJ pr L).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stBJ pr L).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stBJ pr L).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it _ hbd hns
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  exact mW_round U hbij pr L h64 key domain hs hL hk _ P τ it hbd hns

/-- **The cap at an `M` window**: `maskEps`. -/
theorem mPlug_e (hw : IsMWin U hbij pr L h64 key domain hs hL C Wd Ap f w) :
    ∀ τ it, Wd.e w τ it ≤ maskEps (K := K) J.P.nFunctionals pr.S := by
  intro τ it
  rw [hw.e_eq]
  exact mW_e_le U hbij pr L h64 key domain hs hL τ it

/-- **`hstab` at an `M` window** (`WinM.mW_stab`). -/
theorem mPlug_stab (hw : IsMWin U hbij pr L h64 key domain hs hL C Wd Ap f w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItB L) (ds : List Dig),
          (Wd.St w P (τ ++ (stBJ pr L).ents it ds) ↔ Wd.St w P' (τ ++ (stBJ pr L).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.root_eq] at hc
  rw [hw.inW_eq] at hin
  rw [hw.St_eq]
  exact mW_stab U hbij pr L h64 key domain hs hL _ H P P' τ qs hc hin hq hpre hans

/-- **`hcov` at an `M` window** (`WinCs.csW_cov`). -/
theorem mPlug_cov (hw : IsMWin U hbij pr L h64 key domain hs hL C Wd Ap f w) :
    ∀ o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stBJ pr L).items) := by
  intro o pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  exact csW_cov (stBJ pr L) (pr.hdrLen + 8) (Wd.heads w o) pre it post h hsw

/-- **`hEv` at an `M` window** (`WinM.mW_event` on the run log, `WinM.mW_proverLog`): block `k`'s bad event `EvMJ`
at the block prover `Ap.bind (ret ∘ f)` is a window event on the run log of `runF`. -/
theorem mPlug_ev (hL64 : L < 2 ^ 64) (hw : IsMWin U hbij pr L h64 key domain hs hL C Wd Ap f w)
    (chs : α → List (ι × List (ItB L))) (G : QB L → Dig)
    (hev : EvMJ U hbij pr L h64 key domain hs hL (Ap.bind (fun o => OC.ret (f o))) G) :
    ¬ Wd.St w ((runF C (stBJ pr L) Ap chs).runLog G).2
        ((C.toEnc (Wd.root w)).chainFrom G [] (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stBJ pr L).items))
      ∧ Wd.St w ((runF C (stBJ pr L) Ap chs).runLog G).2
        ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w (Ap.run G)).flatMap (stBJ pr L).items)) := by
  have hP := mW_proverLog C (stBJ pr L) Ap chs f G
  have h := mW_event U hbij pr L h64 key domain hs hL hL64 _ G _ hP hev
  have hr : (Ap.bind (fun o => OC.ret (f o))).run G = f (Ap.run G) := by
    rw [OC.run_bind]
    rfl
  rw [hr] at h
  rw [hw.root_eq, hw.St_eq, hw.heads_eq, hw.s_eq]
  exact h

end MPlug

section MInst

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (csIn csSt csE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mCs mSk)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable {SrcC FP : Type} {J : JParams SrcC FP} {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart}

/-- **`jrun_sound_inst` with every window an `M` window** (`IsMWin` per window, at the run prover `runP Adv vOC`):
`hround`, `hstab`, `hcov`, `hEv` are DISCHARGED by `mPlug_*`; `hF`, `hwin`, `hB` and the per-window covers `hacc`
(acceptance at the adapted record and `M`'s claim failing give `EvMJ`) remain. -/
theorem jrun_sound_inst_M (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (pr : JMProf J) (L : ℕ)
    (h64 : 64 ≤ L) (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hk : 0 < J.P.nFunctionals)
    {W ι α : Type} [Fintype W] (V : PublicInstance PB)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (C : ChainEncF ι (ItB L) (QB L) Dig) (Wd : Wins W ι (ItB L) (QB L) Dig α) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax)
    (chs : α → List (ι × List (ItB L)))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap (stBJ pr L).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen (stBJ pr L) (chs o) ≤ nV)
    (B : ℝ≥0∞) (hB : ∀ (H : QB L → Dig) (o : α), vTotF C (stBJ pr L) Wd H [] (chs o) ≤ B)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (vOC : List (List UInt8) → OC (QB L) Dig α) (bV : ℕ) (hv : ∀ b, (vOC b).Bounded bV)
    (f : W → α → JOut)
    (hM : ∀ w, IsMWin U hbij pr L h64 key domain hs hL C Wd (runP Adv vOC) (f w) w)
    (GoodW : W → (QB L → Dig) → Prop)
    (hacc : ∀ w G, InstAcc V Ic (Adv.run G) G → ¬ GoodW w G →
      EvMJ U hbij pr L h64 key domain hs hL ((runP Adv vOC).bind (fun o => OC.ret (f w o))) G) :
    prH (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some () ∧ ¬ ∀ w, GoodW w G)
      ≤ (qa : ℝ≥0∞) * εmax + ((bV : ℝ≥0∞) * εmax + B) + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig :=
  jrun_sound_inst V Ic C (stBJ pr L) Wd εmax hF
    (fun w => mPlug_round hk (hM w))
    (fun w => mPlug_stab (hM w))
    (fun w => mPlug_cov (hM w))
    chs hwin ℓ hℓ nV hnV B hB Adv qa hA vOC bV hv GoodW
    (fun w G => EvMJ U hbij pr L h64 key domain hs hL ((runP Adv vOC).bind (fun o => OC.ret (f w o))) G)
    (fun w G hev => mPlug_ev hL64 (hM w) chs G hev) hacc

end MInst

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's window event (`WinRun`'s two overlapping windows, at the run prover `runP tfA ret`). -/
def fxEv (w : Bool) (H : Bool ⊕ (Fin 64 × Bool) → Fin 64) : Prop :=
  ¬ wvW.St w ((runF tf (oneSteps Bool) (runP tfA (fun o => OC.ret o)) tfChs).runLog H).2
      ((tf.toEnc (wvW.root w)).chainFrom H []
        (((wvW.heads w ((runP tfA (fun o => OC.ret o)).run H)).take (wvW.s w)).flatMap (oneSteps Bool).items))
    ∧ wvW.St w ((runF tf (oneSteps Bool) (runP tfA (fun o => OC.ret o)) tfChs).runLog H).2
      ((tf.toEnc (wvW.root w)).chainFrom H []
        ((wvW.heads w ((runP tfA (fun o => OC.ret o)).run H)).flatMap (oneSteps Bool).items))

theorem runP_ret_tfA : runP tfA (fun o => OC.ret o) = tfA := rfl

/-- **`run_sound_cover` at the fixture** (every premise discharged; `Acc` true, `GoodW w := ¬ fxEv w`). -/
theorem fxSound :
    prH (fun H => True ∧ ¬ ∀ w, ¬ fxEv w H)
      ≤ ((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
        + collBound (1 + 0 + 3 + 1) (Fin 64) :=
  run_sound_cover tf (oneSteps Bool) wvW tfE wv_hF
    (fun w P τ it _ _ hns => wv_round w P τ it hns)
    (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩) wv_hcov tfChs wv_hwin 2 tf_hℓ 3 tf_hnV
    (tfE + tfE) wv_hB tfA 1 tfA_bounded (fun o => OC.ret o) 0 (fun _ => trivial)
    (fun _ => True) (fun w H => ¬ fxEv w H) fxEv (fun _ _ h => h) (fun _ _ _ hg => not_not.mp hg)

/-- **The fixture's event has a member** at `RunFS.tfH` (window `true`, `WinRun.wv_event`). -/
theorem fx_member : True ∧ ¬ ∀ w, ¬ fxEv w tfH := by
  refine ⟨trivial, fun h => ?_⟩
  obtain ⟨w, hw⟩ := wv_event
  exact h w (by unfold fxEv; rw [runP_ret_tfA]; exact hw)

/-- **The fixture's evaluated bound is below one** (`19/64`, `RunFS.tf_bound_lt_one`). -/
theorem fx_bound_lt_one :
    ((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) < 1 := by
  rw [Nat.cast_zero, zero_mul, zero_add, Nat.add_zero]
  exact tf_bound_lt_one

/-- The component's non-vacuity (gate convention): at `RunFS.tfH` the fixture's `hF` holds at `1/64`, its event
(`fxSound`'s) holds, and its evaluated bound is `19/64 < 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := (True ∧ ¬ ∀ w, ¬ fxEv w H)
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, wv_hF, fx_member, fx_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst
