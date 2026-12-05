/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W12: **the stage window's plug-in for the
closure lane** (`AsmInst.IsMWin`'s shape), on J's forest `ForestJ.forestJ` with the forest steps `WinSt.stepsF`.

One window per stage root (IN-C, OUT-C) for its define draws and its LogUp run (the joint list `stSxs`):

* `stSxs` (the joint list `stgDefsV … ++ [stgLkSqV …]` at the stage root's absorb reader);
* **`IsStWin`** (data equations only: window `w` IS the stage root's joint window, at the run prover `Ap` and the
  projection `f` of its output to the stage prover's output (`Ap.bind (ret ∘ f)`), operations `ops`);
* **`EvStJ`** (the stage window's bad event at the stage prover: the trace's side conditions (the forest rule `1` at the
  stage's counters after the offset, operations within `L` bytes, no operation item hand-off shaped, at least `s`
  operations) and a reading of the stage (`StgRd`) with a doomed define draw or a doomed LogUp run, every define
  polynomial vanishing at its drawn challenges (`StgDefAtV`) and LogUp's state at the head (`StgLkAtV`));
* the plug-ins: **`stPlug_round`** (`hround`), **`stPlug_e`** (cap `WinSc.scEps emax`), **`stPlug_stab`**
  (`hstab`), **`stPlug_cov`** (`hcov`), **`stPlug_ev`** (`hEv` at `Ev := EvStJ … (Ap.bind (ret ∘ f))`, on the run log
  of `runF`).

Named premises (each a property of the stage's polynomials or parameters, none carrying a conclusion): the round bounds
`hR` (`SqX.Rbr` of each list entry), `he` (`e ≤ emax`), `hwin` (`s` before every window), `hΦ`/`hΛ` (`VwLoc s`),
`jcsf_defs_bound`'s `StgSame`/`hgt`/`hgeom`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `IsStWin`'s data equations are met by the window family built from them
(`stWd`, one window, `stWd_is`), so the structure is inhabited at every parameter; the cap `WinSc.scEps 5` is strictly
between `0` and `1`. The probability bound `stPlug_round` is `WinCs.csW_round`'s (`WinCs.nonVacuity`: member at bound
`≤ 1/64`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinM

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinStP

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (NIt NItB rekeyShaped)
open ZK60.ProtocolClassify (StgVw VwLoc StgRd StgDefAtV StgLkAtV stgDefSqV stgDefsV stgLkSqV stgDrawing StgSame)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (csIn csE csE_le csW_cov)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd (gSt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open scoped ENNReal

section Plug

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}

/-- **The stage window's joint list**: the define draws and the LogUp run, at the stage root's absorb reader. -/
abbrev stSxs (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) : List (SqX K L) :=
  stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg
    ++ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ]

variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams)
  (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
  (Λ : StgVw L → List (List UInt8 × K) → Prop) (s0 emax : ℕ)
variable {W α β : Type}

/-- **Window `w` IS the stage root's joint window** (data equations only), at the run prover `Ap`, the projection `f`
of its output to the stage prover's (`Ap.bind (ret ∘ f)`) and the stage's operations `ops`. -/
structure IsStWin (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (Ap : OC (QB L) Dig α) (f : α → β)
    (ops : β → List Op) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kS, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn s0
  St_eq : Wd.St w = gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (sqAt U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o)
  s_eq : Wd.s w = s0
  heads_eq : Wd.heads w = fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e_eq : Wd.e w = csE (fun c => Wf (c + o)) (sqSk (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ)) (WinSc.scEps emax)
    (toTF R Ks L off o)

/-- **The stage window's bad event** at the stage prover `A`: the trace's side conditions, and a reading of the stage
with a doomed define draw or a doomed LogUp run, both per-reading facts holding. -/
def EvStJ (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) : Prop :=
  Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))) ∧ (∀ op ∈ ops (A.run G), op.len ≤ L)
    ∧ (∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) ∧ s0 ≤ (ops (A.run G)).length
    ∧ ∃ hdr core ch rs, StgRd kS domain L Pof m hdrLen bgaOf G
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))) hdr core ch rs
      ∧ ((∃ k ∈ stgDrawing P0, ¬ (stgDefSqV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg k).St
            (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS)
              (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k))) [])
          ∨ ¬ (stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ).St (A.runLog G).2
            (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (hdr ++ Block.rootOpsA (Pof ch) core)) [])
      ∧ StgDefAtV U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Φ G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))
      ∧ StgLkAtV U kS domain Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Λ G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))

variable {U R Ks st hinj hst kS hk domain hs hL off o Wf hW hW64 P0 Pof m hdrLen bgaOf Φ dg e Λ s0 emax}
variable {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → β} {ops : β → List Op} {w : W}

/-- **`hround` at a stage window** (`WinSt.stSqF_round`). -/
theorem stPlug_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, sx.Rbr)
    (he : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, sx.e ≤ emax)
    (hw : IsStWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen Φ dg e Λ s0 emax Wd Ap f ops w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  exact stSqF_round U R Ks hbij kS off o Wf hW hW64 _ emax hR he _ s0 P τ it hin hbd hns

/-- **The cap at a stage window**: `WinSc.scEps emax`. -/
theorem stPlug_e (hw : IsStWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen Φ dg e Λ s0 emax Wd Ap f ops w) :
    ∀ τ it, Wd.e w τ it ≤ WinSc.scEps emax := by
  intro τ it
  rw [hw.e_eq]
  exact csE_le _ _ _ _ τ it

/-- **`hstab` at a stage window** (`WinSt.stDLF_stab`). -/
theorem stPlug_stab (hoff : off kS = o) (hΦ : ∀ k h, VwLoc s0 (fun v => Φ v k h)) (hΛ : VwLoc s0 Λ)
    (hwin : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, s0 < sx.a)
    (hw : IsStWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen Φ dg e Λ s0 emax Wd Ap f ops w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  rw [hw.St_eq]
  exact stDLF_stab U R Ks st hinj hst kS domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 P0 m hdrLen Φ dg e
    Λ s0 hΦ hΛ _ hwin H P P' τ qs hc hin hq hpre hans

/-- **`hcov` at a stage window** (`WinCs.csW_cov`). -/
theorem stPlug_cov (hw : IsStWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen Φ dg e Λ s0 emax Wd Ap f ops w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  exact csW_cov (stepsF R Ks L off Wf hW hW64) s0 (Wd.heads w a) pre it post h hsw

/-- **`hEv` at a stage window** (`WinSt.stDLF_event` on the run log, `WinM.mW_proverLog`): the stage's bad event
`EvStJ` at the stage prover `Ap.bind (ret ∘ f)` is a window event on the run log of `runF`. -/
theorem stPlug_ev (hL64 : L < 2 ^ 64) (hoff : off kS = o)
    (hP0 : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (hwin : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, s0 < sx.a)
    (hw : IsStWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen Φ dg e Λ s0 emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hev : EvStJ U R kS domain hs hL o Wf P0 Pof m hdrLen bgaOf Φ dg e Λ s0 (Ap.bind (fun a => OC.ret (f a))) ops G) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  obtain ⟨hok, hfit, hnr, hsl, hdr, core, ch, rs, hrd, hdoom, hDV, hLV⟩ := hev
  have hP := WinM.mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have h := stDLF_event U R Ks hL64 st hinj hst kS hk domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 P0 Pof
    m hdrLen bgaOf Φ dg e Λ hP0 hgt hgeom (Ap.bind (fun a => OC.ret (f a))) ops s0 hwin G _ hP hok hfit hnr hsl hdr
    core ch rs hrd hdoom hDV hLV
  have hr : (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G) := by
    rw [OC.run_bind]
    rfl
  rw [hr] at h
  rw [hw.St_eq, hw.heads_eq, hw.s_eq]
  exact h

end Plug

/-! ## Non-vacuity -/

section NonVac

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (kS : Option Dig) (hk : Ks kS) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
  (o : UInt64) (Wf : UInt64 → ℕ) (P0 : Block.BlockParams) (m hdrLen : ℕ)
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
  (Λ : StgVw L → List (List UInt8 × K) → Prop) (s0 emax : ℕ) {α β : Type} (Ap : OC (QB L) Dig α) (f : α → β)
  (ops : β → List Op) (c : ι)

/-- **The one-window family built from `IsStWin`'s data** (root `c`). -/
noncomputable def stWd : Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csIn s0
  St _ := gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (sqAt U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o)
  s _ := s0
  heads _ := fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e _ := csE (fun c => Wf (c + o)) (sqSk (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ)) (WinSc.scEps emax)
    (toTF R Ks L off o)

/-- **`IsStWin` is inhabited** at every parameter: `stWd`'s window at a root whose start is the stage's. -/
theorem stWd_is (hc : st c = (kS, ⟨startMsg domain, hL⟩)) :
    IsStWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen Φ dg e Λ s0 emax
      (stWd U R Ks kS hk domain hs hL off o Wf P0 m hdrLen Φ dg e Λ s0 emax Ap f ops c) Ap f ops () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

end NonVac

section NonVacFix

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (rAll)

/-- The fixture's start query: the empty domain's start under the key `none`. -/
def fxSt : Unit → QB 128 := fun _ => (none, ⟨startMsg [], by decide⟩)

theorem fxL : (startMsg []).length ≤ 128 := by decide

/-- The component's non-vacuity (gate convention): at the empty domain, key `none`, for EVERY stage parameter `P0` and
define polynomials `Φ`, the one-window family `stWd` meets `IsStWin` (the structure is inhabited), and the cap
`WinSc.scEps 5` is strictly between `0` and `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises c := fxSt c = (none, ⟨startMsg [], fxL⟩)
  honestAccepts c := (∀ (P0 : Block.BlockParams)
      (Φ : StgVw 128 → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → GF) → GF),
      IsStWin (K := GF) 0 rAll (· = none) fxSt none rfl [] rfl fxL (fun _ => 0) 0 (fun _ => 1) P0 0 0 Φ (fun _ => 0) 0
        (fun _ _ => True) 1 5
        (stWd (K := GF) 0 rAll (· = none) none rfl [] rfl fxL (fun _ => 0) 0 (fun _ => 1) P0 0 0 Φ (fun _ => 0) 0
          (fun _ _ => True) 1 5 (OC.ret ()) (fun _ => ()) (fun _ => []) c)
        (OC.ret ()) (fun _ => ()) (fun _ => []) ())
    ∧ (0 : ℝ≥0∞) < WinSc.scEps 5 ∧ WinSc.scEps 5 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, fun P0 Φ => stWd_is (K := GF) 0 rAll (· = none) fxSt none rfl [] rfl fxL (fun _ => 0) 0 (fun _ => 1) P0 0 0
    Φ (fun _ => 0) 0 (fun _ _ => True) 1 5 (OC.ret ()) (fun _ => ()) (fun _ => []) () rfl,
    WinSc.scEps_pos, WinSc.scEps_lt_one⟩

end NonVacFix

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinStP
