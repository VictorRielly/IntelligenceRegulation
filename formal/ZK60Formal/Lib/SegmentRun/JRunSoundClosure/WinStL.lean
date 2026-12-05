/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W27: **the two stage windows** (IN-C, OUT-C), the
ruling on FINDING 7 (option (a)): each stage gets TWO windows on its stage root, because a stage's LogUp run starts at
the head (`(stgLkSqV …).a = hdrLen + 4`) while its define polynomials and slot polynomials read the view only from above
`hdrLen + 4 + m` (`VwLoc`), so no common start serves both:

* **the stage LogUp window** (`IsStLkWin`): the one schedule `[stgLkSqV …]` (no slots), start `s0 < hdrLen + 4` (at J
  `hdrLen + 1`, mirroring the block root's `Lk` window); event `EvStLkJ` (the LogUp branch `WinStU.StULk` with
  `StgLkAtV`); cap `scEps emax`;
* **the stage slots + define draws union window** (`IsStSDWin`): the DISJUNCTION of two schedules with a common start,
  schedule `0` the stage slots' sumchecks (`WinStS.stSch …`), schedule `1` the define draws (`stgDefsV …`) (`sdSx`,
  `sdSc`); event `EvStSDJ` (the slot branch `StUSl` with `StgTermAtV`, or the define branch `StUDf` with `StgDefAtV`);
  cap `2·scEps emax`.

Each plug-in: the data equations (`IsStLkWin`, `IsStSDWin`), `hround` (`stLkPlug_round`; `stSDPlug_round`, the union
bound of the two schedules' `WinStS.stCsF_round`), the cap (`stLkPlug_e`, `stSDPlug_e`), `hstab` (`stLkPlug_stab` from
`VwLoc s0 Λ` only; `stSDPlug_stab` from `VwLoc s0` of `Φ` and `F` only), `hcov` (`stLkPlug_cov`, `stSDPlug_cov`) and
`hEv` (`stLkPlug_ev`, `stSDPlug_ev`: the branch's schedule is escaped at the end and every schedule is not escaped at the
first `s0` heads, `WinStU.stUF_start`). Inhabitation: `stLkWd`, `stLkWd_is`, `stSDWd`, `stSDWd_is`.

Named premises (none carries a conclusion): LogUp: its round bound (`SqX.Rbr`), `e ≤ emax`, `VwLoc s0 Λ`,
`s0 < hdrLen + 4`; slots + define: the define draws' round bounds and escape counts, the slot degrees, `VwLoc s0` of
`Φ` and `F`, the windows after `s0` (`hws`, `hwk`), and as `WinStU.stUPlug_ev`: `StgSame`, slot geometry within `L`,
hosting, `81 ≤ L`, `U² = 7`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the union bound at two copies of `WinCs`'s one-round schedule
(`stSD_round2`), its member (`stSD_mem2`: digest `0`), the evaluated bound `2·(1/64) < 1` (`stSD_lt_one2`), the failure
fixture's start `WinCs.c1_tau0_not` (the chain before the squeeze is not escaped), and both plug-in structures inhabited
at every stage parameter (`stLkWd_is`, `stSDWd_is`). The LogUp window's one-schedule bound is `WinCs.c1Round`'s shape
(`WinCs.nonVacuity`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStU

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.ProtocolClassify (StgVw VwLoc StgRd StgDefAtV StgLkAtV StgTermAtV stgDefSqV stgDefsV stgLkSqV
  stgDrawing stgDefPos StgSame stgSlotV stgSchedV stgN stgVw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS (stCs stCsSk stCs_win stCsF_round stCsF_stab stCsF_event stSch
  stSl_stab0 stSl_win stSl_deg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStU (stUF_start StUSl StUDf StULk stUSl_ever stUDf_ever stULk_ever)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBU (union_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start)
open scoped ENNReal

/-! ## 1. The schedules -/

section Sched

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The LogUp window's one squeeze run**: the stage's LogUp run at the stage's absorb reader. -/
noncomputable def lkSx (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop) :
    List (SqX K L) :=
  [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ]

/-- **The squeeze runs of the union window's schedule `i`**: none (`0`, the slots), the define draws (`≥ 1`). -/
noncomputable def sdSx (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) :
    ℕ → List (SqX K L)
  | 0 => []
  | _ + 1 => stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg

/-- **The slots of the union window's schedule `i`**: the stage's slot schedule at `0`, none otherwise. -/
noncomputable def sdSc (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) : ℕ → List (SlotX K L)
  | 0 => stSch kS domain hs hL P0 m hdrLen hostOf F
  | _ + 1 => []

variable (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
  (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)

/-- Every squeeze run of a union schedule is a define draw. -/
theorem sdSx_mem (i : ℕ) (sx : SqX K L) (h : sx ∈ sdSx kS domain hs hL P0 m hdrLen Φ dg i) :
    sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg := by
  rcases i with _ | i
  · exact absurd h (by simp [sdSx])
  · exact h

/-- Every slot of a union schedule is one of the stage's slot schedule. -/
theorem sdSc_mem (i : ℕ) (sl : SlotX K L) (h : sl ∈ sdSc kS domain hs hL P0 m hdrLen hostOf F i) :
    sl ∈ stSch kS domain hs hL P0 m hdrLen hostOf F := by
  rcases i with _ | i
  · exact h
  · exact absurd h (by simp [sdSc])

/-- **Every union schedule's slots start after `s`** (from `s < stgDefPos … k + (draws k + 3)`). -/
theorem sdSc_win (s : ℕ) (hwk : ∀ k, k < P0.geom.slots.length → s < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (i : ℕ) :
    ∀ k sl, (sdSc kS domain hs hL P0 m hdrLen hostOf F i)[k]? = some sl →
      s < slotsLenX ((sdSc kS domain hs hL P0 m hdrLen hostOf F i).take k) + sl.s := by
  rcases i with _ | i
  · exact stSl_win P0 m hdrLen hostOf _ F s hwk
  · intro k sl h
    exact absurd h (by simp [sdSc])

end Sched

/-! ## 2. The LogUp window's plug-in -/

section PlugLk

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Pof : List Fp2 → Block.BlockParams)
  (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
  (s0 emax : ℕ)
variable {W α β : Type}

/-- **Window `w` IS the stage root's LogUp window** (data equations only), at the run prover `Ap`, the projection `f`
and the stage's operations `ops`: its state is the guarded state of the one schedule `lkSx …`. -/
structure IsStLkWin (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (Ap : OC (QB L) Dig α) (f : α → β)
    (ops : β → List Op) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kS, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn s0
  St_eq : Wd.St w = gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o)
  s_eq : Wd.s w = s0
  heads_eq : Wd.heads w = fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e_eq : Wd.e w = csE (fun c => Wf (c + o)) (stCsSk U (lkSx kS domain hs hL m hdrLen e Λ) [])
    (WinSc.scEps emax) (toTF R Ks L off o)

/-- **The stage LogUp window's bad event** at the stage prover `A`: the trace's side conditions and the LogUp branch (a
reading of the stage with a doomed LogUp run) with `StgLkAtV`, at the prover's log and the stage trace. -/
def EvStLkJ (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) : Prop :=
  Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))) ∧ (∀ op ∈ ops (A.run G), op.len ≤ L)
    ∧ (∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) ∧ s0 ≤ (ops (A.run G)).length
    ∧ StULk kS domain Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) e Λ G
        (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))
    ∧ StgLkAtV U kS domain Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Λ G
        (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))

variable {U R Ks st hinj hst kS hk domain hs hL off o Wf hW hW64 Pof m hdrLen bgaOf e Λ s0 emax}
variable {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → β} {ops : β → List Op} {w : W}

/-- **`hround` at the stage LogUp window** (`WinStS.stCsF_round` at the one squeeze run). -/
theorem stLkPlug_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : (stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ).Rbr) (he : e ≤ emax)
    (hw : IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax Wd Ap f ops w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  exact stCsF_round U R Ks hbij kS off o Wf hW hW64 _ [] emax
    (fun sx h => by
      rw [lkSx, List.mem_singleton] at h
      subst h
      exact hR)
    (fun sx h => by
      rw [lkSx, List.mem_singleton] at h
      subst h
      exact he)
    (fun sl h => absurd h (by simp)) _ s0 P τ it hin hbd hns

/-- **The cap at the stage LogUp window**: `scEps emax`. -/
theorem stLkPlug_e (hw : IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax Wd Ap f ops w) :
    ∀ τ it, Wd.e w τ it ≤ WinSc.scEps emax := by
  intro τ it
  rw [hw.e_eq]
  exact csE_le _ _ _ _ τ it

/-- **`hstab` at the stage LogUp window**, from `VwLoc s0 Λ` alone (`Stages.RunFS.jcsf_lk_stab`). -/
theorem stLkPlug_stab (hoff : off kS = o) (hΛ : VwLoc s0 Λ) (hws : s0 < hdrLen + 4)
    (hw : IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax Wd Ap f ops w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  rw [hw.St_eq]
  exact stCsF_stab U R Ks st hinj hst kS domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64
    (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind (fun a => OC.ret (f a))) s0
    (fun sx h => by
      rw [lkSx, List.mem_singleton] at h
      subst h
      exact hws)
    (fun k sl h => absurd h (by simp))
    (Stages.RunFS.jcsf_lk_stab kS domain hs hL m hdrLen e Λ s0 hΛ _)
    (fun _ _ _ _ _ _ _ _ _ _ sl h _ => absurd h (by simp))
    H P P' τ qs hc hin hq hpre hans

/-- **`hcov` at the stage LogUp window** (`WinCs.csW_cov`). -/
theorem stLkPlug_cov (hw : IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax Wd Ap f ops w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  exact csW_cov (stepsF R Ks L off Wf hW hW64) s0 (Wd.heads w a) pre it post h hsw

/-- **`hEv` at the stage LogUp window**: `EvStLkJ` at the stage prover `Ap.bind (ret ∘ f)` is a window event on the run
log of `runF` (`WinStS.stCsF_event` with `WinStU.stULk_ever`). -/
theorem stLkPlug_ev (hL64 : L < 2 ^ 64) (hoff : off kS = o) (hws : s0 < hdrLen + 4)
    (hw : IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hev : EvStLkJ U R kS domain hs hL o Wf Pof m hdrLen bgaOf e Λ s0 (Ap.bind (fun a => OC.ret (f a))) ops G) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  obtain ⟨hok, hfit, hnr, hsl, hK, hLV⟩ := hev
  have hP := WinM.mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hr : (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G) := by
    rw [OC.run_bind]
    rfl
  have hwin : ∀ P, ∀ c ∈ stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind (fun a => OC.ret (f a))) P,
      s0 < c.a :=
    stCs_win U _ _ _ s0
      (fun sx h => by
        rw [lkSx, List.mem_singleton] at h
        subst h
        exact hws)
      (fun k sl h => absurd h (by simp))
  have hE : everSt W1 (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind (fun a => OC.ret (f a)))
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops ((Ap.bind (fun a => OC.ret (f a))).run G))) := by
    unfold stCs sqAt csAt lkSx
    rw [hP]
    exact stULk_ever U kS domain Pof m hdrLen bgaOf _ e Λ G _ _ hK hLV
  have hb := stCsF_event R Ks hL64 st hinj hst kS hk domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 _ s0
    hwin (Ap.bind (fun a => OC.ret (f a))) ops G _ hok hfit hnr hsl hE
  rw [hr] at hb
  rw [hw.St_eq, hw.heads_eq, hw.s_eq]
  exact hb

end PlugLk

/-! ## 3. The slots + define draws union window's plug-in -/

section PlugSD

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams)
  (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
  (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
  (s0 emax : ℕ)
variable {W α β : Type}

/-- **Window `w` IS the stage root's slots + define draws union window** (data equations only): its state is SOME of the
two schedules' guarded state, its error the sum of the two charges. -/
structure IsStSDWin (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (Ap : OC (QB L) Dig α) (f : α → β)
    (ops : β → List Op) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kS, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn s0
  St_eq : Wd.St w = fun P τ => ∃ i < 2, gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (stCs U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i)
      (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o) P τ
  s_eq : Wd.s w = s0
  heads_eq : Wd.heads w = fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e_eq : Wd.e w = fun τ it => ∑ i ∈ Finset.range 2, csE (fun c => Wf (c + o))
    (stCsSk U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i))
    (WinSc.scEps emax) (toTF R Ks L off o) τ it

/-- **The stage union window's bad event** at the stage prover `A`: the trace's side conditions, and the slot branch
with `StgTermAtV` or the define branch with `StgDefAtV` (each with its own reading). -/
def EvStSDJ (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) : Prop :=
  Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))) ∧ (∀ op ∈ ops (A.run G), op.len ≤ L)
    ∧ (∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) ∧ s0 ≤ (ops (A.run G)).length
    ∧ ((StUSl U kS domain P0 Pof m hdrLen bgaOf hostOf (Block.absOfC (chainEncB kS domain hs L hL)) F G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))
        ∧ StgTermAtV U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) F G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))))
      ∨ (StUDf kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))
        ∧ StgDefAtV U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Φ G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))))

variable {U R Ks st hinj hst kS hk domain hs hL off o Wf hW hW64 P0 Pof m hdrLen bgaOf hostOf Φ dg F s0 emax}
variable {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → β} {ops : β → List Op} {w : W}

/-- **`hround` at the stage union window**: each schedule's round (`WinStS.stCsF_round`), by the union bound. -/
theorem stSDPlug_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, sx.Rbr)
    (he : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, sx.e ≤ emax)
    (hd : ∀ k, k < P0.geom.slots.length → (Block.slotShape P0 k).2.2 < gP ∧ (Block.slotShape P0 k).2.2 ≤ emax)
    (hw : IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax Wd Ap f ops w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  refine (union_le _ 2 (fun i b => gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (stCs U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i)
      (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o) P
    (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b)))).trans (Finset.sum_le_sum (fun i hi => ?_))
  have hi' := Finset.mem_range.mp hi
  exact stCsF_round U R Ks hbij kS off o Wf hW hW64 _ _ emax
    (fun sx h => hR sx (sdSx_mem kS domain hs hL P0 m hdrLen Φ dg i sx h))
    (fun sx h => he sx (sdSx_mem kS domain hs hL P0 m hdrLen Φ dg i sx h))
    (fun sl h => stSl_deg P0 m hdrLen hostOf _ F emax hd sl (sdSc_mem kS domain hs hL P0 m hdrLen hostOf F i sl h))
    _ s0 P τ it hin hbd (fun h => hns ⟨i, hi', h⟩)

/-- **The cap at the stage union window**: `2·scEps emax`. -/
theorem stSDPlug_e
    (hw : IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax Wd Ap f ops w) :
    ∀ τ it, Wd.e w τ it ≤ ((2 : ℕ) : ℝ≥0∞) * WinSc.scEps emax := by
  intro τ it
  rw [hw.e_eq]
  calc ∑ i ∈ Finset.range 2, csE (fun c => Wf (c + o))
        (stCsSk U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i))
        (WinSc.scEps emax) (toTF R Ks L off o) τ it
      ≤ ∑ _i ∈ Finset.range 2, WinSc.scEps emax := Finset.sum_le_sum (fun i _ => csE_le _ _ _ _ τ it)
    _ = ((2 : ℕ) : ℝ≥0∞) * WinSc.scEps emax := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **`hstab` at the stage union window**, from `VwLoc s0` of the define polynomials `Φ` and the slot polynomials `F`
only (`Stages.RunFS.jcsf_defs_stab`, `WinStS.stSl_stab0`). -/
theorem stSDPlug_stab (hoff : off kS = o) (hΦ : ∀ k h, VwLoc s0 (fun v => Φ v k h))
    (hF : ∀ k sn, VwLoc s0 (fun v => F v k sn))
    (hws : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, s0 < sx.a)
    (hwk : ∀ k, k < P0.geom.slots.length → s0 < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (hw : IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax Wd Ap f ops w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  rw [hw.St_eq]
  have h1 := fun i => stCsF_stab U R Ks st hinj hst kS domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64
    (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i)
    (Ap.bind (fun a => OC.ret (f a))) s0
    (fun sx h => hws sx (sdSx_mem kS domain hs hL P0 m hdrLen Φ dg i sx h))
    (sdSc_win kS domain hs hL P0 m hdrLen hostOf F s0 hwk i)
    (fun G1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sx h ext => Stages.RunFS.jcsf_defs_stab kS domain hs hL P0 m hdrLen
      Φ dg s0 hΦ _ G1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sx (sdSx_mem kS domain hs hL P0 m hdrLen Φ dg i sx h) ext)
    (fun G1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sl h ext => stSl_stab0 kS domain hs hL P0 m hdrLen hostOf F s0 hF
      _ G1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sl (sdSc_mem kS domain hs hL P0 m hdrLen hostOf F i sl h) ext)
    H P P' τ qs hc hin hq hpre hans
  exact ⟨exists_congr (fun i => and_congr_right (fun _ => (h1 i).1)),
    fun it ds => exists_congr (fun i => and_congr_right (fun _ => (h1 i).2 it ds))⟩

/-- **`hcov` at the stage union window** (`WinCs.csW_cov`). -/
theorem stSDPlug_cov
    (hw : IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax Wd Ap f ops w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  exact csW_cov (stepsF R Ks L off Wf hW hW64) s0 (Wd.heads w a) pre it post h hsw

/-- **`hEv` at the stage union window**: `EvStSDJ` at the stage prover `Ap.bind (ret ∘ f)` is a window event on the run
log of `runF` (every schedule is not escaped at the first `s0` heads, `WinStU.stUF_start`; the branch's schedule is
escaped at the end, `WinStS.stCsF_event` from `WinStU.stUSl_ever` / `stUDf_ever`). -/
theorem stSDPlug_ev (hU : U ^ 2 = algebraMap GF K 7) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (hoff : off kS = o)
    (hP0 : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2
      ∧ 56 + 16 * ((Block.slotShape (Pof ch) k).2.2 + 1) ≤ L ∧ 55 + 16 * Block.slotTerms (Pof ch) k ≤ L)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (hostOf k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (hws : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, s0 < sx.a)
    (hwk : ∀ k, k < P0.geom.slots.length → s0 < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (hw : IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hev : EvStSDJ U R kS domain hs hL o Wf P0 Pof m hdrLen bgaOf hostOf Φ dg F s0
      (Ap.bind (fun a => OC.ret (f a))) ops G) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  obtain ⟨hok, hfit, hnr, hsl, hbr⟩ := hev
  have hP := WinM.mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hr : (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G) := by
    rw [OC.run_bind]
    rfl
  have hwin : ∀ i, ∀ P, ∀ c ∈ stCs U (sdSx kS domain hs hL P0 m hdrLen Φ dg i)
      (sdSc kS domain hs hL P0 m hdrLen hostOf F i) (Ap.bind (fun a => OC.ret (f a))) P, s0 < c.a :=
    fun i => stCs_win U _ _ _ s0 (fun sx h => hws sx (sdSx_mem kS domain hs hL P0 m hdrLen Φ dg i sx h))
      (sdSc_win kS domain hs hL P0 m hdrLen hostOf F s0 hwk i)
  obtain ⟨j, hj, hE⟩ : ∃ j < 2, everSt W1 (stCs U (sdSx kS domain hs hL P0 m hdrLen Φ dg j)
      (sdSc kS domain hs hL P0 m hdrLen hostOf F j) (Ap.bind (fun a => OC.ret (f a)))
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops ((Ap.bind (fun a => OC.ret (f a))).run G))) := by
    rcases hbr with ⟨hS, hTV⟩ | ⟨hD, hDV⟩
    · refine ⟨0, by norm_num, ?_⟩
      unfold stCs sqAt csAt
      rw [hP]
      exact stUSl_ever U kS domain P0 Pof m hdrLen bgaOf hostOf _ F G _ _ hU hs hL hL64 hL81 hP0 hgt hgeom hhost hS
        hTV
    · refine ⟨1, by norm_num, ?_⟩
      unfold stCs sqAt csAt
      rw [hP]
      exact stUDf_ever U kS domain P0 Pof m hdrLen bgaOf _ Φ dg G _ _ hP0 hgt (fun ch k hk => (hgeom ch k hk).1) hD
        hDV
  have hend := (stCsF_event R Ks hL64 st hinj hst kS hk domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 _ s0
    (hwin j) (Ap.bind (fun a => OC.ret (f a))) ops G _ hok hfit hnr hsl hE).2
  rw [hr] at hend hok hfit hnr hsl
  rw [hw.St_eq, hw.heads_eq, hw.s_eq]
  refine ⟨fun hx => ?_, ⟨j, hj, hend⟩⟩
  obtain ⟨i, _, h⟩ := hx
  exact stUF_start R Ks hL64 st hinj hst kS hk domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 _ s0
    (hwin i) (ops (f (Ap.run G))) G _ hok hfit hnr hsl h

end PlugSD

/-! ## Non-vacuity -/

section NonVac

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (kS : Option Dig) (hk : Ks kS) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
  (o : UInt64) (Wf : UInt64 → ℕ) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
  (Λ : StgVw L → List (List UInt8 × K) → Prop) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
  (s0 emax : ℕ) {α β : Type} (Ap : OC (QB L) Dig α) (f : α → β) (ops : β → List Op) (c : ι)

/-- **The one-window family built from `IsStLkWin`'s data** (root `c`). -/
noncomputable def stLkWd : Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csIn s0
  St _ := gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o)
  s _ := s0
  heads _ := fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e _ := csE (fun c => Wf (c + o)) (stCsSk U (lkSx kS domain hs hL m hdrLen e Λ) [])
    (WinSc.scEps emax) (toTF R Ks L off o)

/-- **`IsStLkWin` is inhabited** at every parameter. -/
theorem stLkWd_is (hc : st c = (kS, ⟨startMsg domain, hL⟩)) :
    IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax
      (stLkWd U R Ks kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax Ap f ops c) Ap f ops () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

/-- **The one-window family built from `IsStSDWin`'s data** (root `c`). -/
noncomputable def stSDWd : Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csIn s0
  St _ := fun P τ => ∃ i < 2, gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (stCs U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i)
      (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o) P τ
  s _ := s0
  heads _ := fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e _ := fun τ it => ∑ i ∈ Finset.range 2, csE (fun c => Wf (c + o))
    (stCsSk U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i))
    (WinSc.scEps emax) (toTF R Ks L off o) τ it

/-- **`IsStSDWin` is inhabited** at every parameter. -/
theorem stSDWd_is (hc : st c = (kS, ⟨startMsg domain, hL⟩)) :
    IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax
      (stSDWd U R Ks kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax Ap f ops c) Ap f ops () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

end NonVac

section NonVacFix

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (rAll)

/-- **The union bound at two copies of `WinCs`'s one-round schedule**, at the doomed chain `tau0` and the next squeeze:
at most the sum of the two charges. -/
theorem stSD_round2 :
    (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
      {b | ∃ i < 2, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
      ≤ ∑ _i ∈ Finset.range 2, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) :=
  (union_le _ 2 _).trans (Finset.sum_le_sum (fun _ _ => c1Round))

/-- **The union's escape set has a member**: digest `0`, through the first copy. -/
theorem stSD_mem2 :
    (fun _ => 0 : Fin (s1.wd (sq1 1)) → Fin 64) ∈
      {b | ∃ i < 2, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b} :=
  ⟨0, by decide, c1_set_mem⟩

/-- **The evaluated union bound is below `1`**: `2·(1/64)`. -/
theorem stSD_lt_one2 : ∑ _i ∈ Finset.range 2, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hle : ((2 : ℕ) : ℝ≥0∞) * csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
      ≤ ((2 : ℕ) : ℝ≥0∞) * wcE1 := by
    gcongr
    exact csE_le w1 [c1.sk] wcE1 _ tau0 (sq1 1)
  refine lt_of_le_of_lt hle ?_
  rw [wcE1, ← mul_div_assoc]
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [Nat.cast_one, mul_one, one_mul]
  exact_mod_cast (by decide : (2 : ℕ) < 64)

/-- The component's non-vacuity (gate convention): the start chain `tau0` is not escaped (premise; the failure
fixture's side), the union of two copies of the one-round schedule has a member in its escape set (digest `0`), the
union bound holds there and evaluates below `1`; `IsStLkWin` and `IsStSDWin` are inhabited at the empty domain, key
`none`, for EVERY stage parameter `P0`, define polynomials `Φ`, LogUp predicate `Λ` and slot polynomials `F`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := ¬ csSt w1 c1Cs (fun it : ItB 64 => it.1) [] tau0
  honestAccepts b := b ∈ {b | ∃ i < 2, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
      {b | ∃ i < 2, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
      ≤ ∑ _i ∈ Finset.range 2, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ ∑ _i ∈ Finset.range 2, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1
    ∧ (∀ (Λ : StgVw 128 → List (List UInt8 × GF) → Prop),
      IsStLkWin (K := GF) 0 rAll (· = none) WinStU.fxStU none rfl [] rfl WinStU.fxLU (fun _ => 0) 0 (fun _ => 1) 0 0
        0 Λ 1 5
        (stLkWd (K := GF) 0 rAll (· = none) none rfl [] rfl WinStU.fxLU (fun _ => 0) 0 (fun _ => 1) 0 0 0 Λ 1 5
          (OC.ret ()) (fun _ => ()) (fun _ => []) ())
        (OC.ret ()) (fun _ => ()) (fun _ => []) ())
    ∧ (∀ (P0 : Block.BlockParams)
      (Φ : StgVw 128 → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → GF) → GF)
      (F : StgVw 128 → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → GF) → GF),
      IsStSDWin (K := GF) 0 rAll (· = none) WinStU.fxStU none rfl [] rfl WinStU.fxLU (fun _ => 0) 0 (fun _ => 1) P0 0 0
        (fun _ => []) Φ (fun _ => 0) F 1 5
        (stSDWd (K := GF) 0 rAll (· = none) none rfl [] rfl WinStU.fxLU (fun _ => 0) 0 (fun _ => 1) P0 0 0
          (fun _ => []) Φ (fun _ => 0) F 1 5 (OC.ret ()) (fun _ => ()) (fun _ => []) ())
        (OC.ret ()) (fun _ => ()) (fun _ => []) ())

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, c1_tau0_not, stSD_mem2, stSD_round2, stSD_lt_one2,
    fun Λ => stLkWd_is (K := GF) 0 rAll (· = none) WinStU.fxStU none rfl [] rfl WinStU.fxLU (fun _ => 0) 0
      (fun _ => 1) 0 0 0 Λ 1 5 (OC.ret ()) (fun _ => ()) (fun _ => []) () rfl,
    fun P0 Φ F => stSDWd_is (K := GF) 0 rAll (· = none) WinStU.fxStU none rfl [] rfl WinStU.fxLU (fun _ => 0) 0
      (fun _ => 1) P0 0 0 (fun _ => []) Φ (fun _ => 0) F 1 5 (OC.ret ()) (fun _ => ()) (fun _ => []) () rfl⟩

end NonVacFix

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL
