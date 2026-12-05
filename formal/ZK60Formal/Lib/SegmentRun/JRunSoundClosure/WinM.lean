/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W3: **`M`'s window core on block `k`'s chain**
(`WinCs` at `M`'s masked-opening schedule; `SharpM.lean`, `JBlockM.lean`, `OpenKnowChain.lean` untouched).

`M`'s chain lemma (`SharpM.evMJ_boundS`, `OpenKnowChain.mask_knowledge_chain_posS`) is `CountW16Chain`'s composition
on block `k`'s chain `chainEncB key domain hs L hL` with steps `stBJ pr L`, heads `headsJ pr L`, window start
`hdrLen + 8`, schedule `maskCsAt … (DmJ …) … A` (one sub-protocol at `aM`) and error `maskEps`. Its pre-lift data, in
the form `RunFS.Wins` and `WinRun.run_chain_sound_F` take:

* `mCs` (the schedule at the block prover `A`), `mSk` (its skeleton), the window's state `csSt pr.W (mCs …) _`,
  error `csE pr.W mSk (maskEps …) _`, range `csIn (hdrLen + 8)`;
* **`mW_round`** (`hround`), **`mW_stab`** (`hstab`, from `colsMJ_stable`), **`mW_start`** (STARTS NOT ESCAPED at
  the first `hdrLen + 8` heads, from `headsJ_hd`), `mW_e_le` (`e ≤ maskEps`), and `csW_cov` for `hcov`;
* **`mW_end`** / **`mW_event`**: `EvMJ` (the block's bad event: `M` enters its window at `aM` with its claim false of the
  extracted data, and is alive at the chain's end) implies, at ANY log `RL` on which the block prover's log is read back
  (`proverLog A RL = (A.runLog G).2`), that the window is not escaped at the first `hdrLen + 8` heads and is escaped at
  the end of `headsJ`; `mW_proverLog`: that premise holds at the run's log (the prover `A0` then the verifier's chains)
  for the block prover `A0.bind (ret ∘ f)` (`OC.runLog_bind`, `proverLog_runLog`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the window's start premise `hdrLen + 8 < aM` holds at the fixture profile
`BridgeH.BlkM.ncPr` (`mW_win_nc`), and `M`'s per-round error at J's parameters over `GF` is positive (`Budget97.jcMask_lb`),
so the window's charge is not inert; the probability bound `mW_round` is `WinCs.csW_round` at `M`'s schedule, whose
fixture (`WinCs.nonVacuity`) has a member at an evaluated bound below `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SharpM
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunFS

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinM

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open scoped ENNReal

section M

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`M`'s schedule at the block prover `A`**, as a function of the log. -/
noncomputable def mCs (A : OC (QB L) Dig JOut) : List (QB L × Dig) → List (CSub Dig) :=
  maskCsAt U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega pr.S pr.aM (DmJ U pr L h64 key domain hs hL)
    (Equiv.refl _) A

/-- **`M`'s skeleton** (the same at every log). -/
noncomputable def mSk : List CSk :=
  [(maskCSubX U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega pr.S pr.aM (DmJ U pr L h64 key domain hs hL [])
    (Equiv.refl _) (fun _ => False)).sk]

theorem mCs_mem (A : OC (QB L) Dig JOut) (P : List (QB L × Dig)) (c : CSub Dig)
    (hc : c ∈ mCs U hbij pr L h64 key domain hs hL A P) :
    c = maskCSubX U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega pr.S pr.aM
      (DmJ U pr L h64 key domain hs hL (proverLog A P)) (Equiv.refl _) (fun _ => False) :=
  List.mem_singleton.mp hc

/-- **`M`'s window starts after `hdrLen + 8` entries**. -/
theorem mW_win (A : OC (QB L) Dig JOut) : ∀ P, ∀ c ∈ mCs U hbij pr L h64 key domain hs hL A P, pr.hdrLen + 8 < c.a := by
  intro P c hc
  rw [mCs_mem U hbij pr L h64 key domain hs hL A P c hc]
  show pr.hdrLen + 8 < pr.aM
  unfold JMProf.aM
  omega

/-- **`hround` for `M`'s window**: from a not-escaped chain of whole steps, a uniform step escapes with probability
at most the step's charge. -/
theorem mW_round (hk : 0 < J.P.nFunctionals) (A : OC (QB L) Dig JOut) (P : List (QB L × Dig))
    (τ : List (ItB L × Dig)) (it : ItB L)
    (hbd : ∃ hs : List (ItB L), τ.map Prod.fst = hs.flatMap (stBJ pr L).items)
    (hns : ¬ csSt pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) P τ) :
    (PMF.uniformOfFintype (Fin ((stBJ pr L).wd it) → Dig)).toOuterMeasure
      {b | csSt pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) P
        (τ ++ (stBJ pr L).ents it (List.ofFn b))}
      ≤ csE pr.W (mSk U hbij pr L h64 key domain hs hL) (maskEps (K := K) J.P.nFunctionals pr.S)
        (fun it : ItB L => it.1) τ it :=
  csW_round pr.W pr.W_pos (mCs U hbij pr L h64 key domain hs hL A) (mSk U hbij pr L h64 key domain hs hL)
    (fun _ => rfl) (maskEps (K := K) J.P.nFunctionals pr.S)
    (fun P c hc => by
      rw [mCs_mem U hbij pr L h64 key domain hs hL A P c hc]
      exact maskCSubX_rbr U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega_prim hk pr.S pr.aM _ (Equiv.refl _) _)
    (fun P c hc => by
      rw [mCs_mem U hbij pr L h64 key domain hs hL A P c hc]
      exact le_rfl)
    (fun P k' c τ h ks ds hc _ _ _ _ hrel => by
      rw [mCs_mem U hbij pr L h64 key domain hs hL A P c (List.mem_of_getElem? hc)] at hrel
      exact absurd hrel id)
    _ (stBJ pr L) (stepsB_ok L pr.W pr.W_pos pr.W_le) P τ it hbd hns

/-- `M`'s window error is at most `maskEps`. -/
theorem mW_e_le (τ : List (ItB L × Dig)) (it : ItB L) :
    csE pr.W (mSk U hbij pr L h64 key domain hs hL) (maskEps (K := K) J.P.nFunctionals pr.S) (fun it : ItB L => it.1)
      τ it ≤ maskEps (K := K) J.P.nFunctionals pr.S :=
  csE_le _ _ _ _ τ it

/-- **`hstab` for `M`'s window** (step-local, on a logged chain of block `k`'s chain in the window). -/
theorem mW_stab (A : OC (QB L) Dig JOut) (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig))
    (qs : List (QB L)) (hc : (chainEncB key domain hs L hL).Chain G τ qs) (hin : csIn (pr.hdrLen + 8) (τ.map Prod.fst))
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (hans : ∀ e ∈ P', e.2 = G e.1) :
    (csSt pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) P τ
        ↔ csSt pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) P' τ)
      ∧ ∀ (it : ItB L) (ds : List Dig),
        (csSt pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) P (τ ++ (stBJ pr L).ents it ds)
          ↔ csSt pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) P'
            (τ ++ (stBJ pr L).ents it ds)) :=
  csW_stab pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) (stBJ pr L)
    (chainEncB key domain hs L hL) (pr.hdrLen + 8) (mW_win U hbij pr L h64 key domain hs hL A)
    (fun H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 ext => by
      unfold mCs
      rw [maskCsAt, maskCsAt, allSt_singleton, allSt_singleton]
      refine subSt_congr pr.W _ _ _ rfl rfl Iff.rfl ?_
      have he : DmJ U pr L h64 key domain hs hL (proverLog A P1)
            ((τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take pr.aM)
          = DmJ U pr L h64 key domain hs hL (proverLog A P1')
            ((τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take pr.aM) := by
        unfold DmJ
        rw [colsMJ_stable pr L h64 key domain hs hL H τ1 qs1 hc1 hl1 P1 P1' hq1 hpre1 A ext pr.aM
          (by unfold JMProf.aM; omega)]
      simp only [maskCSubX, toCSub, he])
    G P P' τ qs hc hin hq hpre hans

/-- **STARTS NOT ESCAPED**: at the first `hdrLen + 8` heads of `headsJ`, `M`'s window is not escaped. -/
theorem mW_start (hL64 : L < 2 ^ 64) (A : OC (QB L) Dig JOut) (P : List (QB L × Dig)) (G : QB L → Dig) (o : JOut) :
    ¬ csSt pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) P
      ((chainEncB key domain hs L hL).chainFrom G [] (((headsJ pr L o).take (pr.hdrLen + 8)).flatMap
        (stBJ pr L).items)) :=
  csW_start_heads pr.W _ _ (stBJ pr L) (chainEncB key domain hs L hL) (pr.hdrLen + 8)
    (mW_win U hbij pr L h64 key domain hs hL A) P G (headsJ pr L o) (headsJ_hd pr L hL64 o)

/-- **The block's bad event is an escape at the end**: `EvMJ` implies, at any log `RL` on which the block prover's
log reads back, that `M`'s window is escaped at the end of `headsJ`. -/
theorem mW_end (A : OC (QB L) Dig JOut) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hP : proverLog A RL = (A.runLog G).2) (hev : EvMJ U hbij pr L h64 key domain hs hL A G) :
    csSt pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) RL
      ((chainEncB key domain hs L hL).chainFrom G [] ((headsJ pr L (A.run G)).flatMap (stBJ pr L).items)) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hev
  unfold csSt mCs
  rw [maskCsAt, hP]
  refine csW_end pr.W _ _ ⟨0, _, rfl, h1, h2, h3, id⟩ ?_
  rw [allSt_singleton]
  exact h4

/-- **`M`'s window event**: the block's bad event `EvMJ` implies the window starts not escaped (first `hdrLen + 8`
heads) and ends escaped (all of `headsJ`), at any log on which the block prover's log reads back. -/
theorem mW_event (hL64 : L < 2 ^ 64) (A : OC (QB L) Dig JOut) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hP : proverLog A RL = (A.runLog G).2) (hev : EvMJ U hbij pr L h64 key domain hs hL A G) :
    ¬ csSt pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G [] (((headsJ pr L (A.run G)).take (pr.hdrLen + 8)).flatMap
          (stBJ pr L).items))
      ∧ csSt pr.W (mCs U hbij pr L h64 key domain hs hL A) (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G [] ((headsJ pr L (A.run G)).flatMap (stBJ pr L).items)) :=
  ⟨mW_start U hbij pr L h64 key domain hs hL hL64 A RL G (A.run G), mW_end U hbij pr L h64 key domain hs hL A G RL hP hev⟩

end M

section Log

open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS

/-- **The block prover's log reads back on the run's log**: for the run's prover `A0` and the block prover
`A0.bind (ret ∘ f)` (the run's output projected to block `k`'s), `proverLog` of the run's log (`runF`: the prover,
then the verifier's chains) is the prover's log. -/
theorem mW_proverLog {ι It Q D α β : Type} [DecidableEq Q] [DecidableEq D] (C : ChainEncF ι It Q D) (S : Steps It)
    (A0 : OC Q D α) (chs : α → List (ι × List It)) (f : α → β) (H : Q → D) :
    proverLog (A0.bind (fun o => OC.ret (f o))) ((runF C S A0 chs).runLog H).2
      = ((A0.bind (fun o => OC.ret (f o))).runLog H).2 := by
  have h1 : ((A0.bind (fun o => OC.ret (f o))).runLog H).2 = (A0.runLog H).2 := by
    rw [OC.runLog_bind]
    simp [OC.runLog]
  rw [runF, OC.runLog_bind, h1, ← h1]
  exact proverLog_runLog _ H _

end Log

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM (ncPr)

/-- At the fixture profile `ncPr`, `M`'s window starts before `M`'s sub-protocol (`hdrLen + 8 < aM`). -/
theorem mW_win_nc : ncPr.hdrLen + 8 < ncPr.aM := by
  unfold JMProf.aM
  omega

/-- The component's non-vacuity (gate convention): the window's start premise holds at `ncPr`, and `M`'s per-round
error at J's parameters over `GF` is positive. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ncPr.hdrLen + 8 < ncPr.aM
  honestAccepts _ := (0 : ℝ≥0∞) < maskEps (K := GF) 34 23

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), mW_win_nc, lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.Budget97.jcMask_lb (K := GF) 34 23)⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinM
