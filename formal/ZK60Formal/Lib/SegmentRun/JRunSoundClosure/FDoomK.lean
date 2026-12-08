/-
Profile J v2 (D109), D105's own-query route (3), option (A) of the reduction lane's FINDING 27, second file: **a kind's
first-doom count at a stage prover `A.bind R`**, the kinds' `εmax` charged only on the adversary's queries.

`RunExtractKinds.FirstKind.prob_le` bounds a kind's event at a prover making `q` queries by
`q·εmax + B + collBound (q + ℓ + 1) + collBound (q + ℓ + 2)`. At a stage prover `A.bind R` (adversary, then the replay
of the run verifier's transcript) this file charges `εmax` on `A`'s `qa` queries and on the replay's off-chain link
queries (`nX`, `0` when the replay is the chain) only: the replay's other queries enter only the collision terms. The
kind's schedule is read on the WHOLE stage-prover log, and the kind's own `hstab` (L24-2's weak stability) moves each
on-chain step's escape probability to that log, so no extraction invariance is needed.

* `bndB` (the bound), **`FirstKind.prob_le_bind`** (any `nX` off-chain positions, `hoff`), **`FirstKind.prob_le_bind_rc`**
  (the replay is the chain: `nX = 0`);
* `bndB_le_bnd`: never worse than `FirstKind.bnd (qa + qR)`; `bndB_add`: the saving is exactly `qR·εmax` at `nX = 0`.

The proof is `ZoneCodeFirst.fs_code_chain_first_log`'s with `FDoomB.chain_sound_wide_seq_B` in place of
`chain_sound_wide_seq_L`: the step bound from the kind's round-by-round lemmas (`codeRbr_step_pos`), the verifier's
escape probabilities along its chain at most its first-doom charge, so at most `B` (`firstCharge_vSum_le`).

Named premise: `hoff` (at most `nX` off-chain link queries after the adversary; from `FDoomB.ReplayChain` at `nX = 0`).
It carries no conclusion: it is a property of the replay's queries, discharged at J by the replay-is-chain facts.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the premise side at `FDoomB`'s fixture (the empty replay is the chain, a
replay asking an off-chain link is not); the bound's arithmetic at a concrete kind's constants (`εmax = 2^-104`,
`B = 3·2^-104`, `qa = 2^64`, `qR = 2^25`, `ℓ = 2^21`) is below `1`; failure control: there the charged bound
`FirstKind.bnd` form exceeds the own-query one by `qR·εmax > 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunExtractKinds
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FDoomB

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK

open ZK60 ZK60.Sound ZK60.Exec ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomB (escP OffAt ReplayChain offFin_of_rc chain_sound_wide_seq_B)
open scoped ENNReal

section Kind

variable {Lq : ℕ} {β : Type}

/-- **The kind's bound at a stage prover**: `(qa + nX)·εmax + B + collBound T + collBound (T + 1)`,
`T = qa + qR + ℓ + 1`. -/
noncomputable def bndB (K : FirstKind Lq β) (qa qR nX : ℕ) : ℝ≥0∞ :=
  ((qa + nX : ℕ) : ℝ≥0∞) * K.εmax + K.B + collBound (qa + qR + K.ℓ + 1) Dig + collBound (qa + qR + K.ℓ + 1 + 1) Dig

/-- **A kind's event at the stage prover `A.bind R` has probability at most `bndB`**: the kind's `εmax` on the
adversary's queries and the replay's off-chain link queries only. -/
theorem FirstKind.prob_le_bind (K : FirstKind Lq β) {α : Type} (A : OC (QB Lq) Dig α) (R : α → OC (QB Lq) Dig β)
    (qa : ℕ) (hA : A.Bounded qa) (qR : ℕ) (hRb : ∀ a, (R a).Bounded qR) (nX : ℕ)
    (hoff : ∀ H : QB Lq → Dig, ∃ F : Finset ℕ, F.card ≤ nX ∧ ∀ t, OffAt K.C K.S K.heads A R H t → t ∈ F) :
    prH (K.Ev (A.bind R)) ≤ bndB K qa qR nX := by
  set A' := A.bind R with hA'def
  have hround : ∀ (P : List (QB Lq × Dig)) (τ : List (K.It × Dig)) (it : K.It), K.s ≤ τ.length →
      (∃ hs : List K.It, τ.map Prod.fst = hs.flatMap K.S.items) →
      ¬ everG K.W (firstSt K.W (K.cs (proverLog A' P))) (τ.map (toTE K.toT)) →
      (PMF.uniformOfFintype (Fin (K.S.wd it) → Dig)).toOuterMeasure
        {b | everG K.W (firstSt K.W (K.cs (proverLog A' P))) ((τ ++ K.S.ents it (List.ofFn b)).map (toTE K.toT))}
        ≤ firstCharge K.W (K.cs (proverLog A' P)) (τ.map (toTE K.toT)) (K.toT it) := by
    intro P τ it _ hbd hns
    exact codeRbr_step_pos K.W K.toT K.S K.hS
      (everG_rbr K.W _ _ (firstSt_rbr K.W K.hW (K.cs (proverLog A' P)) (K.hsort _) (K.hR _) (K.hnorel _))) τ it hbd hns
  have hstabW : ∀ (H : QB Lq → Dig) (L : List (QB Lq × Dig)) (t : ℕ) (τ : List (K.It × Dig)) (qs : List (QB Lq))
      (it : K.It) (e2 : Dig),
      K.C.Chain H τ qs → K.s ≤ τ.length → (∃ hs : List K.It, τ.map Prod.fst = hs.flatMap K.S.items) →
      (∀ z ∈ qs, z ∈ (L.take t).map Prod.fst) → (∀ e ∈ L, e.2 = H e.1) →
      L[t]? = some (K.C.link (K.C.lastD H τ) it, e2) → K.C.link (K.C.lastD H τ) it ∉ (L.take t).map Prod.fst →
        (everG K.W (firstSt K.W (K.cs (proverLog A' (L.take t)))) (τ.map (toTE K.toT))
            ↔ everG K.W (firstSt K.W (K.cs (proverLog A' L))) (τ.map (toTE K.toT)))
        ∧ ∀ ds : List Dig,
          (everG K.W (firstSt K.W (K.cs (proverLog A' (L.take t)))) ((τ ++ K.S.ents it ds).map (toTE K.toT))
            ↔ everG K.W (firstSt K.W (K.cs (proverLog A' L))) ((τ ++ K.S.ents it ds).map (toTE K.toT))) := by
    intro H L t τ qs it e2 hc hs hbd hq hL ht hfirst
    have key : ∀ ext : List (K.It × Dig), (ext = [] ∨ ∃ ds, ext = K.S.ents it ds) →
        (everG K.W (firstSt K.W (K.cs (proverLog A' (L.take t)))) ((τ ++ ext).map (toTE K.toT))
          ↔ everG K.W (firstSt K.W (K.cs (proverLog A' L))) ((τ ++ ext).map (toTE K.toT))) :=
      fun ext hext => everG_congr K.W _ _ _
        (fun τ' hτ' => K.hstab A' H L t τ qs it e2 hc hs hbd hq hL ht hfirst ext hext τ' hτ')
    refine ⟨?_, fun ds => key (K.S.ents it ds) (Or.inr ⟨ds, rfl⟩)⟩
    have h := key [] (Or.inl rfl)
    rw [List.append_nil] at h
    exact h
  set St : List (QB Lq × Dig) → List (K.It × Dig) → Prop :=
    fun P τ => everG K.W (firstSt K.W (K.cs (proverLog A' P))) (τ.map (toTE K.toT)) with hSt
  have hroundε : ∀ (P : List (QB Lq × Dig)) (τ : List (K.It × Dig)) (it : K.It), K.s ≤ τ.length →
      (∃ hs : List K.It, τ.map Prod.fst = hs.flatMap K.S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (K.S.wd it) → Dig)).toOuterMeasure {b | St P (τ ++ K.S.ents it (List.ofFn b))}
        ≤ K.εmax :=
    fun P τ it h1 h2 h3 => (hround P τ it h1 h2 h3).trans (firstCharge_le K.W _ K.εmax (K.hε _) _ _)
  have hB : ∀ H : QB Lq → Dig, K.C.vSumFrom (escP K.S St K.s ((K.C.stepRun K.S K.heads A').runLog H).2) H []
      ((K.heads (A'.run H)).flatMap K.S.items) ≤ K.B := by
    intro H
    refine (vSumFrom_le_along K.C _ (fun τ it => firstCharge K.W
      (K.cs (proverLog A' ((K.C.stepRun K.S K.heads A').runLog H).2)) (τ.map (toTE K.toT)) (K.toT it)) H [] _
      (fun j _ => ?_)).trans (firstCharge_vSum_le K.C K.toT K.W _ (K.hsort _) K.B (K.hB _) H _)
    classical
    unfold escP
    split_ifs with hc
    · exact hround _ _ _ hc.1 hc.2.1 hc.2.2
    · exact zero_le
  have hmain := chain_sound_wide_seq_B K.C K.S St K.s K.εmax hroundε hstabW K.heads K.ℓ K.hℓ A R K.B hB qa hA qR hRb
    nX hoff
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  obtain ⟨hent, hall⟩ := hH
  have hpl : proverLog A' ((K.C.stepRun K.S K.heads A').runLog H).2 = (A'.runLog H).2 := by
    rw [ChainEnc.stepRun, OC.runLog_bind]
    exact proverLog_runLog A' H _
  refine ⟨?_, ?_⟩
  · refine not_everG_first_short K.W _ _ (fun c hc => lt_of_le_of_lt ?_ (K.hwin _ c hc))
    rw [List.length_map, ChainEnc.chainFrom_length, List.length_nil, zero_add]
    exact K.hhd _
  · show everG K.W (firstSt K.W (K.cs (proverLog A' ((K.C.stepRun K.S K.heads A').runLog H).2)))
      ((K.C.chainFrom H [] ((K.heads (A'.run H)).flatMap K.S.items)).map (toTE K.toT))
    rw [hpl]
    exact everG_first_of_event K.W _ (K.hsort _) (K.hnorel _) _ hent hall

/-- **When the replay is the chain** the kind pays `εmax` on the adversary's queries only. -/
theorem FirstKind.prob_le_bind_rc (K : FirstKind Lq β) {α : Type} (A : OC (QB Lq) Dig α) (R : α → OC (QB Lq) Dig β)
    (hrc : ReplayChain K.C K.S K.heads A R) (qa : ℕ) (hA : A.Bounded qa) (qR : ℕ) (hRb : ∀ a, (R a).Bounded qR) :
    prH (K.Ev (A.bind R)) ≤ bndB K qa qR 0 :=
  FirstKind.prob_le_bind K A R qa hA qR hRb 0 (offFin_of_rc K.C K.S K.heads A R hrc)

/-- The own-query bound plus the replay's `qR·εmax` is the charged bound `FirstKind.bnd (qa + qR)`. -/
theorem bndB_add (K : FirstKind Lq β) (qa qR : ℕ) :
    bndB K qa qR 0 + (qR : ℝ≥0∞) * K.εmax = K.bnd (qa + qR) := by
  unfold bndB FirstKind.bnd
  rw [Nat.add_zero, Nat.cast_add, add_mul]
  ring

/-- **Never worse than the charged bound.** -/
theorem bndB_le_bnd (K : FirstKind Lq β) (qa qR : ℕ) : bndB K qa qR 0 ≤ K.bnd (qa + qR) := by
  rw [← bndB_add K qa qR]
  exact le_self_add

end Kind

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.FSChain (smallChain smallHeads zeroProver)
open ZK60.Lib (oneSteps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomB (fxRep fxRBad fx_rc fx_rc_fail)

/-- **The bound in units of `2^-128` at a concrete kind's constants**: `εmax = 2^24` units (`2^-104`), `B = 3·2^24`,
`ℓ = 2^21`; each collision term rounded up to whole units (`T·(T − 1)/2 / 2^128 + 1`). -/
def fxUnits (qa qR nX : ℕ) : ℕ :=
  (qa + nX) * 2 ^ 24 + 3 * 2 ^ 24 + ((qa + qR + 2 ^ 21 + 1) * (qa + qR + 2 ^ 21) / 2 / 2 ^ 128 + 1)
    + ((qa + qR + 2 ^ 21 + 2) * (qa + qR + 2 ^ 21 + 1) / 2 / 2 ^ 128 + 1)

/-- At `qa = 2^64`, `qR = 2^25`, `nX = 0` the own-query bound is below `1` (`2^128` units). -/
theorem fx_units_lt : fxUnits (2 ^ 64) (2 ^ 25) 0 < 2 ^ 128 := by
  unfold fxUnits; norm_num

/-- Failure control: charging the replay's `2^25` queries `εmax` each costs `2^49` more units. -/
theorem fx_units_saving : fxUnits (2 ^ 64 + 2 ^ 25) 0 0 = fxUnits (2 ^ 64) (2 ^ 25) 0 + 2 ^ 25 * 2 ^ 24 := by
  unfold fxUnits; norm_num

/-- The component's non-vacuity (gate convention): the premise side at `FDoomB`'s fixture (the empty replay is the
chain; a replay asking an off-chain link is not); the own-query bound below `1` at a concrete kind's constants, and
strictly below the charged one there. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises qR := qR = 2 ^ 25 ∧ ReplayChain smallChain (oneSteps Bool) smallHeads zeroProver fxRep
    ∧ ¬ ReplayChain smallChain (oneSteps Bool) smallHeads zeroProver fxRBad
  honestAccepts qR := fxUnits (2 ^ 64) qR 0 < 2 ^ 128 ∧ fxUnits (2 ^ 64) qR 0 < fxUnits (2 ^ 64 + qR) 0 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(2 ^ 25 : ℕ), ⟨rfl, fx_rc, fx_rc_fail⟩, fx_units_lt, ?_⟩
  show fxUnits (2 ^ 64) (2 ^ 25) 0 < fxUnits (2 ^ 64 + 2 ^ 25) 0 0
  rw [fx_units_saving]
  norm_num

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK
