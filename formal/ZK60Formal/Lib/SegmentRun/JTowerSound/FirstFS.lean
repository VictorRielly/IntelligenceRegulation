/-
D102 step 7, lane J7 tower soundness, bridge B5 (D63, profile J `w16b6j-dev-v1`): **the first rung's Fiat–Shamir
assembly on the code's chain**, the bind followed by its child (the first rung's own rounds), with the statements read
from the LOG (the source table `vxLog` and the W2 message `gYlog` are functions of the prover's log), through the
NON-vacuous lift `fs_code_handoff_log_pos_step` (`CodeHandoffStep.lean`) on any real `ChainEnc`.

Nothing here uses the D103-vacuous lifts `first_nest_sound*`, `first_path_sound*` or `first_path_sound_round`.

**What is defined and proved.**
* `JFam`, `JFamEq`: the family of chain readings the step-local stability premises quantify over (a prefix of a logged
  chain, or of that chain and one more step) and "a function of the log is frozen on that family".
* **`jfs_handoff_fam`**: `fs_code_handoff_log_pos_step` with the receiver's start-claim stability (`hst0`) asked only
  on that family (the original asks it for EVERY reading, which no log-read statement meets: a header naming a root
  never absorbed reads a different table under a longer log). Same proof; the dropped premises `hRn₁`, `hRn₂` were not
  used by the original's proof.
* `JFirst`: the first rung's configuration (the bind's window `a₁` and labels, the child's window `a₂`, its round
  widths, the code `enc`, the radius `e`, `kr` row bits) and its three LOG-READ functions: the bind's data `datB P x`
  (claims, values, source table), U's row `uB P x`, the W2 message reader `gYP P` (for J: `vxLog` and `gYlog` at
  `proverLog A P`, `Vx.lean`, `B6bFirstLog.lean`).
* `JFirst.bindSub` (the bind, `bindCSub` at `datB P`) and `JFirst.childSub` (the first rung's rounds, `rungCSub` with the
  W2 message `gYP P`, its statement `childX` read off its header: the bind's statement and the bind's draws `bindDraws`
  read by the bind's own reader, or `none` when the bind's round is not read there; `childG`, `childDat`: at `some`,
  the first rung at those draws on the bind's table; at `none`, a statement that is FALSE, `child_none_false`).
* **`JFirst.hand`**: the hand-off premise `hhand` is PROVED (no hypothesis): the child's start claim true at its
  window makes the bind alive at the end, because the child's statement IS the bind's output at the draws the bind's
  reader reads (the reader is frozen after its one round).
* **`JFirst.rd_bind`**, **`JFirst.rd_child`**, **`JFirst.st0_child`**: the stability premises `hrd₁`, `hrd₂`,
  `hst0` from two plain data premises: the bind's data and U's row at the bind's header frozen on the family
  (`hdat`), and the W2 message the child's reader reads frozen on the family (`hgy`; `gYlog_stable_of_cRd` is its
  form on the nest chain).
* **`JFirst.first_fs`** (the B5 bound): for a `q`-query prover, the probability that the bind enters its window with
  its source statement FALSE (`¬ FirstSrcGood` of the log-read data at the bind's header) while the first rung's
  rounds are alive at the end is at most
  `q·max(εB, εR) + (εB + (kr + 3)·εR) + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 2) Dig`,
  `εB = 1/|F|·bias^(2 wT)` (`errB`), `εR = rungErr …` (`errR`), for every chain encoding `C`, steps `S` with
  `StepsOK`, and header length `s < a₁`.
* Fixtures: `child_none_false` (the guard statement has no member), `src_false_unit` (the event's statement part has a
  member: one claim of value `1` with zero coefficients is false of EVERY table), **`first_fs_J_le`** (the bound
  evaluated at J's installed first rung, `|F| = p²`, code `2^20`, 275 positions, `wT ≤ 2^30`: at most
  `(q + kr + 4)·2^-106 + 2^-100`) and **`first_fs_J_lt_one`** (strictly below `1` for `q, kr ≤ 2^60`).

**Not here (B4).** The premises `hdat` and `hgy` for J's chain (`nestEncB`) and J's `xOf₁` (the roots and claims the
header names, absorbed in the first `s` entries; `vxLog_stable`, `gYlog_stable_of_cRd`), `StepsOK` (`stepsN_ok`), and
the inclusion of `evFirstSrc` in this theorem's event (the executable verifier's acceptance read as the chain reader's
acceptance, outgoing W2 weights = `nextVal`) with the two Merkle extraction events.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.Vx
import ZK60Formal.CodeHandoffStep
import ZK60Formal.B6bFirstLog

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open scoped ENNReal

/-! ## 1. The hand-off composition with the stability asked on the step family -/

section Fam

variable {D Q It' : Type}

/-- **The step family**: a prefix of a logged chain's readings, or of that chain and one more step. -/
def JFam (toT : It' → TItem) (S : Steps It') (τ : List (It' × D)) (L : List (TItem × D)) : Prop :=
  (∃ j, L = (τ.map (toTE toT)).take j)
    ∨ ∃ (it : It') (ds : List D) (j : ℕ), L = ((τ ++ S.ents it ds).map (toTE toT)).take j

/-- **A function of the log frozen on the step family**: once the chain's first `s` entries are logged, a longer log
gives the same value on every reading of the family. -/
def JFamEq {β : Type} (C : ChainEnc It' Q D) (toT : It' → TItem) (S : Steps It') (s : ℕ)
    (g : List (Q × D) → List (TItem × D) → β) : Prop :=
  ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), C.Chain H τ qs →
    s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      ∀ L, JFam toT S τ L → g P L = g P' L

variable [Fintype D] [Nonempty D] [DecidableEq D] [Fintype Q] [DecidableEq Q]

/-- **`fs_code_handoff_log_pos_step` with the receiver's start-claim stability asked on the step family only.** -/
theorem jfs_handoff_fam (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (c₁ c₂ : List (Q × D) → CSub D)
    (a₁ a₂ : ℕ) (ha₁ : ∀ P, (c₁ P).a = a₁) (ha₂ : ∀ P, (c₂ P).a = a₂) (ha : a₁ ≤ a₂) (sk₁ sk₂ : CSk)
    (hsk₁ : ∀ P, (c₁ P).sk = sk₁) (hsk₂ : ∀ P, (c₂ P).sk = sk₂) (εmax : ℝ≥0∞)
    (hR₁ : ∀ P, RbrWide (c₁ P).R.n (c₁ P).R.w (c₁ P).St (c₁ P).ε)
    (hR₂ : ∀ P, RbrWide (c₂ P).R.n (c₂ P).R.w (c₂ P).St (c₂ P).ε)
    (hε₁ : ∀ P, (c₁ P).ε ≤ εmax) (hε₂ : ∀ P, (c₂ P).ε ≤ εmax)
    (C : ChainEnc It' Q D) (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S)
    {α : Type} (heads : α → List It') (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (s : ℕ) (hs₁ : s < a₁) (hhd : ∀ o, (((heads o).take s).flatMap S.items).length ≤ s)
    (hrd₁ : JFamEq C toT S s (fun P L => rdAlive W (c₁ P) L))
    (hrd₂ : JFamEq C toT S s (fun P L => rdAlive W (c₂ P) L))
    (hst0 : JFamEq C toT S s (fun P L => (c₂ P).St (L.take a₂) []))
    (hhand : ∀ P (τ : List (TItem × D)), a₂ ≤ τ.length → tRem W (τ.take a₂) = some 0 →
      (c₂ P).St (τ.take a₂) [] → rdAlive W (c₁ P) τ)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => a₂ ≤ (cChain C toT S H (heads (A.run H))).length
        ∧ tRem W ((cChain C toT S H (heads (A.run H))).take a₁) = some 0
        ∧ tRem W ((cChain C toT S H (heads (A.run H))).take a₂) = some 0
        ∧ ¬ (c₁ ((C.stepRun S heads A).runLog H).2).St ((cChain C toT S H (heads (A.run H))).take a₁) []
        ∧ rdAlive W (c₂ ((C.stepRun S heads A).runLog H).2) (cChain C toT S H (heads (A.run H))))
      ≤ (q : ℝ≥0∞) * εmax + ([sk₁, sk₂].map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum
        + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  have hmain := fs_code_chain_sound_sched_log_pos_step W hW (fun P => handCs W (c₁ P) (c₂ P)) [sk₁, sk₂]
    (fun P => by rw [← hsk₁ P, ← hsk₂ P]; try rfl) εmax
    (fun P c hc => by
      simp only [handCs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hR₁ P
      · exact hR₂ P)
    (fun P c hc => by
      simp only [handCs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hε₁ P
      · exact hε₂ P)
    (fun P => handCs_frame W (c₁ P) (c₂ P)) C toT S hS heads ℓ hℓ s
    (fun P c hc => by
      simp only [handCs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · show s < (c₁ P).a
        rw [ha₁]; exact hs₁
      · show s < (c₂ P).a
        rw [ha₂]; omega) hhd
    (fun H P P' τ qs hc hl hq hpre hans => by
      have key : ∀ L : List (TItem × D), JFam toT S τ L →
          (allSt W (handCs W (c₁ P) (c₂ P)) L ↔ allSt W (handCs W (c₁ P') (c₂ P')) L) := by
        intro L hLp
        rw [handCs, handCs, allSt_pair, allSt_pair]
        have r₁ := Iff.of_eq (hrd₁ H P P' τ qs hc hl hq hpre hans L hLp)
        have r₂ := Iff.of_eq (hrd₂ H P P' τ qs hc hl hq hpre hans L hLp)
        have z := Iff.of_eq (hst0 H P P' τ qs hc hl hq hpre hans L hLp)
        refine and_congr ?_ ?_
        · show (L.length < (c₁ P).a ∨ rdAlive W (c₁ P) L ∨ handRel W (c₂ P).a (c₂ P).St L)
            ↔ (L.length < (c₁ P').a ∨ rdAlive W (c₁ P') L ∨ handRel W (c₂ P').a (c₂ P').St L)
          unfold handRel
          rw [ha₁, ha₁, ha₂, ha₂]
          exact or_congr Iff.rfl (or_congr r₁ (and_congr Iff.rfl (and_congr Iff.rfl (not_congr z))))
        · show (L.length < (c₂ P).a ∨ rdAlive W (c₂ P) L ∨ False)
            ↔ (L.length < (c₂ P').a ∨ rdAlive W (c₂ P') L ∨ False)
          rw [ha₂, ha₂]
          exact or_congr Iff.rfl (or_congr r₂ Iff.rfl)
      exact ⟨fun j => key _ (Or.inl ⟨j, rfl⟩), fun it ds j => key _ (Or.inr ⟨it, ds, j, rfl⟩)⟩) q A hA
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  obtain ⟨hlen, ht₁, ht₂, hS₁, hal₂⟩ := hH
  set P := ((C.stepRun S heads A).runLog H).2
  set ch := cChain C toT S H (heads (A.run H))
  refine ⟨⟨0, withRel (c₁ P) (handRel W (c₂ P).a (c₂ P).St), rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show (c₁ P).a ≤ ch.length
    rw [ha₁]; omega
  · show tRem W (ch.take (c₁ P).a) = some 0
    rw [ha₁]; exact ht₁
  · show ¬ (c₁ P).St (ch.take (c₁ P).a) []
    rw [ha₁]; exact hS₁
  · rintro ⟨hlt, -, -⟩
    simp only [withRel, List.length_take, ha₁, ha₂] at hlt
    omega
  · show allSt W (handCs W (c₁ P) (c₂ P)) ch
    rw [handCs, allSt_pair]
    refine ⟨?_, Or.inr (Or.inl hal₂)⟩
    by_cases hS₂ : (c₂ P).St (ch.take a₂) []
    · exact Or.inr (Or.inl (hhand P ch hlen ht₂ hS₂))
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · rw [ha₂]
        rcases Nat.lt_or_eq_of_le hlen with h | h
        · exact h
        · exfalso
          have := ((rdAlive_at_start W (c₂ P) ch (by rw [ha₂]; exact h.symm)).mp hal₂).2
          rw [ha₂] at this
          exact hS₂ this
      · rw [ha₂]; exact ht₂
      · rw [ha₂]; exact hS₂

end Fam

/-! ## 2. The first rung: the bind and its child, with log-read statements -/

/-- **The first rung's configuration** on the code's chain: the bind (window `a₁`, one round of `wT` squeezes, one
draw per claim in the order `eQ`, its statement read off the header by `xOf₁`), the child (the first rung's `kr + 3`
rounds, window `a₂`, `t` positions from `m2` squeezes), the code `enc` of radius `e` and fold gap `B`, and the three
LOG-READ functions: the bind's data `datB P x`, U's row `uB P x`, the W2 message reader `gYP P`. -/
structure JFirst (F μ ν Qc M₁ M₂ Sx Q : Type) [Field F] where
  p : ℕ
  eF : ZMod p × ZMod p ≃ F
  h : ℕ
  enc : (μ → F) →ₗ[F] (Fin (2 ^ h) → F)
  e : ℕ
  kr : ℕ
  uw : (μ → F) → ℕ → F
  src : (ν → F) → μ → F
  upart : (ν → F) → μ → F
  wT : ℕ
  eQ : Qc ≃ Fin wT
  W : UInt64 → ℕ
  a₁ : ℕ
  hasMsg₁ : ℕ → Bool
  lab₁ : ℕ → List UInt8
  xOf₁ : List (TItem × Dig) → Sx
  dec₁ : List UInt8 → M₁
  rel₁ : List (TItem × Dig) → Prop
  t : ℕ
  m2 : ℕ
  hnQ : t ≤ m2 * 4
  gM : M₂ → F
  gR : M₂ → F × F
  B : ℕ
  a₂ : ℕ
  hasMsg₂ : ℕ → Bool
  lab₂ : ℕ → List UInt8
  dec₂ : List UInt8 → M₂
  rel₂ : List (TItem × Dig) → Prop
  datB : List (Q × Dig) → Sx → ZK60.B6b.BindData F (Fin (2 ^ h)) μ Qc kr
  uB : List (Q × Dig) → Sx → Fin (2 ^ h) → F
  gYP : List (Q × Dig) → M₂ → ν → F

/-- The first round's digests of a reading (none when no round is read). -/
def jfReadOne : CRS Dig → Option (List Dig)
  | some (r :: _, _, _) => some r.2
  | _ => none

theorem jfReadOne_eq_some (c : CRS Dig) (ds : List Dig) :
    jfReadOne c = some ds ↔ ∃ m rs pm ds', c = some ((m, ds) :: rs, pm, ds') := by
  constructor
  · intro h
    rcases c with _ | ⟨_ | ⟨⟨m, ds0⟩, rs⟩, pm, ds'⟩
    · change (none : Option (List Dig)) = some ds at h
      cases h
    · change (none : Option (List Dig)) = some ds at h
      cases h
    · change some ds0 = some ds at h
      cases h
      exact ⟨m, rs, pm, ds', rfl⟩
  · rintro ⟨m, rs, pm, ds', rfl⟩
    rfl

namespace JFirst

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
variable (J : JFirst F μ ν Qc M₁ M₂ Sx Q)

/-- The bind's rounds: one round of `wT` squeezes. -/
def R₁ : Rounds := ⟨1, fun _ => J.wT, J.hasMsg₁, J.lab₁⟩

/-- The child's rounds (`rungCSub`'s; the widths do not depend on the W2 reader). -/
def R₂ : Rounds :=
  ⟨J.kr + 3, (ZK60.B6b.rungRdCode (ν := ν) J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (fun _ _ => 0)).w, J.hasMsg₂, J.lab₂⟩

/-- **The bind's draws read off a header**: the header's first `a₁` entries are whole steps and the bind's reader,
from `a₁` on, has read its round; the draws are the code's (`chalRows` of the round's digests). -/
noncomputable def bindDraws (hdr : List (TItem × Dig)) : Option (Qc → F) :=
  if tRem J.W (hdr.take J.a₁) = some 0 then
    (jfReadOne (cRd J.R₁ J.W (hdr.drop J.a₁))).map
      (fun ds => chalRows J.p J.eF J.eQ (vecOf dg0 J.wT (ds.map halves)))
  else none

/-- **The child's statement read off its header**: the bind's statement and the bind's draws. -/
noncomputable def childX (hdr : List (TItem × Dig)) : Option (Sx × (Qc → F)) :=
  (J.bindDraws hdr).map (fun θ => (J.xOf₁ (hdr.take J.a₁), θ))

/-- The child's rung: the first rung at the draws on the bind's claims (`none`: zero claims). -/
noncomputable def childG (P : List (Q × Dig)) :
    Option (Sx × (Qc → F)) → ZK60.B6b.LaterRung F (Fin (2 ^ J.h)) μ ν (Fin J.kr → Bool) (F × F)
  | some (x, θ) => ZK60.B6b.firstRung J.enc J.e J.kr (J.datB P x).C θ J.uw J.src J.upart
  | none => ZK60.B6b.firstRung J.enc J.e J.kr (fun (_ : Qc) _ _ => 0) (fun _ => 0) J.uw J.src J.upart

/-- The child's data: the bind's table, U's row, the batched target (`none`: target `1`, a false statement). -/
noncomputable def childDat (P : List (Q × Dig)) :
    Option (Sx × (Qc → F)) → ZK60.B6b.RungData F (Fin (2 ^ J.h)) (Fin J.kr → Bool)
  | some (x, θ) => ⟨(J.datB P x).V, J.uB P x, ZK60.B6b.firstTarget (J.datB P x).v θ⟩
  | none => ⟨fun _ _ => 0, fun _ => 0, 1⟩

/-- **The bind** on the code's chain at the log `P`. -/
noncomputable def bindSub (P : List (Q × Dig)) : CSub Dig :=
  ZK60.B6b.bindCSub J.p J.eF J.enc J.e J.uw J.src J.upart (J.datB P) J.eQ J.a₁ J.hasMsg₁ J.lab₁ J.xOf₁ J.dec₁ J.rel₁

/-- **The first rung's rounds** on the code's chain at the log `P`. -/
noncomputable def childSub (P : List (Q × Dig)) : CSub Dig :=
  ZK60.B6b.rungCSub J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P) (J.childG P) (J.childDat P) J.B 2 J.e J.a₂
    J.hasMsg₂ J.lab₂ J.childX J.dec₂ J.rel₂

/-- The bind's per-round error, `1/|F|·bias^(2 wT)`. -/
noncomputable def errB : ℝ≥0∞ := (1 : ℝ≥0∞) / Fintype.card F * ZK60.B6b.fp2Bias J.p ^ (2 * J.wT)

/-- The child's per-round error, `rungErr` at the code's biases. -/
noncomputable def errR : ℝ≥0∞ :=
  ZK60.B6b.rungErr F (Fin (2 ^ J.h)) J.B 2 J.e J.t (ZK60.B6b.fp2Bias J.p ^ 2) (ZK60.B6b.fp2Bias J.p ^ 2) 1
    (ZK60.B6b.fp2Bias J.p ^ (2 * (1 + 2 * J.t)))

/-- The bind's skeleton (window, rounds, error) does not depend on the log. -/
theorem bind_sk (P : List (Q × Dig)) : (J.bindSub P).sk = ⟨J.a₁, J.R₁, J.errB⟩ := rfl

/-- The child's skeleton does not depend on the log. -/
theorem child_sk (P : List (Q × Dig)) : (J.childSub P).sk = ⟨J.a₂, J.R₂, J.errR⟩ := rfl

/-- **The guard**: at `none` the child's start statement is false. -/
theorem child_none_false (P : List (Q × Dig)) :
    ¬ (J.childG P none).Good (J.childDat P none).V (J.childDat P none).T := by
  intro hg
  have h1 := ((ZK60.B6b.firstRung_good_iff (k := J.kr) J.enc J.e (fun (_ : Qc) _ _ => (0 : F)) (fun _ => (0 : F))
    J.uw J.src J.upart (fun _ _ => 0) 1).mp hg).2
  simp at h1

/-- The child's statement's bind part is the bind's statement at the header's first `a₁` entries. -/
theorem childX_some {hdr : List (TItem × Dig)} {x : Sx} {θ : Qc → F} (h : J.childX hdr = some (x, θ)) :
    x = J.xOf₁ (hdr.take J.a₁) ∧ J.bindDraws hdr = some θ := by
  simp only [childX, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨θ', hd, rfl, rfl⟩ := h
  exact ⟨rfl, hd⟩

/-- The bind's state depends on the data only at the statement. -/
theorem bindSt_dat_congr (dat dat' : Sx → ZK60.B6b.BindData F (Fin (2 ^ J.h)) μ Qc J.kr) (x : Sx)
    (hx : dat x = dat' x) {M D : Type} (chT : (Fin J.wT → D) → Qc → F) (d₀ : D) (τ : List (M × List D)) :
    ZK60.B6b.bindSt J.enc J.e J.uw J.src J.upart dat J.wT chT d₀ x τ
      = ZK60.B6b.bindSt J.enc J.e J.uw J.src J.upart dat' J.wT chT d₀ x τ := by
  cases τ <;> simp only [ZK60.B6b.bindSt, hx]

/-- The rung's state depends on the rung and the data only at the statement. -/
theorem rungSt_dat_congr {M Sx₂ R Msg : Type} [Fintype R] {Rd : ZK60.B6b.RungRd F (Fin (2 ^ J.h)) ν Msg M Dg}
    (G G' : Sx₂ → ZK60.B6b.LaterRung F (Fin (2 ^ J.h)) μ ν R Msg)
    (dat dat' : Sx₂ → ZK60.B6b.RungData F (Fin (2 ^ J.h)) R) (x : Sx₂) (hG : G x = G' x) (hd : dat x = dat' x)
    (τ : List (M × List Dg)) :
    ZK60.B6b.rungSt Rd G dat x τ = ZK60.B6b.rungSt Rd G' dat' x τ := by
  unfold ZK60.B6b.rungSt
  rw [hG, hd]

/-- **The hand-off holds**: the child's start claim true at its window makes the bind alive at the end. -/
theorem hand (ha : J.a₁ ≤ J.a₂) (P : List (Q × Dig)) (τ : List (TItem × Dig)) (hlen : J.a₂ ≤ τ.length)
    (_ht : tRem J.W (τ.take J.a₂) = some 0) (hst : (J.childSub P).St (τ.take J.a₂) []) :
    rdAlive J.W (J.bindSub P) τ := by
  have hst' : ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P))
      (J.childG P) (J.childDat P) (J.childX (τ.take J.a₂)) [] := hst
  rw [ZK60.B6b.rungSt_nil] at hst'
  have hta : (τ.take J.a₂).take J.a₁ = τ.take J.a₁ := by
    rw [List.take_take, Nat.min_eq_left ha]
  rcases hx : J.childX (τ.take J.a₂) with _ | ⟨x, θ⟩
  · rw [hx] at hst'
    exact absurd hst' (J.child_none_false P)
  · rw [hx] at hst'
    obtain ⟨rfl, hd⟩ := J.childX_some hx
    unfold bindDraws at hd
    split_ifs at hd with htr
    obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨m, rs, pm, ds', hc⟩ := (jfReadOne_eq_some _ _).mp hds
    have hdrop : τ.drop J.a₁ = (τ.take J.a₂).drop J.a₁ ++ τ.drop J.a₂ := by
      conv_lhs => rw [← List.take_append_drop J.a₂ τ]
      exact List.drop_append_of_le_length (by rw [List.length_take]; omega)
    have hc' : cRd J.R₁ J.W (τ.drop J.a₁) = some ((m, ds) :: rs, pm, ds') := by
      rw [hdrop]
      unfold cRd
      rw [List.foldl_append]
      unfold cRd at hc
      rw [hc]
      exact foldl_cRdStep_frozen J.R₁ J.W (by show 1 ≤ ((m, ds) :: rs).length; simp) _
    rw [hta] at htr hst'
    show tRem J.W (τ.take J.a₁) = some 0 ∧ liftC ((J.bindSub P).St (τ.take J.a₁)) (cRd J.R₁ J.W (τ.drop J.a₁))
    rw [hc']
    exact ⟨htr, hst'⟩

variable {It' : Type}

/-- **`hrd₁` from the data premise.** -/
theorem rd_bind (C : ChainEnc It' Q Dig) (toT : It' → TItem) (S : Steps It') (s : ℕ)
    (hdat : JFamEq C toT S s (fun P L => (J.datB P (J.xOf₁ (L.take J.a₁)), J.uB P (J.xOf₁ (L.take J.a₁))))) :
    JFamEq C toT S s (fun P L => rdAlive J.W (J.bindSub P) L) := by
  intro H P P' τ qs hc hl hq hpre hans L hL
  have hd := (Prod.mk.injEq _ _ _ _ ▸ hdat H P P' τ qs hc hl hq hpre hans L hL : _ ∧ _).1
  have hSt : (J.bindSub P).St (L.take J.a₁) = (J.bindSub P').St (L.take J.a₁) := by
    funext τ'
    exact J.bindSt_dat_congr (J.datB P) (J.datB P') _ hd _ _ _
  show (tRem J.W (L.take J.a₁) = some 0 ∧ liftC ((J.bindSub P).St (L.take J.a₁)) (cRd J.R₁ J.W (L.drop J.a₁)))
    = (tRem J.W (L.take J.a₁) = some 0 ∧ liftC ((J.bindSub P').St (L.take J.a₁)) (cRd J.R₁ J.W (L.drop J.a₁)))
  rw [hSt]

/-- The child's rung and data agree under two logs when the bind's data and U's row agree at the bind's header. -/
theorem child_dat_eq (ha : J.a₁ ≤ J.a₂) (P P' : List (Q × Dig)) (L : List (TItem × Dig))
    (hd : J.datB P (J.xOf₁ (L.take J.a₁)) = J.datB P' (J.xOf₁ (L.take J.a₁)))
    (hu : J.uB P (J.xOf₁ (L.take J.a₁)) = J.uB P' (J.xOf₁ (L.take J.a₁))) :
    J.childG P (J.childX (L.take J.a₂)) = J.childG P' (J.childX (L.take J.a₂))
      ∧ J.childDat P (J.childX (L.take J.a₂)) = J.childDat P' (J.childX (L.take J.a₂)) := by
  rcases hx : J.childX (L.take J.a₂) with _ | ⟨x, θ⟩
  · exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, -⟩ := J.childX_some hx
    rw [List.take_take, Nat.min_eq_left ha]
    exact ⟨by simp only [childG, hd], by simp only [childDat, hd, hu]⟩

/-- **`hst0` from the data premise.** -/
theorem st0_child (ha : J.a₁ ≤ J.a₂) (C : ChainEnc It' Q Dig) (toT : It' → TItem) (S : Steps It') (s : ℕ)
    (hdat : JFamEq C toT S s (fun P L => (J.datB P (J.xOf₁ (L.take J.a₁)), J.uB P (J.xOf₁ (L.take J.a₁))))) :
    JFamEq C toT S s (fun P L => (J.childSub P).St (L.take J.a₂) []) := by
  intro H P P' τ qs hc hl hq hpre hans L hL
  have hdu := hdat H P P' τ qs hc hl hq hpre hans L hL
  simp only [Prod.mk.injEq] at hdu
  obtain ⟨hG, hD⟩ := J.child_dat_eq ha P P' L hdu.1 hdu.2
  show ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P))
      (J.childG P) (J.childDat P) (J.childX (L.take J.a₂)) []
    = ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P'))
      (J.childG P') (J.childDat P') (J.childX (L.take J.a₂)) []
  rw [J.rungSt_dat_congr (J.childG P) (J.childG P') (J.childDat P) (J.childDat P') _ hG hD]
  exact propext (ZK60.B6b.rungSt_withY_congr
    (ZK60.B6b.rungRdCode (ν := ν) J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (fun _ _ => 0)) (J.gYP P) (J.gYP P')
    (J.childG P') (J.childDat P') _ [] rfl)

/-- **`hrd₂` from the data premise and the W2-message premise.** -/
theorem rd_child (ha : J.a₁ ≤ J.a₂) (C : ChainEnc It' Q Dig) (toT : It' → TItem) (S : Steps It') (s : ℕ)
    (hdat : JFamEq C toT S s (fun P L => (J.datB P (J.xOf₁ (L.take J.a₁)), J.uB P (J.xOf₁ (L.take J.a₁)))))
    (hgy : JFamEq C toT S s (fun P L => (cRd J.R₂ J.W (L.drop J.a₂)).map
      (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1))))) :
    JFamEq C toT S s (fun P L => rdAlive J.W (J.childSub P) L) := by
  intro H P P' τ qs hc hl hq hpre hans L hL
  have hdu := hdat H P P' τ qs hc hl hq hpre hans L hL
  simp only [Prod.mk.injEq] at hdu
  obtain ⟨hG, hD⟩ := J.child_dat_eq ha P P' L hdu.1 hdu.2
  have hy := hgy H P P' τ qs hc hl hq hpre hans L hL
  show (tRem J.W (L.take J.a₂) = some 0 ∧ liftC ((J.childSub P).St (L.take J.a₂)) (cRd J.R₂ J.W (L.drop J.a₂)))
    = (tRem J.W (L.take J.a₂) = some 0 ∧ liftC ((J.childSub P').St (L.take J.a₂)) (cRd J.R₂ J.W (L.drop J.a₂)))
  rcases hcr : cRd J.R₂ J.W (L.drop J.a₂) with _ | ⟨ptr, pm, ds⟩
  · rfl
  · beta_reduce at hy
    rw [hcr] at hy
    simp only [Option.map_some, Option.some.injEq] at hy
    show (tRem J.W (L.take J.a₂) = some 0 ∧ ZK60.B6b.rungSt
        (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P)) (J.childG P) (J.childDat P)
        (J.childX (L.take J.a₂)) (ptr.map (fun p => (J.dec₂ p.1, p.2.map halves))))
      = (tRem J.W (L.take J.a₂) = some 0 ∧ ZK60.B6b.rungSt
        (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P')) (J.childG P') (J.childDat P')
        (J.childX (L.take J.a₂)) (ptr.map (fun p => (J.dec₂ p.1, p.2.map halves))))
    rw [J.rungSt_dat_congr (J.childG P) (J.childG P') (J.childDat P) (J.childDat P') _ hG hD]
    refine congrArg _ (propext (ZK60.B6b.rungSt_withY_congr
      (ZK60.B6b.rungRdCode (ν := ν) J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (fun _ _ => 0)) (J.gYP P) (J.gYP P')
      (J.childG P') (J.childDat P') _ _ ?_))
    show (((ptr.map (fun p => (J.dec₂ p.1, p.2.map halves)))[J.kr + 1]?).map (fun e => J.gYP P e.1)).getD 0
      = (((ptr.map (fun p => (J.dec₂ p.1, p.2.map halves)))[J.kr + 1]?).map (fun e => J.gYP P' e.1)).getD 0
    simp only [List.getElem?_map, Option.map_map, Function.comp_def]
    rw [hy]

/-- **B5: the first rung's Fiat–Shamir bound on the code's chain, with log-read statements.** For a `q`-query
prover, the bind entering its window with its source statement FALSE of the log-read data while the first rung's
rounds are alive at the end has probability at most
`q·max(εB, εR) + (εB + (kr + 3)·εR) + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 2) Dig`. -/
theorem first_fs [NeZero J.p] [DecidableEq Qc] [Fintype Q] [DecidableEq Q] (hh : J.h ≤ 64) {d : ℕ}
    (henc : Function.Injective J.enc) (hd : Code.MinDist (LinearMap.range J.enc) d) (h2 : 2 * J.e < d)
    (hmca : Code.MCA (LinearMap.range J.enc) J.e J.B) (ha : J.a₁ ≤ J.a₂) (hW : ∀ k, 0 < J.W k)
    (C : ChainEnc It' Q Dig) (toT : It' → TItem) (S : Steps It') (hS : StepsOK J.W toT S)
    {α : Type} (heads : α → List It') (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (s : ℕ) (hs₁ : s < J.a₁) (hhd : ∀ o, (((heads o).take s).flatMap S.items).length ≤ s)
    (hdat : JFamEq C toT S s (fun P L => (J.datB P (J.xOf₁ (L.take J.a₁)), J.uB P (J.xOf₁ (L.take J.a₁)))))
    (hgy : JFamEq C toT S s (fun P L => (cRd J.R₂ J.W (L.drop J.a₂)).map
      (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)))))
    (q : ℕ) (A : OC Q Dig α) (hA : A.Bounded q) :
    prH (fun H => J.a₂ ≤ (cChain C toT S H (heads (A.run H))).length
        ∧ tRem J.W ((cChain C toT S H (heads (A.run H))).take J.a₁) = some 0
        ∧ tRem J.W ((cChain C toT S H (heads (A.run H))).take J.a₂) = some 0
        ∧ ¬ ZK60.B6b.FirstSrcGood J.enc J.e
            (J.datB ((C.stepRun S heads A).runLog H).2 (J.xOf₁ ((cChain C toT S H (heads (A.run H))).take J.a₁))).C
            (J.datB ((C.stepRun S heads A).runLog H).2 (J.xOf₁ ((cChain C toT S H (heads (A.run H))).take J.a₁))).v
            (J.datB ((C.stepRun S heads A).runLog H).2 (J.xOf₁ ((cChain C toT S H (heads (A.run H))).take J.a₁))).V
        ∧ rdAlive J.W (J.childSub ((C.stepRun S heads A).runLog H).2) (cChain C toT S H (heads (A.run H))))
      ≤ (q : ℝ≥0∞) * max J.errB J.errR + (J.errB + ((J.kr + 3 : ℕ) : ℝ≥0∞) * J.errR)
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig := by
  have hOk : ∀ P x, (J.childG P x).Ok d J.B := by
    intro P x
    rcases x with _ | ⟨x, θ⟩
    · exact ZK60.B6b.firstRung_ok J.enc J.e _ _ J.uw J.src J.upart henc hd h2 hmca
    · exact ZK60.B6b.firstRung_ok J.enc J.e _ _ J.uw J.src J.upart henc hd h2 hmca
  have hk : ∀ P x, (J.childG P x).k = J.kr := by
    intro P x
    rcases x with _ | ⟨x, θ⟩ <;> rfl
  have hdeg : ∀ P x, (J.childG P x).deg ≤ 2 := by
    intro P x
    rcases x with _ | ⟨x, θ⟩ <;> exact le_rfl
  have he : ∀ P x, (J.childG P x).e = J.e := by
    intro P x
    rcases x with _ | ⟨x, θ⟩ <;> rfl
  have hmain := jfs_handoff_fam J.W hW J.bindSub J.childSub J.a₁ J.a₂ (fun _ => rfl) (fun _ => rfl) ha
    ⟨J.a₁, J.R₁, J.errB⟩ ⟨J.a₂, J.R₂, J.errR⟩ J.bind_sk J.child_sk (max J.errB J.errR)
    (fun P => ZK60.B6b.bindCSub_rbr J.p J.eF J.enc J.e J.uw J.src J.upart (J.datB P) J.eQ J.a₁ J.hasMsg₁ J.lab₁
      J.xOf₁ J.dec₁ J.rel₁)
    (fun P => ZK60.B6b.rungCSub_rbr J.p J.eF hh J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P) (J.childG P)
      (J.childDat P) (hOk P) (hk P) (hdeg P) (he P) J.a₂ J.hasMsg₂ J.lab₂ J.childX J.dec₂ J.rel₂)
    (fun _ => le_max_left _ _) (fun _ => le_max_right _ _) C toT S hS heads ℓ hℓ s hs₁ hhd
    (J.rd_bind C toT S s hdat) (J.rd_child ha C toT S s hdat hgy) (J.st0_child ha C toT S s hdat)
    (fun P τ hl ht hst => J.hand ha P τ hl ht hst) q A hA
  refine le_trans hmain (le_of_eq ?_)
  have hsum : ([(⟨J.a₁, J.R₁, J.errB⟩ : CSk), ⟨J.a₂, J.R₂, J.errR⟩].map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum
      = J.errB + ((J.kr + 3 : ℕ) : ℝ≥0∞) * J.errR := by
    show ((1 : ℕ) : ℝ≥0∞) * J.errB + (((J.kr + 3 : ℕ) : ℝ≥0∞) * J.errR + 0) = _
    rw [Nat.cast_one, one_mul, add_zero]
  rw [hsum]

end JFirst

/-! ## 3. Fixtures -/

section Fixture

open ZK60.Circuit (gP)

/-- **The event's statement part has a member**: one claim of value `1` with zero coefficients is false of EVERY
table, for every code and radius. -/
theorem src_false_unit {F μ ι : Type} [Field F] [Fintype μ] [Fintype ι] {k : ℕ} (enc : (μ → F) →ₗ[F] (ι → F))
    (e : ℕ) (V : (Fin k → Bool) → ι → F) :
    ¬ ZK60.B6b.FirstSrcGood enc e (fun (_ : Unit) _ _ => (0 : F)) (fun _ => 1) V := by
  rintro ⟨-, h⟩
  have h1 := h ()
  simp [ZK60.B6b.firstDot] at h1

/-- **The bound evaluated at J's installed first rung** (`|F| = p²`, code `2^20`, fold gap `2^20`, J's source radius,
275 positions, at most `2^30` claims, `q + ℓ + 1 ≤ 2^77`): at most `(q + kr + 4)·2^-106 + 2^-100`. -/
theorem first_fs_J_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {wT : ℕ} (hw : wT ≤ 2 ^ 30)
    (q ℓ kr : ℕ) (hT : q + ℓ + 1 ≤ 2 ^ 77) :
    let εB := (1 : ℝ≥0∞) / Fintype.card F * ZK60.B6b.fp2Bias gP ^ (2 * wT)
    let εR := ZK60.B6b.rungErr F (Fin (2 ^ 20)) (2 ^ 20) 2 ZK60.J.sourceRung.radius 275
      (ZK60.B6b.fp2Bias gP ^ 2) (ZK60.B6b.fp2Bias gP ^ 2) 1 (ZK60.B6b.fp2Bias gP ^ (2 * (1 + 2 * 275)))
    (q : ℝ≥0∞) * max εB εR + (εB + ((kr + 3 : ℕ) : ℝ≥0∞) * εR) + collBound (q + ℓ + 1) Dig
        + collBound (q + ℓ + 1 + 1) Dig
      ≤ ((q + kr + 4 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 + (2⁻¹ : ℝ≥0∞) ^ 100 := by
  intro εB εR
  have hB : εB ≤ (2⁻¹ : ℝ≥0∞) ^ 106 := ZK60.B6b.bind_err_le hF hw
  have hR : εR ≤ (2⁻¹ : ℝ≥0∞) ^ 106 := ZK60.B6b.jointSource_rungErr_le hF
  have hc : collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig ≤ (2⁻¹ : ℝ≥0∞) ^ 100 := by
    have hDg : Fintype.card Dig = Fintype.card Dg := card_dig
    have e1 : collBound (q + ℓ + 1) Dig = collBound (q + ℓ + 1) Dg := by unfold collBound; rw [hDg]
    have e2 : collBound (q + ℓ + 1 + 1) Dig = collBound (q + ℓ + 1 + 1) Dg := by unfold collBound; rw [hDg]
    rw [e1, e2]
    exact collBound_pair_le hT
  rw [add_assoc _ (collBound _ _)]
  refine add_le_add ?_ hc
  calc (q : ℝ≥0∞) * max εB εR + (εB + ((kr + 3 : ℕ) : ℝ≥0∞) * εR)
      ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 + ((2⁻¹ : ℝ≥0∞) ^ 106 + ((kr + 3 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106) := by
        gcongr
        exact max_le hB hR
    _ = ((q + kr + 4 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 := by
        push_cast
        ring

/-- **Strictly below `1`** for `q, kr ≤ 2^60`, `ℓ ≤ 2^60`. -/
theorem first_fs_J_lt_one (q kr : ℕ) (hq : q ≤ 2 ^ 60) (hk : kr ≤ 2 ^ 60) :
    ((q + kr + 4 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 + (2⁻¹ : ℝ≥0∞) ^ 100 < 1 := by
  have e : ((q + kr + 4 : ℕ) : ℝ≥0∞) * (((1 : ℕ) : ℝ≥0∞) / ((2 ^ 106 : ℕ) : ℝ≥0∞))
      = ((q + kr + 4 : ℕ) : ℝ≥0∞) / ((2 ^ 106 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_one, ← mul_div_assoc, mul_one]
  rw [inv_two_pow_eq, inv_two_pow_eq, e]
  have h1 : ((q + kr + 4 : ℕ) : ℝ≥0∞) / ((2 ^ 106 : ℕ) : ℝ≥0∞) ≤ ((2 ^ 62 : ℕ) : ℝ≥0∞) / ((2 ^ 106 : ℕ) : ℝ≥0∞) :=
    ENNReal.div_le_div_right (by exact_mod_cast (show q + kr + 4 ≤ 2 ^ 62 by omega)) _
  have h2 : ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 100 : ℕ) : ℝ≥0∞) = ((2 ^ 6 : ℕ) : ℝ≥0∞) / ((2 ^ 106 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [h2]
  calc ((q + kr + 4 : ℕ) : ℝ≥0∞) / ((2 ^ 106 : ℕ) : ℝ≥0∞) + ((2 ^ 6 : ℕ) : ℝ≥0∞) / ((2 ^ 106 : ℕ) : ℝ≥0∞)
      ≤ ((2 ^ 62 : ℕ) : ℝ≥0∞) / ((2 ^ 106 : ℕ) : ℝ≥0∞) + ((2 ^ 6 : ℕ) : ℝ≥0∞) / ((2 ^ 106 : ℕ) : ℝ≥0∞) :=
        add_le_add h1 le_rfl
    _ = ((2 ^ 62 + 2 ^ 6 : ℕ) : ℝ≥0∞) / ((2 ^ 106 : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.div_add_div_same, Nat.cast_add]
    _ < 1 := by
        rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]
        exact_mod_cast (show 2 ^ 62 + 2 ^ 6 < 2 ^ 106 by norm_num)

end Fixture

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstFS

open ZK60.Lib.SegmentRun.JTower
open ZK60.Circuit (gP)
open scoped ENNReal

/-- The component's non-vacuity (gate convention): the reduced event's statement conjunct has a member at a concrete
instance over the Goldilocks field (one claim of value `1`, zero coefficients, the identity code on `Fin 1`, the zero
table: `¬ FirstSrcGood`), and the theorem's bound evaluated at J's installed first rung (`2^60` queries, `5` row bits)
is strictly below `1` (`first_fs_J_lt_one`). -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ((2 ^ 60 + 5 + 4 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 + (2⁻¹ : ℝ≥0∞) ^ 100 < 1
  honestAccepts _ := ¬ ZK60.B6b.FirstSrcGood (LinearMap.id : (Fin 1 → ZK60.Circuit.GF) →ₗ[ZK60.Circuit.GF] _) 0
    (fun (_ : Unit) (_ : Fin 0 → Bool) _ => (0 : ZK60.Circuit.GF)) (fun _ => 1) (fun _ _ => 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), first_fs_J_lt_one (2 ^ 60) 5 le_rfl (by norm_num), src_false_unit _ _ _⟩

end ZK60.Lib.SegmentRun.JTowerSound.FirstFS
