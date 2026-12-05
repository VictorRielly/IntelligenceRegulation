/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S4b step 2a (profile J, `w16b6j-dev-v1`): **the Fiat–Shamir bound of
a stage's define draws and of its LogUp run, on ANY prover's transcript, for polynomials that read the view below a
position `s` before the windows.**

S2/S3b/S4a give a stage's doom (`StgDoomAtV`) at a READING of the stage (`StgRd`). Its first two disjuncts (a doomed
define draw, a doomed LogUp run) are bounded here by the squeeze-run composition (`fs_sq_knowledge_pos`'s proof), on
the transcript of any query-bounded prover `A` whose output's operations are `ops (A.run G)`:

* `jcsf_sq_alive`: `fs_sq_knowledge_pos` with its last conjunct in the `subSt` form the stage lemmas give
  (`stg_def_rd`, `stg_lk_rd`): proof copied from `RelW16Pos.lean`, only the final event step changed (no converse of
  `sqSub_alive` needed). Same bound.
* `jcsf_vw_stab`: a reader of the view below `s` (`VwLoc s`) reads the same at two logs that both contain the queries
  of the chain's first `s` entries, one extending the other (`cutO_stable`): the cuts below `s` are of logged roots.
* `jcsf_defs_stab`, `jcsf_lk_stab`: `hstab` for the stage's define draws (`stgDefsV`) and LogUp run (`stgLkSqV`).
* **`jcsf_defs_bound`**: the probability that the prover's transcript is a reading of the stage with a doomed define
  draw while every define polynomial vanishes at its drawn challenges (`StgDefAtV`) is at most
  `(q·emax + Σ_{k drawing} draws_k·dg_k)/|K|·(1 + p/2^128)² + collBound (q+ℓ+1) + collBound (q+ℓ+2)`.
* **`jcsf_lk_bound`**: the same for the LogUp run (`StgLkAtV`), `(q·e + m·e)/|K|·(1 + p/2^128)² + …`.
Premises (each a property of the stage's polynomials, to be discharged per stage): `VwLoc s` of `Φ` / `Λ`, `s` before
every window (`s < stgDefPos …`, `s < hdrLen + 4`), the round bounds (`Rbr`) of the define draws and of LogUp.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the evaluated bound term `(q·emax + ND)/|K|` at `q = 2^64`, `emax = 2^20`,
`ND = 2^20` is strictly below `1` for every `K` with `|K| = p^2` (`jcsf_term_lt_one`), and the stability lemma is
exercised on a constant reader (`jcsf_vw_stab_const`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp
import ZK60Formal.RelW16Pos
import ZK60Formal.RunStgAlgRun
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS

open ZK60 ZK60.Exec ZK60.Sound
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw stgVw stgCuts VwLoc StgRd StgDefAtV StgLkAtV stgDefSqV stgDefsV stgLkSqV
  stgDrawing stgDefPos StgSame)
open scoped ENNReal

/-! ## 1. The squeeze-run composition with the alive conjunct in `subSt` form -/

section SqPos

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- `sq_event` (`RelW16Chain.lean`) with the alive conjunct in `subSt` form. -/
theorem jcsf_sq_event (U : K) (sxs : List (SqX K L)) (Lg : List (QB L × Dig)) (τ0 τ : List (TItem × Dig))
    (hτ : τ0 = τ) (h1 : ∃ sx ∈ sxs, sx.a ≤ τ.length ∧ ¬ sx.St Lg (τ.take sx.a) [])
    (h2 : ∀ sx ∈ sxs, subSt W1 (sqSub U sx Lg) τ) :
    (∃ (k : ℕ) (c : CSub Dig), (sxs.map (fun sx => sqSub U sx Lg))[k]? = some c ∧ c.a ≤ τ0.length
        ∧ tRem W1 (τ0.take c.a) = some 0 ∧ ¬ c.St (τ0.take c.a) [] ∧ ¬ c.rel (τ0.take c.a))
      ∧ allSt W1 (sxs.map (fun sx => sqSub U sx Lg)) τ0 := by
  subst hτ
  obtain ⟨sx0, hsx0, ha0, hst0⟩ := h1
  obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.mp hsx0
  refine ⟨⟨k0, sqSub U sx0 Lg, by rw [List.getElem?_map, hk0]; rfl, ha0, tRem_W1 _, hst0, id⟩, ?_⟩
  intro k c hc
  rw [List.getElem?_map] at hc
  obtain ⟨sx, hsx, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact h2 sx (List.mem_of_getElem? hsx)

/-- **`fs_sq_knowledge_pos` with the alive conjunct in `subSt` form** (proof copied from `RelW16Pos.lean`, D63 lane
L21; only the final event step differs). -/
theorem jcsf_sq_alive [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (sxs : List (SqX K L)) (emax : ℕ)
    (hR : ∀ sx ∈ sxs, sx.Rbr) (he : ∀ sx ∈ sxs, sx.e ≤ emax)
    {α : Type} (ops : α → List Op) (ℓ s : ℕ) (hwin : ∀ sx ∈ sxs, s < sx.a)
    (q : ℕ) (A : OC (QB L) Dig α) (hA : A.Bounded q)
    (hstab : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) → ∀ sx ∈ sxs, ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P) (τ.map entB ++ ext) = sx.St (proverLog A P') (τ.map entB ++ ext)) :
    prH (fun G : QB L → Dig => (∀ op ∈ ops (A.run G), op.len ≤ L) ∧ (ops (A.run G)).length ≤ ℓ
        ∧ (∃ sx ∈ sxs, sx.a ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))).length
            ∧ ¬ sx.St (A.runLog G).2
              ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))).take sx.a) [])
        ∧ ∀ sx ∈ sxs, subSt W1 (sqSub U sx (A.runLog G).2)
            (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
      ≤ (((q * emax + sqND sxs) : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig := by
  have : Nonempty K := ⟨0⟩
  have hbij := ZK60.Hiding.fp2_bijective hK2 hU seven_not_square
  have hF : Fintype.card K = gP ^ 2 := card_of_pairs gP (Equiv.ofBijective _ hbij)
  let A' : OC (QB L) Dig (List (ItB L)) := A.bind (fun o => .ret (liftItems L (opItems 0 (ops o))))
  have hA' : A'.Bounded q :=
    (hA.bind (fun o => (show (OC.ret (liftItems L (opItems 0 (ops o))) : OC (QB L) Dig (List (ItB L))).Bounded 0
      from trivial))).mono (by simp)
  have hrun : ∀ G, A'.run G = liftItems L (opItems 0 (ops (A.run G))) := fun G => by
    simp only [A', OC.run_bind]
    rfl
  have hlog : ∀ G, (A'.runLog G).2 = (A.runLog G).2 := fun G => by
    simp only [A']
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have hRw : ∀ P, ∀ c ∈ sqAt U sxs A P, RbrWide c.R.n c.R.w c.St c.ε := by
    intro P c hc
    rw [sqAt] at hc
    obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hc
    exact sqSub_rbr U hbij sx (hR sx hsx) _
  have hε : ∀ P, ∀ c ∈ sqAt U sxs A P, c.ε ≤ ((emax * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig := by
    intro P c hc
    rw [sqAt] at hc
    obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hc
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (he sx hsx))) _
  have hframe : ∀ (P : List (QB L × Dig)) (k : ℕ) (c : CSub Dig) (τ : List (TItem × Dig)) (h : TItem)
      (ks : List UInt64) (ds : List Dig), (sqAt U sxs A P)[k]? = some c → tRem W1 τ = some 0 →
      ks.length + 1 = tWd W1 h → ds.length = ks.length + 1 → ¬ subSt W1 c τ → c.rel (τ ++ stE h ks ds) →
        ∃ k' c', k < k' ∧ (sqAt U sxs A P)[k']? = some c' ∧ ¬ subSt W1 c' τ := by
    intro P k c τ h ks ds hc _ _ _ _ hrel
    rw [sqAt, List.getElem?_map] at hc
    obtain ⟨sx, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact absurd hrel id
  have hwin' : ∀ P, ∀ c ∈ sqAt U sxs A P, s < c.a := by
    intro P c hc
    rw [sqAt] at hc
    obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hc
    exact hwin sx hsx
  have hstab' : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) → ∀ ext : List (TItem × Dig),
        allSt W1 (sqAt U sxs A P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt W1 (sqAt U sxs A P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext) := by
    intro G P P' τ qs hc hl hq hpre hans ext
    rw [sqAt, sqAt]
    refine allSt_sq_congr U W1 sxs _ _ _ (fun sx hsx => ?_)
    have hlt := hwin sx hsx
    have hτl : (τ.map (toTE (fun it : ItB L => it.1))).length = s := by rw [List.length_map, hl]
    have e : (τ.map (toTE (fun it : ItB L => it.1)) ++ ext).take sx.a
        = τ.map (toTE (fun it : ItB L => it.1)) ++ ext.take (sx.a - s) := by
      rw [List.take_append, List.take_of_length_le (by omega), hτl]
    rw [e]
    exact hstab G P P' τ qs hc hl hq hpre hans sx hsx _
  have hmain := fs_code_chain_sound_sched_log_pos W1 (fun _ => Nat.one_pos) (sqAt U sxs A) (sqSk sxs)
    (fun P => sqAt_sk U sxs A P) _ hRw hε hframe
    (chainEncB key domain hs L hL) (fun it => it.1) (stepsOne (ItB L)) (stepsOne_ok _)
    (fun l => l.take ℓ) ℓ
    (fun l => by
      show ((l.take ℓ).flatMap (stepsOne (ItB L)).items).length ≤ ℓ
      rw [flatMap_stepsOne, List.length_take]
      exact min_le_left _ _) s hwin'
    (fun o => by
      show (((o.take ℓ).take s).flatMap (stepsOne (ItB L)).items).length ≤ s
      rw [flatMap_stepsOne, List.length_take]
      exact min_le_left _ _) hstab' q A' hA'
  rw [sqSk_charge] at hmain
  refine le_trans (MeasureTheory.measure_mono ?_) (hmain.trans ?_)
  · intro G hG
    rw [Set.mem_ofPred_eq] at hG ⊢
    obtain ⟨hfit, hlen, h1, h2⟩ := hG
    have hfull : proverLog A (((chainEncB key domain hs L hL).stepRun (stepsOne (ItB L))
        (fun l => l.take ℓ) A').runLog G).2 = (A.runLog G).2 := by
      rw [ChainEnc.stepRun, OC.runLog_bind, hlog]
      exact proverLog_runLog A G _
    rw [sqAt, hfull]
    exact jcsf_sq_event U sxs (A.runLog G).2 _ _
      (by rw [hrun G]; exact cChain_trace key domain hs hL hL64 (ops (A.run G)) G hfit ℓ hlen) h1 h2
  · refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    have harith : (q : ℝ≥0∞) * (((emax * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig)
        + ((sqND sxs * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig
        = (((q * emax + sqND sxs) * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig := by
      rw [← mul_div_assoc, ENNReal.div_add_div_same, ← Nat.cast_mul, ← Nat.cast_add]
      congr 2
      ring
    rw [harith]
    exact dig_bound_le gP hF _

end SqPos

/-! ## 2. Readers of the view below `s` are stable -/

section Stab

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- The position `i < s` of a header extending a chain of `s` entries is the chain's. -/
theorem jcsf_absAt (τ : List (ItB L × Dig)) (ext : List (TItem × Dig)) (s i : ℕ) (hl : τ.length = s) (hi : i < s) :
    Block.absAt (τ.map entB ++ ext) i = Block.absAt (τ.map entB) i := by
  have e : (τ.map entB ++ ext).take s = τ.map entB := by
    rw [List.take_append, List.take_of_length_le (by rw [List.length_map, hl]), List.length_map, hl, Nat.sub_self,
      List.take_zero, List.append_nil]
  rw [← ZK60.ProtocolClassify.ssh_absAt_take (τ.map entB ++ ext) s i hi, e]

/-- **A reader of the view below `s` is stable**: at two logs containing the queries of a chain of `s` entries, one
extending the other, the views of any header extending the chain agree below `s` (`cutO_stable`). -/
theorem jcsf_vw_stab (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) {β : Type} (s : ℕ) (f : StgVw L → β) (hf : VwLoc s f) {γ : Type}
    (A : OC (QB L) Dig γ) (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L))
    (hc : (chainEncB key domain hs L hL).Chain G τ qs) (hl : τ.length = s) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst)
    (hpre : P <+: P') (ext : List (TItem × Dig)) :
    f (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (proverLog A P) (τ.map entB ++ ext))
      = f (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (proverLog A P') (τ.map entB ++ ext)) := by
  refine hf _ _ (fun i hi => ?_) rfl
  show Block.cutO _ (Block.absAt (τ.map entB ++ ext) i) (proverLog A P)
    = Block.cutO _ (Block.absAt (τ.map entB ++ ext) i) (proverLog A P')
  rw [jcsf_absAt τ ext s i hl hi]
  exact Block.cutO_stable _ G τ qs hc P P' hq hpre A i

/-- **`hstab` for a stage's define draws** whose polynomials read the view below `s`. -/
theorem jcsf_defs_stab (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (s : ℕ)
    (hΦ : ∀ k h, VwLoc s (fun v => Φ v k h)) {γ : Type} (A : OC (QB L) Dig γ) :
    ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) →
      ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB key domain hs L hL)) Φ dg, ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P) (τ.map entB ++ ext) = sx.St (proverLog A P') (τ.map entB ++ ext) := by
  intro G P P' τ qs hc hl hq hpre _ sx hsx ext
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  funext τr
  show (match ZK60.ProtocolClassify.tHistS P0 hdrLen m k (τ.map entB ++ ext) with
    | some (hh, _) => szSt
        (Φ (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (proverLog A P) (τ.map entB ++ ext)) k hh) τr
    | none => True) = (match ZK60.ProtocolClassify.tHistS P0 hdrLen m k (τ.map entB ++ ext) with
    | some (hh, _) => szSt
        (Φ (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (proverLog A P') (τ.map entB ++ ext)) k hh) τr
    | none => True)
  cases ZK60.ProtocolClassify.tHistS P0 hdrLen m k (τ.map entB ++ ext) with
  | none => rfl
  | some p =>
    obtain ⟨hh, _⟩ := p
    have e : Φ (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (proverLog A P) (τ.map entB ++ ext)) k hh
        = Φ (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (proverLog A P') (τ.map entB ++ ext)) k hh :=
      jcsf_vw_stab key domain hs hL s (fun v => Φ v k hh) (hΦ k hh) A G P P' τ qs hc hl hq hpre ext
    simp only [e]

/-- **`hstab` for a stage's LogUp run** whose state reads the view below `s`. -/
theorem jcsf_lk_stab (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop) (s : ℕ)
    (hΛ : VwLoc s Λ) {γ : Type} (A : OC (QB L) Dig γ) :
    ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) →
      ∀ sx ∈ [stgLkSqV m hdrLen e (Block.absOfC (chainEncB key domain hs L hL)) Λ], ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P) (τ.map entB ++ ext) = sx.St (proverLog A P') (τ.map entB ++ ext) := by
  intro G P P' τ qs hc hl hq hpre _ sx hsx ext
  rw [List.mem_singleton] at hsx
  subst hsx
  exact jcsf_vw_stab key domain hs hL s Λ hΛ A G P P' τ qs hc hl hq hpre ext

end Stab

/-! ## 3. The stage bounds: define draws and LogUp at a reading on the prover's transcript -/

section Bounds

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}

/-- **THE STAGE'S DEFINE DRAWS UNDER FIAT–SHAMIR, AT A READING ON THE PROVER'S TRANSCRIPT.** For any query-bounded
prover `A` whose output's operations are `ops (A.run G)` (within `L` bytes, at most `ℓ`): the probability that this
transcript is a reading of the stage (`StgRd`) in which some define draw is doomed (the first disjunct of `StgDoomAtV`)
while every define polynomial vanishes at its drawn challenges (`StgDefAtV`, the per-outcome fact acceptance gives),
over the prover's log, is at most `(q·emax + Σ_{k drawing} draws_k·dg_k)/|K|·(1 + p/2^128)² + collBound (q+ℓ+1) +
collBound (q+ℓ+2)`. Premises on the polynomials: each drawing slot's define draws round-by-round sound (`Rbr`: from
plain degree by `stgDefSqV_rbr`, or through canonical histories as W16R2's `ssh_inc_rbrC`), `dg k ≤ emax`, reading the
view below `s`, `s` before every define window. -/
theorem jcsf_defs_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL64 : L < 2 ^ 64) (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (emax : ℕ)
    (hR : ∀ k ∈ stgDrawing P0, (stgDefSqV P0 m hdrLen (Block.absOfC (chainEncB key domain hs L hL)) Φ dg k).Rbr)
    (he : ∀ k ∈ stgDrawing P0, dg k ≤ emax)
    (s : ℕ) (hwin : ∀ k ∈ stgDrawing P0, s < stgDefPos P0 m hdrLen k) (hΦ : ∀ k h, VwLoc s (fun v => Φ v k h))
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    {α : Type} (ops : α → List Op) (ℓ q : ℕ) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => (∀ op ∈ ops (A.run G), op.len ≤ L) ∧ (ops (A.run G)).length ≤ ℓ
      ∧ ∃ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) hdr core ch rs
        ∧ (∃ k ∈ stgDrawing P0, ¬ (stgDefSqV P0 m hdrLen (Block.absOfC (chainEncB key domain hs L hL)) Φ dg k).St
            (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
              (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k))) [])
        ∧ StgDefAtV U key domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB key domain hs L hL)) Φ G
            (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
      ≤ (((q * emax + sqND (stgDefsV P0 m hdrLen (Block.absOfC (chainEncB key domain hs L hL)) Φ dg)) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig := by
  refine le_trans (MeasureTheory.measure_mono ?_) (jcsf_sq_alive U hU hK2 key domain hs hL hL64
    (stgDefsV P0 m hdrLen (Block.absOfC (chainEncB key domain hs L hL)) Φ dg) emax ?_ ?_ ops ℓ s ?_ q A hA
    (jcsf_defs_stab key domain hs hL P0 m hdrLen Φ dg s hΦ A))
  · intro G hG
    rw [Set.mem_ofPred_eq] at hG ⊢
    obtain ⟨hfit, hlen, hdr, core, ch, rs, hrd, ⟨k, hk, hn⟩, hDV⟩ := hG
    refine ⟨hfit, hlen, ?_, ?_⟩
    · have hslen : core.slots.length = (Pof ch).geom.slots.length := hrd.2.2.2.1.1
      have hkl : k < core.slots.length := by
        rw [hslen, ← (hP ch).2]
        exact List.mem_range.mp (List.mem_filter.mp hk).1
      obtain ⟨q', hq'⟩ : ∃ q', core.slots[k]? = some q' := ⟨_, List.getElem?_eq_getElem hkl⟩
      obtain ⟨h1, h2⟩ := ZK60.ProtocolClassify.stg_rd_def key domain Pof m hdrLen bgaOf G _ hdr core ch rs hrd (hgt ch)
        k q' hq'
      have ha : (stgDefSqV P0 m hdrLen (Block.absOfC (chainEncB key domain hs L hL)) Φ dg k).a
          = stgDefPos (Pof ch) m hdrLen k := ZK60.ProtocolClassify.stg_stgDefPos (hP ch) m hdrLen k
      refine ⟨_, List.mem_map_of_mem hk, by rw [ha]; exact h2, ?_⟩
      rw [ha, h1]
      exact hn
    · exact ZK60.ProtocolClassify.stg_defs_V U P0 m hdrLen _ Φ dg _ _
        (ZK60.ProtocolClassify.stg_def_rd U key domain P0 Pof m hdrLen _
          (ZK60.ProtocolClassify.stgΦAt P0 m hdrLen Φ _) dg bgaOf G _ _ hdr core ch rs hrd (hP ch) (hgeom ch) (hgt ch)
          (ZK60.ProtocolClassify.stgDefAt_of_V U key domain P0 Pof m hdrLen bgaOf _ Φ G _ _ hP hgt hDV))
  · intro sx hsx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
    exact hR k hk
  · intro sx hsx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
    exact he k hk
  · intro sx hsx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
    exact hwin k hk

/-- **THE STAGE'S LOGUP RUN UNDER FIAT–SHAMIR, AT A READING ON THE PROVER'S TRANSCRIPT.** The probability that the
prover's transcript is a reading of the stage whose LogUp run is doomed at its window (the second disjunct of
`StgDoomAtV`) while its state holds at the head's challenges (`StgLkAtV`) is at most
`(q·e + m·e)/|K|·(1 + p/2^128)² + collBound (q+ℓ+1) + collBound (q+ℓ+2)`, `m` the head's draws, `e` the round bound. -/
theorem jcsf_lk_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL64 : L < 2 ^ 64) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (hR : (stgLkSqV m hdrLen e (Block.absOfC (chainEncB key domain hs L hL)) Λ).Rbr)
    (s : ℕ) (hwin : s < hdrLen + 4) (hΛ : VwLoc s Λ)
    {α : Type} (ops : α → List Op) (ℓ q : ℕ) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => (∀ op ∈ ops (A.run G), op.len ≤ L) ∧ (ops (A.run G)).length ≤ ℓ
      ∧ ∃ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) hdr core ch rs
        ∧ ¬ (stgLkSqV m hdrLen e (Block.absOfC (chainEncB key domain hs L hL)) Λ).St (A.runLog G).2
            (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)) []
        ∧ StgLkAtV U key domain Pof m hdrLen bgaOf (Block.absOfC (chainEncB key domain hs L hL)) Λ G
            (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
      ≤ (((q * e + m * e) : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig := by
  have hnd : sqND [stgLkSqV m hdrLen e (Block.absOfC (chainEncB key domain hs L hL)) Λ] = m * e := by
    simp [sqND, stgLkSqV]
  rw [← hnd]
  refine le_trans (MeasureTheory.measure_mono ?_) (jcsf_sq_alive U hU hK2 key domain hs hL hL64
    [stgLkSqV m hdrLen e (Block.absOfC (chainEncB key domain hs L hL)) Λ] e ?_ ?_ ops ℓ s ?_ q A hA
    (jcsf_lk_stab key domain hs hL m hdrLen e Λ s hΛ A))
  · intro G hG
    rw [Set.mem_ofPred_eq] at hG ⊢
    obtain ⟨hfit, hlen, hdr, core, ch, rs, hrd, hn, hLV⟩ := hG
    obtain ⟨h1, h2⟩ := ZK60.ProtocolClassify.stg_rd_head key domain Pof m hdrLen bgaOf G _ hdr core ch rs hrd
    refine ⟨hfit, hlen, ⟨_, List.mem_singleton_self _, h2, ?_⟩, ?_⟩
    · show ¬ (stgLkSqV m hdrLen e (Block.absOfC (chainEncB key domain hs L hL)) Λ).St (A.runLog G).2
        ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))).take (hdrLen + 4)) []
      rw [h1]
      exact hn
    · intro sx hsx
      rw [List.mem_singleton] at hsx
      subst hsx
      exact (ZK60.ProtocolClassify.stg_lk_V U m hdrLen e _ Λ _ _).mp
        (ZK60.ProtocolClassify.stg_lk_rd U key domain Pof m hdrLen e _ (ZK60.ProtocolClassify.stgΛAt hdrLen Λ _)
          bgaOf G _ _ hdr core ch rs hrd
          (ZK60.ProtocolClassify.stgLkAt_of_V U key domain Pof m hdrLen bgaOf _ Λ G _ _ hLV))
  · intro sx hsx
    rw [List.mem_singleton] at hsx
    subst hsx
    exact hR
  · intro sx hsx
    rw [List.mem_singleton] at hsx
    subst hsx
    exact le_rfl
  · intro sx hsx
    rw [List.mem_singleton] at hsx
    subst hsx
    exact hwin

end Bounds

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI jcsi_lu_bad jcsiFixI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)

/-- The LogUp bound's leading term at the IN-C parameters (`m = 15` head draws, round bound `e = 2^19`) and `q = 2^64`
prover queries: `(2^64·2^19 + 15·2^19)/|K| < 1` for every extension `K` of `GF` with `[K : GF] = 2`. -/
theorem jcsf_term_lt_one {K : Type} [Field K] [Fintype K] [Algebra GF K] (hK2 : Module.finrank GF K = 2) :
    (((2 ^ 64 * 2 ^ 19 + 15 * 2 ^ 19 : ℕ) : ℕ) : ℝ≥0∞) / Fintype.card K < 1 := by
  have hcard : Fintype.card K = Fintype.card GF ^ 2 := by
    rw [← hK2]
    exact Module.card_eq_pow_finrank
  have hgP : Fintype.card GF = gP := ZMod.card gP
  have hK : 2 ^ 64 * 2 ^ 19 + 15 * 2 ^ 19 < Fintype.card K := by
    rw [hcard, hgP]
    unfold gP
    norm_num
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast hK

/-- **The bad event's doom conjunct is inhabited** (`jcsf_lk_bound`'s third conjunct): at the concrete IN-C reading of
S3b's fixture (over `GF`, J's words `1`, padded embedding zero), the LogUp state `stgLkSqV … (jcsi_ΛI …)` is doomed at
its window for every log and every header. -/
theorem jcsf_lk_doom_fix (m hdrLen e : ℕ) (Lg : List (QB 64 × Dig)) (hdr : List (TItem × Dig)) :
    ¬ (stgLkSqV m hdrLen e (fun _ => none)
      (jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0)).St
      Lg hdr [] :=
  jcsi_lu_bad _

/-- A constant reader is stable (`jcsf_vw_stab`'s premise at its simplest). -/
theorem jcsf_vw_stab_const (s : ℕ) : VwLoc (L := 64) s (fun _ => (0 : ℕ)) :=
  ZK60.ProtocolClassify.vwLoc_const s 0

/-- The component's non-vacuity (gate convention): the LogUp bound's bad event has its doom conjunct inhabited at a
concrete IN-C reading (`jcsf_lk_doom_fix`), and its leading term at the IN-C parameters evaluates below `1` over `GF`'s
quadratic extensions (`jcsf_term_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (QB 64 × Dig) × List (TItem × Dig)
  premises x := ¬ (stgLkSqV 15 0 (2 ^ 19) (fun _ => none)
      (jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0)).St
      x.1 x.2 []
  honestAccepts _ := ∀ (K : Type) [Field K] [Fintype K] [Algebra GF K], Module.finrank GF K = 2 →
    (((2 ^ 64 * 2 ^ 19 + 15 * 2 ^ 19 : ℕ) : ℕ) : ℝ≥0∞) / Fintype.card K < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([], []), jcsf_lk_doom_fix 15 0 (2 ^ 19) [] [], fun K _ _ _ hK2 => jcsf_term_lt_one (K := K) hK2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS
