/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S4b step 2e (profile J, `w16b6j-dev-v1`): **the Fiat–Shamir bound of
a stage's slot sumchecks at a reading on any prover's transcript, at the stage's real slot polynomial.**

The stage doom needs no slot term (`RunDoom.lean`), but the per-outcome facts do: W16R2 derives `StgDefAtV` from the
slots' start states (`StgSlotStartAt`, at the stage's real slot polynomial `stgFstI` / `stgFstO`) and the true claims
(`StgTrueAt`), through `ssh_defAtV`. Here, for any view-reading slot polynomial `F`:
* **`jcsf_sl_bound`**: the probability that the prover's transcript is a reading of the stage in which some slot's
  sumcheck state fails before its first round (the negation of `StgSlotStartAt` at that reading), while every slot's
  terminal identity holds (`StgTermAtV`, the per-outcome fact acceptance gives), over the prover's log, is at most
  `(q + ℓ + 1)·dmax/|K|·(1 + p/2^128)² + collBound (q+ℓ+1) + collBound (q+ℓ+2)` (`fs_code_chain_sound_sched_log`
  at the slot schedule `stgSchedV`, as `exec_sumchecks_fs_knowledge` does for a slots-only transcript; the slots sit at
  their stage windows `stgDefPos k + draws k + 3`).
  Premises: slot degrees `< p` and `≤ dmax`, `F` reads the view below `s`, `s` before every slot window, the stage's
  shape facts (`StgSame`, slot geometry within `L`), its hosting `hostOf`, `81 ≤ L` (as `stg_sl_rd`).
* `jcsf_slotStart_of`: outside that event, at a reading, `StgSlotStartAt` holds (the form `ssh_defAtV` consumes).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the slot state fails at a concrete stage slot (over `GF`, one-slot
shape, a constant slot polynomial `1` against claimed sum `0` with one variable: `cubeSum = 2 ≠ 0`), so the bound's bad
event's doom conjunct has a member (`jcsf_sl_doom_fix`), and the leading term at `q + ℓ + 1 = 2^64`, `dmax = 2^10` is
below `1` (`jcsf_slterm_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom
import ZK60Formal.RunStgShieldRd
import ZK60Formal.StageInExtractSlots
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl

open ZK60 ZK60.Exec ZK60.Sound
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_vw_stab)
open scoped ENNReal

section Sl

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- Slot `k` of the stage's view schedule at a log is the slot at its stage window. -/
theorem jcsf_sched_get (U : K) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (absOf : QB L → Option (List UInt8)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (Lg : List (QB L × Dig)) (k : ℕ) (hk : k < P0.geom.slots.length) :
    (slotSubs U (slotsAt (stgSchedV P0 m hdrLen hostOf absOf F) Lg))[k]?
      = some (slotSub U ((stgSlotV P0 m hdrLen hostOf absOf F k).at Lg) (stgDefPos P0 m hdrLen k + (P0.draws k + 3))) := by
  rw [slotSubs_getElem?, slotsLen_take_at, slotsAt, List.getElem?_map,
    (stgSchedV_get P0 m hdrLen hostOf absOf F k _).mpr ⟨hk, rfl⟩]
  show some (slotSub U ((stgSlotV P0 m hdrLen hostOf absOf F k).at Lg)
    (slotsLenX ((stgSchedV P0 m hdrLen hostOf absOf F).take k) + (stgSlotV P0 m hdrLen hostOf absOf F k).s)) = _
  rw [stgV_win P0 m hdrLen hostOf absOf F k hk.le]

/-- Every element of the stage's view schedule at a log is a slot at its stage window. -/
theorem jcsf_sched_mem (U : K) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (absOf : QB L → Option (List UInt8)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (Lg : List (QB L × Dig)) (c : CSub Dig) (hc : c ∈ slotSubs U (slotsAt (stgSchedV P0 m hdrLen hostOf absOf F) Lg)) :
    ∃ k, k < P0.geom.slots.length
      ∧ c = slotSub U ((stgSlotV P0 m hdrLen hostOf absOf F k).at Lg) (stgDefPos P0 m hdrLen k + (P0.draws k + 3)) := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
  have hlt : k < P0.geom.slots.length := by
    rw [slotSubs_getElem?, slotsAt, List.getElem?_map] at hk
    obtain ⟨sl, hsl, -⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨sx, hsx, -⟩ := Option.map_eq_some_iff.mp hsl
    exact ((stgSchedV_get P0 m hdrLen hostOf absOf F k sx).mp hsx).1
  rw [jcsf_sched_get U P0 m hdrLen hostOf absOf F Lg k hlt] at hk
  exact ⟨k, hlt, (Option.some.inj hk).symm⟩

end Sl

section Bound

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}

/-- **THE STAGE'S SLOT SUMCHECKS UNDER FIAT–SHAMIR, AT A READING ON THE PROVER'S TRANSCRIPT.** -/
theorem jcsf_sl_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams)
    (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (hostOf : ℕ → List (ℕ × ℕ))
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (dmax : ℕ)
    (hd : ∀ k, k < P0.geom.slots.length → (Block.slotShape P0 k).2.2 < gP ∧ (Block.slotShape P0 k).2.2 ≤ dmax)
    (s : ℕ) (hwin : ∀ k, k < P0.geom.slots.length → s < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (hF : ∀ k sn, VwLoc s (fun v => F v k sn))
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2
      ∧ 56 + 16 * ((Block.slotShape (Pof ch) k).2.2 + 1) ≤ L ∧ 55 + 16 * Block.slotTerms (Pof ch) k ≤ L)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (hostOf k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    {α : Type} (ops : α → List Op) (ℓ q : ℕ) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => (∀ op ∈ ops (A.run G), op.len ≤ L) ∧ (ops (A.run G)).length ≤ ℓ
      ∧ (∃ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) hdr core ch rs
        ∧ ∃ k q', core.slots[k]? = some q' ∧ ¬ (slotSub U ((stgSlotV P0 m hdrLen hostOf
            (Block.absOfC (chainEncB key domain hs L hL)) F k).at (A.runLog G).2)
            (stgDefPos P0 m hdrLen k + (P0.draws k + 3))).St
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k)
              ++ Block.slotPreOps (Pof ch) k q')) [])
      ∧ StgTermAtV U key domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB key domain hs L hL)) F G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
      ≤ (((q + ℓ + 1) * dmax : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig := by
  have : Nonempty K := ⟨0⟩
  have hbij := ZK60.Hiding.fp2_bijective hK2 hU seven_not_square
  have hFc : Fintype.card K = gP ^ 2 := card_of_pairs gP (Equiv.ofBijective _ hbij)
  set absOf := Block.absOfC (chainEncB key domain hs L hL) with habs
  set sch := stgSchedV P0 m hdrLen hostOf absOf F with hsch
  let cs : List (QB L × Dig) → List (CSub Dig) := fun P => slotSubs U (slotsAt sch (proverLog A P))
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
  have hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε := by
    intro P c hc
    obtain ⟨k, hk, rfl⟩ := jcsf_sched_mem U P0 m hdrLen hostOf absOf F _ c hc
    exact slotSub_rbr U hbij _ (hd k hk).1 _
  have hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ ((dmax * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig := by
    intro P c hc
    obtain ⟨k, hk, rfl⟩ := jcsf_sched_mem U P0 m hdrLen hostOf absOf F _ c hc
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (hd k hk).2)) _
  have hframe : ∀ (P : List (QB L × Dig)) (k : ℕ) (c : CSub Dig) (τ : List (TItem × Dig)) (h : TItem)
      (ks : List UInt64) (ds : List Dig), (cs P)[k]? = some c → tRem W1 τ = some 0 →
      ks.length + 1 = tWd W1 h → ds.length = ks.length + 1 → ¬ subSt W1 c τ → c.rel (τ ++ stE h ks ds) →
        ∃ k' c', k < k' ∧ (cs P)[k']? = some c' ∧ ¬ subSt W1 c' τ := by
    intro P k c τ h ks ds hc _ _ _ _ hrel
    obtain ⟨k0, -, rfl⟩ := jcsf_sched_mem U P0 m hdrLen hostOf absOf F _ c (List.mem_of_getElem? hc)
    exact absurd hrel id
  have hwin' : ∀ P, ∀ c ∈ cs P, s < c.a := by
    intro P c hc
    obtain ⟨k, hk, rfl⟩ := jcsf_sched_mem U P0 m hdrLen hostOf absOf F _ c hc
    exact hwin k hk
  have hstab : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) → ∀ ext : List (TItem × Dig),
        allSt W1 (cs P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt W1 (cs P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext) := by
    intro G P P' τ qs hc hl hq hpre _ ext
    refine allSt_slotsAt_congr U W1 sch _ _ _ (fun k sl hsl => ?_)
    obtain ⟨hk, rfl⟩ := (stgSchedV_get P0 m hdrLen hostOf absOf F k sl).mp hsl
    have hlt := hwin k hk
    rw [stgV_win P0 m hdrLen hostOf absOf F k hk.le]
    have hτl : (τ.map (toTE (fun it : ItB L => it.1))).length = s := by rw [List.length_map, hl]
    have e : (τ.map (toTE (fun it : ItB L => it.1)) ++ ext).take (stgDefPos P0 m hdrLen k + (P0.draws k + 3))
        = τ.map (toTE (fun it : ItB L => it.1)) ++ ext.take (stgDefPos P0 m hdrLen k + (P0.draws k + 3) - s) := by
      rw [List.take_append, List.take_of_length_le (by omega), hτl]
    rw [e]
    show (match StageFS.tSeenS P0 hdrLen m k (τ.map entB ++ ext.take _) with
      | some (sn, _) => (F (stgVw absOf (proverLog A P) (τ.map entB ++ ext.take _)) k sn, stgClaim hostOf k sn)
      | none => (fun _ => 0, Fp2.zero))
      = (match StageFS.tSeenS P0 hdrLen m k (τ.map entB ++ ext.take _) with
      | some (sn, _) => (F (stgVw absOf (proverLog A P') (τ.map entB ++ ext.take _)) k sn, stgClaim hostOf k sn)
      | none => (fun _ => 0, Fp2.zero))
    cases StageFS.tSeenS P0 hdrLen m k (τ.map entB ++ ext.take _) with
    | none => rfl
    | some p =>
      obtain ⟨sn, _⟩ := p
      have e2 := jcsf_vw_stab key domain hs hL s (fun v => F v k sn) (hF k sn) A G P P' τ qs hc hl hq hpre
        (ext.take (stgDefPos P0 m hdrLen k + (P0.draws k + 3) - s))
      exact Prod.ext e2 rfl
  have hmain := fs_code_chain_sound_sched_log W1 (fun _ => Nat.one_pos) cs _ hR hε hframe
    (chainEncB key domain hs L hL) (fun it => it.1) (stepsOne (ItB L)) (stepsOne_ok _)
    (fun l => l.take ℓ) ℓ
    (fun l => by
      show ((l.take ℓ).flatMap (stepsOne (ItB L)).items).length ≤ ℓ
      rw [flatMap_stepsOne, List.length_take]
      exact min_le_left _ _) s hwin'
    (fun o => by
      show (((o.take ℓ).take s).flatMap (stepsOne (ItB L)).items).length ≤ s
      rw [flatMap_stepsOne, List.length_take]
      exact min_le_left _ _) hstab q A' hA'
  refine le_trans (MeasureTheory.measure_mono ?_) (hmain.trans ?_)
  · intro G hG
    rw [Set.mem_ofPred_eq] at hG ⊢
    obtain ⟨hfit, hlen, ⟨hdr, core, ch, rs, hrd, k, q', hq', hn⟩, hTV⟩ := hG
    have hfull : proverLog A (((chainEncB key domain hs L hL).stepRun (stepsOne (ItB L))
        (fun l => l.take ℓ) A').runLog G).2 = (A.runLog G).2 := by
      rw [ChainEnc.stepRun, OC.runLog_bind, hlog]
      exact proverLog_runLog A G _
    have htr : cChain (chainEncB key domain hs L hL) (fun it => it.1) (stepsOne (ItB L)) G
        ((fun l => l.take ℓ) (A'.run G)) = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)) := by
      rw [hrun G]
      exact cChain_trace key domain hs hL hL64 (ops (A.run G)) G hfit ℓ hlen
    show (∃ (k : ℕ) (c : CSub Dig), (cs _)[k]? = some c ∧ _) ∧ allSt W1 (cs _) _
    simp only [cs]
    rw [hfull, htr]
    have hslen : core.slots.length = (Pof ch).geom.slots.length := hrd.2.2.2.1.1
    have hkl : k < P0.geom.slots.length := by
      rw [(hP ch).2, ← hslen]
      exact (List.getElem?_eq_some_iff.mp hq').1
    obtain ⟨h1, h2⟩ := stg_rd_slot key domain Pof m hdrLen bgaOf G _ hdr core ch rs hrd (hgt ch) k q' hq'
    have hpos : stgDefPos P0 m hdrLen k + (P0.draws k + 3)
        = stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by
      rw [stg_stgDefPos (hP ch) m hdrLen k, (hP ch).1]
    refine ⟨⟨k, _, jcsf_sched_get U P0 m hdrLen hostOf absOf F _ k hkl, ?_, tRem_W1 _, ?_, id⟩, ?_⟩
    · show stgDefPos P0 m hdrLen k + (P0.draws k + 3) ≤ _
      rw [hpos]
      exact h2
    · show ¬ (slotSub U _ (stgDefPos P0 m hdrLen k + (P0.draws k + 3))).St
        ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))).take
          (stgDefPos P0 m hdrLen k + (P0.draws k + 3))) []
      rw [hpos, h1]
      exact hn
    · exact (stg_allSt_V U P0 m hdrLen hostOf absOf F _ _).mp
        (stg_sl_rd U hU key domain hs hL hL64 hL81 P0 Pof m hdrLen hostOf absOf (stgFAt P0 m hdrLen F _) bgaOf G _ _
          hdr core ch rs hrd (hP ch) (hgeom ch) (hgt ch) (hhost ch)
          (stgTermAt_of_V U key domain P0 Pof m hdrLen bgaOf absOf F G _ _ hP hgt hTV))
  · refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    rw [← mul_div_assoc, ← Nat.cast_mul, ← mul_assoc]
    exact dig_bound_le gP hFc _

/-- **Outside the slot event, at a reading, every slot starts alive** (`StgSlotStartAt`, the form `ssh_defAtV`
consumes). -/
theorem jcsf_slotStart_of (U : K) (key : Option Dig) (domain : List UInt8) (P0 : Block.BlockParams)
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hostOf : ℕ → List (ℕ × ℕ)) (absOf : QB L → Option (List UInt8))
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (h : ¬ ∃ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs
        ∧ ∃ k q', core.slots[k]? = some q' ∧ ¬ (slotSub U ((stgSlotV P0 m hdrLen hostOf absOf F k).at Lg)
            (stgDefPos P0 m hdrLen k + (P0.draws k + 3))).St
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k)
              ++ Block.slotPreOps (Pof ch) k q')) []) :
    StgSlotStartAt U key domain P0 Pof m hdrLen bgaOf hostOf absOf F G Lg τ := by
  intro hdr core ch rs hrd k q' hq'
  by_contra hn
  exact h ⟨hdr, core, ch, rs, hrd, k, q', hq', hn⟩

end Bound

/-! ## Non-vacuity -/

section NonVac

/-- **A slot whose state fails before its first round**: over `GF`, one variable, degree `1`, the constant polynomial
`1` against the claimed sum `0` (its cube sum is `2`). -/
theorem jcsf_sl_doom_fix (x : List (TItem × Dig)) :
    ¬ (slotSub (0 : GF) ⟨0, 1, 1, fun _ => (fun _ => (1 : GF), Fp2.zero)⟩ 0).St x [] := by
  rw [slotSub_St]
  rintro (h | h)
  · exact h (ZK60.StageX.IndDegLE.const 1)
  · change Fp2.zero.toK (0 : GF) = cubeSum (fun _ : Fin 1 → GF => (1 : GF)) at h
    rw [Fp2.toK_zero, RunDoom.jcsf_cube_const] at h
    norm_num at h
    exact absurd h.symm (by decide)

/-- The slot bound's leading term at `q + ℓ + 1 = 2^64`, `dmax = 2^10` is below `1` for `[K : GF] = 2`. -/
theorem jcsf_slterm_lt_one {K : Type} [Field K] [Fintype K] [Algebra GF K] (hK2 : Module.finrank GF K = 2) :
    (((2 ^ 64 * 2 ^ 10 : ℕ) : ℕ) : ℝ≥0∞) / Fintype.card K < 1 := by
  have hcard : Fintype.card K = Fintype.card GF ^ 2 := by
    rw [← hK2]
    exact Module.card_eq_pow_finrank
  have hgP : Fintype.card GF = gP := ZMod.card gP
  have hK : 2 ^ 64 * 2 ^ 10 < Fintype.card K := by
    rw [hcard, hgP]
    unfold gP
    norm_num
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast hK

/-- The component's non-vacuity (gate convention): the slot bound's doom conjunct has a member (a slot over `GF`
whose state fails before its first round), and its leading term evaluates below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (TItem × Dig)
  premises x := ¬ (slotSub (0 : GF) ⟨0, 1, 1, fun _ => (fun _ => (1 : GF), Fp2.zero)⟩ 0).St x []
  honestAccepts _ := ∀ (K : Type) [Field K] [Fintype K] [Algebra GF K], Module.finrank GF K = 2 →
    (((2 ^ 64 * 2 ^ 10 : ℕ) : ℕ) : ℝ≥0∞) / Fintype.card K < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], jcsf_sl_doom_fix [], fun K _ _ _ hK2 => jcsf_slterm_lt_one (K := K) hK2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl
