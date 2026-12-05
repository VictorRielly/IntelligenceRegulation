/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S4b step 2b (profile J, `w16b6j-dev-v1`): **IN-C's define-draw and
LogUp Fiat–Shamir bounds on J's transcript at a reading, the locality premises discharged.**

`RunFS.lean`'s `jcsf_defs_bound` / `jcsf_lk_bound` need the stage's polynomials to read the view below a position `s`
before the windows (`VwLoc s`). For IN-C on J:
* `jcsf_vwLoc_dataK`, `jcsf_vwLoc_ΛI`: J's IN-C data and LogUp predicate read the view below `n` when the `A_in` root
  position `iA` and J's root position `pos` are below `n` (`stgIOX_loc`, `vwLoc_jXv`);
* `jcsf_vwLoc_ΦIC`: `sshΦIC` reads the view below `n` when its `H` root (`hdrLen + 4 + m`) is, the IO semantics reads
  below `n`, and the schedule's header bound `n0 ≤ n` (W16R2's `vwLoc_sshΦO`, for IN-C);
* **`jcsf_inc_lk_bound`**: the LogUp bound at `Λ := jcsi_ΛI` (`m = 15`, `e = 2^19`, `jcsi_lu_rbr`), `s = hdrLen + 1`:
  `(q·2^19 + 15·2^19)/|K|·(1 + p/2^128)² + collBound (q+ℓ+1) + collBound (q+ℓ+2)`;
* **`jcsf_inc_defs_bound`**: the define-draw bound at `Φ := sshΦIC … (jCsIOI …)`, `dg := sshDgI` (W16R2's
  `ssh_inc_rbrC`), `s = hdrLen + 20`: `(q·emax + Σ_k draws_k·sshDgI k)/|K|·(1 + p/2^128)² + …`. Premises `hIO0`,
  `hIO1` (IN-C's IO semantics of degree one, `StgCsIODeg`: S3a's `jcsi_ioDeg` gives both), `hn0 : n0 ≤ hdrLen + 20`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S3b's concrete IN-C reading the LogUp predicate's view locality holds
at `n = 1` with `iA = pos = 0` (`jcsf_vwLoc_fix`), and the bad event's doom conjunct is inhabited there
(`jcsf_lk_doom_fix`, `RunFS.lean`), with the leading term below `1` (`jcsf_term_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS
import ZK60Formal.RunStgShieldDg
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsiData jcsiDataK jcsi_ΛI jcsi_lu_rbr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_defs_bound jcsf_lk_bound)
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open scoped ENNReal

/-! ## 1. Locality -/

section Loc

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ} (U : K) (tag : MTag) (h64 : 64 ≤ Lq)

/-- J's IN-C data reads the view below `n` (its `A_in` root and J's root below `n`). -/
theorem jcsf_vwLoc_dataK (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos n : ℕ) (hA : iA < n) (hp : pos < n) :
    VwLoc n (jcsiDataK U tag h64 P I Epad iA xJ pos) := by
  intro v v' h1 h2
  have eA : ∀ lc h Q e r, stgIOX (K := K) tag h64 lc h Q e r iA v = stgIOX tag h64 lc h Q e r iA v' :=
    fun lc h Q e r => stgIOX_loc tag h64 lc h Q e r iA n hA v v' h1 h2
  have eX : jXv xJ pos v = jXv xJ pos v' := vwLoc_jXv xJ pos n hp v v' h1 h2
  simp only [jcsiDataK, jcsiData, stgPlK, stgPlB, eA, eX]

/-- J's IN-C LogUp predicate reads the view below `n`. -/
theorem jcsf_vwLoc_ΛI (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos n : ℕ) (hA : iA < n) (hp : pos < n) :
    VwLoc n (jcsi_ΛI U tag h64 P I Epad iA xJ pos) := by
  intro v v' h1 h2
  funext τ
  show stgLkInG (RingHom.id K) (jcsiDataK U tag h64 P I Epad iA xJ pos) v τ
    = stgLkInG (RingHom.id K) (jcsiDataK U tag h64 P I Epad iA xJ pos) v' τ
  unfold stgLkInG
  rw [jcsf_vwLoc_dataK U tag h64 P I Epad iA xJ pos n hA hp v v' h1 h2]

variable (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **`sshΦIC` reads the view below `n`** (W16R2's `vwLoc_sshΦO` for IN-C): its `A` root `hdrLen` and `H` root
`hdrLen + 4 + m` below `n`, the IO semantics reading below `n`, the schedule's header bound `n0 ≤ n`. -/
theorem jcsf_vwLoc_ΦIC (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen m lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (n : ℕ) (hIOl : VwLoc n csIO) (hH : hdrLen + 4 + m < n)
    (hn0 : n0 ≤ n) (k : ℕ) (hh : List Fp2 × List (List Fp2)) :
    VwLoc n (fun v => sshΦIC U hbij tag h64 P0 Vi n0 hdrLen m lc h Q e rA rH csIO v k hh) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) n (by omega) hH csIO hIOl v v' h1 h2
  have hw : v.2.take n0 = v'.2.take n0 := by
    have h3 := congrArg (fun l => l.take n0) h2
    simp only [List.take_take, Nat.min_eq_left hn0] at h3
    exact h3
  show stgΦRC U hbij P0 (fun v ch => (vdWin Vi (v.2.take n0)).bp (incCtx (vdWin Vi (v.2.take n0)).pub ch))
      (fun v k => StageV.incElog (vdWin Vi (v.2.take n0)).pub (vdWin Vi (v.2.take n0)).geo.bLogN k)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO) v k hh
    = stgΦRC U hbij P0 (fun v ch => (vdWin Vi (v.2.take n0)).bp (incCtx (vdWin Vi (v.2.take n0)).pub ch))
      (fun v k => StageV.incElog (vdWin Vi (v.2.take n0)).pub (vdWin Vi (v.2.take n0)).geo.bLogN k)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO) v' k hh
  unfold stgΦRC
  beta_reduce
  rw [hc, hw]

end Loc

/-! ## 2. IN-C's bounds on J -/

section Inst

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}

/-- **IN-C'S LOGUP RUN UNDER FIAT–SHAMIR ON J** (`jcsf_lk_bound` at `jcsi_ΛI`, `m = 15`, `e = 2^19`; the round bound
`jcsi_lu_rbr` and the locality `jcsf_vwLoc_ΛI` at `s = hdrLen + 1` discharged; J's root before IN-C's root operations,
`hpos`). -/
theorem jcsf_inc_lk_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (pos hdrLen : ℕ) (hpos : pos < hdrLen + 1) (hV : P.V ≤ 2 ^ 17) (Pof : List Fp2 → Block.BlockParams)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) {α : Type} (ops : α → List Op) (ℓ q : ℕ) (A : OC (QB L) Dig α)
    (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => (∀ op ∈ ops (A.run G), op.len ≤ L) ∧ (ops (A.run G)).length ≤ ℓ
      ∧ ∃ hdr core ch rs, StgRd key domain L Pof 15 hdrLen bgaOf G
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) hdr core ch rs
        ∧ ¬ (stgLkSqV 15 hdrLen shdP_eI (Block.absOfC (chainEncB key domain hs L hL))
            (jcsi_ΛI U tag h64 P I Epad hdrLen xJ pos)).St (A.runLog G).2
            (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)) []
        ∧ StgLkAtV U key domain Pof 15 hdrLen bgaOf (Block.absOfC (chainEncB key domain hs L hL))
            (jcsi_ΛI U tag h64 P I Epad hdrLen xJ pos) G
            (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
      ≤ (((q * shdP_eI + 15 * shdP_eI) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig :=
  jcsf_lk_bound U hU hK2 key domain hs hL hL64 Pof 15 hdrLen bgaOf shdP_eI (jcsi_ΛI U tag h64 P I Epad hdrLen xJ pos)
    (jcsi_lu_rbr U tag h64 P I Epad hdrLen xJ pos hdrLen _ hV) (hdrLen + 1) (by omega)
    (jcsf_vwLoc_ΛI U tag h64 P I Epad hdrLen xJ pos (hdrLen + 1) (by omega) hpos) ops ℓ q A hA

/-- **IN-C'S DEFINE DRAWS UNDER FIAT–SHAMIR ON J** (`jcsf_defs_bound` at `sshΦIC`, `dg := sshDgI`, `m = 15`; the
round bounds by W16R2's `ssh_inc_rbrC` and the locality at `s = hdrLen + 20` discharged). -/
theorem jcsf_inc_defs_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L) (P0 : Block.BlockParams) (Vi : IncV)
    (n0 hdrLen lc h Q e rA rH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (hIOl : VwLoc (hdrLen + 20) csIO) (hn0 : n0 ≤ hdrLen + 20)
    (hPin : ∀ cx, StgSame P0 (Vi.bp cx)) (hlc : Vi.pub.lt ≤ lc)
    (hIO0 : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub) csIO)
    (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIO)
    (emax : ℕ) (he : ∀ k ∈ stgDrawing P0, sshDgI k ≤ emax)
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) {α : Type} (ops : α → List Op) (ℓ q : ℕ) (A : OC (QB L) Dig α)
    (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => (∀ op ∈ ops (A.run G), op.len ≤ L) ∧ (ops (A.run G)).length ≤ ℓ
      ∧ ∃ hdr core ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen bgaOf G
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) hdr core ch rs
        ∧ (∃ k ∈ stgDrawing P0, ¬ (stgDefSqV P0 15 hdrLen (Block.absOfC (chainEncB key domain hs L hL))
              (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO) sshDgI k).St
            (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
              (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
                ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) [])
        ∧ StgDefAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen bgaOf
            (Block.absOfC (chainEncB key domain hs L hL)) (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO)
            G (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
      ≤ (((q * emax + sqND (stgDefsV P0 15 hdrLen (Block.absOfC (chainEncB key domain hs L hL))
            (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO) sshDgI)) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig :=
  jcsf_defs_bound U hU hK2 key domain hs hL hL64 P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen bgaOf
    (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO) sshDgI emax
    (fun k _ => ssh_inc_rbrC U hbij tag h64 hU P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO _ hPin hlc hIO0 hIO1 k) he
    (hdrLen + 20) (fun k _ => by unfold stgDefPos; omega)
    (fun k hh => jcsf_vwLoc_ΦIC U tag h64 hbij P0 Vi n0 hdrLen 15 lc h Q e rA rH csIO (hdrLen + 20) hIOl
      (by omega) hn0 k hh)
    (fun _ => hPin _) hgt hgeom ops ℓ q A hA

end Inst

/-! ## 3. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsiFixI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_lk_doom_fix jcsf_term_lt_one)

/-- At S3b's concrete IN-C reading, the LogUp predicate's locality holds at `n = 1` (`iA = pos = 0`). -/
theorem jcsf_vwLoc_fix :
    VwLoc 1 (jcsi_ΛI (K := GF) (Lq := 64) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0
      (fun _ _ _ => 1) 0) :=
  jcsf_vwLoc_ΛI 0 MTag.legacy le_rfl _ _ _ 0 _ 0 1 (by decide) (by decide)

/-- The component's non-vacuity (gate convention): the locality premise discharged here holds at S3b's concrete
IN-C reading, the IN-C LogUp bound's doom conjunct is inhabited there, and its leading term evaluates below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (QB 64 × Dig) × List (TItem × Dig)
  premises x := ¬ (stgLkSqV 15 0 shdP_eI (fun _ => none)
      (jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0)).St
      x.1 x.2 []
  honestAccepts _ := VwLoc 1 (jcsi_ΛI (K := GF) (Lq := 64) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI
      (fun _ _ => 0) 0 (fun _ _ _ => 1) 0)
    ∧ ∀ (K : Type) [Field K] [Fintype K] [Algebra GF K], Module.finrank GF K = 2 →
      (((2 ^ 64 * 2 ^ 19 + 15 * 2 ^ 19 : ℕ) : ℕ) : ℝ≥0∞) / Fintype.card K < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([], []), jcsf_lk_doom_fix 15 0 shdP_eI [] [], jcsf_vwLoc_fix,
    fun K _ _ _ hK2 => jcsf_term_lt_one (K := K) hK2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSJ
