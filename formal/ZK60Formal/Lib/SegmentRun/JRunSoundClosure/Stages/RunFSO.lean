/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S4b step 2c (profile J, `w16b6j-dev-v1`): **OUT-C's define-draw and
LogUp Fiat–Shamir bounds on J's transcript at a reading, the locality and round-bound premises discharged** (the OUT-C
twins of `RunFSJ.lean`).

OUT-C's doom on J (`OutC.jcso_doom_of_not_rel`, `RunRd.jcsr_outc_doom_run`) is `StgDoomAtV` at `Pof := fun _ => (F b).bp`,
`m = 2`, `bgaOf := OutcV.bga`, `Φ := sshΦO … (jCsIOO U jcsEv xJ pos)`, `dg := sshDgO`, `Λ := shd_ΛO U tag h64 O hdrLen`.
* `jcsf_vwLoc_ΛO`: `shd_ΛO` (its limb, plane and multiplicity readers of the `A_out` root at view position `iA`) reads
  the view below `n` when `iA < n` (`vwLoc_stgPlB`);
* `jcsf_vwLoc_ΦO`: `sshΦO` reads the view below `n` when its `H` root `hdrLen + 6` is below `n`, its IO semantics reads
  below `n`, and `n0 ≤ n` (W16R2's `vwLoc_sshΦO` at a general `n`; that lemma's `hdrLen + 9` is slot 0's define window
  itself, so the bound needs `n = hdrLen + 8`);
* **`jcsf_outc_lk_bound`**: `jcsf_lk_bound` at `Λ := shd_ΛO`, `m = 2`, `e = shdP_eO = 2^16` (`stgLkOut_rbr`),
  `s = hdrLen + 1`: `(q·2^16 + 2·2^16)/|K|·(1 + p/2^128)² + collBound (q+ℓ+1) + collBound (q+ℓ+2)`; no premise on J's
  root position (`shd_ΛO` does not read J's words);
* **`jcsf_outc_defs_bound`**: `jcsf_defs_bound` at `Φ := sshΦO … (jCsIOO U jcsEv xJ pos)`, `dg := sshDgO` (W16R2's
  `ssh_outc_rbr`, its IO-degree premise by S2's `jcso_ioDeg`), `s = hdrLen + 8`:
  `(q·emax + Σ_k draws_k·sshDgO k)/|K|·(1 + p/2^128)² + …`. Premises: `hpos : pos < hdrLen + 8` (J's root before
  OUT-C's `H` root; on J's run `Rt.rootPos` is far below OUT-C's header), `hn0 : n0 ≤ hdrLen + 8`, the family's
  `StgSame`/`lt` facts for every index (`ssh_outc_rbr` reads the family at the window's view; on J the family is
  constant, `F := fun _ => Vo`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a concrete OUT-C instance (over `GF`, public data `O0`, `A_out` root at
view position `0`) the LogUp predicate's locality holds at `n = 1` (`jcsf_vwLoc_fixO`), and the LogUp bound's leading
term at OUT-C's parameters, `(2^64·2^16 + 2·2^16)/|K|`, is below `1` for every `K` with `[K : GF] = 2`
(`jcsf_termO_lt_one`). These exercise the discharged premises and one evaluated term; they do not exhibit a doomed
OUT-C state.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.OutC
import ZK60Formal.RunStgShieldOutCube
import ZK60Formal.RunStgShieldDg
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_defs_bound jcsf_lk_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcso_ioDeg)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. Locality -/

section Loc

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ} (U : K) (tag : MTag) (h64 : 64 ≤ Lq)

/-- **OUT-C's LogUp predicate reads the view below `n`** (its `A_out` root at view position `iA < n`). -/
theorem jcsf_vwLoc_ΛO [DecidableEq K] (O : OutcPub) (iA n : ℕ) (hA : iA < n) :
    VwLoc n (shd_ΛO U tag h64 O iA) := by
  intro v v' h1 h2
  have e1 : shdOutcLimb U tag h64 O iA v = shdOutcLimb U tag h64 O iA v' :=
    vwLoc_stgPlB U tag h64 _ _ _ _ _ iA _ _ n hA v v' h1 h2
  have e2 : shdOutcPl U tag h64 O iA v = shdOutcPl U tag h64 O iA v' := by
    funext p
    exact vwLoc_stgPlB U tag h64 _ _ _ _ _ iA _ _ n hA v v' h1 h2
  have e3 : shdOutcMult U tag h64 O iA v = shdOutcMult U tag h64 O iA v' := by
    funext j
    have hp : stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_MULT) 12 v
        = stgPlB U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_MULT) 12 v' :=
      vwLoc_stgPlB U tag h64 _ _ _ _ _ iA _ _ n hA v v' h1 h2
    unfold shdOutcMult
    rw [hp]
  funext τ
  show stgLkOut (shdOutcLimb U tag h64 O iA) (shdOutcPl U tag h64 O iA) (shdOutcMult U tag h64 O iA) v τ
    = stgLkOut (shdOutcLimb U tag h64 O iA) (shdOutcPl U tag h64 O iA) (shdOutcMult U tag h64 O iA) v' τ
  unfold stgLkOut
  rw [e1, e2, e3]

variable (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **`sshΦO` reads the view below `n`** (W16R2's `vwLoc_sshΦO` at any `n` above its `H` root `hdrLen + 6`). -/
theorem jcsf_vwLoc_ΦO (P0 : Block.BlockParams) (F : ℕ → OutcV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (n : ℕ) (hIOl : VwLoc n csIO) (hH : hdrLen + 4 + 2 < n)
    (hn0 : n0 ≤ n) (k : ℕ) (hh : List Fp2 × List (List Fp2)) :
    VwLoc n (fun v => sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH csIO v k hh) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) n (by omega) hH csIO hIOl v v' h1 h2
  have hw : v.2.take n0 = v'.2.take n0 := by
    have h3 := congrArg (fun l => l.take n0) h2
    simp only [List.take_take, Nat.min_eq_left hn0] at h3
    exact h3
  show stgΦR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) v k hh
    = stgΦR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) v' k hh
  unfold stgΦR
  beta_reduce
  rw [hc, hw]

end Loc

/-! ## 2. OUT-C's bounds on J -/

section Inst

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}

/-- **OUT-C'S LOGUP RUN UNDER FIAT–SHAMIR ON J** (`jcsf_lk_bound` at `shd_ΛO`, `m = 2`, `e = shdP_eO`; the round bound
`stgLkOut_rbr` and the locality `jcsf_vwLoc_ΛO` at `s = hdrLen + 1` discharged). -/
theorem jcsf_outc_lk_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L) (O : OutcPub)
    (hdrLen : ℕ) (Pof : List Fp2 → Block.BlockParams) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) {α : Type}
    (ops : α → List Op) (ℓ q : ℕ) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => (∀ op ∈ ops (A.run G), op.len ≤ L) ∧ (ops (A.run G)).length ≤ ℓ
      ∧ ∃ hdr core ch rs, StgRd key domain L Pof 2 hdrLen bgaOf G
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) hdr core ch rs
        ∧ ¬ (stgLkSqV 2 hdrLen shdP_eO (Block.absOfC (chainEncB key domain hs L hL))
            (shd_ΛO U tag h64 O hdrLen)).St (A.runLog G).2
            (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)) []
        ∧ StgLkAtV U key domain Pof 2 hdrLen bgaOf (Block.absOfC (chainEncB key domain hs L hL))
            (shd_ΛO U tag h64 O hdrLen) G
            (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
      ≤ (((q * shdP_eO + 2 * shdP_eO) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig :=
  jcsf_lk_bound U hU hK2 key domain hs hL hL64 Pof 2 hdrLen bgaOf shdP_eO (shd_ΛO U tag h64 O hdrLen)
    (stgLkOut_rbr hdrLen _ _ _ _) (hdrLen + 1) (by omega)
    (jcsf_vwLoc_ΛO U tag h64 O hdrLen (hdrLen + 1) (by omega)) ops ℓ q A hA

/-- **OUT-C'S DEFINE DRAWS UNDER FIAT–SHAMIR ON J** (`jcsf_defs_bound` at `sshΦO … (jCsIOO U jcsEv xJ pos)`,
`dg := sshDgO`, `m = 2`; the round bounds by W16R2's `ssh_outc_rbr` with S2's `jcso_ioDeg`, the locality at
`s = hdrLen + 8` discharged). -/
theorem jcsf_outc_defs_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L) (P0 : Block.BlockParams) (F : ℕ → OutcV) (b : ℕ)
    (n0 hdrLen lc h Q e rA rH : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (hpos : pos < hdrLen + 8) (hn0 : n0 ≤ hdrLen + 8)
    (hPout : ∀ b, StgSame P0 (F b).bp) (hlc : ∀ b, (F b).pub.lt ≤ lc)
    (emax : ℕ) (he : ∀ k ∈ stgDrawing P0, sshDgO k ≤ emax)
    (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    {α : Type} (ops : α → List Op) (ℓ q : ℕ) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => (∀ op ∈ ops (A.run G), op.len ≤ L) ∧ (ops (A.run G)).length ≤ ℓ
      ∧ ∃ hdr core ch rs, StgRd key domain L (fun _ => (F b).bp) 2 hdrLen OutcV.bga G
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) hdr core ch rs
        ∧ (∃ k ∈ stgDrawing P0, ¬ (stgDefSqV P0 2 hdrLen (Block.absOfC (chainEncB key domain hs L hL))
              (sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH (jCsIOO U jcsEv xJ pos)) sshDgO k).St
            (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
              (hdr ++ StageFS.stageRootOps (F b).bp core 2 ++ Block.fullOps (F b).bp 0 (core.slots.take k))) [])
        ∧ StgDefAtV U key domain P0 (fun _ => (F b).bp) 2 hdrLen OutcV.bga
            (Block.absOfC (chainEncB key domain hs L hL))
            (sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH (jCsIOO U jcsEv xJ pos))
            G (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
      ≤ (((q * emax + sqND (stgDefsV P0 2 hdrLen (Block.absOfC (chainEncB key domain hs L hL))
            (sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH (jCsIOO U jcsEv xJ pos)) sshDgO)) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig :=
  jcsf_defs_bound U hU hK2 key domain hs hL hL64 P0 (fun _ => (F b).bp) 2 hdrLen OutcV.bga
    (sshΦO U hbij tag h64 P0 F n0 hdrLen lc h Q e rA rH (jCsIOO U jcsEv xJ pos)) sshDgO emax
    (fun k _ => ssh_outc_rbr U hbij tag h64 hU P0 F n0 hdrLen lc h Q e rA rH (jCsIOO U jcsEv xJ pos) _ hPout hlc
      (fun b' => jcso_ioDeg U hbij hU xJ pos (F b').geo.bLogN (OutcPrivIO (F b').pub)) k) he
    (hdrLen + 8) (fun k _ => by unfold stgDefPos; omega)
    (fun k hh => jcsf_vwLoc_ΦO U tag h64 hbij P0 F n0 hdrLen lc h Q e rA rH (jCsIOO U jcsEv xJ pos) (hdrLen + 8)
      (vwLoc_jCsIOO U jcsEv xJ pos (hdrLen + 8) hpos) (by omega) hn0 k hh)
    (fun _ => hPout b) (fun _ => hgt) (fun _ => hgeom) ops ℓ q A hA

end Inst

/-! ## 3. Non-vacuity -/

section NonVac

/-- The fixture's OUT-C public data (numeric fields zero, no margin weights, digest `zeroDig`). -/
def jcsfO0 : OutcPub := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], zeroDig, 0, 0⟩

/-- At a concrete OUT-C instance (over `GF`, public data `jcsfO0`, `A_out` root at view position `0`), the LogUp
predicate's locality holds at `n = 1`. -/
theorem jcsf_vwLoc_fixO : VwLoc 1 (shd_ΛO (K := GF) (Lq := 64) 0 MTag.legacy le_rfl jcsfO0 0) :=
  jcsf_vwLoc_ΛO 0 MTag.legacy le_rfl jcsfO0 0 1 (by decide)

/-- **The OUT-C LogUp bound's leading term** at `q = 2^64`, `e = shdP_eO = 2^16`, `m = 2`:
`(2^64·2^16 + 2·2^16)/|K| < 1` for every `K` with `[K : GF] = 2`. -/
theorem jcsf_termO_lt_one {K : Type} [Field K] [Fintype K] [Algebra GF K] (hK2 : Module.finrank GF K = 2) :
    (((2 ^ 64 * shdP_eO + 2 * shdP_eO : ℕ) : ℕ) : ℝ≥0∞) / Fintype.card K < 1 := by
  have hcard : Fintype.card K = Fintype.card GF ^ 2 := by
    rw [← hK2]
    exact Module.card_eq_pow_finrank
  have hgP : Fintype.card GF = gP := ZMod.card gP
  have hK : 2 ^ 64 * shdP_eO + 2 * shdP_eO < Fintype.card K := by
    rw [hcard, hgP]
    unfold gP shdP_eO
    norm_num
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast hK

/-- The component's non-vacuity (gate convention): the locality premise discharged here holds at a concrete OUT-C
instance, and the OUT-C LogUp bound's leading term evaluates below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := VwLoc 1 (shd_ΛO (K := GF) (Lq := 64) 0 MTag.legacy le_rfl jcsfO0 0)
  honestAccepts _ := ∀ (K : Type) [Field K] [Fintype K] [Algebra GF K], Module.finrank GF K = 2 →
    (((2 ^ 64 * shdP_eO + 2 * shdP_eO : ℕ) : ℕ) : ℝ≥0∞) / Fintype.card K < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcsf_vwLoc_fixO, fun K _ _ _ hK2 => jcsf_termO_lt_one (K := K) hK2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSO
