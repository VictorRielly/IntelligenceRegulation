/-
D102 step 7, lane J7 tower soundness, bridge B4 sixth piece (D63, profile J `w16b6j-dev-v1`): **the first rung's
bound on J's nest chain for the ADAPTIVE chain prover** (`adaptOC`, `Adapt.lean`), so that the chain may carry items
J's verifier computes from earlier challenges (session-5 finding (ii): `tgt`, the `blockT3` targets, each hand-off's
`prev` digest).

`first_fs_nest` (`FirstNest.lean`) asks two premises for EVERY output `o` of its prover: the heads' items are at most
`ℓ` (`hℓ`) and the first `s` heads are width-1 steps (`hhd`). The adaptive prover's output `(A.run H, hs)` has arbitrary
type `α × List It`, so the heads are read by a SANITISING reader `adHeads` (the head list when it has at most `n` heads
and its first `s` heads have at most `s` items, the empty list otherwise); on the adaptive prover's actual output the
reader returns exactly the adaptive heads (`adHeads_run`), given that `nxt` chooses a width-1 head whenever the chain
so far is shorter than `s` (`hnx`, a property of the verifier's next-item function: J's header items are absorbs and
width-1 squeezes).

* `flatMap_items_le`: `n` heads of width at most `w` have at most `n·w` items;
* `adHeads`, `adHeads_len` (`hℓ` at `ℓ = n·w`), `adHeads_hd` (`hhd`);
* **`adaptHeads_take`**, **`adaptHeads_hd`**: under `hnx` the first `k ≤ s` adaptive heads have exactly `k` items;
* **`adHeads_run`**: the reader returns the adaptive heads on `adaptOC`'s output;
* `stepsK_wd_le`: `stepsK`'s widths are at most `w` when `W` is;
* **`first_fs_adapt`**: `first_fs_nest` at the prover `adaptOC (nestEncB ..) (stepsK ..) A₀ nxt n` (at most
  `q + (1 + n·w)` queries), its chain the adaptive heads. The bound is `first_fs_nest`'s at `q + (1 + n·w)` queries and
  `ℓ = n·w`; no new probability argument.

Fixture (`nonVacuity`): on `Adapt.lean`'s two-head chain (`nvC`, `nvS`, every step width 1, `nxt` choosing while the
chain has fewer than two entries), the sanitising reader returns the two adaptive heads `[true, true]` (premise
`hnx` met at `s = 2`), and returns `[]` on an output with more heads than `n`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.NestPre

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB keyBytes absLbl Role)
open ZK60.Circuit (GF)
open scoped ENNReal

section AdHeads

variable {It Q D α : Type} (C : ChainEnc It Q D) (S : Steps It)

/-- `n` heads of width at most `w` have at most `n·w` items. -/
theorem flatMap_items_le (w : ℕ) (hw : ∀ it, S.wd it ≤ w) : ∀ l : List It, (l.flatMap S.items).length ≤ l.length * w
  | [] => by simp
  | it :: l => by
    have h1 := flatMap_items_le w hw l
    have h2 := hw it
    simp only [List.flatMap_cons, List.length_append, Steps.items, List.length_map, List.length_range,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The sanitising head reader**: the head list when it has at most `n` heads and its first `s` heads have at most
`s` items, the empty list otherwise. -/
def adHeads (n s : ℕ) (o : α × List It) : List It :=
  if o.2.length ≤ n ∧ ((o.2.take s).flatMap S.items).length ≤ s then o.2 else []

/-- `first_fs_nest`'s `hℓ` for the sanitising reader, at `ℓ = n·w`. -/
theorem adHeads_len (n s w : ℕ) (hw : ∀ it, S.wd it ≤ w) (o : α × List It) :
    ((adHeads S n s o).flatMap S.items).length ≤ n * w := by
  unfold adHeads
  split_ifs with h
  · exact (flatMap_items_le S w hw _).trans (Nat.mul_le_mul_right w h.1)
  · simp

/-- `first_fs_nest`'s `hhd` for the sanitising reader. -/
theorem adHeads_hd (n s : ℕ) (o : α × List It) : (((adHeads S n s o).take s).flatMap S.items).length ≤ s := by
  unfold adHeads
  split_ifs with h
  · exact h.2
  · simp

/-- **The first `k ≤ s` adaptive heads have exactly `k` items** when `nxt` chooses a width-1 head on every chain
shorter than `s`. -/
theorem adaptHeads_take (H : Q → D) (nxt : α → List (It × D) → Option It) (o : α) (n s : ℕ)
    (hnx : ∀ τ it, τ.length < s → nxt o τ = some it → S.wd it = 1) : ∀ k, k ≤ s →
    k ≤ (adaptHeads C S H nxt o n []).length →
    (((adaptHeads C S H nxt o n []).take k).flatMap S.items).length = k
  | 0, _, _ => by simp
  | k + 1, hks, hkl => by
    have ih := adaptHeads_take H nxt o n s hnx k (by omega) (by omega)
    have hlt : k < (adaptHeads C S H nxt o n []).length := by omega
    have hsplit : adaptHeads C S H nxt o n [] = (adaptHeads C S H nxt o n []).take k ++
        (adaptHeads C S H nxt o n [])[k] :: (adaptHeads C S H nxt o n []).drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
    have hn := adaptHeads_next C S H nxt o n [] _ _ _ hsplit
    have hlen : (C.chainFrom H [] (((adaptHeads C S H nxt o n []).take k).flatMap S.items)).length < s := by
      rw [C.chainFrom_length, ih]
      simp only [List.length_nil, Nat.zero_add]
      omega
    have hw1 := hnx _ _ hlen hn
    rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append, ih]
    simp [Steps.items, hw1]

/-- **The first `s` adaptive heads have at most `s` items** (`first_fs_nest`'s `hhd` on the actual output). -/
theorem adaptHeads_hd (H : Q → D) (nxt : α → List (It × D) → Option It) (o : α) (n s : ℕ)
    (hnx : ∀ τ it, τ.length < s → nxt o τ = some it → S.wd it = 1) :
    (((adaptHeads C S H nxt o n []).take s).flatMap S.items).length ≤ s := by
  by_cases hsl : s ≤ (adaptHeads C S H nxt o n []).length
  · exact (adaptHeads_take C S H nxt o n s hnx s le_rfl hsl).le
  · have h := adaptHeads_take C S H nxt o n s hnx _ (by omega) le_rfl
    rw [List.take_length] at h
    rw [List.take_of_length_le (by omega), h]
    omega

/-- **The sanitising reader returns the adaptive heads on the adaptive prover's output.** -/
theorem adHeads_run (H : Q → D) (A : OC Q D α) (nxt : α → List (It × D) → Option It) (n s : ℕ)
    (hnx : ∀ o τ it, τ.length < s → nxt o τ = some it → S.wd it = 1) :
    adHeads S n s ((adaptOC C S A nxt n).run H) = adaptHeads C S H nxt (A.run H) n [] := by
  rw [adaptOC_run]
  unfold adHeads
  split_ifs with h
  · rfl
  · exact absurd ⟨adaptHeads_length C S H nxt (A.run H) n [], adaptHeads_hd C S H nxt (A.run H) n s (hnx (A.run H))⟩ h

end AdHeads

section Nest

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- `stepsK`'s widths are at most `w` when every `W c` is (and `W` is positive). -/
theorem stepsK_wd_le (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) (w : ℕ) (hWw : ∀ c, W c ≤ w) :
    ∀ it, (stepsK R L off W hW hW64).wd it ≤ w := by
  have h1 : 1 ≤ w := (hW 0).trans_le (hWw 0)
  intro it
  obtain ⟨t, ht⟩ := it
  cases t with
  | rekey k prev l => exact h1
  | std k t =>
    cases t with
    | absorb l x => exact h1
    | squeeze c => exact hWw _

/-- **B5 on J's nest chain for the adaptive chain prover**: `first_fs_nest` at the prover `adaptOC (nestEncB ..)
(stepsK ..) A₀ nxt n` (the original prover `A₀`, at most `q` queries, then `n` heads, each chosen by `nxt` from `A₀`'s
output and the chain so far), its heads read by `adHeads`. The event's chain is the adaptive heads' chain; the bound
is `first_fs_nest`'s at `q + (1 + n·w)` queries and `ℓ = n·w`, `w` bounding the widths `J.W`. Premise `hnx`: `nxt`
chooses a width-1 head whenever the chain is shorter than `s` (the header's items). -/
theorem first_fs_adapt {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Algebra GF F] [Fintype F] [DecidableEq F] [Fintype μ]
    [Fintype Qc] [DecidableEq Qc] (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L)) [NeZero J.p]
    (tags : Role → MTag) (h64 : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (U : F) (nA dA dH : ℕ)
    (pos : Fin (2 ^ J.h) → ℕ) (rows : ℕ) (Cf : Sx → Qc → (Fin J.kr → Bool) → μ → F) (vf : Sx → Qc → F)
    (aR hR : Sx → Option Dig) (labA labH : List UInt8)
    (hdatB : J.datB = datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows Cf vf aR hR)
    (huB : J.uB = uLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) U nA dA dH pos rows aR hR)
    (k : Option Dig) (lbl : List UInt8) (rootOf : M₂ → Option Dig) (xW2 : List (QB L × Dig) → Dig → ν → F)
    (hgYP : J.gYP = fun P => ZK60.B6b.gYlog (absLbl lbl) rootOf xW2 (proverLog A P))
    (hlab : J.lab₂ (J.kr + 1) = keyBytes k ++ lbl) (hmsg : J.hasMsg₂ (J.kr + 1) = true)
    (hrootOf : ∀ x r, rootOf (J.dec₂ x) = some r → x = r.toList)
    (hh : J.h ≤ 64) {d : ℕ} (henc : Function.Injective J.enc) (hd : Code.MinDist (LinearMap.range J.enc) d)
    (h2 : 2 * J.e < d) (hmca : Code.MCA (LinearMap.range J.enc) J.e J.B) (ha : J.a₁ ≤ J.a₂)
    (hW : ∀ c, 0 < J.W c) (hW64 : ∀ c, J.W c ≤ 2 ^ 64) (w : ℕ) (hWw : ∀ c, J.W c ≤ w)
    (s : ℕ) (hs₁ : s < J.a₁)
    (haR : ∀ hdr a, aR (J.xOf₁ hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s)
    (hhR : ∀ hdr r, hR (J.xOf₁ hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s)
    {α : Type} (q : ℕ) (A₀ : OC (QB L) Dig α) (hA₀ : A₀.Bounded q)
    (nxt : α → List (NItB R L × Dig) → Option (NItB R L)) (n : ℕ)
    (hnx : ∀ o τ it, τ.length < s → nxt o τ = some it → tWd J.W (toTK R L off it) = 1) :
    prH (fun H => J.a₂ ≤ (cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [])).length
        ∧ tRem J.W ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [])).take J.a₁)
            = some 0
        ∧ tRem J.W ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [])).take J.a₂)
            = some 0
        ∧ ¬ ZK60.B6b.FirstSrcGood J.enc J.e
            (J.datB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64)
                (adHeads (stepsK R L off J.W hW hW64) n s)
                (adaptOC (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) A₀ nxt n)).runLog H).2
              (J.xOf₁ ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
                (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n
                  [])).take J.a₁))).C
            (J.datB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64)
                (adHeads (stepsK R L off J.W hW hW64) n s)
                (adaptOC (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) A₀ nxt n)).runLog H).2
              (J.xOf₁ ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
                (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n
                  [])).take J.a₁))).v
            (J.datB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64)
                (adHeads (stepsK R L off J.W hW hW64) n s)
                (adaptOC (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) A₀ nxt n)).runLog H).2
              (J.xOf₁ ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
                (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n
                  [])).take J.a₁))).V
        ∧ rdAlive J.W (J.childSub (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64)
                (adHeads (stepsK R L off J.W hW hW64) n s)
                (adaptOC (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) A₀ nxt n)).runLog H).2)
            (cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
              (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [])))
      ≤ ((q + (1 + n * w) : ℕ) : ℝ≥0∞) * max J.errB J.errR + (J.errB + ((J.kr + 3 : ℕ) : ℝ≥0∞) * J.errR)
        + collBound (q + (1 + n * w) + n * w + 1) Dig + collBound (q + (1 + n * w) + n * w + 1 + 1) Dig := by
  have hw := stepsK_wd_le R L off J.W hW hW64 w hWw
  have h := first_fs_nest R L off key domain hs hL J tags h64 A U nA dA dH pos rows Cf vf aR hR labA labH hdatB huB k lbl
    rootOf xW2 hgYP hlab hmsg hrootOf hh henc hd h2 hmca ha hW hW64 (adHeads (stepsK R L off J.W hW hW64) n s) (n * w)
    (adHeads_len _ n s w hw) s hs₁ (adHeads_hd _ n s) haR hhR (q + (1 + n * w))
    (adaptOC (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) A₀ nxt n)
    (adaptOC_bounded _ _ A₀ q hA₀ nxt n w hw)
  have e : ∀ H, adHeads (stepsK R L off J.W hW hW64) n s
      ((adaptOC (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) A₀ nxt n).run H)
      = adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [] :=
    fun H => adHeads_run _ _ H A₀ nxt n s hnx
  simp only [e] at h
  exact h

end Nest

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstAdapt

open ZK60.Sound ZK60.Lib.SegmentRun.JTower ZK60.Lib.SegmentRun.JTowerSound.Adapt

/-- The fixture's prover: no queries, output `()`. -/
def nvA : OC (Option (Bool × Bool)) Bool Unit := .ret ()

/-- The component's non-vacuity (gate convention): on `Adapt.lean`'s two-head chain (every step width 1, `nxt`
choosing `true` while the chain has fewer than two entries), the premise `hnx` holds at `s = 2`, the sanitising reader
returns the two adaptive heads `[true, true]` on the adaptive prover's output for the all-`false` oracle, and it
returns `[]` on an output with three heads when `n = 2`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ o τ it, τ.length < 2 → nvNxt o τ = some it → nvS.wd it = 1
  honestAccepts _ := adHeads nvS 2 2 ((adaptOC nvC nvS nvA nvNxt 2).run (fun _ => false)) = [true, true]
    ∧ adHeads nvS 2 2 (((), [true, true, true]) : Unit × List Bool) = []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · rw [adHeads_run nvC nvS _ nvA nvNxt 2 2 (fun _ _ _ _ _ => rfl)]
    rfl
  · rfl

end ZK60.Lib.SegmentRun.JTowerSound.FirstAdapt
