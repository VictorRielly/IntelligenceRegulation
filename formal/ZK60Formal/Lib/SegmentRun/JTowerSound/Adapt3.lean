/-
D102 step 7, lane J7 tower soundness, fix (E) step E3 (Neon ruling 2026-12-05T03:35:30Z): **the three-sub-protocol
first rung (`First3.lean`) on J's nest chain, and for the adaptive chain prover**: the same wrappers as `first_fs_nest`
(`FirstNest.lean`) and `first_fs_adapt` (`FirstAdapt.lean`) around `JFirst.first_fs3`.

* **`first_fs_nest3`**: `first_fs3` at the nest chain from the block's start (`nestEncB R key domain ..`, items read by
  `toTK`, steps `stepsK`); every chain premise discharged as in `first_fs_nest` (`hdat_nest`; `hgy_nest` now on the
  HEAD reader `R₂h`, whose round `kr + 1` is the one carrying the W2 root).
* **`first_fs_adapt3`**: `first_fs_nest3` at the adaptive prover `adaptOC (nestEncB ..) (stepsK ..) A₀ nxt n`, its heads
  read by `adHeads`; the bound is the same at `q + (1 + n·w)` queries and `ℓ = n·w`.

The bound is `first_fs`'s, unchanged by the split: `q·max(εB, εR) + (εB + (kr + 3)·εR) + collBound … + collBound …`.
No new probability argument. Fixture (`nonVacuity`): the three windows' premises at a concrete instance (`a₁ = 1 ≤
a₂ = 2 ≤ a₃ = 3`, `s = 0`), and the BAT window of `First3`'s J-shaped chain is alive (`First3.nonVacuity`'s instance).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.First3

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB keyBytes absLbl Role)
open ZK60.Circuit (GF)
open scoped ENNReal

section Nest3

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`first_fs3` on J's nest chain** (`first_fs_nest`'s premises; the W2 message read by the head's reader). -/
theorem first_fs_nest3 {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Algebra GF F] [Fintype F] [DecidableEq F] [Fintype μ]
    [Fintype Qc] [DecidableEq Qc] (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L)) [NeZero J.p] (a₃ : ℕ) (labB : List UInt8)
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
    (h2 : 2 * J.e < d) (hmca : Code.MCA (LinearMap.range J.enc) J.e J.B) (ha : J.a₁ ≤ J.a₂) (ha' : J.a₂ ≤ a₃)
    (hW : ∀ c, 0 < J.W c) (hW64 : ∀ c, J.W c ≤ 2 ^ 64)
    {α : Type} (heads : α → List (NItB R L)) (ℓ : ℕ)
    (hℓ : ∀ o, ((heads o).flatMap (stepsK R L off J.W hW hW64).items).length ≤ ℓ)
    (s : ℕ) (hs₁ : s < J.a₁) (hhd : ∀ o, (((heads o).take s).flatMap (stepsK R L off J.W hW hW64).items).length ≤ s)
    (haR : ∀ hdr a, aR (J.xOf₁ hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s)
    (hhR : ∀ hdr r, hR (J.xOf₁ hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s)
    (q : ℕ) (Aq : OC (QB L) Dig α) (hA : Aq.Bounded q) :
    prH (fun H => a₃ ≤ (cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (heads (Aq.run H))).length
        ∧ tRem J.W ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (heads (Aq.run H))).take J.a₁) = some 0
        ∧ tRem J.W ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (heads (Aq.run H))).take J.a₂) = some 0
        ∧ tRem J.W ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (heads (Aq.run H))).take a₃) = some 0
        ∧ ¬ ZK60.B6b.FirstSrcGood J.enc J.e
            (J.datB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64) heads Aq).runLog H).2
              (J.xOf₁ ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
                (heads (Aq.run H))).take J.a₁))).C
            (J.datB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64) heads Aq).runLog H).2
              (J.xOf₁ ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
                (heads (Aq.run H))).take J.a₁))).v
            (J.datB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64) heads Aq).runLog H).2
              (J.xOf₁ ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
                (heads (Aq.run H))).take J.a₁))).V
        ∧ rdAlive J.W (J.batJ a₃ labB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64) heads
            Aq).runLog H).2)
            (cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H (heads (Aq.run H))))
      ≤ (q : ℝ≥0∞) * max J.errB J.errR + (J.errB + ((J.kr + 3 : ℕ) : ℝ≥0∞) * J.errR)
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig := by
  have hdat : JFamEq (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) s
      (fun P Lr => (J.datB P (J.xOf₁ (Lr.take J.a₁)), J.uB P (J.xOf₁ (Lr.take J.a₁)))) := by
    rw [hdatB, huB]
    exact hdat_nest R L off key domain hs hL tags h64 A U nA dA dH pos rows Cf vf aR hR _ s J.a₁ hs₁.le J.xOf₁ labA labH
      haR hhR
  have hgy : JFamEq (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) s
      (fun P Lr => (cRd J.R₂h J.W (Lr.drop J.a₂)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)))) := by
    rw [hgYP]
    exact hgy_nest R L off key domain hs hL J.W hW hW64 J.R₂h J.W J.a₂ (J.kr + 1) k lbl hlab hmsg A J.dec₂ rootOf
      hrootOf xW2 s
  exact J.first_fs3 a₃ labB hh henc hd h2 hmca ha ha' hW (nestEncB R key domain hs L hL) (toTK R L off)
    (stepsK R L off J.W hW hW64) (stepsK_ok R L off J.W hW hW64) heads ℓ hℓ s hs₁ hhd hdat hgy q Aq hA

/-- **`first_fs3` on J's nest chain for the adaptive chain prover** (`first_fs_adapt`'s premises). -/
theorem first_fs_adapt3 {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Algebra GF F] [Fintype F] [DecidableEq F] [Fintype μ]
    [Fintype Qc] [DecidableEq Qc] (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L)) [NeZero J.p] (a₃ : ℕ) (labB : List UInt8)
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
    (h2 : 2 * J.e < d) (hmca : Code.MCA (LinearMap.range J.enc) J.e J.B) (ha : J.a₁ ≤ J.a₂) (ha' : J.a₂ ≤ a₃)
    (hW : ∀ c, 0 < J.W c) (hW64 : ∀ c, J.W c ≤ 2 ^ 64) (w : ℕ) (hWw : ∀ c, J.W c ≤ w)
    (s : ℕ) (hs₁ : s < J.a₁)
    (haR : ∀ hdr a, aR (J.xOf₁ hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s)
    (hhR : ∀ hdr r, hR (J.xOf₁ hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s)
    {α : Type} (q : ℕ) (A₀ : OC (QB L) Dig α) (hA₀ : A₀.Bounded q)
    (nxt : α → List (NItB R L × Dig) → Option (NItB R L)) (n : ℕ)
    (hnx : ∀ o τ it, τ.length < s → nxt o τ = some it → tWd J.W (toTK R L off it) = 1) :
    prH (fun H => a₃ ≤ (cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [])).length
        ∧ tRem J.W ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [])).take J.a₁)
            = some 0
        ∧ tRem J.W ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [])).take J.a₂)
            = some 0
        ∧ tRem J.W ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [])).take a₃)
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
        ∧ rdAlive J.W (J.batJ a₃ labB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64)
                (adHeads (stepsK R L off J.W hW hW64) n s)
                (adaptOC (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) A₀ nxt n)).runLog H).2)
            (cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
              (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [])))
      ≤ ((q + (1 + n * w) : ℕ) : ℝ≥0∞) * max J.errB J.errR + (J.errB + ((J.kr + 3 : ℕ) : ℝ≥0∞) * J.errR)
        + collBound (q + (1 + n * w) + n * w + 1) Dig + collBound (q + (1 + n * w) + n * w + 1 + 1) Dig := by
  have hw := stepsK_wd_le R L off J.W hW hW64 w hWw
  have h := first_fs_nest3 R L off key domain hs hL J a₃ labB tags h64 A U nA dA dH pos rows Cf vf aR hR labA labH hdatB
    huB k lbl rootOf xW2 hgYP hlab hmsg hrootOf hh henc hd h2 hmca ha ha' hW hW64
    (adHeads (stepsK R L off J.W hW hW64) n s) (n * w) (adHeads_len _ n s w hw) s hs₁ (adHeads_hd _ n s) haR hhR
    (q + (1 + n * w)) (adaptOC (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) A₀ nxt n)
    (adaptOC_bounded _ _ A₀ q hA₀ nxt n w hw)
  have e : ∀ H, adHeads (stepsK R L off J.W hW hW64) n s
      ((adaptOC (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) A₀ nxt n).run H)
      = adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off J.W hW hW64) H nxt (A₀.run H) n [] :=
    fun H => adHeads_run _ _ H A₀ nxt n s hnx
  simp only [e] at h
  exact h

end Nest3

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.Adapt3

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower ZK60.Lib.SegmentRun.JTowerSound.First3
open scoped ENNReal

/-- The component's non-vacuity (gate convention): the window order `first_fs_adapt3` asks (`a₁ ≤ a₂ ≤ a₃`) holds at
the fixture's windows `1, 2, 3`; the bound evaluated at J's installed first rung is below `1` (`first_fs_J_lt_one`);
and the BAT window of `First3`'s J-shaped chain (`nvChain`: round 0, an interstitial absorb, the BAT label absorb, its
squeeze) is alive, so the event's last conjunct has a member past an interstitial absorb. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 3
  honestAccepts _ := ((2 ^ 60 + 5 + 4 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 + (2⁻¹ : ℝ≥0∞) ^ 100 < 1
    ∧ rdAlive (fun _ => 1) (tailSub (fun _ => 1) nvC3 1 3 (fun _ => true) (fun _ => [1])) nvChain

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by norm_num, by norm_num⟩, first_fs_J_lt_one (2 ^ 60) 5 le_rfl (by norm_num), nvChain_bat_alive⟩

end ZK60.Lib.SegmentRun.JTowerSound.Adapt3
