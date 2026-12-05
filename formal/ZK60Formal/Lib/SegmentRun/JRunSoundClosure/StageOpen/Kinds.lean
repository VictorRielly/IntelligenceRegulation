/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece 2: **the Fiat–Shamir bounds of the openings' kinds
(`opB`, `M`, `opA`) on ANY profile's transcript, in the doomed-and-alive form the ordered cover consumes.**

W16R2's ordered cover (RunChainUOrd.lean: `KindRun.Dm`, `KindRun.Al`, `AliveOrd`, `exists_dm_al`) reduces a false
opening claim on an accepted transcript to "some kind has a doomed entrant AND is alive at the end"; W16R2 bounds that
only inside its run-wide gate. J's stages are bounded one at a time, on a profile whose parts are the stage's own
(J's IN-C operations ARE `rtPartStps (jIncPart p) (jIncData …)`, `jRtInst`'s `inOps`), so each kind's event is needed on
its own, for ANY profile `pf`, output reader `rd` and kinds data `D`:

* **`jso_dmal_le`**: for any kind `K` on any transcript family `tr` and any `q`-query prover, `Pr[K.Dm K.np ∧ K.Al K.np]`
  is at most the kind's first-doom bound `K.toFirstKind.bnd q` (L27's `KindRun.ev_of_parts`, L24's `FirstKind.prob_le`);
* **`jso_dmal_u126`**: for a kind of one error per round (`PowForm n j`) with at most `2^21` chain items, within
  `(q + 1)·(n·2^(126−j) + 2^17)/2^126` for `q + 1 ≤ 2^102` (`lin_of_powForm`, `FirstKind.bnd_le_u126`);
* **`jso_opB_u126`**, **`jso_M_u126`**, **`jso_opA_u126`**: the three opening kinds of W16R2's kinds data at any valid
  profile (`rtKB`, `rtKM`, `rtKA`; forms `rtK_forms`, chains `rtK_chain`), at `n = pf.parts.length`:
  `opB` within `(q + 1)·(1 + 2^17)/2^126`, `M` within `(q + 1)·(3·2^20 + 2^17)/2^126`, `opA` within
  `(q + 1)·(2^16 + 2^17)/2^126`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the doomed-entrant conjunct `EntD` is inhabited (`jso_entD_fix`: a
one-round sub-protocol whose state is false at its window `0` entered doomed on the empty chain, for every parse), and
the three evaluated bounds at `q = 2^64` are strictly below `1` (`jso_kinds_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunChainUOrd
import ZK60Formal.RunTrKinds
import ZK60Formal.RunExtractKinds
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. One kind's doomed-and-alive event -/

section One

variable {Lq : ℕ} {α : Type} {tr : (QB Lq → Dig) → α → List (TItem × Dig)}

/-- **A KIND'S DOOMED-AND-ALIVE EVENT IS RARE**: some sub-protocol of the kind (in its `np` parts) entered its window
doomed and every one is alive at the end, on the transcript of a `q`-query prover: at most the kind's first-doom
bound. -/
theorem jso_dmal_le (K : KindRun tr) (q : ℕ) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig => K.Dm K.np (A.runLog G).2 (tr G (A.run G))
        ∧ K.Al K.np (A.runLog G).2 (tr G (A.run G)))
      ≤ K.toFirstKind.bnd q := by
  refine le_trans (MeasureTheory.measure_mono ?_) (K.toFirstKind.prob_le q A hA)
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  exact K.ev_of_parts A G hG.1 hG.2

/-- **The same, at a one-error-per-round kind's constants**: within `(q + 1)·(n·2^(126−j) + 2^17)/2^126`. -/
theorem jso_dmal_u126 (K : KindRun tr) (n j : ℕ) (hj : j ≤ 126) (hn : 1 ≤ n) (hP : K.PowForm n j)
    (hℓ : K.RC.ℓ ≤ 2 ^ 21) (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig => K.Dm K.np (A.runLog G).2 (tr G (A.run G))
        ∧ K.Al K.np (A.runLog G).2 (tr G (A.run G)))
      ≤ u126 q (n * 2 ^ (126 - j) + 2 ^ 17) :=
  (jso_dmal_le K q A hA).trans (K.toFirstKind.bnd_le_u126 q _ hq hℓ (lin_of_powForm K n j hj hn hP q))

end One

/-! ## 2. The three opening kinds at any valid profile -/

section Three

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.Valid (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **The openings' second halves**: some part's `opB` entered doomed and all are alive at the end, within
`(q + 1)·(1 + 2^17)/2^126`. -/
theorem jso_opB_u126 (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig =>
        (rtKB key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G))
        ∧ (rtKB key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G)))
      ≤ u126 q (1 * 2 ^ (126 - 126) + 2 ^ 17) := by
  have hc := rtK_chain key domain hs Lq hL pf rd hL64 hv U hbij D hD
    (rtKB key domain hs Lq hL pf rd hL64 hv U hbij D hD) (by simp)
  have h := jso_dmal_u126 (rtKB key domain hs Lq hL pf rd hL64 hv U hbij D hD) 1 126 le_rfl le_rfl
    (rtK_forms key domain hs Lq hL pf rd hL64 hv U hbij D hD).2.2.2.1 hc.1 q hq A hA
  rwa [hc.2] at h

/-- **`M`**: some part's `M` entered doomed and all are alive at the end, within `(q + 1)·(3·2^20 + 2^17)/2^126`. -/
theorem jso_M_u126 (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig =>
        (rtKM key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G))
        ∧ (rtKM key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G)))
      ≤ u126 q (3 * 2 ^ (126 - 106) + 2 ^ 17) := by
  have hc := rtK_chain key domain hs Lq hL pf rd hL64 hv U hbij D hD
    (rtKM key domain hs Lq hL pf rd hL64 hv U hbij D hD) (by simp)
  have h := jso_dmal_u126 (rtKM key domain hs Lq hL pf rd hL64 hv U hbij D hD) 3 106 (by norm_num) (by norm_num)
    (rtK_forms key domain hs Lq hL pf rd hL64 hv U hbij D hD).2.1 hc.1 q hq A hA
  rwa [hc.2] at h

/-- **The openings' first halves**: some part's `opA` entered doomed and all are alive at the end, within
`(q + 1)·(2^16 + 2^17)/2^126`. -/
theorem jso_opA_u126 (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig =>
        (rtKA key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G))
        ∧ (rtKA key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G)))
      ≤ u126 q (1 * 2 ^ (126 - 110) + 2 ^ 17) := by
  have hc := rtK_chain key domain hs Lq hL pf rd hL64 hv U hbij D hD
    (rtKA key domain hs Lq hL pf rd hL64 hv U hbij D hD) (by simp)
  have h := jso_dmal_u126 (rtKA key domain hs Lq hL pf rd hL64 hv U hbij D hD) 1 110 (by norm_num) le_rfl
    (rtK_forms key domain hs Lq hL pf rd hL64 hv U hbij D hD).2.2.1 hc.1 q hq A hA
  rwa [hc.2] at h

end Three

/-! ## 3. Non-vacuity -/

section NonVac

/-- A one-round sub-protocol at window `0` whose state is false. -/
def jsoSubF : CSub Dig := ⟨0, ⟨1, fun _ => 1, fun _ => false, fun _ => []⟩, 0, fun _ _ => False, fun _ => False⟩

/-- **The doomed-entrant conjunct is inhabited**: `jsoSubF` entered its window doomed on the empty chain, for every
parse `W`. -/
theorem jso_entD_fix (W : UInt64 → ℕ) : EntD W jsoSubF [] :=
  ⟨le_rfl, rfl, id⟩

/-- `(q + 1)·c/2^126 < 1` at `q = 2^64` for `c < 2^61`. -/
theorem jso_u126_lt_one (c : ℕ) (hc : c < 2 ^ 61) : u126 (2 ^ 64) c < 1 := by
  have h : (2 ^ 64 + 1) * c < 2 ^ 126 := by
    calc (2 ^ 64 + 1) * c < (2 ^ 64 + 1) * 2 ^ 61 := Nat.mul_lt_mul_of_pos_left hc (by norm_num)
      _ ≤ 2 ^ 126 := by norm_num
  unfold u126
  rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast h

/-- **The three evaluated bounds at `q = 2^64` are below `1`.** -/
theorem jso_kinds_lt_one :
    u126 (2 ^ 64) (1 * 2 ^ (126 - 126) + 2 ^ 17) < 1 ∧ u126 (2 ^ 64) (3 * 2 ^ (126 - 106) + 2 ^ 17) < 1
      ∧ u126 (2 ^ 64) (1 * 2 ^ (126 - 110) + 2 ^ 17) < 1 :=
  ⟨jso_u126_lt_one _ (by norm_num), jso_u126_lt_one _ (by norm_num), jso_u126_lt_one _ (by norm_num)⟩

/-- The component's non-vacuity (gate convention): the doomed-entrant conjunct of the kinds' events is inhabited
(`jso_entD_fix`), and the three kinds' evaluated bounds at `q = 2^64` are below `1` (`jso_kinds_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := UInt64 → ℕ
  premises W := EntD W jsoSubF []
  honestAccepts _ := u126 (2 ^ 64) (1 * 2 ^ (126 - 126) + 2 ^ 17) < 1
    ∧ u126 (2 ^ 64) (3 * 2 ^ (126 - 106) + 2 ^ 17) < 1 ∧ u126 (2 ^ 64) (1 * 2 ^ (126 - 110) + 2 ^ 17) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 1, jso_entD_fix _, jso_kinds_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds
