/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece 1: **the Merkle extraction at a J stage's three
roots, on any query-bounded stage prover.**

J's stage verifiers (`jIncVerify`, `jOutcVerify`, JRunStage.lean) check the stage segment's `M`, `A` and `H` openings
(`maskVerify`, `pcsVerify` at `seg.core.aRoot` / `seg.core.hRoot`) themselves. W16R2's knowledge argument for those
openings starts from ONE Merkle extraction event over its whole run (`EvXR`). On J each stage is bounded on its own
prover's transcript, so the extraction event is the one of a single `Block.Core` (a stage segment's core carries the
three roots and the three openings): L22's `EvXB` (ExtractInstW16.lean), which is stated for ANY query-bounded prover
whose output is `(ops, core)`. Here:

* `jsoPv`, `jsoPv_bounded`, `jsoPv_run`, `jsoPv_log`: a stage prover (any output `α`, its stage operations `ops`, its
  stage core `coreOf`) as a prover of `(ops, core)`, with the same queries and log;
* `JsoEvX`: the stage's extraction event (an opened column verifies against one of the stage's three roots, all its
  queries asked by the prover or by the stage verifier's Merkle work, and it is not the column extracted from the
  prover's log cut at that root's first absorption);
* **`jso_xfail_bound`**: `Pr[JsoEvX] ≤ collBound T' + (2T'² + 4T')/|Dig|`, `T' = q + nA(dA+2) + nH(dH+2) + nM(dM+2)`;
* **`jso_xfail_u126`**: at J's stage geometry (`A`, `H`: 256 columns of depth 16; `M`: 256 of depth 12, the
  arguments W16R2's `EvXR` uses for the stages), `≤ (q + 1)·(2^16 + 2^18)/2^126` for `q + 1 ≤ 2^102`;
* **`jso_opened_eq_A`**, **`jso_opened_eq_H`**, **`jso_opened_eq_M`**: outside the event, every opened column of the
  stage's `A`, `H`, `M` opening that the stage verifier's Merkle work checks (path of the tree's depth, verifying
  against the root) IS the column extracted from the stage prover's log at that root.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the bad event's mismatch conjunct is inhabited (`jso_x_mis_fix`: at an
empty prover log nothing is extracted, so EVERY column of every depth, position and root mismatches), and the evaluated
bound at `q = 2^64` is strictly below `1` (`jso_term_lt_one`: `(2^64 + 1)·(2^16 + 2^18)/2^126 < 1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExtractInstW16
import ZK60Formal.RunExtractKinds
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Ext

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open scoped ENNReal

/-! ## 1. A stage prover as a prover of `(ops, core)` -/

section Pv

variable {L : ℕ} {α : Type}

/-- **The stage prover as a prover of the stage verifier's operations and the stage segment's core.** -/
def jsoPv (A : OC (QB L) Dig α) (ops : α → List Op) (coreOf : α → Block.Core) :
    OC (QB L) Dig (List Op × Block.Core) :=
  A.bind (fun o => .ret (ops o, coreOf o))

theorem jsoPv_bounded (A : OC (QB L) Dig α) (ops : α → List Op) (coreOf : α → Block.Core) (q : ℕ)
    (hA : A.Bounded q) : (jsoPv A ops coreOf).Bounded q :=
  (hA.bind (fun o => (show (OC.ret (ops o, coreOf o) : OC (QB L) Dig (List Op × Block.Core)).Bounded 0
    from trivial))).mono (by simp)

theorem jsoPv_run (A : OC (QB L) Dig α) (ops : α → List Op) (coreOf : α → Block.Core) (G : QB L → Dig) :
    (jsoPv A ops coreOf).run G = (ops (A.run G), coreOf (A.run G)) := by
  simp only [jsoPv, OC.run_bind]
  rfl

theorem jsoPv_log (A : OC (QB L) Dig α) (ops : α → List Op) (coreOf : α → Block.Core) (G : QB L → Dig) :
    ((jsoPv A ops coreOf).runLog G).2 = (A.runLog G).2 := by
  simp only [jsoPv]
  rw [OC.runLog_bind]
  simp [OC.runLog]

end Pv

/-! ## 2. The stage's extraction event and its bound -/

section Ev

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}

/-- **The stage's Merkle extraction event** (L22's `EvXB` at the stage prover's `(ops, core)`): an opened column verifies
against one of the stage's three roots, all its queries were asked by the prover or by the stage verifier's Merkle
work, and it is not the column extracted from the prover's log cut at that root's first absorption. -/
def JsoEvX (nA nH nM dA dH dM : ℕ) (A : OC (QB L) Dig α) (ops : α → List Op) (coreOf : α → Block.Core)
    (G : QB L → Dig) : Prop :=
  EvXB tag L h64 key domain hs hL nA nH nM dA dH dM (jsoPv A ops coreOf) G

/-- **THE STAGE'S EXTRACTION FAILURE IS RARE** (`extract_fail_block` at the stage prover): at most
`collBound T' + (2T'² + 4T')/|Dig|`, `T' = q + nA(dA + 2) + nH(dH + 2) + nM(dM + 2)`. -/
theorem jso_xfail_bound (nA nH nM dA dH dM q : ℕ) (A : OC (QB L) Dig α) (ops : α → List Op)
    (coreOf : α → Block.Core) (hA : A.Bounded q) :
    prH (JsoEvX tag L h64 key domain hs hL nA nH nM dA dH dM A ops coreOf)
      ≤ collBound (q + (nA * (dA + 2) + (nH * (dH + 2) + nM * (dM + 2)))) Dig
        + ((2 * (q + (nA * (dA + 2) + (nH * (dH + 2) + nM * (dM + 2))))
            * (q + (nA * (dA + 2) + (nH * (dH + 2) + nM * (dM + 2))))
          + (1 + 3) * (q + (nA * (dA + 2) + (nH * (dH + 2) + nM * (dM + 2)))) : ℕ) : ℝ≥0∞) / Fintype.card Dig :=
  extract_fail_block tag L h64 key domain hs hL nA nH nM dA dH dM q (jsoPv A ops coreOf)
    (jsoPv_bounded A ops coreOf q hA)

/-- The stage's Merkle work at J's stage geometry: `256·18 + 256·18 + 256·14 = 12,800` queries, within `2^22·(q + 1)`. -/
theorem jso_work_le (q : ℕ) : q + (256 * (16 + 2) + (256 * (16 + 2) + 256 * (12 + 2))) ≤ 2 ^ 22 * (q + 1) := by
  norm_num
  omega

/-- **The stage's extraction failure at J's stage geometry** (`A`, `H`: 256 columns of depth 16; `M`: 256 of depth
12): at most `(q + 1)·(2^16 + 2^18)/2^126` for `q + 1 ≤ 2^102`. -/
theorem jso_xfail_u126 (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB L) Dig α) (ops : α → List Op)
    (coreOf : α → Block.Core) (hA : A.Bounded q) :
    prH (JsoEvX tag L h64 key domain hs hL 256 256 256 16 16 12 A ops coreOf) ≤ u126 q (2 ^ 16 + 2 ^ 18) :=
  (jso_xfail_bound tag L h64 key domain hs hL 256 256 256 16 16 12 q A ops coreOf hA).trans
    (xfail_le_u126_102 q _ 3 hq (jso_work_le q) (by norm_num))

end Ev

/-! ## 3. Outside the event, the opened columns are the extracted ones -/

section Opened

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}
  (nA nH nM dA dH dM : ℕ) (A : OC (QB L) Dig α) (ops : α → List Op) (coreOf : α → Block.Core) (G : QB L → Dig)

/-- **Outside the stage's extraction event, a checked opened column of the stage's `A` opening IS the extracted one.** -/
theorem jso_opened_eq_A (hX : ¬ JsoEvX tag L h64 key domain hs hL nA nH nM dA dH dM A ops coreOf G)
    (jo : ℕ × MerkleOpening Dig Dig (ColV L)) (hjo : jo ∈ colsV L nA (coreOf (A.run G)).aOpen.columns)
    (hl : jo.2.path.length = dA) (hop : (merkleEncV tag L h64).Opens G dA (coreOf (A.run G)).aRoot jo.1 jo.2) :
    (merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL)) (coreOf (A.run G)).aRoot
      (A.runLog G).2) dA jo.1 (coreOf (A.run G)).aRoot = some jo.2.col := by
  have h := opened_eq_extracted tag L h64 key domain hs hL nA nH nM dA dH dM (jsoPv A ops coreOf) G hX
    (coreOf (A.run G)).aRoot (by rw [jsoPv_run]; simp [rootsV]) dA jo.1 jo.2 hop
    (blockV_queries_A tag L h64 nA nH nM dA dH dM (jsoPv A ops coreOf) G jo (by rw [jsoPv_run]; exact hjo) hl)
  rwa [jsoPv_log] at h

/-- **The same for the stage's `H` opening.** -/
theorem jso_opened_eq_H (hX : ¬ JsoEvX tag L h64 key domain hs hL nA nH nM dA dH dM A ops coreOf G)
    (jo : ℕ × MerkleOpening Dig Dig (ColV L)) (hjo : jo ∈ colsV L nH (coreOf (A.run G)).hOpen.columns)
    (hl : jo.2.path.length = dH) (hop : (merkleEncV tag L h64).Opens G dH (coreOf (A.run G)).hRoot jo.1 jo.2) :
    (merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL)) (coreOf (A.run G)).hRoot
      (A.runLog G).2) dH jo.1 (coreOf (A.run G)).hRoot = some jo.2.col := by
  have h := opened_eq_extracted tag L h64 key domain hs hL nA nH nM dA dH dM (jsoPv A ops coreOf) G hX
    (coreOf (A.run G)).hRoot (by rw [jsoPv_run]; simp [rootsV]) dH jo.1 jo.2 hop
    (blockV_queries_H tag L h64 nA nH nM dA dH dM (jsoPv A ops coreOf) G jo (by rw [jsoPv_run]; exact hjo) hl)
  rwa [jsoPv_log] at h

/-- **The same for the stage's `M` opening.** -/
theorem jso_opened_eq_M (hX : ¬ JsoEvX tag L h64 key domain hs hL nA nH nM dA dH dM A ops coreOf G)
    (jo : ℕ × MerkleOpening Dig Dig (ColV L)) (hjo : jo ∈ colsV L nM (coreOf (A.run G)).maskOpen.columns)
    (hl : jo.2.path.length = dM) (hop : (merkleEncV tag L h64).Opens G dM (coreOf (A.run G)).maskRoot jo.1 jo.2) :
    (merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL)) (coreOf (A.run G)).maskRoot
      (A.runLog G).2) dM jo.1 (coreOf (A.run G)).maskRoot = some jo.2.col := by
  have h := opened_eq_extracted tag L h64 key domain hs hL nA nH nM dA dH dM (jsoPv A ops coreOf) G hX
    (coreOf (A.run G)).maskRoot (by rw [jsoPv_run]; simp [rootsV]) dM jo.1 jo.2 hop
    (blockV_queries_M tag L h64 nA nH nM dA dH dM (jsoPv A ops coreOf) G jo (by rw [jsoPv_run]; exact hjo) hl)
  rwa [jsoPv_log] at h

end Opened

/-! ## 4. Non-vacuity -/

section NonVac

/-- **The bad event's mismatch conjunct is inhabited**: from an empty prover log nothing is extracted, so every column
of every depth, position and root differs from the extracted one. -/
theorem jso_x_mis_fix (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (d j : ℕ) (r : Dig) (col : ColV L) :
    (merkleEncV tag L h64).extractCol [] d j r ≠ some col := by
  cases d <;> simp [MerkleEnc.extractCol, MerkleEnc.descend, findPre]

/-- **The evaluated bound is below `1`**: `(2^64 + 1)·(2^16 + 2^18)/2^126 < 1`. -/
theorem jso_term_lt_one : u126 (2 ^ 64) (2 ^ 16 + 2 ^ 18) < 1 := by
  have h : (2 ^ 64 + 1) * (2 ^ 16 + 2 ^ 18) < 2 ^ 126 := by norm_num
  unfold u126
  rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast h

/-- The component's non-vacuity (gate convention): the extraction event's mismatch conjunct holds at an empty log for
every column (`jso_x_mis_fix`), and the evaluated stage bound at `q = 2^64` is below `1` (`jso_term_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ × Dig
  premises x := ∀ col : ColV 64, (merkleEncV MTag.legacy 64 le_rfl).extractCol [] x.1 x.2.1 x.2.2 ≠ some col
  honestAccepts _ := u126 (2 ^ 64) (2 ^ 16 + 2 ^ 18) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(16, 0, zeroDig), fun col => jso_x_mis_fix MTag.legacy 64 le_rfl 16 0 zeroDig col, jso_term_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Ext
