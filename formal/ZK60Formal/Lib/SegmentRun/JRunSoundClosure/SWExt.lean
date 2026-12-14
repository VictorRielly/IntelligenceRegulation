/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 2: **the stage's claim semantics generic in the column
extractor, and its instance at the single-query salted leaf.**

The v1 IN-C stack reads the stage's `A`, `H` and `M` tables from the prover's log through v1's two-query leaf
(`Link.colXc` at `merkleEncV`): `ProtocolClassify.stgCsv` (claims on `A` / `H`), `stgMsv` / `stgRv` (`M`), and through
them the define polynomial `sshΦIC` and the slot polynomial `stgFstIC` that the IN-C windows read. At S every IN-C opening
is checked at rule `lrV2` (`LeafRuleExec.incVAtR`: `pcsAtR`, `maskFieldR`), whose leaf is one salted query, so the S
windows and the S opening facts must read the tables through the salted extraction. This file states the semantics once,
generic in a column extractor `cx`, and instantiates it twice:

* `ColEx L` (a column extractor: depth, row count, cut log, root bytes, position, to the column's words); `cxV1` (v1's
  `colXc`, the row count unused) and **`cxS`** (the tag-checked salted extraction `SaltXJ.sOpenX` at
  `saltedMerkleEncB tag L rows`, nothing when `32 + 8·rows > L` or the root bytes are no digest);
* `uxG`, **`stgCsvG`**, **`stgMsvG`**, **`stgRvG`**, **`sshΦICG`**, **`stgFstICG`** (the v1 definitions with the extractor
  a parameter; `M`'s column has `2·S + 4` words, `LinkW16GlueW16`'s `hcl2`);
* v1 cross-checks: **`uxG_v1`** (`= UxC`), **`stgCsvG_v1`**, **`stgMsvG_v1`**, **`stgRvG_v1`**, **`sshΦICG_v1`**,
  **`stgFstICG_v1`** (each `= ` its v1 original, by unfolding);
* the two facts the v1 stack reads of the semantics, at every extractor: **`stgCsvG_value`** (a claim's semantics reads
  its functional only, when the IO part does) and **`stgMsvG_mlin`** (`M`'s semantics is linear on the extracted rows).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at `L = 2^20`: at the salted encoding of a six-row table, the
column of an opening logged in order is extracted by `cxS` at the root's bytes (`cxS_two`); failure control: on the empty
log `cxS` extracts nothing (`cxS_nil`), so the salted semantics reads the log.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunStgShieldC
import ZK60Formal.RunStgShieldDefC
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SaltXJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV incCtx incElog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ
open ZK60.Circuit (gP GF)

/-! ## 1. Column extractors -/

section Ex

/-- **A column extractor**: at a tree depth, a column row count, a cut log and the root's bytes, the words of the
column at a position (no column: no words). -/
abbrev ColEx (L : ℕ) : Type := ℕ → ℕ → List (QB L × Dig) → Option (List UInt8) → ℕ → List Fp

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **v1's extractor** (`Link.colXc` at `merkleEncV`, two-query leaf; the row count is not read). -/
noncomputable def cxV1 : ColEx L :=
  fun d _ cut rb j => ((colXc tag L h64 d cut rb j).map Subtype.val).getD []

/-- **S's extractor**: the tag-checked salted extraction (`SaltXJ.sOpenX`) at the single-query salted encoding of
`rows`-word columns, at the root the bytes read as a digest. -/
noncomputable def cxS : ColEx L :=
  fun d rows cut rb j =>
    if hr : 32 + 8 * rows ≤ L then
      match rb.bind digOf? with
      | some r => ((sOpenX (saltedMerkleEncB tag L rows h64 hr) cut d j r).map (fun o => o.col.1)).getD []
      | none => []
    else []

end Ex

/-! ## 2. The claim semantics, generic in the extractor -/

section Sem

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ} (cx : ColEx L)

/-- **The extracted matrix** (`Link.UxC` at the extractor `cx`). -/
noncomputable def uxG (d rows : ℕ) {N : ℕ} (cut : List (QB L × Dig)) (rb : Option (List UInt8)) :
    Fin rows → Fin N → K :=
  fun r j => algebraMap GF K (((cx d rows cut rb j).getD r Fp.zero).toGF)

/-- **The stage's claims' semantics over the view** (`stgCsv` at the extractor `cx`). -/
noncomputable def stgCsvG (lc h Q e rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) :
    StgVw L → Block.Cm → Block.ZClaim → K :=
  fun v cm z =>
    match cm with
    | .a => claimSem U rA lc Q (decodeRows (encGL (K := K) lc h Q) e (uxG cx h rA (v.1 iA) (Block.absAt v.2 iA))) z
    | .h => claimSem U rH lc Q (decodeRows (encGL (K := K) lc h Q) e (uxG cx h rH (v.1 iH) (Block.absAt v.2 iH))) z
    | cm => csIO v cm z

/-- **The extracted mask table** (`colsC` at the extractor `cx`, columns of `2·S + 4` words). -/
noncomputable def colsG (S : ℕ) (cut : List (QB L × Dig)) (rb : Option (List UInt8)) : Fin (2 ^ 12) → List Fp :=
  fun j => cx 12 (2 * S + 4) cut rb j

/-- **`M`'s semantics over the view** (`stgMsv` at the extractor `cx`). -/
noncomputable def stgMsvG (S iM : ℕ) : StgVw L → List (ℕ × List Fp2) → K :=
  fun v => msOfTab U S (colsG cx S (v.1 iM) (Block.absAt v.2 iM))

/-- **The extracted mask rows over the view** (`stgRv` at the extractor `cx`). -/
noncomputable def stgRvG (S iM : ℕ) : StgVw L → ℕ → ℕ → K :=
  fun v => mRowX U S (colsG cx S (v.1 iM) (Block.absAt v.2 iM))

/-- **A claim's semantics reads its functional only**, when the IO part does (`stgCsv_value` at every extractor). -/
theorem stgCsvG_value (lc h Q e rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (hIO : ∀ v (cm : Block.Cm) (z : Block.ZClaim) (a : Fp2), csIO v cm { z with value := a } = csIO v cm z) :
    ∀ v (cm : Block.Cm) (z : Block.ZClaim) (a : Fp2),
      stgCsvG U cx lc h Q e rA rH iA iH csIO v cm { z with value := a }
        = stgCsvG U cx lc h Q e rA rH iA iH csIO v cm z := by
  intro v cm z a
  cases cm with
  | a => rfl
  | h => rfl
  | inp => exact hIO v .inp z a
  | out => exact hIO v .out z a

/-- **`M`'s semantics is linear on the extracted rows** (`stgMsv_mlin` at every extractor: `msOfTab_mlin`). -/
theorem stgMsvG_mlin (S iM : ℕ) (v : StgVw L) :
    Block.MLin U (stgMsvG U cx S iM v) (stgRvG U cx S iM v) 512 :=
  msOfTab_mlin U S _

end Sem

/-! ## 3. The stage polynomials, generic in the extractor -/

section Poly

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {L : ℕ} (cx : ColEx L)

/-- **IN-C's define polynomial over the view** (`sshΦIC` at the extractor `cx`). -/
noncomputable def sshΦICG (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen m lc h Q e rA rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) :
    StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K :=
  stgΦRC U hbij P0 (fun v ch => (vdWin Vi (v.2.take n0)).bp (incCtx (vdWin Vi (v.2.take n0)).pub ch))
    (fun v k => incElog (vdWin Vi (v.2.take n0)).pub (vdWin Vi (v.2.take n0)).geo.bLogN k)
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsvG U cx lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO)

/-- **IN-C's slot polynomial over the view** (`stgFstIC` at the extractor `cx`). -/
noncomputable def stgFstICG (P0 : Block.BlockParams) (Win : List (TItem × Dig) → IncV) (n0 hdrLen m : ℕ)
    (lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) :
    StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K :=
  stgFRC U hbij P0 (fun v ch => (Win (v.2.take n0)).bp (incCtx (Win (v.2.take n0)).pub ch))
    (fun v k => incElog (Win (v.2.take n0)).pub (Win (v.2.take n0)).geo.bLogN k)
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsvG U cx lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO)
    (stgRvG U cx S (hdrLen + 3))

end Poly

/-! ## 4. v1 cross-checks -/

section V1

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) {L : ℕ} (h64 : 64 ≤ L)

theorem uxG_v1 (d rows : ℕ) {N : ℕ} (cut : List (QB L × Dig)) (rb : Option (List UInt8)) :
    uxG (K := K) (cxV1 tag L h64) d rows (N := N) cut rb = UxC tag L h64 d rows cut rb := rfl

theorem stgCsvG_v1 (lc h Q e rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) :
    stgCsvG U (cxV1 tag L h64) lc h Q e rA rH iA iH csIO = stgCsv U tag h64 lc h Q e rA rH iA iH csIO := by
  funext v cm z
  cases cm <;> rfl

theorem colsG_v1 (S : ℕ) (cut : List (QB L × Dig)) (rb : Option (List UInt8)) :
    colsG (cxV1 tag L h64) S cut rb = colsC tag L h64 cut rb := rfl

theorem stgMsvG_v1 (S iM : ℕ) : stgMsvG U (cxV1 tag L h64) S iM = stgMsv U tag h64 S iM := rfl

theorem stgRvG_v1 (S iM : ℕ) : stgRvG U (cxV1 tag L h64) S iM = stgRv U tag h64 S iM := rfl

theorem sshΦICG_v1 (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen m lc h Q e rA rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) :
    sshΦICG U hbij (cxV1 tag L h64) P0 Vi n0 hdrLen m lc h Q e rA rH csIO
      = sshΦIC U hbij tag h64 P0 Vi n0 hdrLen m lc h Q e rA rH csIO := by
  unfold sshΦICG sshΦIC
  rw [stgCsvG_v1]

theorem stgFstICG_v1 (P0 : Block.BlockParams) (Win : List (TItem × Dig) → IncV) (n0 hdrLen m : ℕ)
    (lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) :
    stgFstICG U hbij (cxV1 tag L h64) P0 Win n0 hdrLen m lc h Q e rA rH S csIO
      = stgFstIC U hbij tag h64 P0 Win n0 hdrLen m lc h Q e rA rH S csIO := by
  unfold stgFstICG stgFstIC
  rw [stgCsvG_v1, stgRvG_v1]

end V1

/-! ## 5. The salted extractor reads the log -/

section Fx

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **On the empty log the salted extractor extracts nothing.** -/
theorem cxS_nil (d rows : ℕ) (rb : Option (List UInt8)) (j : ℕ) : cxS tag L h64 d rows [] rb j = [] := by
  unfold cxS
  split
  · rename_i hr
    cases hb : rb.bind digOf? with
    | none => rfl
    | some r =>
      have hn : sOpenX (saltedMerkleEncB tag L rows h64 hr) ([] : List (QB L × Dig)) d j r = none := by
        unfold sOpenX
        cases d with
        | zero => simp [sDescP, sLeaf, findPre]
        | succ d => simp [sDescP, sNode, findPre]
      simp only [hn, Option.map_none, Option.getD_none]
  · rfl

/-- **An opening logged in order is extracted**: at the salted encoding of `rows`-word columns, a leaf query and the
node query above it, read at the root's bytes, give the column's words. -/
theorem cxS_two (rows : ℕ) (hr : 32 + 8 * rows ≤ L) (s ℓ sib root : Dig) (c : ColR rows) (hne : ℓ ≠ root) :
    cxS tag L h64 1 rows
      [((saltedMerkleEncB tag L rows h64 hr).leafQ s c, ℓ), ((saltedMerkleEncB tag L rows h64 hr).nodeQ ℓ sib, root)]
      (some root.toList) 0 = c.1 := by
  unfold cxS
  simp only [hr, ↓reduceDIte, Option.bind_some, digOf?_toList]
  rw [sOpenX_two _ s c ℓ sib root hne]
  rfl

end Fx

/-! ## 6. Non-vacuity -/

/-- Premises: a query bound of at least `2^20` bytes (the deployed `hL20`). Honest: at the salted encoding of six-word
columns, `cxS` extracts a column logged in order (`cxS_two`); control: on the empty log it extracts nothing
(`cxS_nil`), so a nonzero column is read from the log and not supplied by the extractor. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L
  honestAccepts L := (∀ (tag : MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * 6 ≤ L) (s ℓ sib root : Dig) (c : ColR 6),
      ℓ ≠ root →
        cxS tag L h64 1 6
          [((saltedMerkleEncB tag L 6 h64 hr).leafQ s c, ℓ), ((saltedMerkleEncB tag L 6 h64 hr).nodeQ ℓ sib, root)]
          (some root.toList) 0 = c.1)
    ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (d rows : ℕ) (rb : Option (List UInt8)) (j : ℕ), cxS tag L h64 d rows [] rb j = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), (le_rfl : 2 ^ 20 ≤ 2 ^ 20),
    fun tag h64 hr s ℓ sib root c hne => cxS_two tag (2 ^ 20) h64 6 hr s ℓ sib root c hne,
    fun tag h64 d rows rb j => cxS_nil tag (2 ^ 20) h64 d rows rb j⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
