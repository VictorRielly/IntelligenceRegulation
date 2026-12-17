/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, part 2: **the first rung's A/H
column extraction at the single-query salted leaf, at any log reader, and its failure bound** (S's twin of
`B6bFirstAH.EvFirstAH` / `firstAH_code_extract_fail` / `firstA_auth_eq_extracted`).

v1's first rung reads the block's A and H tables through v1's two-query leaf (`merkleEncV`), cut at the chain reader
`absDigC (chainEncB ..)`. At S every A/H column is checked by `authenticateR lrV2` (one salted query), so the tables
must be read through the CHECKED salted extraction (`SaltXJ.sOpenX` at `CenXSJ.encS`), at the same reader:

* **`XEvR`**: one role's salted extraction failure at the reader `absOf` (`CenXSJ.XEvS` with its label-free reader
  replaced by any `absOf`): an opening that opens against the prover's root with all its queries asked by `A.bind V`
  that the extraction from the prover's log cut at the root does not return;
* **`xEvR_bound`**: `≤ collBound T Dig + (2T² + 2T)/|Dig|` (from `SaltXJ.sOpenX_fail_run`, one root);
* **`EvFirstAHS`** (A's event or H's) and **`evFirstAHS_bound`**: `≤ 2·(collBound T Dig + (2T² + 2T)/|Dig|)`, exactly
  v1's `firstAH_code_extract_fail` constant: the first rung's side event costs at S what it costs at v1;
* **`wXR_of_auth`**: outside `XEvR`, a column `authenticateR lrV2` accepts against the prover's root, whose salted
  queries the run asks, is the extracted one (`CenXSJ.wXS`) at the prover's log cut at the root, on any log extending
  the run log.

Premises named (none carries a conclusion): the query membership `hq` and the salted fit `32 + 8·lanes ≤ L`. No new
bound beyond `SaltXJ.sOpenX_fail_run` (gated, with its own non-vacuity).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a two-entry log consistent with a toy oracle the checked salted
extraction returns the logged opening (`SaltXJ`'s fixture); failure control: an opening that opens with its queries
asked and that the extraction does not return IS in `XEvR` (`xEvR_of_none`), so the event is inhabited by every
extraction miss and is not empty by construction.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenXSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ (sOpenX sOpenX_fail_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS authenticateR_opensS colXS wXS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 authenticateR)
open scoped ENNReal

section Ext

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (absOf : QB L → Option Dig)
variable {α β : Type}

/-- **One role's salted extraction failure at the reader `absOf`**: some salted opening opens against the prover's
root with all its queries asked by `A.bind V`, but the checked extraction from the prover's log cut at the root (under
`absOf`) does not return it. -/
def XEvR (ro : Role) (nw : ℕ) (hr : 32 + 8 * nw ≤ L) (A : OC (QB L) Dig α) (rr : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig) : Prop :=
  ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColR nw)), (encS tags L h64 ro nw hr).Opens G h (rr (A.run G)) j o
    ∧ (∀ v ∈ (encS tags L h64 ro nw hr).openQs G j o, v ∈ OC.queries G (A.bind V))
    ∧ sOpenX (encS tags L h64 ro nw hr) (cutAt absOf (rr (A.run G)) (A.runLog G).2) h j (rr (A.run G)) ≠ some o

/-- **The salted extraction failure bound at any reader** (one role, one root). -/
theorem xEvR_bound (ro : Role) (nw : ℕ) (hr : 32 + 8 * nw ≤ L) (A : OC (QB L) Dig α) (rr : α → Dig)
    (V : α → OC (QB L) Dig β) (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (XEvR tags L h64 absOf ro nw hr A rr V)
      ≤ collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig := by
  refine le_trans ?_ (sOpenX_fail_run (encS tags L h64 ro nw hr) absOf A (fun a => [rr a]) 1 (fun _ => by simp) V T
    hCm)
  unfold prH
  refine MeasureTheory.measure_mono (fun H hH => ?_)
  obtain ⟨h, j, o, h1, h2, h3⟩ := hH
  exact ⟨rr (A.run H), List.mem_singleton_self _, h, j, o, h1, h2, h3⟩

/-- **The first rung's A/H extraction failure at S** (the twin of `EvFirstAH` at the salted encodings of A's and H's
columns, `nA` and `nH` words). -/
def EvFirstAHS (nA nH : ℕ) (hA : 32 + 8 * nA ≤ L) (hH : 32 + 8 * nH ≤ L) (A : OC (QB L) Dig α) (rA rH : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig) : Prop :=
  XEvR tags L h64 absOf .a nA hA A rA V G ∨ XEvR tags L h64 absOf .h nH hH A rH V G

/-- **The first rung's side event costs at S what it costs at v1**: `≤ 2·(collBound T Dig + (2T² + 2T)/|Dig|)`, the
constant of `B6bFirstAH.firstAH_code_extract_fail`. -/
theorem evFirstAHS_bound (nA nH : ℕ) (hA : 32 + 8 * nA ≤ L) (hH : 32 + 8 * nH ≤ L) (A : OC (QB L) Dig α)
    (rA rH : α → Dig) (V : α → OC (QB L) Dig β) (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (EvFirstAHS tags L h64 absOf nA nH hA hH A rA rH V)
      ≤ 2 * (collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig) := by
  rw [two_mul]
  have hu : prH (EvFirstAHS tags L h64 absOf nA nH hA hH A rA rH V)
      ≤ prH (XEvR tags L h64 absOf .a nA hA A rA V) + prH (XEvR tags L h64 absOf .h nH hH A rH V) := by
    unfold prH EvFirstAHS
    exact MeasureTheory.measure_union_le _ _
  exact hu.trans (add_le_add (xEvR_bound tags L h64 absOf .a nA hA A rA V T hCm)
    (xEvR_bound tags L h64 absOf .h nH hH A rH V T hCm))

/-- **Outside `XEvR`, an authenticated column is the extracted one** at the prover's log cut at the root under
`absOf`, on any log that extends the prover's run log. -/
theorem wXR_of_auth (ro : Role) (A : OC (QB L) Dig α) (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (s : Shp) (hs : s.role = ro) (hr : 32 + 8 * s.lanes ≤ L) (hX : ¬ XEvR tags L h64 absOf ro s.lanes hr A rr V G)
    (Rl : List (QB L × Dig)) (pos : ℕ) (c : Col)
    (h : authenticateR lrV2 (liftH G) tags s (rr (A.run G)) pos c = true)
    (hq : ∀ hc : c.words.length = s.lanes,
      ∀ v ∈ (encS tags L h64 ro s.lanes hr).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    wXS tags L h64 ro s.codeLog s.lanes hr (cutAt absOf (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl)))
      (rr (A.run G)) pos = c.words := by
  subst hs
  rw [proverLog_runLog]
  obtain ⟨hc, hop⟩ := authenticateR_opensS tags L h64 G s _ pos c hr h
  have hext : sOpenX (encS tags L h64 s.role s.lanes hr) (cutAt absOf (rr (A.run G)) (A.runLog G).2) s.codeLog pos
      (rr (A.run G)) = some ⟨⟨c.words, hc⟩, c.salt, c.path⟩ := by
    by_contra hne
    exact hX ⟨s.codeLog, pos, _, hop, hq hc, hne⟩
  simp only [wXS, colXS, hext, Option.map_some]

/-- **`wXR_of_auth` in the column form**: outside `XEvR`, the checked salted extraction at the prover's log cut at the
root returns a column whose words are the authenticated column's (the form the generic tables read). -/
theorem colXR_of_auth (ro : Role) (A : OC (QB L) Dig α) (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (s : Shp) (hs : s.role = ro) (hr : 32 + 8 * s.lanes ≤ L) (hX : ¬ XEvR tags L h64 absOf ro s.lanes hr A rr V G)
    (Rl : List (QB L × Dig)) (pos : ℕ) (c : Col)
    (h : authenticateR lrV2 (liftH G) tags s (rr (A.run G)) pos c = true)
    (hq : ∀ hc : c.words.length = s.lanes,
      ∀ v ∈ (encS tags L h64 ro s.lanes hr).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    (colXS tags L h64 ro s.codeLog s.lanes hr (cutAt absOf (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl)))
      (rr (A.run G)) pos).map Subtype.val = some c.words := by
  subst hs
  rw [proverLog_runLog]
  obtain ⟨hc, hop⟩ := authenticateR_opensS tags L h64 G s _ pos c hr h
  have hext : sOpenX (encS tags L h64 s.role s.lanes hr) (cutAt absOf (rr (A.run G)) (A.runLog G).2) s.codeLog pos
      (rr (A.run G)) = some ⟨⟨c.words, hc⟩, c.salt, c.path⟩ := by
    by_contra hne
    exact hX ⟨s.codeLog, pos, _, hop, hq hc, hne⟩
  simp only [colXS, hext, Option.map_some]

/-- **Failure control**: an opening that opens with its queries asked and that the extraction does not return is in
`XEvR` (every extraction miss is a member of the event). -/
theorem xEvR_of_none (ro : Role) (nw : ℕ) (hr : 32 + 8 * nw ≤ L) (A : OC (QB L) Dig α) (rr : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig) (h j : ℕ) (o : MerkleOpening Dig Dig (ColR nw))
    (hop : (encS tags L h64 ro nw hr).Opens G h (rr (A.run G)) j o)
    (hq : ∀ v ∈ (encS tags L h64 ro nw hr).openQs G j o, v ∈ OC.queries G (A.bind V))
    (hn : sOpenX (encS tags L h64 ro nw hr) (cutAt absOf (rr (A.run G)) (A.runLog G).2) h j (rr (A.run G)) = none) :
    XEvR tags L h64 absOf ro nw hr A rr V G :=
  ⟨h, j, o, hop, hq, by rw [hn]; simp⟩

end Ext

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `CenXSJ`'s (the checked salted extraction returns a logged opening
at a toy oracle; failure control: at the empty log it extracts nothing), with this module's own failure control
`xEvR_of_none`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ.nonVacuitySpec.Fixture
  premises x := ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ.nonVacuitySpec.premises x
  honestAccepts x := ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE
