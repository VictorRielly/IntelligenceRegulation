/-
Profile J v2 (D109), D105's own-query route (3), step (c), ruling J7c-7 (`vOC := vOCSE`), the CUT STEP for OUT-C's
opening (C), generic layer (`OkOApp`): **OUT-C's opening facts at the salted extractor do not change when a log is
extended by queries under a key separated from the stage tag.**

The extended recording pass `SWPassE.vOCSE` appends to `vOCS`'s log a replay of the run chain's operations from a fresh
keyed transcript (`SWPassE.repE`); every such query carries the run key (`OwnLogJ.jcNewOC_keys`, `OwnLogJ.jOpsOC_keys`).
The salted extraction (`SaltXJ.sOpenX`) accepts only a found question that IS a node or leaf query of the encoding,
whose key is the tag's node or leaf key; under `KeySep` neither is the run key. A root the prefix log absorbs is cut
inside the prefix (`cutAt_append`); a root it does not absorb is cut after the whole prefix
(`OwnLogJ.cutAt_append_none`), and the appended part adds only refused questions. So:

* `NoSQ` (no appended question is a node or leaf query of a salted encoding), **`sNode_append`**, **`sDescP_append`**,
  **`sLeaf_append`**, **`sOpenX_append`** (the salted extraction ignores such questions);
* `KeyOff` (every appended question's key is neither the tag's leaf key nor its node key), `keyOff_of_sep` (one key
  with `KeySep`), `keyOff_append`, **`noSQ_of_off`** (such questions are no salted Merkle queries, at
  `saltedMerkleEncB`);
* **`cxS_append_key`** (S's extractor `SWExt.cxS` ignores an appended key-separated log), `cutAt_self_none`,
  **`cxS_cutO_app`** (the same at every root cut, absorbed in the prefix or not);
* **`uxG_app`**, **`stgCsvG_app`**, **`stgMsvG_app`** (the claim semantics and `M`'s semantics over the view);
* **`jcsOpenOutOkG_app`**: `SWOutF.JcsOpenOutOkG` at `cxS` holds at `P ++ V` iff it holds at `P`, for every `V` with
  `KeyOff`.

Named premise: `KeyOff tag L V` (a fact of the appended computation; for one run-key replay it follows from
`KeySep tag key`, public, at S `FarDepSJ.keySepS`). None carries a conclusion. No probability bound; no constant moves.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 2^20`, an appended question under the tag's node key IS found by
the salted node search (`fx_sNode_found`), so key separation is load-bearing; honest: the empty append changes no node
search (`sNode_append` at `X = []`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OwnLogJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OkOApp

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ (sNode sDescP sLeaf sOpenX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ (findPre_bind_append cutAt_append_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxS uxG stgCsvG stgMsvG colsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen (JcsOpenOkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF (JcsOpenOutOkG)

/-! ## 1. The salted extraction ignores appended non-Merkle questions -/

section Gen

variable {Q D S Col : Type} [DecidableEq Q] [DecidableEq D] (M : SaltedMerkleEnc Q D S Col)

/-- No appended question is a node or leaf query of the salted encoding. -/
def NoSQ (X : List (Q × D)) : Prop :=
  ∀ e ∈ X, (∀ l r, M.nodeQ l r ≠ e.1) ∧ (∀ s c, M.leafQ s c ≠ e.1)

theorem sNode_append (P X : List (Q × D)) (hX : NoSQ M X) (t : D) : sNode M (P ++ X) t = sNode M P t := by
  unfold sNode
  refine findPre_bind_append P X t _ (fun e he => ?_)
  rcases M.nodeDec e.1 with _ | lr
  · rfl
  · exact if_neg ((hX e he).1 lr.1 lr.2)

theorem sDescP_append (P X : List (Q × D)) (hX : NoSQ M X) (j : ℕ) :
    ∀ (h : ℕ) (t : D), sDescP M (P ++ X) h j t = sDescP M P h j t
  | 0, _ => rfl
  | h + 1, t => by
    rw [sDescP, sDescP, sNode_append M P X hX t]
    rcases sNode M P t with _ | lr
    · rfl
    · dsimp only
      rw [sDescP_append P X hX j h]

theorem sLeaf_append (P X : List (Q × D)) (hX : NoSQ M X) (t : D) : sLeaf M (P ++ X) t = sLeaf M P t := by
  unfold sLeaf
  refine findPre_bind_append P X t _ (fun e he => ?_)
  rcases M.leafDec e.1 with _ | sc
  · rfl
  · exact if_neg ((hX e he).2 sc.1 sc.2)

/-- **THE SALTED EXTRACTION IGNORES APPENDED NON-MERKLE QUESTIONS.** -/
theorem sOpenX_append (P X : List (Q × D)) (hX : NoSQ M X) (h j : ℕ) (root : D) :
    sOpenX M (P ++ X) h j root = sOpenX M P h j root := by
  unfold sOpenX
  rw [sDescP_append M P X hX j h root]
  simp only [sLeaf_append M P X hX]

end Gen

/-! ## 2. S's extractor under an appended key-separated log -/

section Ext

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **Every question carries a key other than the tag's leaf and node keys** (the appended log's premise). -/
def KeyOff (X : List (QB L × Dig)) : Prop := ∀ e ∈ X, e.1.1 ≠ tag.leaf ∧ e.1.1 ≠ tag.node

/-- Questions all under one key separated from the tag (`KeySep`) meet `KeyOff`. -/
theorem keyOff_of_sep {k : Option Dig} (hsep : KeySep tag k) (X : List (QB L × Dig)) (hX : ∀ e ∈ X, e.1.1 = k) :
    KeyOff tag L X := fun e he => by
  rw [hX e he]
  exact ⟨fun h => hsep.leaf_ne_key h.symm, fun h => hsep.node_ne_key h.symm⟩

theorem keyOff_append (X Y : List (QB L × Dig)) (hX : KeyOff tag L X) (hY : KeyOff tag L Y) :
    KeyOff tag L (X ++ Y) := fun e he => by
  rcases List.mem_append.mp he with h | h
  · exact hX e h
  · exact hY e h

/-- **Questions under keys other than the tag's leaf and node keys are no salted Merkle queries.** -/
theorem noSQ_of_off (rows : ℕ) (hr : 32 + 8 * rows ≤ L) (X : List (QB L × Dig)) (hX : KeyOff tag L X) :
    NoSQ (saltedMerkleEncB tag L rows h64 hr) X := by
  intro e he
  refine ⟨fun l r hq => (hX e he).2 ?_, fun s c hq => (hX e he).1 ?_⟩
  · rw [← hq]; rfl
  · rw [← hq]; rfl

/-- **S'S EXTRACTOR IGNORES AN APPENDED KEY-SEPARATED LOG**, at every depth, row count, root and position. -/
theorem cxS_append_key (d rows : ℕ) (P V : List (QB L × Dig))
    (hV : KeyOff tag L V) (rb : Option (List UInt8)) (j : ℕ) :
    cxS tag L h64 d rows (P ++ V) rb j = cxS tag L h64 d rows P rb j := by
  unfold cxS
  by_cases hr : 32 + 8 * rows ≤ L
  · rw [dif_pos hr, dif_pos hr]
    generalize rb.bind digOf? = o
    rcases o with _ | r
    · rfl
    · simp only [sOpenX_append _ P V (noSQ_of_off tag L h64 rows hr V hV)]
  · rw [dif_neg hr, dif_neg hr]

/-- With no absorption of `r` in `P`, the cut of `P` is all of `P`. -/
theorem cutAt_self_none {Q D β : Type} [DecidableEq β] (absOf : Q → Option β) (r : β) (P : List (Q × D))
    (h : ¬ ∃ e ∈ P, absOf e.1 = some r) : cutAt absOf r P = P := by
  rw [cutAt, (List.findIdx_eq_length.mpr (fun e he => by
    simp only [isAbsAt, decide_eq_false_iff_not]; exact fun hx => h ⟨e, he, hx⟩)), List.take_length]

/-- **S's extractor at a root cut reads the same on `P ++ V` as on `P`** (`V` key-separated): a root absorbed in `P`
is cut inside `P`; otherwise both cuts start with all of `P`, and `V`'s part is refused. -/
theorem cxS_cutO_app (absOf : QB L → Option (List UInt8)) (d rows : ℕ)
    (o : Option (List UInt8)) (P V : List (QB L × Dig)) (hV : KeyOff tag L V) (rb : Option (List UInt8))
    (j : ℕ) :
    cxS tag L h64 d rows (Block.cutO absOf o (P ++ V)) rb j = cxS tag L h64 d rows (Block.cutO absOf o P) rb j := by
  rcases o with _ | x
  · rfl
  · show cxS tag L h64 d rows (cutAt absOf x (P ++ V)) rb j = cxS tag L h64 d rows (cutAt absOf x P) rb j
    by_cases hP : ∃ e ∈ P, absOf e.1 = some x
    · rw [cutAt_append _ _ _ _ hP]
    · rw [cutAt_append_none _ _ _ _ hP, cutAt_self_none _ _ _ hP]
      exact cxS_append_key tag L h64 d rows P _ (fun e he => hV e (List.mem_of_mem_take he)) rb j

end Ext

/-! ## 3. The semantics over the view, and OUT-C's opening facts -/

section Sem

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (L : ℕ) (h64 : 64 ≤ L)

theorem uxG_app (absOf : QB L → Option (List UInt8)) (d rows : ℕ) {N : ℕ}
    (o : Option (List UInt8)) (P V : List (QB L × Dig)) (hV : KeyOff tag L V) (rb : Option (List UInt8)) :
    (uxG (K := K) (cxS tag L h64) d rows (N := N) (Block.cutO absOf o (P ++ V)) rb)
      = uxG (K := K) (cxS tag L h64) d rows (N := N) (Block.cutO absOf o P) rb := by
  funext r j
  unfold uxG
  rw [cxS_cutO_app tag L h64 absOf d rows o P V hV rb j]

/-- **The claim semantics over the view is the same at `P ++ V` and at `P`.** -/
theorem stgCsvG_app (absOf : QB L → Option (List UInt8))
    (lc h Q e0 rA rH iA iH : ℕ) (P V : List (QB L × Dig)) (hV : KeyOff tag L V) (τ : List (TItem × Dig)) :
    stgCsvG U (cxS tag L h64) lc h Q e0 rA rH iA iH (fun _ _ _ => 0) (stgVw absOf (P ++ V) τ)
      = stgCsvG U (cxS tag L h64) lc h Q e0 rA rH iA iH (fun _ _ _ => 0) (stgVw absOf P τ) := by
  funext cm z
  cases cm
  · simp only [stgCsvG, stgVw, stgCuts]
    rw [uxG_app tag L h64 absOf h rA _ P V hV]
  · simp only [stgCsvG, stgVw, stgCuts]
    rw [uxG_app tag L h64 absOf h rH _ P V hV]
  · rfl
  · rfl

/-- **`M`'s semantics over the view is the same at `P ++ V` and at `P`.** -/
theorem stgMsvG_app (absOf : QB L → Option (List UInt8)) (S iM : ℕ)
    (P V : List (QB L × Dig)) (hV : KeyOff tag L V) (τ : List (TItem × Dig)) :
    stgMsvG U (cxS tag L h64) S iM (stgVw absOf (P ++ V) τ) = stgMsvG U (cxS tag L h64) S iM (stgVw absOf P τ) := by
  unfold stgMsvG colsG
  have e : (fun j : Fin (2 ^ 12) => cxS tag L h64 12 (2 * S + 4) (Block.cutO absOf (Block.absAt τ iM) (P ++ V))
      (Block.absAt τ iM) j)
      = fun j : Fin (2 ^ 12) => cxS tag L h64 12 (2 * S + 4) (Block.cutO absOf (Block.absAt τ iM) P) (Block.absAt τ iM) j := by
    funext j
    exact cxS_cutO_app tag L h64 absOf 12 (2 * S + 4) _ P V hV _ j
  exact congrArg (msOfTab U S) e

/-- **OUT-C'S OPENING FACTS AT S'S EXTRACTOR DO NOT SEE AN APPENDED KEY-SEPARATED LOG.** -/
theorem jcsOpenOutOkG_app (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Vo : StageV.OutcV)
    (hdrLen lc h Q e0 rA rH S : ℕ) (G : QB L → Dig) (P V : List (QB L × Dig)) (hV : KeyOff tag L V)
    (τ : List (TItem × Dig)) :
    JcsOpenOutOkG U (cxS tag L h64) key domain hs hL Vo hdrLen lc h Q e0 rA rH S G (P ++ V) τ
      ↔ JcsOpenOutOkG U (cxS tag L h64) key domain hs hL Vo hdrLen lc h Q e0 rA rH S G P τ := by
  unfold JcsOpenOutOkG JcsOpenOkG StgClaimsAH StgMAt
  simp only [stgCsvG_app U tag L h64 _ lc h Q e0 rA rH _ _ P V hV,
    stgMsvG_app U tag L h64 _ S _ P V hV]

end Sem

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: an appended question under the tag's node key, logged with the searched answer, IS found by
the salted node search when it is the node query of its own halves (so key separation is load-bearing). -/
theorem fx_sNode_found (tag : MTag) (l r d : Dig) :
    sNode (saltedMerkleEncB tag (2 ^ 20) 1 (by norm_num) (by norm_num)) ([] ++
      [((saltedMerkleEncB tag (2 ^ 20) 1 (by norm_num) (by norm_num)).nodeQ l r, d)]) d = some (l, r) := by
  rw [List.nil_append]
  unfold sNode
  have hf : findPre [((saltedMerkleEncB tag (2 ^ 20) 1 (by norm_num) (by norm_num)).nodeQ l r, d)] d
      = some ((saltedMerkleEncB tag (2 ^ 20) 1 (by norm_num) (by norm_num)).nodeQ l r) := by
    simp [findPre]
  rw [hf, Option.bind_some, (saltedMerkleEncB tag (2 ^ 20) 1 (by norm_num) (by norm_num)).nodeDec_nodeQ l r,
    Option.bind_some, if_pos rfl]

/-- Premises (failure control): an appended node query under the tag's key is found. Honest: the empty append changes
no node search. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := MTag × Dig × Dig
  premises x := sNode (saltedMerkleEncB x.1 (2 ^ 20) 1 (by norm_num) (by norm_num)) ([] ++
      [((saltedMerkleEncB x.1 (2 ^ 20) 1 (by norm_num) (by norm_num)).nodeQ x.2.1 x.2.2, x.2.1)]) x.2.1
    = some (x.2.1, x.2.2)
  honestAccepts x := ∀ P : List (QB (2 ^ 20) × Dig),
    sNode (saltedMerkleEncB x.1 (2 ^ 20) 1 (by norm_num) (by norm_num)) (P ++ []) x.2.1
      = sNode (saltedMerkleEncB x.1 (2 ^ 20) 1 (by norm_num) (by norm_num)) P x.2.1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(MTag.legacy, zeroDig, zeroDig), fx_sNode_found MTag.legacy zeroDig zeroDig zeroDig,
    fun P => sNode_append _ P [] (fun _ h => by simp at h) zeroDig⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OkOApp
