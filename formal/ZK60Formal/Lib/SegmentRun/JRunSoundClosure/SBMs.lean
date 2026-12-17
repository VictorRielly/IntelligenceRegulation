/-
Profile J v2 (D109), the J7 bundle at S, ruling J7b-3 (a), the `M` window core, part 4: **`M`'s extraction at S**
(the salted single-query leaf, D109): the event, its bound, and the link `SBMc.MExtL` at S.

* `mColsS`, `mem_mColsS`, `mCheckS`, `mCheckS_bounded`, `mCheckS_queries`, **`blockVJS`** (the verifier's salted Merkle
  work on `M`: the first `256` opened columns of `2·S + 4` words, each checked at depth `12` by
  `SaltedMerkleEnc.checkOC` of `saltedMerkleEncB`), `blockVJS_bounded` (`256·(12 + 2)` queries, v1's count);
* **`EvXJS`** (twin of `JBlockM.EvXJ`): an opening at `M`'s root that opens under the salted encoding, all of whose
  queries the prover or that work asked, and that the checked salted extraction (`SaltXJ.sOpenX`) does not return from
  the prover's log cut at the root's first absorption;
* **`extract_fail_jmS`**: `Pr[EvXJS] ≤ collBound (q + 256·14) + (2T² + 2T)/|Dig|`, `T = q + 256·14`: EXACTLY v1's
  `extract_fail_jm` bound (`SaltXJ.sOpenX_fail_run`, one root);
* **`mExtL_S`**: `SBMc.MExtL lrV2 (SWExt.cxS tag L h64) tag S … A (EvXJS …)`: outside the event, every accepted `M`
  column (rule `lrV2`'s leaf, `opensSaltedB_iff`) is the column `cxS` extracts.

No premise carries a conclusion. The bound is v1's term unchanged, so the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the salted extractor reads a column logged in order and nothing from the
empty log (`SWExt`'s fixture and control), so the link's conclusion reads the prover's log.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SaltXJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMs

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 colLeafR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ (sOpenX sOpenX_fail_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMc (MExtL)
open scoped ENNReal

/-! ## 1. The verifier's salted Merkle work on `M` -/

section Work

variable (tag : MTag) (L S : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * (2 * S + 4) ≤ L)

/-- **`M`'s opened columns as salted openings**: the first `256`, those with `2·S + 4` words. -/
noncomputable def mColsS (cs : List Block.Column) : List (ℕ × MerkleOpening Dig Dig (ColR (2 * S + 4))) :=
  (cs.take 256).filterMap (fun c =>
    haveI := Classical.propDecidable (c.col.length = 2 * S + 4)
    if h : c.col.length = 2 * S + 4 then some (c.j, ⟨⟨c.col, h⟩, c.salt, c.path⟩) else none)

theorem mColsS_length (cs : List Block.Column) : (mColsS S cs).length ≤ 256 :=
  (List.length_filterMap_le _ _).trans (List.length_take_le _ _)

/-- **Column `k` is listed** when `k < 256` and it has `2·S + 4` words. -/
theorem mem_mColsS (cs : List Block.Column) (k : ℕ) (hk : k < 256) (hkl : k < cs.length)
    (hlen : (cs.getD k ⟨0, [], zeroDig, []⟩).col.length = 2 * S + 4) :
    ((cs.getD k ⟨0, [], zeroDig, []⟩).j,
      (⟨⟨(cs.getD k ⟨0, [], zeroDig, []⟩).col, hlen⟩, (cs.getD k ⟨0, [], zeroDig, []⟩).salt,
        (cs.getD k ⟨0, [], zeroDig, []⟩).path⟩ : MerkleOpening Dig Dig (ColR (2 * S + 4)))) ∈ mColsS S cs := by
  unfold mColsS
  refine List.mem_filterMap.mpr ⟨cs.getD k ⟨0, [], zeroDig, []⟩, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
    exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  · rw [dite_eq_left hlen]

/-- **The salted checks at depth `12`** of a list of openings. -/
noncomputable def mCheckS : List (ℕ × MerkleOpening Dig Dig (ColR (2 * S + 4))) → OC (QB L) Dig Unit
  | [] => .ret ()
  | jo :: rest => ((saltedMerkleEncB tag L (2 * S + 4) h64 hr).checkOC 12 jo.1 jo.2).bind (fun _ => mCheckS rest)

theorem mCheckS_bounded : ∀ (l : List (ℕ × MerkleOpening Dig Dig (ColR (2 * S + 4)))),
    (mCheckS tag L S h64 hr l).Bounded (l.length * 13)
  | [] => trivial
  | jo :: rest => by
    have hb := ((saltedMerkleEncB tag L (2 * S + 4) h64 hr).checkOC_bounded 12 jo.1 jo.2).bind
      (fun _ => mCheckS_bounded rest)
    refine hb.mono ?_
    simp only [List.length_cons]
    omega

theorem mCheckS_queries (G : QB L → Dig) : ∀ (l : List (ℕ × MerkleOpening Dig Dig (ColR (2 * S + 4))))
    (jo : ℕ × MerkleOpening Dig Dig (ColR (2 * S + 4))), jo ∈ l → jo.2.path.length = 12 →
    ∀ v ∈ (saltedMerkleEncB tag L (2 * S + 4) h64 hr).openQs G jo.1 jo.2, v ∈ OC.queries G (mCheckS tag L S h64 hr l)
  | [], _, hjo, _ => by simp at hjo
  | jo' :: rest, jo, hjo, hl => by
    intro v hv
    rw [mCheckS, OC.queries_bind]
    rcases List.mem_cons.mp hjo with rfl | hjo
    · rw [(saltedMerkleEncB tag L (2 * S + 4) h64 hr).checkOC_queries G hl]
      exact List.mem_append_left _ hv
    · exact List.mem_append_right _ (mCheckS_queries G rest jo hjo hl v hv)

/-- **The verifier's salted Merkle work on `M`** at S. -/
noncomputable def blockVJS (out : JOut) : OC (QB L) Dig Unit :=
  mCheckS tag L S h64 hr (mColsS S out.2.maskOpen.columns)

/-- At most `256·(12 + 2)` queries (v1's `blockVJ` count at `256` columns of depth `12`). -/
theorem blockVJS_bounded (out : JOut) : (blockVJS tag L S h64 hr out).Bounded (256 * (12 + 2)) :=
  (mCheckS_bounded tag L S h64 hr _).mono (by have := mColsS_length S out.2.maskOpen.columns; omega)

end Work

/-! ## 2. The event, its bound and the link at S -/

section Ev

variable (tag : MTag) (L S : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * (2 * S + 4) ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **THE EXTRACTION FAILURE AT `M`'S COLUMNS AT S** (twin of `JBlockM.EvXJ` at the salted encoding). -/
def EvXJS (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  ∃ r ∈ rootsVJ (A.run G), ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColR (2 * S + 4))),
    (saltedMerkleEncB tag L (2 * S + 4) h64 hr).Opens G h r j o
    ∧ (∀ v ∈ (saltedMerkleEncB tag L (2 * S + 4) h64 hr).openQs G j o,
        v ∈ OC.queries G (A.bind (blockVJS tag L S h64 hr)))
    ∧ sOpenX (saltedMerkleEncB tag L (2 * S + 4) h64 hr) (cutAt (absD (chainEncB key domain hs L hL)) r (A.runLog G).2)
        h j r ≠ some o

/-- **THE EXTRACTION FAILURE AT S IS RARE**: v1's `extract_fail_jm` bound at `256` columns of depth `12`. -/
theorem extract_fail_jmS (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (EvXJS tag L S h64 hr key domain hs hL A)
      ≤ collBound (q + 256 * (12 + 2)) Dig
        + ((2 * (q + 256 * (12 + 2)) * (q + 256 * (12 + 2)) + (1 + 1) * (q + 256 * (12 + 2)) : ℕ) : ℝ≥0∞)
          / Fintype.card Dig :=
  sOpenX_fail_run (saltedMerkleEncB tag L (2 * S + 4) h64 hr) (absD (chainEncB key domain hs L hL)) A rootsVJ 1
    (fun _ => le_rfl) (blockVJS tag L S h64 hr) _ (OC.Bounded.bind hA (fun o => blockVJS_bounded tag L S h64 hr o))

/-- **THE LINK AT S**: outside `EvXJS`, every accepted `M` column under rule `lrV2`'s leaf is the column the salted
extractor `cxS` returns at `M`'s root. -/
theorem mExtL_S (A : OC (QB L) Dig JOut) :
    MExtL lrV2 (cxS tag L h64) tag S key domain hs hL A (EvXJS tag L S h64 hr key domain hs hL A) := by
  intro G hX j hj hjl hcl hpl hv
  set c := (A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩ with hc
  have hop : (saltedMerkleEncB tag L (2 * S + 4) h64 hr).Opens G 12 (A.run G).2.maskRoot c.j
      ⟨⟨c.col, hcl⟩, c.salt, c.path⟩ := by
    rw [opensSaltedB_iff]
    show (decide (c.path.length = 12) && decide (c.col.length = 2 * S + 4)
      && verifyPath (liftH G) tag (A.run G).2.maskRoot c.j (colLeafR lrV2 (liftH G) tag c.col c.salt) c.path) = true
    rw [hv, decide_eq_true hpl, decide_eq_true hcl]
    rfl
  have hmem := mem_mColsS S (A.run G).2.maskOpen.columns j (by have e : mQ = 256 := rfl; omega) hjl hcl
  have hq : ∀ v ∈ (saltedMerkleEncB tag L (2 * S + 4) h64 hr).openQs G c.j ⟨⟨c.col, hcl⟩, c.salt, c.path⟩,
      v ∈ OC.queries G (A.bind (blockVJS tag L S h64 hr)) := by
    intro v hv'
    rw [OC.queries_bind, List.mem_append]
    exact Or.inr (mCheckS_queries tag L S h64 hr G _ _ hmem hpl v hv')
  have hext : sOpenX (saltedMerkleEncB tag L (2 * S + 4) h64 hr) (cutAt (absD (chainEncB key domain hs L hL))
      (A.run G).2.maskRoot (A.runLog G).2) 12 c.j (A.run G).2.maskRoot = some ⟨⟨c.col, hcl⟩, c.salt, c.path⟩ := by
    by_contra hne
    exact hX ⟨_, List.mem_singleton_self _, 12, c.j, ⟨⟨c.col, hcl⟩, c.salt, c.path⟩, hop, hq, hne⟩
  rw [cutAt_absD] at hext
  unfold cxS
  rw [dite_eq_left hr, Option.bind_some, digOf?_toList]
  show ((sOpenX (saltedMerkleEncB tag L (2 * S + 4) h64 hr) (cutAt (absOfC (chainEncB key domain hs L hL))
    (A.run G).2.maskRoot.toList (A.runLog G).2) 12 c.j (A.run G).2.maskRoot).map (fun o => o.col.1)).getD [] = c.col
  rw [hext]
  rfl

end Ev

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWExt.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWExt.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMs
