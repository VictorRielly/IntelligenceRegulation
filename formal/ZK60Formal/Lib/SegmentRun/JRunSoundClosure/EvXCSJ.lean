/-
Profile J v2 (D109) at the salted leaf: **the input endpoint's extraction event at S, its bound, and the checked
salted extraction outside it** (`FarXCJ.JfxEvXC`, `jfx_xfail_u126`, `jfx_xokC` at S).

* `rxColsS`, `rxCheckS`, `rxWorkS`, `jsoVxES`: the run verifier's salted Merkle work on the endpoint opening's
  columns (the first `256` with `rows` values and paths of at most `64` entries, each checked at its own depth by
  `SaltedMerkleEnc.checkOC` of the salted encoding `saltedMerkleEncB`); at most `256·66` queries;
* **`JfxEvXCS`**: an opening at the endpoint root that opens under the salted encoding, whose queries were all asked by
  the prover or by that work, and that the checked salted extraction (`sOpenX`) does not return from the prover's log;
* **`jfx_xfailS_u126`**: `Pr[JfxEvXCS] ≤ (q + 1)·(2^16 + 2^18)/2^126` for `q + 1 ≤ 2^102` (`SaltXJ.sOpenX_fail_run`,
  `xfail_le_u126_102`): v1's bound;
* **`jfx_xokCS`**: outside the event, on a header whose message at `g.ipos` reads as the endpoint root,
  `AliveSJ.RhXOkCS` holds (`opensSaltedB_iff`: a column that verifies under the v2 leaf opens under the salted
  encoding; `epxAtS_of_ext`, `epxHnS_at_root`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the evaluated bound at `q = 2^64` is below `1`; failure fixture: the
checked salted extraction returns nothing on the empty log (`SaltXJ.fx_sOpenX_none` at the toy encoding), so an
opening that opens there is in the event's last conjunct.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AliveSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarXCJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.EvXCSJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The salted Merkle work on an opening's columns -/

section Work

variable (tag : MTag) (L rows : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * rows ≤ L)

/-- **An opening's columns as salted openings**: the first `256` opened columns with `rows` values and paths of at
most `64` entries. -/
noncomputable def rxColsS (cs : List Block.Column) : List (ℕ × MerkleOpening Dig Dig (ColR rows)) :=
  (cs.take 256).filterMap (fun c =>
    haveI := Classical.propDecidable (c.col.length = rows ∧ c.path.length ≤ 64)
    if h : c.col.length = rows ∧ c.path.length ≤ 64 then some (c.j, ⟨⟨c.col, h.1⟩, c.salt, c.path⟩) else none)

theorem rxColsS_length (cs : List Block.Column) : (rxColsS rows cs).length ≤ 256 :=
  (List.length_filterMap_le _ _).trans (List.length_take_le _ _)

theorem rxColsS_path (cs : List Block.Column) : ∀ jo ∈ rxColsS rows cs, jo.2.path.length ≤ 64 := by
  intro jo hjo
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hjo
  by_cases h : c.col.length = rows ∧ c.path.length ≤ 64
  · rw [dite_eq_left h] at hc
    cases hc
    exact h.2
  · rw [dite_eq_right h] at hc
    cases hc

/-- **Column `k` is listed** when `k < 256`, it has `rows` values and its path at most `64` entries. -/
theorem mem_rxColsS (cs : List Block.Column) (k : ℕ) (hk : k < 256) (hkl : k < cs.length)
    (hlen : (cs.getD k ⟨0, [], zeroDig, []⟩).col.length = rows)
    (hp : (cs.getD k ⟨0, [], zeroDig, []⟩).path.length ≤ 64) :
    ((cs.getD k ⟨0, [], zeroDig, []⟩).j,
      (⟨⟨(cs.getD k ⟨0, [], zeroDig, []⟩).col, hlen⟩, (cs.getD k ⟨0, [], zeroDig, []⟩).salt,
        (cs.getD k ⟨0, [], zeroDig, []⟩).path⟩ : MerkleOpening Dig Dig (ColR rows))) ∈ rxColsS rows cs := by
  unfold rxColsS
  refine List.mem_filterMap.mpr ⟨cs.getD k ⟨0, [], zeroDig, []⟩, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
    exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  · rw [dite_eq_left ⟨hlen, hp⟩]

/-- **The verifier's salted hashing for a list of openings, each at its own path's depth.** -/
noncomputable def rxCheckS : List (ℕ × MerkleOpening Dig Dig (ColR rows)) → OC (QB L) Dig Unit
  | [] => .ret ()
  | jo :: rest =>
    ((saltedMerkleEncB tag L rows h64 hr).checkOC jo.2.path.length jo.1 jo.2).bind (fun _ => rxCheckS rest)

theorem rxCheckS_bounded : ∀ (l : List (ℕ × MerkleOpening Dig Dig (ColR rows))),
    (∀ jo ∈ l, jo.2.path.length ≤ 64) → (rxCheckS tag L rows h64 hr l).Bounded (l.length * 66)
  | [], _ => trivial
  | jo :: rest, h => by
    have hb := ((saltedMerkleEncB tag L rows h64 hr).checkOC_bounded jo.2.path.length jo.1 jo.2).bind
      (fun _ => rxCheckS_bounded rest (fun jo' hj => h jo' (List.mem_cons_of_mem _ hj)))
    refine hb.mono ?_
    have h0 := h jo List.mem_cons_self
    simp only [List.length_cons]
    omega

theorem rxCheckS_queries (G : QB L → Dig) : ∀ (l : List (ℕ × MerkleOpening Dig Dig (ColR rows)))
    (jo : ℕ × MerkleOpening Dig Dig (ColR rows)), jo ∈ l →
    ∀ v ∈ (saltedMerkleEncB tag L rows h64 hr).openQs G jo.1 jo.2, v ∈ OC.queries G (rxCheckS tag L rows h64 hr l)
  | [], _, hjo => by simp at hjo
  | jo' :: rest, jo, hjo => by
    intro v hv
    rw [rxCheckS, OC.queries_bind]
    rcases List.mem_cons.mp hjo with rfl | hjo
    · rw [(saltedMerkleEncB tag L rows h64 hr).checkOC_queries G rfl]
      exact List.mem_append_left _ hv
    · exact List.mem_append_right _ (rxCheckS_queries G rest jo hjo v hv)

/-- **The endpoint opening's own salted Merkle work.** -/
noncomputable def jsoVxES {α : Type} (eOf : α → Block.OpeningZk) (o : α) : OC (QB L) Dig Unit :=
  rxCheckS tag L rows h64 hr (rxColsS rows (eOf o).columns)

theorem jsoVxES_bounded {α : Type} (eOf : α → Block.OpeningZk) (o : α) :
    (jsoVxES tag L rows h64 hr eOf o).Bounded (256 * 66) :=
  (rxCheckS_bounded tag L rows h64 hr _ (rxColsS_path rows _)).mono
    (Nat.mul_le_mul_right 66 (rxColsS_length rows _))

end Work

/-! ## 2. The event and its bound -/

section Ev

variable (tag : MTag) (L rows : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * rows ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}

/-- **THE INPUT ENDPOINT'S EXTRACTION EVENT AT S**: an opening at the endpoint root that opens under the salted
encoding, all of whose queries the prover or the run verifier's salted Merkle work asked, and that the checked salted
extraction does not return from the prover's log cut at the root's first absorption under `rd`. -/
def JfxEvXCS (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (A : OC (QB L) Dig α)
    (G : QB L → Dig) : Prop :=
  ∃ r ∈ [epRoot], ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColR rows)),
    (saltedMerkleEncB tag L rows h64 hr).Opens G h r j o
    ∧ (∀ v ∈ (saltedMerkleEncB tag L rows h64 hr).openQs G j o,
        v ∈ OC.queries G (A.bind (jsoVxES tag L rows h64 hr eOf)))
    ∧ sOpenX (saltedMerkleEncB tag L rows h64 hr) (cutAt (absMOf L key domain hs hL rd) r (A.runLog G).2) h j r
        ≠ some o

/-- **THE EVENT IS RARE**: at most `(q + 1)·(2^16 + 2^18)/2^126` for `q + 1 ≤ 2^102` (v1's bound). -/
theorem jfx_xfailS_u126 (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (q : ℕ)
    (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (JfxEvXCS tag L rows h64 hr key domain hs hL rd epRoot eOf A) ≤ u126 q (2 ^ 16 + 2 ^ 18) :=
  (sOpenX_fail_run (saltedMerkleEncB tag L rows h64 hr) (absMOf L key domain hs hL rd) A (fun _ => [epRoot]) 1
    (fun _ => le_rfl) (jsoVxES tag L rows h64 hr eOf) (q + 256 * 66)
    (OC.Bounded.bind hA (fun o => jsoVxES_bounded tag L rows h64 hr eOf o))).trans
    (xfail_le_u126_102 q _ 1 hq (by omega) (by norm_num))

/-- **THE CHECKED SALTED EXTRACTION OUTSIDE THE EVENT**: at a geometry with `g.rows = rows`, at most `256` queries and
paths of at most `64` entries, on a header whose message at `g.ipos` reads (under `rd`) as `epRoot`, every sampled
column of the endpoint opening that verifies against `epRoot` under the v2 leaf is the column the checked salted
extractor returns (`RhXOkCS`). -/
theorem jfx_xokCS (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (A : OC (QB L) Dig α)
    (G : QB L → Dig) (g : RkGeo) (hgr : g.rows = rows)
    (hX : ¬ JfxEvXCS tag L rows h64 hr key domain hs hL rd epRoot eOf A G) (hgQ : g.Q ≤ 256) (hgh : g.h ≤ 64)
    (hdr : List (TItem × Dig)) (habs : (Block.absAt hdr g.ipos).bind rd = some epRoot) :
    RhXOkCS tag L h64 key domain hs hL rd g (hgr ▸ hr) (A.runLog G).2 G hdr (eOf (A.run G)) epRoot := by
  subst hgr
  intro hcan k hkQ hkl hpath hver hlen
  rw [rx_toOZ_getD] at hpath hver hlen ⊢
  have hmemc : (eOf (A.run G)).columns.getD k ⟨0, [], zeroDig, []⟩ ∈ (eOf (A.run G)).columns :=
    mem_of_getD_lt _ _ hkl _
  set c := (eOf (A.run G)).columns.getD k ⟨0, [], zeroDig, []⟩ with hcdef
  have hpath' : c.path.length = g.h := hpath
  have hver' : verifyPath (liftH G) tag epRoot c.j (colLeafR lrV2 (liftH G) tag c.col c.salt) c.path = true := hver
  have hlen' : c.col.length = g.rows := hlen
  have hop : (saltedMerkleEncB tag L g.rows h64 hr).Opens G g.h epRoot c.j ⟨⟨c.col, hlen'⟩, c.salt, c.path⟩ := by
    rw [opensSaltedB_iff]
    show (decide (c.path.length = g.h) && decide (c.col.length = g.rows)
      && verifyPath (liftH G) tag epRoot c.j (colLeafR lrV2 (liftH G) tag c.col c.salt) c.path) = true
    rw [hver', decide_eq_true hpath', decide_eq_true hlen']
    rfl
  have hmem := mem_rxColsS g.rows (eOf (A.run G)).columns k (lt_of_lt_of_le hkQ hgQ) hkl hlen' (hpath'.trans_le hgh)
  have hq : ∀ v ∈ (saltedMerkleEncB tag L g.rows h64 hr).openQs G c.j ⟨⟨c.col, hlen'⟩, c.salt, c.path⟩,
      v ∈ OC.queries G (A.bind (jsoVxES tag L g.rows h64 hr eOf)) := by
    intro v hv
    rw [OC.queries_bind, List.mem_append]
    exact Or.inr (rxCheckS_queries tag L g.rows h64 hr G _ _ hmem v hv)
  have hext : sOpenX (saltedMerkleEncB tag L g.rows h64 hr) (cutAt (absMOf L key domain hs hL rd) epRoot
      (A.runLog G).2) g.h c.j epRoot = some ⟨⟨c.col, hlen'⟩, c.salt, c.path⟩ := by
    by_contra hne
    exact hX ⟨epRoot, List.mem_singleton_self _, g.h, c.j, ⟨⟨c.col, hlen'⟩, c.salt, c.path⟩, hop, hq, hne⟩
  have hcc : ∀ a ∈ c.col, a.Canon := hcan.2.2 c hmemc
  have he := epxAtS_of_ext tag L h64 key domain hs hL rd g.h g.rows hr epRoot (A.runLog G).2 c.j _ hext hcc
  have hH := epxHnS_at_root tag L h64 key domain hs hL rd g.h g.ipos g.rows hr (A.runLog G).2 hdr epRoot habs c.j
  show (epxHnS tag L h64 key domain hs hL rd g.h g.ipos g.rows hr (A.runLog G).2 hdr c.j).map (fun o => o.col.1)
    = some c.col
  rw [hH, he]
  rfl

end Ev

/-! ## Non-vacuity -/

/-- The event's evaluated bound at `q = 2^64` is below `1`; failure fixture: at the empty log the checked salted
extraction of the toy encoding returns nothing (`SaltXJ.fx_sOpenX_none`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q + 1 ≤ 2 ^ 102
  honestAccepts q := u126 q (2 ^ 16 + 2 ^ 18) < 1
    ∧ sOpenX fxToyS ([] : List ((ℕ × ℕ × ℕ) × ℕ)) 1 0 9 = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 64 : ℕ), show (2 ^ 64 : ℕ) + 1 ≤ 2 ^ 102 by norm_num,
    ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one _ (by norm_num), fx_sOpenX_none⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.EvXCSJ
