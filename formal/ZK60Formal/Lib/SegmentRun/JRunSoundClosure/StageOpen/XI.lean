/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece 4b: **the Merkle extraction at stage IN-C's replay
twin: the extraction facts `RhXOk` (`A`, `H`), `RhXMOk` (`M`) and `RhXOkM` (the input endpoint) outside two rare
events, on the log of IN-C's stage prover.**

Piece 4 (`AliveI`) proves IN-C's acceptance facts `RhOpW`, `RhMW`, `RhOpWM` given the extraction facts. Here those are
derived outside the stage's extraction events, W16R2's `rx_xok` / `rx_xmok` / `ab_xok_in` pattern on a single stage:

* **`jso_xok_A`**, **`jso_xok_H`**: at ANY query-bounded stage prover (output `α`, core reader `coreOf`), outside
  `Ext.JsoEvX`, an opening geometry `g` of depth `dA` (`dH`) with at most `nA` (`nH`) queries and rows fitting `L`, and
  a header absorbing the root at `g.ipos`: `RhXOk` holds for the core's `A` (`H`) opening at the prover's log;
* **`jso_xmok_of`**, **`jso_xmok`**: likewise `RhXMOk` for the core's `M` opening (depth `12`, `mQ ≤ nM`), from `M`'s own check `MaskOk`;
* `jsoVxE`, **`JsoEvXE`**: the input endpoint's extraction event: L51's `EvXM` under a reader `rd`, the single root
  `epRoot`, no block work and the endpoint opening's own Merkle work (`rxWork` on its columns);
  **`jso_xfailE_u126`**: `Pr[JsoEvXE] ≤ (q + 1)·(2^16 + 2^18)/2^126` (`extract_fail_xm_u126`, `q + 1 ≤ 2^102`);
  **`jso_xokE`**: outside it `RhXOkM rd` holds for the endpoint opening, for a header whose message at `g.ipos` reads
  (under `rd`) as `epRoot`;
* **`jso_xfail14_u126`**: `JsoEvX` at J's stage geometry as built (`A`, `H`: 256 columns of depth `ogStage.h = 14`;
  `M`: 256 of depth 12): `≤ (q + 1)·(2^16 + 2^18)/2^126`;
* the twin (`RepI.jsoRepI`, outputs IN-C's operations and `some seg`): `jsoCoreI`, `jsoEpI` (its core and endpoint
  opening), **`jso_xfailI_u126`**, **`jso_xfailEI_u126`** (both events at the twin prover
  `jcProver Adv (jsoRepI …)`, budget `qa + (1 + (|hdr| + (2 + inLen)))`), and **`jso_xokI_A`**, **`jso_xokI_H`**,
  **`jso_xmokI`**, **`jso_xokEI`**: when the twin outputs `some seg`, the four extraction facts for `seg`'s openings
  hold at the log of IN-C's stage prover `jcProver Adv (jcRep … 0)` (`RepI.jso_pvI_log`).

No new premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the endpoint event's mismatch conjunct is inhabited
(`jso_xe_mis_fix`: from an empty prover log nothing is extracted under any reader, so every column mismatches), and the
evaluated bound of both events at `q = 2^64` is strictly below `1` (`Ext.jso_term_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.Ext
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI
import ZK60Formal.RunExtractWork
import ZK60Formal.RunEpBInc
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Ext
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open scoped ENNReal

/-! ## 1. The extraction facts at any stage prover, outside `JsoEvX` -/

section Gen

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}
  (nA nH nM dA dH : ℕ) (A : OC (QB L) Dig α) (ops : α → List Op) (coreOf : α → Block.Core) (G : QB L → Dig)

/-- **`A`'S EXTRACTION OUTSIDE THE STAGE'S EVENT**: at a geometry of depth `dA`, at most `nA` queries and rows fitting
`L`, on a header absorbing the core's `A` root at the geometry's position, every sampled `A` column that verifies against
the root is the column extracted there from the prover's log (`RhXOk`). -/
theorem jso_xok_A (dM : ℕ) (hX : ¬ JsoEvX tag L h64 key domain hs hL nA nH nM dA dH dM A ops coreOf G)
    (g : RkGeo) (hgh : g.h = dA) (hgQ : g.Q ≤ nA) (hfit : 8 * g.rows ≤ L) (hdr : List (TItem × Dig))
    (habs : Block.absAt hdr g.ipos = some (coreOf (A.run G)).aRoot.toList) :
    RhXOk tag L h64 key domain hs hL g (A.runLog G).2 G hdr (coreOf (A.run G)).aOpen (coreOf (A.run G)).aRoot := by
  intro k hkQ hkl hpath hver hlen
  rw [rx_toOZ_getD] at hpath hver hlen ⊢
  set c := (coreOf (A.run G)).aOpen.columns.getD k ⟨0, [], zeroDig, []⟩ with hcdef
  have hpath' : c.path.length = dA := hpath.trans hgh
  have hver' : verifyPath (liftH G) tag (coreOf (A.run G)).aRoot c.j
      (saltLeaf (liftH G) tag (colDigest (liftH G) tag c.col) c.salt) c.path = true := hver
  have hlen' : c.col.length = g.rows := hlen
  have hf : 8 * c.col.length ≤ L := by rw [hlen']; exact hfit
  have hop := opensV_of_exec tag L h64 G dA (coreOf (A.run G)).aRoot c.j c.col hf c.salt c.path hpath' hver'
  have hmem : (c.j, (⟨⟨c.col, hf⟩, c.salt, c.path⟩ : MerkleOpening Dig Dig (ColV L)))
      ∈ colsV L nA (coreOf (A.run G)).aOpen.columns :=
    mem_colsV L nA (coreOf (A.run G)).aOpen.columns k (lt_of_lt_of_le hkQ hgQ) hkl hf
  have hext : (merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL))
      (coreOf (A.run G)).aRoot (A.runLog G).2) dA c.j (coreOf (A.run G)).aRoot = some ⟨c.col, hf⟩ :=
    jso_opened_eq_A tag L h64 key domain hs hL nA nH nM dA dH dM A ops coreOf G hX _ hmem hpath' hop
  show (colX tag L h64 key domain hs hL g.h g.ipos (A.runLog G).2 hdr c.j).map Subtype.val = some c.col
  rw [colX_root tag L h64 key domain hs hL g.h g.ipos (A.runLog G).2 hdr _ habs c.j, hgh, hext]
  rfl

/-- **`H`'S EXTRACTION OUTSIDE THE STAGE'S EVENT** (`jso_xok_A`'s twin). -/
theorem jso_xok_H (dM : ℕ) (hX : ¬ JsoEvX tag L h64 key domain hs hL nA nH nM dA dH dM A ops coreOf G)
    (g : RkGeo) (hgh : g.h = dH) (hgQ : g.Q ≤ nH) (hfit : 8 * g.rows ≤ L) (hdr : List (TItem × Dig))
    (habs : Block.absAt hdr g.ipos = some (coreOf (A.run G)).hRoot.toList) :
    RhXOk tag L h64 key domain hs hL g (A.runLog G).2 G hdr (coreOf (A.run G)).hOpen (coreOf (A.run G)).hRoot := by
  intro k hkQ hkl hpath hver hlen
  rw [rx_toOZ_getD] at hpath hver hlen ⊢
  set c := (coreOf (A.run G)).hOpen.columns.getD k ⟨0, [], zeroDig, []⟩ with hcdef
  have hpath' : c.path.length = dH := hpath.trans hgh
  have hver' : verifyPath (liftH G) tag (coreOf (A.run G)).hRoot c.j
      (saltLeaf (liftH G) tag (colDigest (liftH G) tag c.col) c.salt) c.path = true := hver
  have hlen' : c.col.length = g.rows := hlen
  have hf : 8 * c.col.length ≤ L := by rw [hlen']; exact hfit
  have hop := opensV_of_exec tag L h64 G dH (coreOf (A.run G)).hRoot c.j c.col hf c.salt c.path hpath' hver'
  have hmem : (c.j, (⟨⟨c.col, hf⟩, c.salt, c.path⟩ : MerkleOpening Dig Dig (ColV L)))
      ∈ colsV L nH (coreOf (A.run G)).hOpen.columns :=
    mem_colsV L nH (coreOf (A.run G)).hOpen.columns k (lt_of_lt_of_le hkQ hgQ) hkl hf
  have hext : (merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL))
      (coreOf (A.run G)).hRoot (A.runLog G).2) dH c.j (coreOf (A.run G)).hRoot = some ⟨c.col, hf⟩ :=
    jso_opened_eq_H tag L h64 key domain hs hL nA nH nM dA dH dM A ops coreOf G hX _ hmem hpath' hop
  show (colX tag L h64 key domain hs hL g.h g.ipos (A.runLog G).2 hdr c.j).map Subtype.val = some c.col
  rw [colX_root tag L h64 key domain hs hL g.h g.ipos (A.runLog G).2 hdr _ habs c.j, hgh, hext]
  rfl

/-- **`M`'S EXTRACTION OUTSIDE THE STAGE'S EVENT** (`rx_xmok` on one stage): `M`'s own check `MaskOk` on `tM` fixes the
sampled indices and checks each sampled column's path (depth `12`); outside `JsoEvX` (at least `mQ` checked `M`
columns), on a header absorbing the core's `M` root at `mpos`, the table extracted at every sampled index is the opened
column (`RhXMOk`). -/
theorem jso_xmok_of (hX : ¬ JsoEvX tag L h64 key domain hs hL nA nH nM dA dH 12 A ops coreOf G) (hnM : mQ ≤ nM)
    (S mpos : ℕ) (hdr : List (TItem × Dig)) (tM tA : Tr) (mo : Block.MaskOpening) (root : Dig)
    (hmo : (coreOf (A.run G)).maskOpen = mo) (hr : (coreOf (A.run G)).maskRoot = root) (fs : List MaskFunctional)
    (hok : MaskOk (liftH G) tag (rootFp 9) (rootFp 12) root S fs (toMO mo) tM tA)
    (habs : Block.absAt hdr mpos = some root.toList) (hfit : 8 * (2 * S + 4) ≤ L) :
    RhXMOk tag L h64 key domain hs hL S mpos (A.runLog G).2 G hdr tM mo := by
  intro j hj
  have hT4 := rx_mPre_tr (liftH G) tM S mo
  obtain ⟨-, -, -, idx', hidx', hlen, hcols⟩ := hok
  have hc := challengeIndices_sqDs (liftH G) mQ mDom (runOps (liftH G) tM (stpsOps (mPre S mo))) (by decide)
    (by decide)
  rw [show (mQ + 3) / 4 = 64 from rfl] at hc
  have e2 : some (idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64),
      runOps (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) (List.replicate 64 Op.squeeze))
      = some (idx', tA) := by
    rw [← hc, hT4]
    exact hidx'
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨hidx, -⟩ := e2
  have hil : (idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64)).length = mQ := by
    rw [idxOf_length, sqDs_length]
    rfl
  have hml : (toMO mo).columns.length = mo.columns.length := List.length_map _
  have hjl : (j : ℕ) < mo.columns.length := by
    rw [← hml, hlen, ← hidx, hil]
    exact j.isLt
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hcols j (by rw [hml]; exact hjl)
  rw [rx_toMO_getD] at h1 h2 h3 h4
  set c := mo.columns.getD j ⟨0, [], zeroDig, []⟩ with hcdef
  have h1' : c.j = idx'.getD j 0 := h1
  have h2' : c.col.length = 2 * S + 4 := h2
  have h3' : c.path.length = 12 := h3
  have h4' : verifyPath (liftH G) tag root c.j (saltLeaf (liftH G) tag (colDigest (liftH G) tag c.col) c.salt) c.path
      = true := h4
  have hf : 8 * c.col.length ≤ L := by rw [h2']; exact hfit
  have hop := opensV_of_exec tag L h64 G 12 root c.j c.col hf c.salt c.path h3' h4'
  have hmem : (c.j, (⟨⟨c.col, hf⟩, c.salt, c.path⟩ : MerkleOpening Dig Dig (ColV L)))
      ∈ colsV L nM (coreOf (A.run G)).maskOpen.columns := by
    rw [hmo]
    exact mem_colsV L nM mo.columns j (lt_of_lt_of_le j.isLt hnM) hjl hf
  have hop' : (merkleEncV tag L h64).Opens G 12 (coreOf (A.run G)).maskRoot c.j ⟨⟨c.col, hf⟩, c.salt, c.path⟩ := by
    rw [hr]
    exact hop
  have hext0 := jso_opened_eq_M tag L h64 key domain hs hL nA nH nM dA dH 12 A ops coreOf G hX _ hmem h3' hop'
  rw [hr] at hext0
  have hext : (merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL)) root (A.runLog G).2) 12
      c.j root = some ⟨c.col, hf⟩ := hext0
  have hjeq : c.j = (idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64)).getD j 0 := by
    rw [h1', ← hidx]
  show ((colX tag L h64 key domain hs hL 12 mpos (A.runLog G).2 hdr
    ((idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64)).getD j 0)).map
      Subtype.val).getD [] = c.col
  rw [← hjeq, colX_root tag L h64 key domain hs hL 12 mpos (A.runLog G).2 hdr root habs c.j, hext]
  rfl

/-- **`M`'S EXTRACTION OUTSIDE THE STAGE'S EVENT** at the core's own `M` opening and root (`jso_xmok_of`). -/
theorem jso_xmok (hX : ¬ JsoEvX tag L h64 key domain hs hL nA nH nM dA dH 12 A ops coreOf G) (hnM : mQ ≤ nM)
    (S mpos : ℕ) (hdr : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional)
    (hok : MaskOk (liftH G) tag (rootFp 9) (rootFp 12) (coreOf (A.run G)).maskRoot S fs
      (toMO (coreOf (A.run G)).maskOpen) tM tA)
    (habs : Block.absAt hdr mpos = some (coreOf (A.run G)).maskRoot.toList) (hfit : 8 * (2 * S + 4) ≤ L) :
    RhXMOk tag L h64 key domain hs hL S mpos (A.runLog G).2 G hdr tM (coreOf (A.run G)).maskOpen :=
  jso_xmok_of tag L h64 key domain hs hL nA nH nM dA dH A ops coreOf G hX hnM S mpos hdr tM tA _ _ rfl rfl fs hok habs
    hfit

end Gen

/-! ## 2. The input endpoint's extraction event, its bound, and the extraction outside it -/

section Ep

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}

/-- **The endpoint opening's own Merkle work**: `rxWork` on its columns (each of the first `256` that fit `L` and have
paths of at most `64` entries, checked at its own path's depth). -/
noncomputable def jsoVxE (eOf : α → Block.OpeningZk) (o : α) : OC (QB L) Dig Unit :=
  rxWork tag L h64 [(eOf o).columns]

theorem jsoVxE_bounded (eOf : α → Block.OpeningZk) (o : α) : (jsoVxE tag L h64 eOf o).Bounded (256 * 66) :=
  (rxWork_bounded tag L h64 [(eOf o).columns]).mono (by simp)

/-- A placeholder core reader (no block work in the endpoint's event). -/
def jsoCore0 (_ : α) (_ : ℕ) : List Op × Block.Core := ([], rxCore0)

/-- **THE INPUT ENDPOINT'S EXTRACTION EVENT** (L51's `EvXM` under the reader `rd`): an opened column verifies against
the endpoint root `epRoot`, all its queries were asked by the prover or by the endpoint opening's own Merkle work, and it
is not the column extracted from the prover's log cut at the first query reading (under `rd`) as `epRoot`. -/
def JsoEvXE (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (A : OC (QB L) Dig α)
    (G : QB L → Dig) : Prop :=
  EvXM tag L h64 key domain hs hL rd 0 0 0 0 0 0 0 jsoCore0 (jsoVxE tag L h64 eOf) (fun _ => [epRoot]) A G

/-- **THE ENDPOINT'S EXTRACTION FAILURE IS RARE**: at most `(q + 1)·(2^16 + 2^18)/2^126` for `q + 1 ≤ 2^102`
(`extract_fail_xm_u126`: one root, `256·66` Merkle queries). -/
theorem jso_xfailE_u126 (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (q : ℕ)
    (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (JsoEvXE tag L h64 key domain hs hL rd epRoot eOf A) ≤ u126 q (2 ^ 16 + 2 ^ 18) :=
  extract_fail_xm_u126 tag L h64 key domain hs hL rd 0 0 0 0 0 0 0 jsoCore0 (jsoVxE tag L h64 eOf) (256 * 66)
    (jsoVxE_bounded tag L h64 eOf) (fun _ => [epRoot]) 1 (fun _ => le_rfl) (by norm_num) (by norm_num) q hq A hA

/-- **THE ENDPOINT'S EXTRACTION OUTSIDE ITS EVENT** (`ab_xok_in` on one opening): at a geometry with at most `256`
queries, paths of at most `64` entries and rows fitting `L`, on a header whose message at `g.ipos` reads (under `rd`) as
`epRoot`, every sampled column of the endpoint opening that verifies against `epRoot` is the one `colXM` extracts
(`RhXOkM`). -/
theorem jso_xokE (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (A : OC (QB L) Dig α)
    (G : QB L → Dig) (hX : ¬ JsoEvXE tag L h64 key domain hs hL rd epRoot eOf A G) (g : RkGeo) (hgQ : g.Q ≤ 256)
    (hgh : g.h ≤ 64) (hfit : 8 * g.rows ≤ L) (hdr : List (TItem × Dig))
    (habs : (Block.absAt hdr g.ipos).bind rd = some epRoot) :
    RhXOkM tag L h64 key domain hs hL rd g (A.runLog G).2 G hdr (eOf (A.run G)) epRoot := by
  intro k hkQ hkl hpath hver hlen
  rw [rx_toOZ_getD] at hpath hver hlen ⊢
  set c := (eOf (A.run G)).columns.getD k ⟨0, [], zeroDig, []⟩ with hcdef
  have hpath' : c.path.length = g.h := hpath
  have hver' : verifyPath (liftH G) tag epRoot c.j (saltLeaf (liftH G) tag (colDigest (liftH G) tag c.col) c.salt)
      c.path = true := hver
  have hlen' : c.col.length = g.rows := hlen
  have hf : 8 * c.col.length ≤ L := by rw [hlen']; exact hfit
  have hop := opensV_of_exec tag L h64 G g.h epRoot c.j c.col hf c.salt c.path hpath' hver'
  have hmem : (c.j, (⟨⟨c.col, hf⟩, c.salt, c.path⟩ : MerkleOpening Dig Dig (ColV L)))
      ∈ rxCols L (eOf (A.run G)).columns :=
    mem_rxCols L (eOf (A.run G)).columns k (lt_of_lt_of_le hkQ hgQ) hkl hf (hpath'.trans_le hgh)
  have hq : ∀ v ∈ (merkleEncV tag L h64).openQs G c.j (⟨⟨c.col, hf⟩, c.salt, c.path⟩ : MerkleOpening Dig Dig (ColV L)),
      v ∈ OC.queries G (A.bind (runV tag L h64 0 0 0 0 0 0 0 jsoCore0 (jsoVxE tag L h64 eOf))) := by
    intro v hv
    rw [OC.queries_bind, List.mem_append]
    refine Or.inr ?_
    show v ∈ OC.queries G ((blocksV tag L h64 0 0 0 0 0 0 jsoCore0 (A.run G) 0).bind
      (fun _ => jsoVxE tag L h64 eOf (A.run G)))
    rw [OC.queries_bind, List.mem_append]
    exact Or.inr (rxWork_queries tag L h64 G [(eOf (A.run G)).columns] _ (List.mem_singleton_self _) _ hmem v hv)
  have hext : (merkleEncV tag L h64).extractCol (cutAt (absMOf L key domain hs hL rd) epRoot (A.runLog G).2) g.h c.j
      epRoot = some ⟨c.col, hf⟩ := by
    by_contra hne
    exact hX ⟨epRoot, List.mem_singleton_self _, g.h, c.j, ⟨⟨c.col, hf⟩, c.salt, c.path⟩, hop, hq, hne⟩
  show (colXM tag L h64 key domain hs hL rd g.h g.ipos (A.runLog G).2 hdr c.j).map Subtype.val = some c.col
  unfold colXM
  rw [habs]
  simp only
  rw [hext]
  rfl

end Ep

/-! ## 3. The stage event at J's stage geometry -/

section Geo

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}

/-- The stage's Merkle work at J's stage geometry as built: `256·16 + 256·16 + 256·14 = 11,776` queries. -/
theorem jso_work14_le (q : ℕ) : q + (256 * (14 + 2) + (256 * (14 + 2) + 256 * (12 + 2))) ≤ 2 ^ 22 * (q + 1) := by
  norm_num
  omega

/-- **The stage's extraction failure at J's stage geometry as built** (`A`, `H`: 256 columns of depth `ogStage.h = 14`;
`M`: 256 of depth 12): at most `(q + 1)·(2^16 + 2^18)/2^126` for `q + 1 ≤ 2^102`. -/
theorem jso_xfail14_u126 (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB L) Dig α) (ops : α → List Op)
    (coreOf : α → Block.Core) (hA : A.Bounded q) :
    prH (JsoEvX tag L h64 key domain hs hL 256 256 256 14 14 12 A ops coreOf) ≤ u126 q (2 ^ 16 + 2 ^ 18) :=
  (jso_xfail_bound tag L h64 key domain hs hL 256 256 256 14 14 12 q A ops coreOf hA).trans
    (xfail_le_u126_102 q _ 3 hq (jso_work14_le q) (by norm_num))

end Geo

/-! ## 4. At IN-C's replay twin, on the log of IN-C's stage prover -/

section Twin

variable {L : ℕ} {InSeg : Type}

/-- **The twin's core**: the decoded IN-C segment's (a zero core where the twin outputs none). -/
def jsoCoreI (cI : InSeg → Block.Core) (x : List Op × Option InSeg) : Block.Core := (x.2.map cI).getD rxCore0

/-- **The twin's endpoint opening**: the decoded IN-C segment's (an empty opening where the twin outputs none). -/
def jsoEpI (eI : InSeg → Block.OpeningZk) (x : List Op × Option InSeg) : Block.OpeningZk := (x.2.map eI).getD ⟨[], [], []⟩

theorem jsoCoreI_some (cI : InSeg → Block.Core) (x : List Op × Option InSeg) (seg : InSeg) (h : x.2 = some seg) :
    jsoCoreI cI x = cI seg := by
  rw [jsoCoreI, h]
  rfl

theorem jsoEpI_some (eI : InSeg → Block.OpeningZk) (x : List Op × Option InSeg) (seg : InSeg) (h : x.2 = some seg) :
    jsoEpI eI x = eI seg := by
  rw [jsoEpI, h]
  rfl

variable (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
  (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))

/-- **IN-C's stage event at the twin prover is rare**: `JsoEvX` at 256/256/256 columns, depths 14/14/12, at
`jcProver Adv (jsoRepI …)`, `≤ (q + 1)·(2^16 + 2^18)/2^126` with `q = qa + (1 + (|hdr| + (2 + inLen)))`. -/
theorem jso_xfailI_u126 (cI : InSeg → Block.Core) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (hq : qa + (1 + (hdr.length + (2 + inLen))) + 1 ≤ 2 ^ 102) :
    prH (JsoEvX tag L h64 key domain hs hL 256 256 256 14 14 12
        (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) Prod.fst (jsoCoreI cI))
      ≤ u126 (qa + (1 + (hdr.length + (2 + inLen)))) (2 ^ 16 + 2 ^ 18) :=
  jso_xfail14_u126 tag L h64 key domain hs hL _ hq _ Prod.fst (jsoCoreI cI)
    (jcProver_bounded hAdv (fun s => jso_repI_bounded domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 s))

/-- **IN-C's endpoint event at the twin prover is rare**: `JsoEvXE` at `jcProver Adv (jsoRepI …)`, the same bound. -/
theorem jso_xfailEI_u126 (rd : List UInt8 → Option Dig) (epRoot : Dig) (eI : InSeg → Block.OpeningZk) (qa : ℕ)
    (hAdv : Adv.Bounded qa) (hq : qa + (1 + (hdr.length + (2 + inLen))) + 1 ≤ 2 ^ 102) :
    prH (JsoEvXE tag L h64 key domain hs hL rd epRoot (jsoEpI eI)
        (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)))
      ≤ u126 (qa + (1 + (hdr.length + (2 + inLen)))) (2 ^ 16 + 2 ^ 18) :=
  jso_xfailE_u126 tag L h64 key domain hs hL rd epRoot (jsoEpI eI) _ hq _
    (jcProver_bounded hAdv (fun s => jso_repI_bounded domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 s))

variable (bdig0 : ℕ → Dig) (decF : ℕ → List UInt8 → Dig → Dig → Option ((Block.Core × Option (List UInt8)) × Dig))
  (blkOC : ℕ → Block.Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : ZK60.J.Blk.JOut)
  (G : QB L → Dig)

/-- **`A`'S EXTRACTION ON IN-C'S STAGE PROVER'S LOG**: outside the twin's stage event, when the twin outputs `some seg`,
`RhXOk` holds for `seg`'s `A` opening at the log of `jcProver Adv (jcRep … 0)`. -/
theorem jso_xokI_A (cI : InSeg → Block.Core)
    (hX : ¬ JsoEvX tag L h64 key domain hs hL 256 256 256 14 14 12
      (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) Prod.fst (jsoCoreI cI) G)
    (seg : InSeg) (hout : ((jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)).run G).2 = some seg)
    (g : RkGeo) (hgh : g.h = 14) (hgQ : g.Q ≤ 256) (hfit : 8 * g.rows ≤ L) (hd : List (TItem × Dig))
    (habs : Block.absAt hd g.ipos = some (cI seg).aRoot.toList) :
    RhXOk tag L h64 key domain hs hL g
      ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).runLog G).2 G hd
      (cI seg).aOpen (cI seg).aRoot := by
  have hc := jsoCoreI_some cI _ seg hout
  have h := jso_xok_A tag L h64 key domain hs hL 256 256 256 14 14
    (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) Prod.fst (jsoCoreI cI) G 12 hX g hgh hgQ
    hfit hd (by rw [hc]; exact habs)
  rw [hc, jso_pvI_log domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 Adv G] at h
  exact h

/-- **`H`'S EXTRACTION ON IN-C'S STAGE PROVER'S LOG** (`jso_xokI_A`'s twin). -/
theorem jso_xokI_H (cI : InSeg → Block.Core)
    (hX : ¬ JsoEvX tag L h64 key domain hs hL 256 256 256 14 14 12
      (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) Prod.fst (jsoCoreI cI) G)
    (seg : InSeg) (hout : ((jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)).run G).2 = some seg)
    (g : RkGeo) (hgh : g.h = 14) (hgQ : g.Q ≤ 256) (hfit : 8 * g.rows ≤ L) (hd : List (TItem × Dig))
    (habs : Block.absAt hd g.ipos = some (cI seg).hRoot.toList) :
    RhXOk tag L h64 key domain hs hL g
      ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).runLog G).2 G hd
      (cI seg).hOpen (cI seg).hRoot := by
  have hc := jsoCoreI_some cI _ seg hout
  have h := jso_xok_H tag L h64 key domain hs hL 256 256 256 14 14
    (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) Prod.fst (jsoCoreI cI) G 12 hX g hgh hgQ
    hfit hd (by rw [hc]; exact habs)
  rw [hc, jso_pvI_log domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 Adv G] at h
  exact h

/-- **`M`'S EXTRACTION ON IN-C'S STAGE PROVER'S LOG**: outside the twin's stage event, when the twin outputs `some seg`
and `seg`'s `M` check holds on `tM`, `RhXMOk` holds for `seg`'s `M` opening at the log of `jcProver Adv (jcRep … 0)`. -/
theorem jso_xmokI (cI : InSeg → Block.Core)
    (hX : ¬ JsoEvX tag L h64 key domain hs hL 256 256 256 14 14 12
      (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) Prod.fst (jsoCoreI cI) G)
    (seg : InSeg) (hout : ((jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)).run G).2 = some seg)
    (S mpos : ℕ) (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional)
    (hok : MaskOk (liftH G) tag (rootFp 9) (rootFp 12) (cI seg).maskRoot S fs (toMO (cI seg).maskOpen) tM tA)
    (habs : Block.absAt hd mpos = some (cI seg).maskRoot.toList) (hfit : 8 * (2 * S + 4) ≤ L) :
    RhXMOk tag L h64 key domain hs hL S mpos
      ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).runLog G).2 G hd
      tM (cI seg).maskOpen := by
  have hc := jsoCoreI_some cI _ seg hout
  have h := jso_xmok tag L h64 key domain hs hL 256 256 256 14 14
    (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) Prod.fst (jsoCoreI cI) G hX le_rfl S mpos
    hd tM tA fs (by rw [hc]; exact hok) (by rw [hc]; exact habs) hfit
  rw [hc, jso_pvI_log domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 Adv G] at h
  exact h

/-- **THE ENDPOINT'S EXTRACTION ON IN-C'S STAGE PROVER'S LOG**: outside the twin's endpoint event, when the twin outputs
`some seg`, `RhXOkM rd` holds for `seg`'s endpoint opening at `epRoot` at the log of `jcProver Adv (jcRep … 0)`. -/
theorem jso_xokEI (rd : List UInt8 → Option Dig) (epRoot : Dig) (eI : InSeg → Block.OpeningZk)
    (hX : ¬ JsoEvXE tag L h64 key domain hs hL rd epRoot (jsoEpI eI)
      (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) G)
    (seg : InSeg) (hout : ((jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)).run G).2 = some seg)
    (g : RkGeo) (hgQ : g.Q ≤ 256) (hgh : g.h ≤ 64) (hfit : 8 * g.rows ≤ L) (hd : List (TItem × Dig))
    (habs : (Block.absAt hd g.ipos).bind rd = some epRoot) :
    RhXOkM tag L h64 key domain hs hL rd g
      ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).runLog G).2 G hd
      (eI seg) epRoot := by
  have hc := jsoEpI_some eI _ seg hout
  have h := jso_xokE tag L h64 key domain hs hL rd epRoot (jsoEpI eI)
    (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) G hX g hgQ hgh hfit hd habs
  rw [hc, jso_pvI_log domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 Adv G] at h
  exact h

end Twin

/-! ## 5. Non-vacuity -/

section NonVac

/-- **The endpoint event's mismatch conjunct is inhabited**: from an empty prover log nothing is extracted under any
reader, so every column of every depth, position and root differs from the extracted one. -/
theorem jso_xe_mis_fix (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (rd : List UInt8 → Option Dig)
    (d j : ℕ) (r : Dig) (col : ColV L) :
    (merkleEncV tag L h64).extractCol (cutAt (absMOf L key domain hs hL rd) r []) d j r ≠ some col := by
  have h : cutAt (absMOf L key domain hs hL rd) r ([] : List (QB L × Dig)) = [] := by simp [cutAt]
  rw [h]
  exact jso_x_mis_fix tag L h64 d j r col

/-- The component's non-vacuity (gate convention): the endpoint event's mismatch conjunct holds at an empty log for
every reader and column (`jso_xe_mis_fix`), and the evaluated bound of both events at `q = 2^64` is below `1`
(`Ext.jso_term_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ × Dig
  premises x := ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ 64)
    (col : ColV 64), (merkleEncV MTag.legacy 64 le_rfl).extractCol
      (cutAt (absMOf 64 none domain hs hL abRdIn) x.2.2 []) x.1 x.2.1 x.2.2 ≠ some col
  honestAccepts _ := u126 (2 ^ 64) (2 ^ 16 + 2 ^ 18) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(11, 0, zeroDig), fun domain hs hL col =>
    jso_xe_mis_fix MTag.legacy 64 le_rfl none domain hs hL abRdIn 11 0 zeroDig col, jso_term_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
