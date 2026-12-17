/-
Profile J v2 (D109), D105's own-query route (3), step (c), item 2 piece 1 (`OpnXS`): **IN-C's extraction facts at the
salted leaf, outside per-opening salted extraction events, at S's IN-C stage prover read at the prover's own
statement** (the S twin of `StageOpen.XI`).

v1's `XI` derives the cover's extraction facts (`RhXOk` for `A`/`H`, `RhXMOk` for `M`, `RhXOkM` for the input endpoint)
outside the twin's two Merkle extraction events, through v1's two-query leaf (`merkleEncV`, `colX`). At S every IN-C
opening is checked at rule `lrV2` (single salted leaf query) and the stage's claim semantics read the tables through the
salted extractor `SWExt.cxS`. Here:

* §1, generic in the opening's row count, root and columns: the run verifier's salted Merkle work `wkS`, **`XOpS`** (an
  opening at the prover's root that opens under the salted encoding, whose queries the run asked, and that the checked
  salted extraction `SaltXJ.sOpenX` does not return from the log cut at the root's first absorption) and
  **`xOpS_u126`**: `Pr[XOpS] ≤ (q + 1)·2/2^126` (`SaltXJ.sOpenX_fail_run`, `FarTightJ.xfail_le_u126_2`);
* §2, the facts outside it: **`RhXOkS`** / **`xokS_AH`** (`A`, `H`: every sampled column that verifies under the v2
  leaf is the column `cxS` extracts at the header's root), **`RhXMOkS`** / **`xokS_M`** (`M`: from S's own `M` check
  `RtIncLJ.MaskOkL lrV2`, the table `colsG cxS` at every sampled index is the opened column), **`xokS_X`** (the input
  endpoint: `AliveSJ.RhXOkCS` under a header reader, the checked salted extractor);
* §3, S's IN-C stage prover with its decoded segment and statement in the output (`sInRepXS`): **`sInRepXS_log`** (the
  same log as `RepTwI.sInRepS`, always), **`bindX_log`** (read at the prover's own statement: the same log as
  `P.bind (atStmt (sInRepS Lq cfg))`, the prover of `BndTwS.bndInS`), **`sInRepXS_bounded`** (`qRIS cfg` queries), and
  **`sInRepXS_trace`**: on every accepted run of S at the statement (a `RunTrace` of S's entry, run record and stage
  steps), the output's segment is the trace's `T.inSeg`.

Constant: at S the four openings have four row counts (`A`, `H`, `M`, the endpoint), so IN-C has four salted extraction
terms where v1 had two (`FixNXS3` charges the two extra terms at `u126`'s `8` units per query).

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the event's evaluated bound at `q = 2^64`
is below `1`; failure fixture: the checked salted extraction returns nothing on the empty log (`SaltXJ.fx_sOpenX_none`),
so an opening that opens is in the event's last conjunct there; and `RhXOkS` holds at an opening with no columns.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EvXCSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWExt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarTightJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepTwIT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BndTwS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QCntS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ (sOpenX sOpenX_fail_run fxToyS fx_sOpenX_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ (RhXOkCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvXCSJ (rxColsS rxColsS_length rxColsS_path mem_rxColsS rxCheckS
  rxCheckS_bounded rxCheckS_queries)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS colsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (MaskOkL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ (xfail_le_u126_2)
open scoped ENNReal

/-! ## 1. One opening's salted extraction event and its bound -/

section Ev

variable (tag : MTag) (L rows : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * rows ≤ L) {α : Type}

/-- **The run verifier's salted Merkle work on an opening's columns** (the first `256` with `rows` values and paths of
at most `64` entries, each checked at its own depth). -/
noncomputable def wkS (cols : α → List Block.Column) (a : α) : OC (QB L) Dig Unit :=
  rxCheckS tag L rows h64 hr (rxColsS rows (cols a))

theorem wkS_bounded (cols : α → List Block.Column) (a : α) : (wkS tag L rows h64 hr cols a).Bounded (256 * 66) :=
  (rxCheckS_bounded tag L rows h64 hr _ (rxColsS_path rows _)).mono
    (Nat.mul_le_mul_right 66 (rxColsS_length rows _))

/-- **ONE OPENING'S SALTED EXTRACTION EVENT**: an opening at the root the prover's output names (`rt`), that opens
under the salted encoding of `rows`-word columns, all of whose queries the prover or the run verifier's salted work on
the output's columns (`cols`) asked, and that the checked salted extraction does not return from the prover's log cut at
the root's first absorption under `absOf`. -/
def XOpS (absOf : QB L → Option Dig) (rt : α → Option Dig) (cols : α → List Block.Column) (A : OC (QB L) Dig α)
    (G : QB L → Dig) : Prop :=
  ∃ r ∈ (rt (A.run G)).toList, ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColR rows)),
    (saltedMerkleEncB tag L rows h64 hr).Opens G h r j o
    ∧ (∀ v ∈ (saltedMerkleEncB tag L rows h64 hr).openQs G j o,
        v ∈ OC.queries G (A.bind (wkS tag L rows h64 hr cols)))
    ∧ sOpenX (saltedMerkleEncB tag L rows h64 hr) (cutAt absOf r (A.runLog G).2) h j r ≠ some o

/-- **THE EVENT IS RARE**: at most `(q + 1)·2/2^126` for a prover of `q` queries, `q + 1 ≤ 2^102`. -/
theorem xOpS_u126 (absOf : QB L → Option Dig) (rt : α → Option Dig) (cols : α → List Block.Column) (q : ℕ)
    (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (XOpS tag L rows h64 hr absOf rt cols A) ≤ u126 q 2 :=
  (sOpenX_fail_run (saltedMerkleEncB tag L rows h64 hr) absOf A (fun a => (rt a).toList) 1
    (fun a => by cases rt a <;> simp) (wkS tag L rows h64 hr cols) (q + 256 * 66)
    (OC.Bounded.bind hA (fun a => wkS_bounded tag L rows h64 hr cols a))).trans
    (xfail_le_u126_2 q _ 1 hq (by omega) (by norm_num))

/-- **A listed column's queries are the run's** (the salted work on the output's columns asks them). -/
theorem wkS_queries (cols : α → List Block.Column) (A : OC (QB L) Dig α) (G : QB L → Dig) (cs : List Block.Column)
    (hcols : cols (A.run G) = cs) (jo : ℕ × MerkleOpening Dig Dig (ColR rows)) (hjo : jo ∈ rxColsS rows cs) :
    ∀ v ∈ (saltedMerkleEncB tag L rows h64 hr).openQs G jo.1 jo.2, v ∈ OC.queries G (A.bind (wkS tag L rows h64 hr cols)) := by
  intro v hv
  rw [OC.queries_bind, List.mem_append]
  refine Or.inr ?_
  show v ∈ OC.queries G (rxCheckS tag L rows h64 hr (rxColsS rows (cols (A.run G))))
  rw [hcols]
  exact rxCheckS_queries tag L rows h64 hr G _ jo hjo v hv

end Ev

/-! ## 2. The extraction facts outside the event -/

section Facts

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}

/-- **S's `RhXOk`** (`A`, `H`): every sampled column of `zo` that verifies against `root` under the v2 leaf at depth
`g.h`, with `g.rows` values, is the column the salted extractor `cxS` reads at the root the header absorbs at `g.ipos`
(the cut and root bytes `SWExt.stgCsvG` reads through the stage view). -/
def RhXOkS (g : RkGeo) (P : List (QB L × Dig)) (G : QB L → Dig) (hdr : List (TItem × Dig)) (zo : Block.OpeningZk)
    (root : Dig) : Prop :=
  ∀ (k : ℕ), k < g.Q → k < zo.columns.length →
    ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.2.length = g.h →
    verifyPath (liftH G) tag root ((toOZ zo).columns.getD k (0, [], zeroDig, [])).1
      (colLeafR lrV2 (liftH G) tag ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1
        ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.1) ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.2.2
      = true →
    ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1.length = g.rows →
    cxS tag L h64 g.h g.rows (Block.cutO (Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr g.ipos) P)
        (Block.absAt hdr g.ipos) ((toOZ zo).columns.getD k (0, [], zeroDig, [])).1
      = ((toOZ zo).columns.getD k (0, [], zeroDig, [])).2.1

/-- `cxS` at a header absorbing `root`, from the checked salted extraction at `root`. -/
theorem cxS_of_ext (d rows : ℕ) (hr : 32 + 8 * rows ≤ L) (P : List (QB L × Dig)) (hdr : List (TItem × Dig)) (i : ℕ)
    (root : Dig) (habs : Block.absAt hdr i = some root.toList) (j : ℕ) (o : MerkleOpening Dig Dig (ColR rows))
    (hext : sOpenX (saltedMerkleEncB tag L rows h64 hr) (cutAt (absD (chainEncB key domain hs L hL)) root P) d j root
      = some o) :
    cxS tag L h64 d rows (Block.cutO (Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr i) P)
      (Block.absAt hdr i) j = o.col.1 := by
  rw [habs]
  unfold cxS
  simp only [hr, ↓reduceDIte, Option.bind_some, digOf?_toList]
  show ((sOpenX (saltedMerkleEncB tag L rows h64 hr) (cutAt (Block.absOfC (chainEncB key domain hs L hL)) root.toList P)
    d j root).map (fun o => o.col.1)).getD [] = o.col.1
  rw [← cutAt_absD, hext]
  rfl

/-- **`A`'S / `H`'S EXTRACTION OUTSIDE THE EVENT**: at a geometry with `g.rows = rows`, at most `256` queries and paths
of at most `64` entries, when the prover's output names `root` and the opening's columns, on a header absorbing `root` at
`g.ipos`: `RhXOkS`. -/
theorem xokS_AH (rows : ℕ) (hr : 32 + 8 * rows ≤ L) (rt : α → Option Dig) (cols : α → List Block.Column)
    (A : OC (QB L) Dig α) (G : QB L → Dig) (g : RkGeo) (hgr : g.rows = rows) (root : Dig) (zo : Block.OpeningZk)
    (hX : ¬ XOpS tag L rows h64 hr (absD (chainEncB key domain hs L hL)) rt cols A G)
    (hrt : rt (A.run G) = some root) (hcols : cols (A.run G) = zo.columns) (hgQ : g.Q ≤ 256) (hgh : g.h ≤ 64)
    (hdr : List (TItem × Dig)) (habs : Block.absAt hdr g.ipos = some root.toList) :
    RhXOkS tag L h64 key domain hs hL g (A.runLog G).2 G hdr zo root := by
  subst hgr
  intro k hkQ hkl hpath hver hlen
  rw [rx_toOZ_getD] at hpath hver hlen ⊢
  set c := zo.columns.getD k ⟨0, [], zeroDig, []⟩ with hcdef
  have hpath' : c.path.length = g.h := hpath
  have hver' : verifyPath (liftH G) tag root c.j (colLeafR lrV2 (liftH G) tag c.col c.salt) c.path = true := hver
  have hlen' : c.col.length = g.rows := hlen
  have hop : (saltedMerkleEncB tag L g.rows h64 hr).Opens G g.h root c.j ⟨⟨c.col, hlen'⟩, c.salt, c.path⟩ := by
    rw [opensSaltedB_iff]
    show (decide (c.path.length = g.h) && decide (c.col.length = g.rows)
      && verifyPath (liftH G) tag root c.j (colLeafR lrV2 (liftH G) tag c.col c.salt) c.path) = true
    rw [hver', decide_eq_true hpath', decide_eq_true hlen']
    rfl
  have hmem := mem_rxColsS g.rows zo.columns k (lt_of_lt_of_le hkQ hgQ) hkl hlen' (hpath'.trans_le hgh)
  have hq := wkS_queries tag L g.rows h64 hr cols A G zo.columns hcols _ hmem
  have hext : sOpenX (saltedMerkleEncB tag L g.rows h64 hr) (cutAt (absD (chainEncB key domain hs L hL)) root
      (A.runLog G).2) g.h c.j root = some ⟨⟨c.col, hlen'⟩, c.salt, c.path⟩ := by
    by_contra hne
    exact hX ⟨root, by rw [hrt]; exact List.mem_singleton_self _, g.h, c.j, _, hop, hq, hne⟩
  exact cxS_of_ext tag L h64 key domain hs hL g.h g.rows hr (A.runLog G).2 hdr g.ipos root habs c.j _ hext

/-- **S's `RhXMOk`** (`M`): at every index `M`'s check samples on `tM`, the table `colsG cxS` reads at the root the
header absorbs at `mpos` is the opened column (`SWExt.stgMsvG`'s table). -/
def RhXMOkS (S mpos : ℕ) (P : List (QB L × Dig)) (G : QB L → Dig) (hdr : List (TItem × Dig)) (tM : Tr)
    (mo : Block.MaskOpening) : Prop :=
  ∀ (j : Fin mQ)
    (hj : (idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64)).getD j 0 < 2 ^ 12),
    colsG (cxS tag L h64) S (Block.cutO (Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr mpos) P)
        (Block.absAt hdr mpos)
        ⟨(idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64)).getD j 0, hj⟩
      = (mo.columns.getD j ⟨0, [], zeroDig, []⟩).col

/-- **`M`'S EXTRACTION OUTSIDE THE EVENT**: S's own `M` check `MaskOkL lrV2` on `tM` fixes the sampled indices and checks
each sampled column's path (depth `12`) under the v2 leaf; outside the event of `2·S + 4`-word columns, when the prover's
output names `root` and `M`'s columns, on a header absorbing `root` at `mpos`: `RhXMOkS`. -/
theorem xokS_M (S : ℕ) (hrM : 32 + 8 * (2 * S + 4) ≤ L) (rt : α → Option Dig) (cols : α → List Block.Column)
    (A : OC (QB L) Dig α) (G : QB L → Dig) (root : Dig) (mo : Block.MaskOpening)
    (hX : ¬ XOpS tag L (2 * S + 4) h64 hrM (absD (chainEncB key domain hs L hL)) rt cols A G)
    (hrt : rt (A.run G) = some root) (hcols : cols (A.run G) = mo.columns) (mpos : ℕ) (hdr : List (TItem × Dig))
    (tM tA : Tr) (fs : List MaskFunctional)
    (hok : MaskOkL lrV2 (liftH G) tag (rootFp 9) (rootFp 12) root S fs (toMO mo) tM tA)
    (habs : Block.absAt hdr mpos = some root.toList) :
    RhXMOkS tag L h64 key domain hs hL S mpos (A.runLog G).2 G hdr tM mo := by
  intro j hj
  have hT4 := rx_mPre_tr (liftH G) tM S mo
  obtain ⟨-, -, -, idx', hidx', hlen, hcolsK⟩ := hok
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
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hcolsK j (by rw [hml]; exact hjl)
  rw [rx_toMO_getD] at h1 h2 h3 h4
  set c := mo.columns.getD j ⟨0, [], zeroDig, []⟩ with hcdef
  have h1' : c.j = idx'.getD j 0 := h1
  have h2' : c.col.length = 2 * S + 4 := h2
  have h3' : c.path.length = 12 := h3
  have h4' : verifyPath (liftH G) tag root c.j (colLeafR lrV2 (liftH G) tag c.col c.salt) c.path = true := h4
  have hop : (saltedMerkleEncB tag L (2 * S + 4) h64 hrM).Opens G 12 root c.j ⟨⟨c.col, h2'⟩, c.salt, c.path⟩ := by
    rw [opensSaltedB_iff]
    show (decide (c.path.length = 12) && decide (c.col.length = 2 * S + 4)
      && verifyPath (liftH G) tag root c.j (colLeafR lrV2 (liftH G) tag c.col c.salt) c.path) = true
    rw [h4', decide_eq_true h3', decide_eq_true h2']
    rfl
  have hj256 : (j : ℕ) < 256 := j.isLt
  have hmem := mem_rxColsS (2 * S + 4) mo.columns j hj256 hjl h2' (by rw [h3']; norm_num)
  have hq := wkS_queries tag L (2 * S + 4) h64 hrM cols A G mo.columns hcols _ hmem
  have hext : sOpenX (saltedMerkleEncB tag L (2 * S + 4) h64 hrM) (cutAt (absD (chainEncB key domain hs L hL)) root
      (A.runLog G).2) 12 c.j root = some ⟨⟨c.col, h2'⟩, c.salt, c.path⟩ := by
    by_contra hne
    exact hX ⟨root, by rw [hrt]; exact List.mem_singleton_self _, 12, c.j, _, hop, hq, hne⟩
  have hjeq : c.j = (idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64)).getD j 0 := by
    rw [h1', ← hidx]
  show cxS tag L h64 12 (2 * S + 4) (Block.cutO (Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr mpos)
      (A.runLog G).2) (Block.absAt hdr mpos)
      ((idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64)).getD j 0) = c.col
  rw [← hjeq]
  exact cxS_of_ext tag L h64 key domain hs hL 12 (2 * S + 4) hrM (A.runLog G).2 hdr mpos root habs c.j _ hext

/-- **THE INPUT ENDPOINT'S EXTRACTION OUTSIDE THE EVENT** (`EvXCSJ.jfx_xokCS` with the root named by the prover's
output): at a geometry with `g.rows = rows`, at most `256` queries and paths of at most `64` entries, on a header whose
message at `g.ipos` reads (under `rd`) as the endpoint root: `RhXOkCS`. -/
theorem xokS_X (rows : ℕ) (hr : 32 + 8 * rows ≤ L) (rd : List UInt8 → Option Dig) (rt : α → Option Dig)
    (cols : α → List Block.Column) (A : OC (QB L) Dig α) (G : QB L → Dig) (g : RkGeo) (hgr : g.rows = rows)
    (epRoot : Dig) (zo : Block.OpeningZk)
    (hX : ¬ XOpS tag L rows h64 hr (absMOf L key domain hs hL rd) rt cols A G)
    (hrt : rt (A.run G) = some epRoot) (hcols : cols (A.run G) = zo.columns) (hgQ : g.Q ≤ 256) (hgh : g.h ≤ 64)
    (hdr : List (TItem × Dig)) (habs : (Block.absAt hdr g.ipos).bind rd = some epRoot) :
    RhXOkCS tag L h64 key domain hs hL rd g (hgr ▸ hr) (A.runLog G).2 G hdr zo epRoot := by
  subst hgr
  intro hcan k hkQ hkl hpath hver hlen
  rw [rx_toOZ_getD] at hpath hver hlen ⊢
  have hmemc : zo.columns.getD k ⟨0, [], zeroDig, []⟩ ∈ zo.columns := mem_of_getD_lt _ _ hkl _
  set c := zo.columns.getD k ⟨0, [], zeroDig, []⟩ with hcdef
  have hpath' : c.path.length = g.h := hpath
  have hver' : verifyPath (liftH G) tag epRoot c.j (colLeafR lrV2 (liftH G) tag c.col c.salt) c.path = true := hver
  have hlen' : c.col.length = g.rows := hlen
  have hop : (saltedMerkleEncB tag L g.rows h64 hr).Opens G g.h epRoot c.j ⟨⟨c.col, hlen'⟩, c.salt, c.path⟩ := by
    rw [opensSaltedB_iff]
    show (decide (c.path.length = g.h) && decide (c.col.length = g.rows)
      && verifyPath (liftH G) tag epRoot c.j (colLeafR lrV2 (liftH G) tag c.col c.salt) c.path) = true
    rw [hver', decide_eq_true hpath', decide_eq_true hlen']
    rfl
  have hmem := mem_rxColsS g.rows zo.columns k (lt_of_lt_of_le hkQ hgQ) hkl hlen' (hpath'.trans_le hgh)
  have hq := wkS_queries tag L g.rows h64 hr cols A G zo.columns hcols _ hmem
  have hext : sOpenX (saltedMerkleEncB tag L g.rows h64 hr) (cutAt (absMOf L key domain hs hL rd) epRoot
      (A.runLog G).2) g.h c.j epRoot = some ⟨⟨c.col, hlen'⟩, c.salt, c.path⟩ := by
    by_contra hne
    exact hX ⟨epRoot, by rw [hrt]; exact List.mem_singleton_self _, g.h, c.j, _, hop, hq, hne⟩
  have hcc : ∀ a ∈ c.col, a.Canon := hcan.2.2 c hmemc
  have he := epxAtS_of_ext tag L h64 key domain hs hL rd g.h g.rows hr epRoot (A.runLog G).2 c.j _ hext hcc
  have hH := epxHnS_at_root tag L h64 key domain hs hL rd g.h g.ipos g.rows hr (A.runLog G).2 hdr epRoot habs c.j
  show (epxHnS tag L h64 key domain hs hL rd g.h g.ipos g.rows hr (A.runLog G).2 hdr c.j).map (fun o => o.col.1)
    = some c.col
  rw [hH, he]
  rfl

end Facts

/-! ## 3. S's IN-C stage prover with its segment and statement -/

section Gen

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (twRun_ret twRunLog_ret)

variable {L : ℕ} {Bytes InSeg : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op)
  (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))

/-- **Two `inPreD` runs whose continuations return without asking have the same log** (any defaults, any values). -/
theorem inPreD_log_ret {β β' : Type} (segs : List Bytes) (d1 : β) (d2 : β')
    (f1 : Tr → InSeg × Dig × Dig → Tr × List Op → β) (f2 : Tr → InSeg × Dig × Dig → Tr × List Op → β')
    (G : QB L → Dig) :
    ((inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs d1 (fun t0 d x => .ret (f1 t0 d x))).runLog G).2
      = ((inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs d2
          (fun t0 d x => .ret (f2 t0 d x))).runLog G).2 := by
  unfold inPreD
  rw [OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
  congr 2
  rcases segs[0]? with _ | raw0
  · rfl
  · simp only
    rw [OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
    congr 2
    rcases ((decInC raw0 _ _).run G) with _ | d
    · rfl
    · simp only
      rw [OC.runLog_bind, OC.runLog_bind]
      rfl

/-- **An `inPreD` run whose segment 0 decodes to `d` returns its continuation's value at `d`.** -/
theorem inPreD_run_dec {β : Type} (segs : List Bytes) (dflt : β) (F : Tr → InSeg × Dig × Dig → Tr × List Op → β)
    (G : QB L → Dig) (raw0 : Bytes) (h0 : segs[0]? = some raw0) (d : InSeg × Dig × Dig)
    (hd : (decInC raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      ((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G)).run G = some d) :
    ∃ t0 x, (inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt (fun t0 d x => .ret (F t0 d x))).run G
      = F t0 d x := by
  have hnew : (jcNewOC (L := L) domain key).run G = Tr.newKeyed (liftH G) domain key := jcNewOC_run domain key G
  have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH G) domain key) hdr).run G
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr := jOpsOC_run G _ hdr
  unfold inPreD
  rw [OC.run_bind, hnew, OC.run_bind, hops0]
  simp only [h0, OC.run_bind, twRun_ret, hd]
  exact ⟨_, _, rfl⟩

end Gen

section AtS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (sInRepS stgInS okS_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS decOS_bounded icsDS iRL_state iRL_pos
  iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (atStmt qRIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (inPreD_bounded)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt stagePub_inC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's IN-C stage prover with its decoded segment and statement**: `RepTwI.sInRepS`'s computation, with the decoded
IN-C segment (none where segment 0 is missing or refused) and the statement added to the output. -/
noncomputable def sInRepXS (s : ClsStmt Hdr) (segs : List (List UInt8)) :
    OC (QB Lq) Dig (List Op × Option (JInSeg (viDS cfg) (pDS cfg)) × ClsStmt Hdr) :=
  inPreD cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) segs ([], none, s)
    (fun _ d x => .ret (x.2 ++ stgInS cfg s, some d.1, s))

/-- **The same log as S's IN-C stage prover**, at every statement, segment list and oracle. -/
theorem sInRepXS_log (s : ClsStmt Hdr) (segs : List (List UInt8)) (G : QB Lq → Dig) :
    ((sInRepXS Lq cfg s segs).runLog G).2 = ((sInRepS Lq cfg s segs).runLog G).2 :=
  inPreD_log_ret cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) segs ([], none, s) []
    (fun _ d x => (x.2 ++ stgInS cfg s, some d.1, s)) (fun _ _ x => x.2 ++ stgInS cfg s) G

/-- **Read at the prover's own statement: the same log as `P.bind (atStmt (sInRepS Lq cfg))`** (`BndTwS.bndInS`'s
stage prover). -/
theorem bindX_log (P : OC (QB Lq) Dig (ClsStmt Hdr × List (List UInt8))) (G : QB Lq → Dig) :
    ((P.bind (atStmt (sInRepXS Lq cfg))).runLog G).2 = ((P.bind (atStmt (sInRepS Lq cfg))).runLog G).2 := by
  rw [OC.runLog_bind, OC.runLog_bind]
  congr 1
  exact sInRepXS_log Lq cfg (P.run G).1 (P.run G).2 G

/-- **It asks at most `qRIS cfg` queries.** -/
theorem sInRepXS_bounded (s : ClsStmt Hdr) (segs : List (List UInt8)) : (sInRepXS Lq cfg s segs).Bounded (qRIS cfg) := by
  have h := inPreD_bounded cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
    (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) segs ([], none, s)
    (fun _ d x => .ret (x.2 ++ stgInS cfg s, some d.1, s)) 2 (14080 + 0) 0 (fun t => posOC_bounded t)
    (fun r b p => decOS_bounded Lq cfg s r b p) (fun _ _ _ => trivial)
  rw [jHdr_length] at h
  exact h

/-- **ON EVERY ACCEPTED RUN OF S AT THE STATEMENT, THE OUTPUT'S SEGMENT IS THE TRACE'S** (a `RunTrace` of S's entry,
run record and stage steps, as in `RepTwIT.sInRepTS_agree_trace`). -/
theorem sInRepXS_trace (hL20 : 2 ^ 20 ≤ Lq) (s : ClsStmt Hdr) (base : Entry (Layout PB))
    {B : BlockSteps (SigJ PB (viDS cfg) (pDS cfg))}
    {BT : ZK60.B6b.BlockTowerIface (SigJ PB (viDS cfg) (pDS cfg)).TS (SigJ PB (viDS cfg) (pDS cfg)).CS
      (SigJ PB (viDS cfg) (pDS cfg)).Dig (SigJ PB (viDS cfg) (pDS cfg)).SrcClaims
      (SigJ PB (viDS cfg) (pDS cfg)).TowerProof}
    {JTw : ZK60.B6b.TowerIface (SigJ PB (viDS cfg) (pDS cfg)).TS (SigJ PB (viDS cfg) (pDS cfg)).CS
      (SigJ PB (viDS cfg) (pDS cfg)).Dig (SigJ PB (viDS cfg) (pDS cfg)).WideClaims
      (SigJ PB (viDS cfg) (pDS cfg)).JointProof}
    {l : ℕ} {segs : List (List UInt8)} (G : QB Lq → Dig)
    (T : ZK60.J.RunTrace (iEH (Vi := viDS cfg) (p := pDS cfg) (entryAt base cfg.domain cfg.key cfg.hw s) G)
      (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) B (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G) BT JTw l
      segs) :
    ((sInRepXS Lq cfg s segs).run G).2 = (some T.inSeg, s) := by
  have ht0 : T.tr0 = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw s) :=
    jHdr_start cfg.domain cfg.key cfg.hw s (liftH G) T.tr0 T.htr0
  have hdec := T.hdecIn
  rw [iRL_decodeIn (lrV2OC (L := Lq))] at hdec
  have hd : (decOS Lq cfg s T.raw0 (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw s)).state
      ((posOC (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw s))).run G)).run G
      = some (T.inSeg, T.root, T.end0) := by
    rw [← ht0]
    rw [iRL_state, iRL_pos] at hdec
    exact hdec
  obtain ⟨t0, x, hx⟩ := inPreD_run_dec cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
    (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) segs ([], none, s)
    (fun _ d x => (x.2 ++ stgInS cfg s, some d.1, s)) G T.raw0 T.hraw0 (T.inSeg, T.root, T.end0) hd
  unfold sInRepXS
  rw [hx]

end AtS

/-! ## Non-vacuity -/

/-- `RhXOkS` holds at an opening with no columns (every tag, geometry, log, oracle, header and root). -/
theorem fx_rhXOkS_nil (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (g : RkGeo)
    (P : List (QB L × Dig)) (G : QB L → Dig) (hdr : List (TItem × Dig)) (root : Dig) :
    RhXOkS tag L h64 key domain hs hL g P G hdr ⟨[], [], []⟩ root := by
  intro k _ hkl
  exact absurd hkl (Nat.not_lt_zero k)

/-- The event's evaluated bound at `q = 2^64` is below `1`; failure fixture: at the empty log the checked salted
extraction of the toy encoding returns nothing (`SaltXJ.fx_sOpenX_none`), so an opening that opens there is in the
event's last conjunct; and `RhXOkS` holds at an opening with no columns. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q + 1 ≤ 2 ^ 102
  honestAccepts q := u126 q 2 < 1
    ∧ sOpenX fxToyS ([] : List ((ℕ × ℕ × ℕ) × ℕ)) 1 0 9 = none
    ∧ ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ 64)
      (g : RkGeo) (G : QB 64 → Dig) (root : Dig),
      RhXOkS MTag.legacy 64 le_rfl none domain hs hL g [] G [] ⟨[], [], []⟩ root

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 64 : ℕ), show (2 ^ 64 : ℕ) + 1 ≤ 2 ^ 102 by norm_num,
    ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one _ (by norm_num), fx_sOpenX_none,
    fun domain hs hL g G root => fx_rhXOkS_nil MTag.legacy 64 le_rfl none domain hs hL g [] G [] root⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS
