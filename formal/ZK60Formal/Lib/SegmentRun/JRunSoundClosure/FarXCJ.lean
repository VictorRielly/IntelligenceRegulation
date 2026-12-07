/-
Profile J (`w16b6j-dev-v1`), the extraction term's far case, piece (c): **the input endpoint's extraction event for BOTH
extractions at IN-C's replay twin** (`StageOpen.XI.JsoEvXE` with W16R2's `EvXC` in place of L51's `EvXM`).

The far case reads the endpoint's matrix with the CHECKED extractor (`epxOps`, `exXx`, `exUx`), so the column test
needs the sampled columns to be the checked extractor's (`RhXOkC`), not only the unchecked one's (`RhXOkM`).

* **`JfxEvXC`**: `EvXC` under the reader `rd`, the one root `epRoot`, no block work and the endpoint opening's own
  Merkle work (`XI.jsoVxE`), the same parameters as `XI.JsoEvXE`; `jfx_evXC_of_xe`: it contains `JsoEvXE`;
* **`jfx_xfail_u126`**: `Pr[JfxEvXC] ≤ (q + 1)·(2^16 + 2^18)/2^126` for `q + 1 ≤ 2^102` (`extract_fail_xc_u126`);
* **`jfx_xokC`**: outside it, `RhXOkC rd` holds for the endpoint opening, for a header whose message at `g.ipos` reads
  (under `rd`) as `epRoot`; **`jfx_xokM`**: and `RhXOkM rd` (`XI.jso_xokE`, through `jfx_evXC_of_xe`);
* at the twin (`RepI.jsoRepI`): **`jfx_xfailI_u126`** (budget `qa + (1 + (|hdr| + (2 + inLen)))`), **`jfx_xokCI`**,
  **`jfx_xokMI`**: both extraction facts for the twin's segment's endpoint opening at the log of IN-C's stage prover
  `jcProver Adv (jcRep … 0)` (`RepI.jso_pvI_log`).

No new premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the event's checked-mismatch disjunct is inhabited (at the
empty log the checked extraction returns nothing, `jfx_mis_fix`), and the evaluated bound at `q = 2^64` is below `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
import ZK60Formal.RunEpXOpW
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarXCJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Ext
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open scoped ENNReal

/-! ## 1. The event, its bound, and both extractions outside it -/

section Ep

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}

/-- **THE INPUT ENDPOINT'S EXTRACTION EVENT FOR BOTH EXTRACTIONS** (`EvXC`, the parameters of `XI.JsoEvXE`). -/
def JfxEvXC (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (A : OC (QB L) Dig α)
    (G : QB L → Dig) : Prop :=
  EvXC tag L h64 key domain hs hL rd 0 0 0 0 0 0 0 jsoCore0 (jsoVxE tag L h64 eOf) (fun _ => [epRoot]) A G

/-- **It contains `XI.JsoEvXE`.** -/
theorem jfx_evXC_of_xe (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk)
    (A : OC (QB L) Dig α) (G : QB L → Dig) (h : JsoEvXE tag L h64 key domain hs hL rd epRoot eOf A G) :
    JfxEvXC tag L h64 key domain hs hL rd epRoot eOf A G :=
  evXC_of_xm tag L h64 key domain hs hL rd 0 0 0 0 0 0 0 jsoCore0 (jsoVxE tag L h64 eOf) (fun _ => [epRoot]) A G h

/-- **THE EVENT IS RARE**: at most `(q + 1)·(2^16 + 2^18)/2^126` for `q + 1 ≤ 2^102`. -/
theorem jfx_xfail_u126 (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (q : ℕ)
    (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (JfxEvXC tag L h64 key domain hs hL rd epRoot eOf A) ≤ u126 q (2 ^ 16 + 2 ^ 18) :=
  extract_fail_xc_u126 tag L h64 key domain hs hL rd 0 0 0 0 0 0 0 jsoCore0 (jsoVxE tag L h64 eOf) (256 * 66)
    (jsoVxE_bounded tag L h64 eOf) (fun _ => [epRoot]) 1 (fun _ => le_rfl) (by norm_num) (by norm_num) q hq A hA

/-- **THE CHECKED EXTRACTION OUTSIDE THE EVENT**: at a geometry with at most `256` queries, paths of at most `64`
entries and rows fitting `L`, on a header whose message at `g.ipos` reads (under `rd`) as `epRoot`, every sampled
column of the endpoint opening that verifies against `epRoot` is the column the checked extractor returns
(`RhXOkC`). -/
theorem jfx_xokC (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (A : OC (QB L) Dig α)
    (G : QB L → Dig) (hX : ¬ JfxEvXC tag L h64 key domain hs hL rd epRoot eOf A G) (g : RkGeo) (hgQ : g.Q ≤ 256)
    (hgh : g.h ≤ 64) (hfit : 8 * g.rows ≤ L) (hdr : List (TItem × Dig))
    (habs : (Block.absAt hdr g.ipos).bind rd = some epRoot) :
    RhXOkC tag L h64 key domain hs hL rd g (A.runLog G).2 G hdr (eOf (A.run G)) epRoot := by
  intro hcan k hkQ hkl hpath hver hlen
  rw [rx_toOZ_getD] at hpath hver hlen ⊢
  have hmemc : (eOf (A.run G)).columns.getD k ⟨0, [], zeroDig, []⟩ ∈ (eOf (A.run G)).columns :=
    mem_of_getD_lt _ _ hkl _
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
  have hext : (merkleEncV tag L h64).ebOpenX (cutAt (absMOf L key domain hs hL rd) epRoot (A.runLog G).2) g.h c.j
      epRoot = some ⟨⟨c.col, hf⟩, c.salt, c.path⟩ := by
    by_contra hne
    exact hX ⟨epRoot, List.mem_singleton_self _, g.h, c.j, ⟨⟨c.col, hf⟩, c.salt, c.path⟩, hop, hq, Or.inr hne⟩
  have hcc : ∀ a ∈ c.col, a.Canon := hcan.2.2 c hmemc
  have he := epxAt_of_ext tag L h64 key domain hs hL rd g.h g.rows epRoot (A.runLog G).2 c.j _ hext ⟨hlen', hcc⟩
  have hH := epxHn_at_root tag L h64 key domain hs hL rd g.h g.ipos g.rows (A.runLog G).2 hdr epRoot habs c.j
  show (epxHn tag L h64 key domain hs hL rd g.h g.ipos g.rows (A.runLog G).2 hdr c.j).map (fun o => o.col.1)
    = some c.col
  rw [hH, he]
  rfl

/-- **THE UNCHECKED EXTRACTION OUTSIDE THE EVENT** (`XI.jso_xokE` through `jfx_evXC_of_xe`). -/
theorem jfx_xokM (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (A : OC (QB L) Dig α)
    (G : QB L → Dig) (hX : ¬ JfxEvXC tag L h64 key domain hs hL rd epRoot eOf A G) (g : RkGeo) (hgQ : g.Q ≤ 256)
    (hgh : g.h ≤ 64) (hfit : 8 * g.rows ≤ L) (hdr : List (TItem × Dig))
    (habs : (Block.absAt hdr g.ipos).bind rd = some epRoot) :
    RhXOkM tag L h64 key domain hs hL rd g (A.runLog G).2 G hdr (eOf (A.run G)) epRoot :=
  jso_xokE tag L h64 key domain hs hL rd epRoot eOf A G
    (fun h => hX (jfx_evXC_of_xe tag L h64 key domain hs hL rd epRoot eOf A G h)) g hgQ hgh hfit hdr habs

end Ep

/-! ## 2. At IN-C's replay twin, on the log of IN-C's stage prover -/

section Twin

variable {L : ℕ} {InSeg : Type}
variable (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
  (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))

/-- **THE EVENT AT THE TWIN PROVER IS RARE**: the same bound at budget `qa + (1 + (|hdr| + (2 + inLen)))`. -/
theorem jfx_xfailI_u126 (rd : List UInt8 → Option Dig) (epRoot : Dig) (eI : InSeg → Block.OpeningZk) (qa : ℕ)
    (hAdv : Adv.Bounded qa) (q : ℕ) (hq0 : qa + (1 + (hdr.length + (2 + inLen))) ≤ q) (hq : q + 1 ≤ 2 ^ 102) :
    prH (JfxEvXC tag L h64 key domain hs hL rd epRoot (jsoEpI eI)
        (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)))
      ≤ u126 q (2 ^ 16 + 2 ^ 18) :=
  jfx_xfail_u126 tag L h64 key domain hs hL rd epRoot (jsoEpI eI) q hq _
    (ZK60.OC.Bounded.mono (jcProver_bounded hAdv
      (fun s => jso_repI_bounded domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 s)) hq0)

variable (bdig0 : ℕ → Dig) (decF : ℕ → List UInt8 → Dig → Dig → Option ((Block.Core × Option (List UInt8)) × Dig))
  (blkOC : ℕ → Block.Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : ZK60.J.Blk.JOut)
  (G : QB L → Dig)

/-- **THE CHECKED EXTRACTION ON IN-C'S STAGE PROVER'S LOG**: outside the twin's event, when the twin outputs
`some seg`, `RhXOkC rd` holds for `seg`'s endpoint opening at `epRoot` at the log of `jcProver Adv (jcRep … 0)`. -/
theorem jfx_xokCI (rd : List UInt8 → Option Dig) (epRoot : Dig) (eI : InSeg → Block.OpeningZk)
    (hX : ¬ JfxEvXC tag L h64 key domain hs hL rd epRoot (jsoEpI eI)
      (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) G)
    (seg : InSeg) (hout : ((jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)).run G).2 = some seg)
    (g : RkGeo) (hgQ : g.Q ≤ 256) (hgh : g.h ≤ 64) (hfit : 8 * g.rows ≤ L) (hd : List (TItem × Dig))
    (habs : (Block.absAt hd g.ipos).bind rd = some epRoot) :
    RhXOkC tag L h64 key domain hs hL rd g
      ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).runLog G).2 G hd
      (eI seg) epRoot := by
  have hc := jsoEpI_some eI _ seg hout
  have h := jfx_xokC tag L h64 key domain hs hL rd epRoot (jsoEpI eI)
    (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) G hX g hgQ hgh hfit hd habs
  rw [hc, jso_pvI_log domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 Adv G] at h
  exact h

/-- **THE UNCHECKED EXTRACTION ON IN-C'S STAGE PROVER'S LOG** (`XI.jso_xokEI` through `jfx_evXC_of_xe`). -/
theorem jfx_xokMI (rd : List UInt8 → Option Dig) (epRoot : Dig) (eI : InSeg → Block.OpeningZk)
    (hX : ¬ JfxEvXC tag L h64 key domain hs hL rd epRoot (jsoEpI eI)
      (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)) G)
    (seg : InSeg) (hout : ((jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)).run G).2 = some seg)
    (g : RkGeo) (hgQ : g.Q ≤ 256) (hgh : g.h ≤ 64) (hfit : 8 * g.rows ≤ L) (hd : List (TItem × Dig))
    (habs : (Block.absAt hd g.ipos).bind rd = some epRoot) :
    RhXOkM tag L h64 key domain hs hL rd g
      ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).runLog G).2 G hd
      (eI seg) epRoot :=
  jso_xokEI tag h64 key domain hs hL hdr inOps inLen stmtD0 st0 pos0 decIn0 Adv bdig0 decF blkOC o0 G rd epRoot eI
    (fun h => hX (jfx_evXC_of_xe tag L h64 key domain hs hL rd epRoot (jsoEpI eI) _ G h)) seg hout g hgQ hgh hfit hd
    habs

end Twin

/-! ## 3. Non-vacuity -/

section NonVac

/-- **The event's checked-mismatch disjunct is inhabited**: from an empty prover log the checked extraction returns
nothing under any reader, so it differs from every opening. -/
theorem jfx_mis_fix (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (rd : List UInt8 → Option Dig)
    (d j : ℕ) (r : Dig) (o : MerkleOpening Dig Dig (ColV L)) :
    (merkleEncV tag L h64).ebOpenX (cutAt (absMOf L key domain hs hL rd) r []) d j r ≠ some o ∨
      (merkleEncV tag L h64).extractCol (cutAt (absMOf L key domain hs hL rd) r []) d j r ≠ some o.col :=
  Or.inr (jso_xe_mis_fix tag L h64 key domain hs hL rd d j r o.col)

/-- The component's non-vacuity (gate convention): the event's mismatch disjunction holds at the empty log for every
reader and opening (`jfx_mis_fix`), and the evaluated bound at `q = 2^64` is below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ × Dig
  premises x := ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ 64)
    (o : MerkleOpening Dig Dig (ColV 64)),
    (merkleEncV MTag.legacy 64 le_rfl).ebOpenX (cutAt (absMOf 64 none domain hs hL abRdIn) x.2.2 []) x.1 x.2.1 x.2.2
        ≠ some o ∨
      (merkleEncV MTag.legacy 64 le_rfl).extractCol (cutAt (absMOf 64 none domain hs hL abRdIn) x.2.2 []) x.1 x.2.1
        x.2.2 ≠ some o.col
  honestAccepts _ := u126 (2 ^ 64) (2 ^ 16 + 2 ^ 18) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(11, 0, zeroDig), fun domain hs hL o =>
    jfx_mis_fix MTag.legacy 64 le_rfl none domain hs hL abRdIn 11 0 zeroDig o, jso_term_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarXCJ
