/-
J8 completeness, the squeeze-freshness premise, part 5 (item 2 of the session-40 plan, first piece): **the counter
discipline of the run's opening computations** (the plane tree, the start transcript, the token table's tree), the
three steps of `TagFreeStateSJ.stateAtS` before the trace.

* `logBelow_ocMap`: a mapped computation is below `n` when each element is;
* `logBelow_levelUpOC`, **`logBelow_treeLevelsOC`**: a Merkle level climb asks only node queries, so it is below every
  counter under any key other than the node key;
* **`logBelow_tableTreeOC`** (the privacy lane's `QLOpen.tableTreeOC` at the D109 leaf rule `lrV2OC`) and
  **`logBelow_planeTreeOC`** (`QLTokTree.planeTreeOC`): below every counter under a key other than the tag's leaf and
  node keys;
* **`logBelow_clsStartOC`**: the start transcript (`QLStart.clsStartOC`: the keyed start query and eight header
  absorbs) is below every counter under every key when the start message is not 47 bytes (the domain pin);
  `clsStartOC_counter`: it ends at counter `0`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a depth-`0` climb is below every counter; failure control: one level
climb over two leaves asks its node query, keyed by the node key (so the key hypothesis is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshLogJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTokTree
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOpen
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLStart

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshTreeJ

open ZK60 ZK60.Exec ZK60.J
open ZK60.ProtocolClassify (ClsHdrW ClsStmt clsHdrOf clsStart)
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocMap ocMap_run hq)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (levelUpOC levelUpOC_run treeLevelsOC lrV2OC colLeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLStart (planeLeafOC clsStartOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTokTree (planeTreeOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

section Gen

variable {L : ℕ} {α β : Type}

/-- **A mapped computation is below `n`** when each element's is. -/
theorem logBelow_ocMap {k : Option Dig} {n : ℕ} {G : QB L → Dig} (f : α → OC (QB L) Dig β) :
    ∀ (l : List α), (∀ a ∈ l, LogBelow k n G (f a)) → LogBelow k n G (ocMap f l)
  | [], _ => logBelow_ret _
  | a :: l, h => by
    unfold ocMap
    exact logBelow_bind (h a List.mem_cons_self)
      (logBelow_bind (logBelow_ocMap f l fun b hb => h b (List.mem_cons_of_mem _ hb)) (logBelow_ret _))

/-- **One level climb** asks only node queries. -/
theorem logBelow_levelUpOC {k : Option Dig} {n : ℕ} (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig)
    (hk : ∀ a b, (nodeQ a b).key ≠ k) (cur : Array Dig) : LogBelow k n G (levelUpOC nodeQ fb cur) := by
  unfold levelUpOC
  exact logBelow_bind (logBelow_ocMap _ _ fun i _ => logBelow_liftHashOC_key G k n _ (hk _ _)) (logBelow_ret _)

/-- **A Merkle level climb** is below every counter under a key other than its node key. -/
theorem logBelow_treeLevelsOC {k : Option Dig} {n : ℕ} (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig)
    (hk : ∀ a b, (nodeQ a b).key ≠ k) : ∀ (d : ℕ) (cur : Array Dig), LogBelow k n G (treeLevelsOC nodeQ fb d cur)
  | 0, _ => logBelow_ret _
  | d + 1, cur => by
    unfold treeLevelsOC
    exact logBelow_bind (logBelow_levelUpOC G nodeQ fb hk cur)
      (logBelow_bind (logBelow_treeLevelsOC G nodeQ fb hk d _) (logBelow_ret _))

/-- **A table's tree at the D109 leaf rule** is below every counter under a key other than the tag's leaf and node
keys. -/
theorem logBelow_tableTreeOC {k : Option Dig} {n : ℕ} (G : QB L → Dig) (tag : MTag) (hl : tag.leaf ≠ k)
    (hn : tag.node ≠ k) (depth : ℕ) (T : ZK60.HonestOpen.Table) :
    LogBelow k n G (tableTreeOC (lrV2OC (L := L)) tag depth T) := by
  unfold tableTreeOC
  refine logBelow_bind (logBelow_ocMap _ _ fun j _ => ?_) ?_
  · exact logBelow_liftHashOC_key G k n _ hl
  · exact logBelow_treeLevelsOC G _ _ (fun _ _ => hn) _ _

end Gen

section Plane

variable {V' St' Salt : Type} (C : ZK60.Exec.PlaneCommit V' St' Salt) (L : ℕ) (h64 : 64 ≤ L) (hrS : 32 + 8 * C.R ≤ L)

/-- **The input plane's tree** is below every counter under a key other than its tag's leaf and node keys. -/
theorem logBelow_planeTreeOC {k : Option Dig} {n : ℕ} (G : QB L → Dig) (hl : C.tag.leaf ≠ k) (hn : C.tag.node ≠ k)
    (v : V') (r : Salt) : LogBelow k n G (planeTreeOC C L h64 hrS v r) := by
  unfold planeTreeOC
  refine logBelow_bind (logBelow_ocMap _ _ fun i _ => ?_) (logBelow_treeLevelsOC G _ _ (fun _ _ => hn) _ _)
  unfold planeLeafOC
  split
  · intro q hq
    rw [OC.queries_ask, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact sqBelow_key_ne hl
    · exact logBelow_ret _ q hq
  · exact logBelow_ret _

end Plane

section Start

variable {L : ℕ}

theorem opSq_clsHdrOf {Hdr : Type} (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) : opSq (clsHdrOf hw s) = 0 := rfl

/-- **The start transcript ends at counter `0`.** -/
theorem clsStartOC_counter {Hdr : Type} (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (G : QB L → Dig) : ((clsStartOC domain key hw s).run G).counter.toNat = 0 := by
  rw [ZK60.Lib.SegmentRun.JPrivacy.QLStart.clsStartOC_run]
  unfold clsStart
  rw [runOps_counter_toNat (liftH G) _ _ (by rw [opSq_clsHdrOf]; show (0 : UInt64).toNat + 0 < 2 ^ 64; decide),
    opSq_clsHdrOf]
  rfl

/-- **The start transcript is below every counter under every key** when the start message is not 47 bytes. -/
theorem logBelow_clsStartOC {Hdr : Type} (k : Option Dig) (n : ℕ) (G : QB L → Dig) (domain : List UInt8)
    (key : Option Dig) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hd : (startMsg domain).length ≠ 47) :
    LogBelow k n G (clsStartOC domain key hw s) := by
  unfold clsStartOC
  refine logBelow_bind (logBelow_jcNewOC G k n domain key hd) ?_
  have h0 : ((jcNewOC (L := L) domain key).run G).counter.toNat = 0 := by
    rw [jcNewOC_run]
    rfl
  have h := logBelow_jOpsOC G k ((jcNewOC (L := L) domain key).run G) (clsHdrOf hw s)
    (by rw [h0, opSq_clsHdrOf]; decide)
  rw [h0, opSq_clsHdrOf] at h
  exact logBelow_mono (Nat.zero_le n) h

end Start

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a node-query encoder at `L = 64`; premise: it keys every node query `none`; conclusion: a
depth-`0` climb is below every counter under every key, and (failure control) a one-level climb over two leaves asks a
query keyed `none`, so `logBelow_treeLevelsOC`'s key hypothesis cannot be dropped for the key `none`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig → Dig → HIn
  premises f := f = fun a b => ⟨none, a.toList ++ b.toList⟩
  honestAccepts f :=
    (∀ (k : Option Dig) (n : ℕ) (G : QB 64 → Dig), LogBelow k n G (treeLevelsOC (L := 64) f zeroDig 0 #[zeroDig])) ∧
    ∀ G : QB 64 → Dig, ∃ q ∈ OC.queries G (levelUpOC (L := 64) f zeroDig #[zeroDig, zeroDig]), q.1 = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun a b => ⟨none, a.toList ++ b.toList⟩, rfl, fun k n G => logBelow_ret _, fun G => ?_⟩
  have hl : (zeroDig.toList ++ zeroDig.toList).length ≤ 64 := by simp
  refine ⟨(none, ⟨zeroDig.toList ++ zeroDig.toList, hl⟩), ?_, rfl⟩
  unfold levelUpOC
  rw [OC.queries_bind]
  refine List.mem_append_left _ ?_
  show _ ∈ OC.queries G (ocMap _ [0])
  unfold ocMap
  rw [OC.queries_bind]
  refine List.mem_append_left _ ?_
  unfold hq ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC.liftHashOC
  split
  · rw [OC.queries_ask]; exact List.mem_cons_self
  · rename_i h; exact absurd hl h

end ZK60.Lib.SegmentRun.JHonest.FreshTreeJ
