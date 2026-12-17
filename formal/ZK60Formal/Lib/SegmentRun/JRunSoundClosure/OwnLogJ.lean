/-
Profile J (`w16b6j-dev-v1`), the extraction term's lift to the prover's OWN log: **the checked input-endpoint extractor
reads the same openings on the adversary's own log as on the common log `jcLg4` and every extension of it.**

The stage covers read `CloseInJ` and `ZeroInJ` at a window prover's log, which extends the common log `jcLg4 G`
(the adversary's log, then the verifier's replay up to `bind_root`). The knowledge extractor sees only the adversary's
log. The replay's queries are all transcript queries under the run key (`jcNewOC`, `jOpsOC`), and the Merkle
encoding's checked extraction accepts only queries under the stage tag's column, leaf and node keys; with the run key
key-separated from the tag (`KeySep`, decided at J by `KeySepJ.keySep_J`), appending such queries changes nothing.

* `findPre_bind_append`: a check that refuses every appended query gives the same result on `P ++ X` as on `P`;
* **`ebOpenX_append`**: the checked opening (`ebNode`, `ebDescP`, `ebOpenX`) ignores appended queries that are no
  node, leaf or column query of the encoding;
* `cutAt_append_none`: with no absorption in `P`, the cut of `P ++ V` is `P` followed by the cut of `V`;
* **`epxAt_append_key`**: the checked extractor at any root ignores an appended log whose queries all carry a key
  separated from the tag;
* `jOpsOC_keys`, `jcNewOC_keys`, **`jcPreR_keys`**: every query of the common replay carries the run key;
* **`jcLg4_epxOps`**: the checked extractor at the statement's input root is the same on `jcLg4 G` and on the
  adversary's own log; **`own_epxOps`**: the same for every extension `jcLg4 G ++ Rx` (with `RunPv.jcsp_epxOps`);
* **`own_closeInJ`**, **`own_zeroInJ`**: `CloseInJ` and `ZeroInJ` at a window log extending `jcLg4 G` are the same at the
  adversary's own log.

Named premises: `KeySep tag key` (public, decided at J), `143 ≤ L` (`jcsp_epxOps`'s). None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the key premise is met at J (`KeySepJ.keySep_J` at the run key); failure
fixture `fx_find_key`: an appended query under the tag's node key IS found (`findPre` on `[] ++ [((k, m), d)]` at `d`), so
key separation is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ZeroClJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeySepJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ

open ZK60 ZK60.Exec ZK60.Sound ZK60.ProtocolClassify ZK60.StageX
open ZK60.J ZK60.J.Run
open ZK60.Exec.Link (merkleEncV)
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jcPreR jcLg4 runOps_key4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsp_epxOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StgClJ (CloseInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroClJ (ZeroInJ)

/-! ## 1. The checked opening ignores appended non-Merkle queries -/

section Generic

variable {Q D S Col : Type} [DecidableEq Q] [DecidableEq D]

/-- A check that refuses every appended query reads the same on `P ++ X` as on `P`. -/
theorem findPre_bind_append {α : Type} (P X : List (Q × D)) (t : D) (f : Q → Option α)
    (hf : ∀ e ∈ X, f e.1 = none) : (findPre (P ++ X) t).bind f = (findPre P t).bind f := by
  unfold findPre
  rw [List.find?_append]
  rcases hP : List.find? (fun e => decide (e.2 = t)) P with _ | e
  · rcases hX : List.find? (fun e => decide (e.2 = t)) X with _ | e'
    · simp [hP, hX]
    · simp only [hP, hX, Option.none_or, Option.map_some, Option.bind_some, Option.map_none, Option.bind_none]
      exact hf e' (List.mem_of_find?_eq_some hX)
  · simp [hP]

variable (M : MerkleEnc Q D S Col)

/-- No appended query is a node, leaf or column query of the encoding. -/
def NoMQ (X : List (Q × D)) : Prop :=
  ∀ e ∈ X, (∀ l r, M.nodeQ l r ≠ e.1) ∧ (∀ x s, M.leafQ x s ≠ e.1) ∧ (∀ c, M.colQ c ≠ e.1)

theorem ebNode_append (P X : List (Q × D)) (hX : NoMQ M X) (t : D) : M.ebNode (P ++ X) t = M.ebNode P t := by
  unfold MerkleEnc.ebNode
  refine findPre_bind_append P X t _ (fun e he => ?_)
  rcases M.nodeDec e.1 with _ | lr
  · rfl
  · exact if_neg ((hX e he).1 lr.1 lr.2)

theorem ebDescP_append (P X : List (Q × D)) (hX : NoMQ M X) (j : ℕ) :
    ∀ (h : ℕ) (t : D), M.ebDescP (P ++ X) h j t = M.ebDescP P h j t
  | 0, _ => rfl
  | h + 1, t => by
    rw [MerkleEnc.ebDescP, MerkleEnc.ebDescP, ebNode_append M P X hX t]
    rcases M.ebNode P t with _ | lr
    · rfl
    · dsimp only
      rw [ebDescP_append P X hX j h]

/-- **THE CHECKED OPENING IGNORES APPENDED NON-MERKLE QUERIES.** -/
theorem ebOpenX_append (P X : List (Q × D)) (hX : NoMQ M X) (h j : ℕ) (root : D) :
    M.ebOpenX (P ++ X) h j root = M.ebOpenX P h j root := by
  have hl : ∀ t : D, (findPre (P ++ X) t).bind (fun y => (M.leafDec y).bind fun xs =>
      if M.leafQ xs.1 xs.2 = y then some xs else none)
      = (findPre P t).bind (fun y => (M.leafDec y).bind fun xs =>
      if M.leafQ xs.1 xs.2 = y then some xs else none) := fun t =>
    findPre_bind_append P X t _ (fun e he => by
      rcases M.leafDec e.1 with _ | xs
      · rfl
      · exact if_neg ((hX e he).2.1 xs.1 xs.2))
  have hc : ∀ t : D, (findPre (P ++ X) t).bind (fun z => (M.colDec z).bind fun c =>
      if M.colQ c = z then some c else none)
      = (findPre P t).bind (fun z => (M.colDec z).bind fun c => if M.colQ c = z then some c else none) := fun t =>
    findPre_bind_append P X t _ (fun e he => by
      rcases M.colDec e.1 with _ | c
      · rfl
      · exact if_neg ((hX e he).2.2 c))
  unfold MerkleEnc.ebOpenX
  rw [ebDescP_append M P X hX j h root]
  simp only [hl, hc]

end Generic

/-! ## 2. The cut, and the checked extractor under an appended key-separated log -/

section Cut

variable {Q D β : Type} [DecidableEq β]

/-- With no absorption of `r` in `P`, the cut of `P ++ V` is `P` followed by the cut of `V`. -/
theorem cutAt_append_none (absOf : Q → Option β) (r : β) (P V : List (Q × D))
    (h : ¬ ∃ e ∈ P, absOf e.1 = some r) : cutAt absOf r (P ++ V) = P ++ cutAt absOf r V := by
  have hP : P.findIdx (isAbsAt absOf r) = P.length := by
    rw [List.findIdx_eq_length]
    intro e he
    simp only [isAbsAt, decide_eq_false_iff_not]
    exact fun hx => h ⟨e, he, hx⟩
  rw [cutAt, cutAt, List.findIdx_append, hP, if_neg (lt_irrefl _), Nat.add_comm, List.take_length_add_append]

end Cut

section Ext

variable (tag : MTag) {L : ℕ} (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- Queries under a key separated from the tag are no Merkle queries of the encoding. -/
theorem noMQ_of_key {k : Option Dig} (hsep : KeySep tag k) (X : List (QB L × Dig)) (hX : ∀ e ∈ X, e.1.1 = k) :
    NoMQ (merkleEncV tag L h64) X := by
  intro e he
  refine ⟨fun l r hq => hsep.node_ne_key ?_, fun x s hq => hsep.leaf_ne_key ?_, fun c hq => hsep.col_ne_key ?_⟩
  · rw [← hX e he, ← hq]; rfl
  · rw [← hX e he, ← hq]; rfl
  · rw [← hX e he, ← hq]; rfl

/-- **THE CHECKED EXTRACTOR IGNORES AN APPENDED KEY-SEPARATED LOG**, at any reader, root and position. -/
theorem epxAt_append_key {k : Option Dig} (hsep : KeySep tag k) (rd : List UInt8 → Option Dig) (d rows : ℕ) (r : Dig)
    (P V : List (QB L × Dig)) (hV : ∀ e ∈ V, e.1.1 = k) (j : ℕ) :
    epxAt tag L h64 key domain hs hL rd d rows r (P ++ V) j = epxAt tag L h64 key domain hs hL rd d rows r P j := by
  unfold epxAt
  by_cases hP : ∃ e ∈ P, absMOf L key domain hs hL rd e.1 = some r
  · rw [cutAt_append _ _ _ _ hP]
  · rw [cutAt_append_none _ _ _ _ hP]
    have hc : P = cutAt (absMOf L key domain hs hL rd) r P := by
      rw [cutAt, (List.findIdx_eq_length.mpr (fun e he => by
        simp only [isAbsAt, decide_eq_false_iff_not]; exact fun hx => hP ⟨e, he, hx⟩)), List.take_length]
    have hX : NoMQ (merkleEncV tag L h64) (cutAt (absMOf L key domain hs hL rd) r V) :=
      noMQ_of_key tag h64 hsep _ (fun e he => hV e (List.mem_of_mem_take he))
    rw [ebOpenX_append _ P _ hX, ← hc]

end Ext

/-! ## 3. The common replay asks only run-key queries -/

section Keys

variable {L : ℕ}

theorem jOpsOC_keys (G : QB L → Dig) : ∀ (t : Tr) (ops : List Op),
    ∀ e ∈ ((jOpsOC (L := L) t ops).runLog G).2, e.1.1 = t.key
  | t, [] => by simp [jOpsOC, OC.runLog]
  | t, .absorb l x :: ops => by
    intro e he
    rw [jOpsOC] at he
    split at he
    · simp only [OC.runLog, List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact jOpsOC_keys G { t with state := G _ } ops e he
    · exact jOpsOC_keys G { t with state := zeroDig } ops e he
  | t, .squeeze :: ops => by
    intro e he
    rw [jOpsOC] at he
    split at he
    · simp only [OC.runLog, List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact jOpsOC_keys G { t with state := G _, counter := t.counter + 1 } ops e he
    · exact jOpsOC_keys G { t with state := zeroDig, counter := t.counter + 1 } ops e he

theorem jOpsOC_run_key (G : QB L → Dig) (t : Tr) (ops : List Op) : ((jOpsOC (L := L) t ops).run G).key = t.key := by
  rw [jOpsOC_run]
  exact runOps_key4 _ t ops

theorem jcNewOC_keys (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) :
    (∀ e ∈ ((jcNewOC (L := L) domain key).runLog G).2, e.1.1 = key) ∧ ((jcNewOC (L := L) domain key).run G).key = key := by
  unfold jcNewOC
  by_cases h : (startMsg domain).length ≤ L
  · rw [dif_pos h]
    refine ⟨fun e he => ?_, rfl⟩
    simp only [OC.runLog, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [he]
  · rw [dif_neg h]
    exact ⟨fun e he => by simp [OC.runLog] at he, rfl⟩

/-- **EVERY QUERY OF THE COMMON REPLAY CARRIES THE RUN KEY.** -/
theorem jcPreR_keys {Bytes InSeg : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (segs : List Bytes) (G : QB L → Dig) :
    ∀ e ∈ ((jcPreR (L := L) domain key hdr stmtD0 st0 pos0 decIn0 segs).runLog G).2, e.1.1 = key := by
  obtain ⟨hN, hNk⟩ := jcNewOC_keys G domain key
  intro e he
  unfold jcPreR at he
  rw [OC.runLog_bind, List.mem_append] at he
  rcases he with he | he
  · exact hN e he
  rw [OC.runLog_bind, List.mem_append] at he
  rcases he with he | he
  · rw [jOpsOC_keys G _ hdr e he, hNk]
  have hk0 : ((jOpsOC (L := L) ((jcNewOC (L := L) domain key).run G) hdr).run G).key = key := by
    rw [jOpsOC_run_key, hNk]
  revert he
  generalize (jOpsOC (L := L) ((jcNewOC (L := L) domain key).run G) hdr).run G = t0 at hk0 ⊢
  intro he
  split at he
  · simp [OC.runLog] at he
  · split at he
    · simp [OC.runLog] at he
    · rw [OC.runLog_bind, List.mem_append] at he
      rcases he with he | he
      · rw [jOpsOC_keys G _ _ e he, hk0]
      · simp [OC.runLog] at he

end Keys

/-! ## 4. At the common log and its extensions: the adversary's own log -/

section Own

variable {L : ℕ} (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **THE EXTRACTOR AT THE INPUT ROOT IS THE SAME ON THE COMMON LOG AND ON THE ADVERSARY'S OWN LOG.** -/
theorem jcLg4_epxOps (hsep : KeySep tag key) {Hdr InSeg : Type} (hdr : List Op) (s : ClsStmt Hdr)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) (rd : List UInt8 → Option Dig) (d rows N : ℕ) :
    epxOps tag L h64 key domain hs hL rd d rows (N := N) (jcLg4 domain key hdr stmtD0 st0 pos0 decIn0 Adv G) s
      = epxOps tag L h64 key domain hs hL rd d rows (N := N) (Adv.runLog G).2 s := by
  funext j
  unfold epxOps jcLg4
  rw [OC.runLog_bind]
  exact epxAt_append_key tag h64 key domain hs hL hsep rd d rows s.inRoot _ _
    (jcPreR_keys domain key hdr stmtD0 st0 pos0 decIn0 (Adv.run G) G) j.val

/-- **AT EVERY EXTENSION OF THE COMMON LOG** (`RunPv.jcsp_epxOps`, then `jcLg4_epxOps`). -/
theorem own_epxOps (hsep : KeySep tag key) (h143 : 143 ≤ L) {Hdr InSeg : Type} (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (lg Rx : List (QB L × Dig))
    (hlg : lg = jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx) (d rows N : ℕ) :
    epxOps tag L h64 key domain hs hL abRdIn d rows (N := N) lg s
      = epxOps tag L h64 key domain hs hL abRdIn d rows (N := N) (Adv.runLog G).2 s := by
  rw [hlg, jcsp_epxOps key domain hs hL tag h64 h143 hw s stmtD0 st0 pos0 decIn0 Adv G Rx d rows N]
  exact jcLg4_epxOps tag h64 key domain hs hL hsep _ s stmtD0 st0 pos0 decIn0 Adv G abRdIn d rows N

/-- **`CloseInJ` at a log extending the common log is `CloseInJ` at the adversary's own log.** -/
theorem own_closeInJ (hsep : KeySep tag key) (h143 : 143 ≤ L) {Hdr InSeg : Type} (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (lg Rx : List (QB L × Dig))
    (hlg : lg = jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx) :
    CloseInJ Hdr tag L h64 key domain hs hL s lg ↔ CloseInJ Hdr tag L h64 key domain hs hL s (Adv.runLog G).2 := by
  unfold CloseInJ
  rw [own_epxOps tag h64 key domain hs hL hsep h143 hw s stmtD0 st0 pos0 decIn0 Adv G lg Rx hlg 11 6 (2 ^ 11)]

/-- **`ZeroInJ` at a log extending the common log is `ZeroInJ` at the adversary's own log.** -/
theorem own_zeroInJ (hsep : KeySep tag key) (h143 : 143 ≤ L) {Hdr InSeg : Type} (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (lg Rx : List (QB L × Dig))
    (hlg : lg = jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx) :
    ZeroInJ Hdr tag L h64 key domain hs hL s lg ↔ ZeroInJ Hdr tag L h64 key domain hs hL s (Adv.runLog G).2 := by
  unfold ZeroInJ
  rw [own_epxOps tag h64 key domain hs hL hsep h143 hw s stmtD0 st0 pos0 decIn0 Adv G lg Rx hlg 11 6 (2 ^ 11)]

end Own

/-! ## Non-vacuity -/

/-- **Failure fixture**: a query under the tag's own key IS found when appended, so key separation is load-bearing. -/
theorem fx_find_key (k : Option Dig) (m : {l : List UInt8 // l.length ≤ 64}) (d : Dig) :
    findPre ([] ++ [((k, m), d)] : List (QB 64 × Dig)) d = some (k, m) := by
  simp [findPre]

open ZK60.Lib.SegmentRun.JRunSoundClosure.KeySepJ (jMaskTagJ litRunJ keySep_J jKsJ) in
/-- The component's non-vacuity (gate convention): the key premise holds at J's mask tag and every J transcript key;
failure fixture: an appended query under the tag's key is found. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Option Dig
  premises k := k ∈ jKsJ
  honestAccepts k := KeySep jMaskTagJ k
    ∧ ∀ (m : {l : List UInt8 // l.length ≤ 64}) (d : Dig),
      findPre ([] ++ [((k, m), d)] : List (QB 64 × Dig)) d = some (k, m)

open ZK60.Lib.SegmentRun.JRunSoundClosure.KeySepJ (jMaskTagJ keySep_J jKsJ) in
theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(jKsJ.head (by simp [jKsJ])), List.head_mem _, keySep_J _ (List.head_mem _), fun m d => fx_find_key _ m d⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ
