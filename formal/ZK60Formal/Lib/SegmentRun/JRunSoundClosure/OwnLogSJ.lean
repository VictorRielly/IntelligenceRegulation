/-
Profile J v2 (D109), the far replay's own-log step at the salted leaf (the reduction lane's item 2, first part): the
twin of `OwnLogJ` for the checked SALTED extractor `SaltEpxJ.epxAtS`.

* Generic in a salted encoding: `NoMQS` (no appended query is a node or salted-leaf query), `sNode_append`,
  `sDescP_append`, `sLeaf_append`, **`sOpenX_append`** (the tag-checked salted extraction ignores appended non-Merkle
  queries); the prefix lemma is `OwnLogJ.findPre_bind_append`.
* At the deployed salted encoding: `noMQS_of_key` (queries under a key separated from the tag are none of the salted
  encoding's: its node query is under `tag.node`, its leaf query under `tag.leaf`; `KeySep`), **`epxAtS_append_key`**.
* On J's common replay: **`jcsp_epxAtS`** (the cut at the input root of every extension of the common log is the
  common log's, `RunPv.jcsp_cut_in`, leaf-free), **`jcLg4_epxOpsS`**, **`own_epxOpsS`**, **`own_closeInJS`**,
  **`own_zeroInJS`**: at every log `jcLg4 G ++ Rx` the salted extractor, `CloseInJS` and `ZeroInJS` are the ones at
  the ADVERSARY'S OWN log. Premises: `KeySep tag key`, `143 ≤ L`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the toy salted encoding `SaltXJ.fxToyS` the fixture log's opening is
extracted (`fx_sOpenX_some`) and STILL extracted after appending a query that is no node or leaf query (`sOpenX_append`
at a `NoMQS` suffix); control: appending the fixture's own leaf query in front changes nothing either, but a log of only
a non-Merkle query extracts nothing (`none`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OwnLogJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.JEpLinkSU
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogSJ

open ZK60 ZK60.Exec ZK60.Sound ZK60.ProtocolClassify ZK60.StageX
open ZK60.J ZK60.J.Run
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jcPreR jcLg4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsp_cut_in)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ (findPre_bind_append cutAt_append_none jcPreR_keys)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ (sNode sDescP sLeaf sOpenX fxToyS fxLog fx_sOpenX_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (epxAtS epxOpsS CloseInJS)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (jOpsS ZeroInJS)

/-! ## 1. The salted extraction ignores appended non-Merkle queries -/

section Generic

variable {Q D S Col : Type} [DecidableEq Q] [DecidableEq D] (M : SaltedMerkleEnc Q D S Col)

/-- No appended query is a node or salted-leaf query of the encoding. -/
def NoMQS (X : List (Q × D)) : Prop :=
  ∀ e ∈ X, (∀ l r, M.nodeQ l r ≠ e.1) ∧ (∀ s c, M.leafQ s c ≠ e.1)

theorem sNode_append (P X : List (Q × D)) (hX : NoMQS M X) (t : D) : sNode M (P ++ X) t = sNode M P t := by
  unfold sNode
  refine findPre_bind_append P X t _ (fun e he => ?_)
  rcases M.nodeDec e.1 with _ | lr
  · rfl
  · exact if_neg ((hX e he).1 lr.1 lr.2)

theorem sDescP_append (P X : List (Q × D)) (hX : NoMQS M X) :
    ∀ (h j : ℕ) (t : D), sDescP M (P ++ X) h j t = sDescP M P h j t
  | 0, _, _ => rfl
  | h + 1, j, t => by
    rw [sDescP, sDescP, sNode_append M P X hX t]
    rcases sNode M P t with _ | lr
    · rfl
    · dsimp only
      rw [sDescP_append P X hX h j]

theorem sLeaf_append (P X : List (Q × D)) (hX : NoMQS M X) (ℓ : D) : sLeaf M (P ++ X) ℓ = sLeaf M P ℓ := by
  unfold sLeaf
  refine findPre_bind_append P X ℓ _ (fun e he => ?_)
  rcases M.leafDec e.1 with _ | sc
  · rfl
  · exact if_neg ((hX e he).2 sc.1 sc.2)

/-- **THE TAG-CHECKED SALTED EXTRACTION IGNORES APPENDED NON-MERKLE QUERIES.** -/
theorem sOpenX_append (P X : List (Q × D)) (hX : NoMQS M X) (h j : ℕ) (root : D) :
    sOpenX M (P ++ X) h j root = sOpenX M P h j root := by
  unfold sOpenX
  rw [sDescP_append M P X hX h j root]
  simp only [sLeaf_append M P X hX]

end Generic

/-! ## 2. The checked salted extractor under an appended key-separated log -/

section Ext

variable (tag : MTag) {L : ℕ} (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- Queries under a key separated from the tag are none of the salted encoding's queries. -/
theorem noMQS_of_key {k : Option Dig} (hsep : KeySep tag k) (rows : ℕ) (hr : 32 + 8 * rows ≤ L)
    (X : List (QB L × Dig)) (hX : ∀ e ∈ X, e.1.1 = k) : NoMQS (saltedMerkleEncB tag L rows h64 hr) X := by
  intro e he
  refine ⟨fun l r hq => hsep.node_ne_key ?_, fun s c hq => hsep.leaf_ne_key ?_⟩
  · rw [← hX e he, ← hq]; rfl
  · rw [← hX e he, ← hq]; rfl

/-- **THE CHECKED SALTED EXTRACTOR IGNORES AN APPENDED KEY-SEPARATED LOG**, at any reader, root and position. -/
theorem epxAtS_append_key {k : Option Dig} (hsep : KeySep tag k) (rd : List UInt8 → Option Dig) (d rows : ℕ)
    (hr : 32 + 8 * rows ≤ L) (r : Dig) (P V : List (QB L × Dig)) (hV : ∀ e ∈ V, e.1.1 = k) (j : ℕ) :
    epxAtS tag L h64 key domain hs hL rd d rows hr r (P ++ V) j
      = epxAtS tag L h64 key domain hs hL rd d rows hr r P j := by
  unfold epxAtS
  by_cases hP : ∃ e ∈ P, absMOf L key domain hs hL rd e.1 = some r
  · rw [cutAt_append _ _ _ _ hP]
  · rw [cutAt_append_none _ _ _ _ hP]
    have hc : P = cutAt (absMOf L key domain hs hL rd) r P := by
      rw [cutAt, (List.findIdx_eq_length.mpr (fun e he => by
        simp only [isAbsAt, decide_eq_false_iff_not]; exact fun hx => hP ⟨e, he, hx⟩)), List.take_length]
    have hX : NoMQS (saltedMerkleEncB tag L rows h64 hr) (cutAt (absMOf L key domain hs hL rd) r V) :=
      noMQS_of_key tag h64 hsep rows hr _ (fun e he => hV e (List.mem_of_mem_take he))
    rw [sOpenX_append _ P _ hX, ← hc]

end Ext

/-! ## 3. At the common log and its extensions: the adversary's own log -/

section Own

variable {L : ℕ} (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **The salted extractor at the input root is the same on the common log and every extension** (the cut is). -/
theorem jcsp_epxAtS (h143 : 143 ≤ L) {Hdr InSeg : Type} (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) (Rx : List (QB L × Dig)) (d rows : ℕ)
    (hr : 32 + 8 * rows ≤ L) :
    epxAtS tag L h64 key domain hs hL abRdIn d rows hr s.inRoot
        (jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx)
      = epxAtS tag L h64 key domain hs hL abRdIn d rows hr s.inRoot
        (jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G) := by
  funext j
  unfold epxAtS
  rw [jcsp_cut_in key domain hs hL h143 hw s stmtD0 st0 pos0 decIn0 Adv G Rx]

/-- **THE SALTED EXTRACTOR AT THE INPUT ROOT IS THE SAME ON THE COMMON LOG AND ON THE ADVERSARY'S OWN LOG.** -/
theorem jcLg4_epxOpsS (hsep : KeySep tag key) {Hdr InSeg : Type} (hdr : List Op) (s : ClsStmt Hdr)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) (rd : List UInt8 → Option Dig) (d rows N : ℕ)
    (hr : 32 + 8 * rows ≤ L) :
    epxOpsS tag L h64 key domain hs hL rd d rows hr (N := N) (jcLg4 domain key hdr stmtD0 st0 pos0 decIn0 Adv G) s
      = epxOpsS tag L h64 key domain hs hL rd d rows hr (N := N) (Adv.runLog G).2 s := by
  funext j
  unfold epxOpsS jcLg4
  rw [OC.runLog_bind]
  exact epxAtS_append_key tag h64 key domain hs hL hsep rd d rows hr s.inRoot _ _
    (jcPreR_keys domain key hdr stmtD0 st0 pos0 decIn0 (Adv.run G) G) j.val

/-- **AT EVERY EXTENSION OF THE COMMON LOG** (`jcsp_epxAtS`, then `jcLg4_epxOpsS`). -/
theorem own_epxOpsS (hsep : KeySep tag key) (h143 : 143 ≤ L) {Hdr InSeg : Type} (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (lg Rx : List (QB L × Dig))
    (hlg : lg = jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx) (d rows N : ℕ)
    (hr : 32 + 8 * rows ≤ L) :
    epxOpsS tag L h64 key domain hs hL abRdIn d rows hr (N := N) lg s
      = epxOpsS tag L h64 key domain hs hL abRdIn d rows hr (N := N) (Adv.runLog G).2 s := by
  have h1 : epxOpsS tag L h64 key domain hs hL abRdIn d rows hr (N := N) lg s
      = epxOpsS tag L h64 key domain hs hL abRdIn d rows hr (N := N)
        (jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G) s := by
    funext j
    unfold epxOpsS
    rw [hlg, jcsp_epxAtS tag h64 key domain hs hL h143 hw s stmtD0 st0 pos0 decIn0 Adv G Rx d rows hr]
  rw [h1]
  exact jcLg4_epxOpsS tag h64 key domain hs hL hsep _ s stmtD0 st0 pos0 decIn0 Adv G abRdIn d rows N hr

/-- **`CloseInJS` at a log extending the common log is `CloseInJS` at the adversary's own log.** -/
theorem own_closeInJS (hsep : KeySep tag key) (h143 : 143 ≤ L) (hrS : 32 + 8 * 6 ≤ L) {Hdr InSeg : Type}
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (lg Rx : List (QB L × Dig))
    (hlg : lg = jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx) :
    CloseInJS Hdr tag L h64 hrS key domain hs hL s lg
      ↔ CloseInJS Hdr tag L h64 hrS key domain hs hL s (Adv.runLog G).2 := by
  unfold CloseInJS
  rw [own_epxOpsS tag h64 key domain hs hL hsep h143 hw s stmtD0 st0 pos0 decIn0 Adv G lg Rx hlg 11 6 (2 ^ 11) hrS]

/-- **`ZeroInJS` at a log extending the common log is `ZeroInJS` at the adversary's own log.** -/
theorem own_zeroInJS (hsep : KeySep tag key) (h143 : 143 ≤ L) (hrS : 32 + 8 * 6 ≤ L) {Hdr InSeg : Type}
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (lg Rx : List (QB L × Dig))
    (hlg : lg = jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx) :
    ZeroInJS Hdr tag L h64 hrS key domain hs hL s lg
      ↔ ZeroInJS Hdr tag L h64 hrS key domain hs hL s (Adv.runLog G).2 := by
  unfold ZeroInJS jOpsS
  rw [own_epxOpsS tag h64 key domain hs hL hsep h143 hw s stmtD0 st0 pos0 decIn0 Adv G lg Rx hlg 11 6 (2 ^ 11) hrS]

end Own

/-! ## Non-vacuity -/

/-- A non-Merkle query of the toy salted encoding: its first coordinate `2` is neither the leaf (`0`) nor the node
(`1`) label. -/
theorem fx_noMQS : NoMQS fxToyS [((2, 0, 0), 9)] := by
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  exact ⟨fun l r h => by simp [fxToyS] at h, fun s c h => by simp [fxToyS] at h⟩

/-- Premise: the appended suffix asks no node or salted-leaf query of the toy encoding. Honest: the fixture log's
opening is extracted, and still after appending the suffix; control: the suffix alone extracts nothing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ((ℕ × ℕ × ℕ) × ℕ)
  premises X := NoMQS fxToyS X
  honestAccepts X := sOpenX fxToyS (fxLog ++ X) 1 0 9 = some ⟨4, 3, [7]⟩ ∧ sOpenX fxToyS X 1 0 9 = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[((2, 0, 0), 9)], fx_noMQS, by rw [sOpenX_append fxToyS fxLog _ fx_noMQS]; exact fx_sOpenX_some, rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogSJ
