/-
Profile J v2 (D109), the reduction's opening-extraction step at the SALTED leaf, on the transcript log: **the checked
extractor of the input endpoint at the salted leaf and IN-C's input closeness at S**.

Twins of `RunEpXExt`'s `epxAt`, `epxHn`, `epxH`, `exXx`, `exUx`, `epxOps` and of `StgClJ.CloseInJ`, with the v1
extraction (`merkleEncV … ebOpenX`, then a row-count check) replaced by the salted one (`SaltXJ.sOpenX` at
`saltedMerkleEncB tag L rows`, whose leaf decoder already fixes the row count), the canonical check kept:

* `epxAtS`, `epxHnS`, `epxHS`, `exXxS`, `exUxS`, **`epxOpsS`**: the checked salted extractor, read from the prover's log
  cut at the root's first absorption under `rd` (the cut and the reader are v1's: they read the transcript chain, not
  the leaf);
* **`epxAtS_opens`**, **`exS_hops`**: every opening it returns opens against its root under the salted bounded encoding
  (the encoding of `DeployedV2.PlaneCommit.OpensS`), for every adversary and oracle; **`epxAtS_canon`**, `exS_hcan`;
* `epxHnS_cutEq`, **`exXxS_cut`**, **`exUxS_cut`** (cut readers), **`epxHnS_at_root`**, `epxHS_at_root`,
  `epxAtS_of_ext`;
* **`CloseInJS`**: IN-C's input closeness at radius `768` inside the columns the salted extractor opens, at the
  statement's input root (the `CloseInJ` of S); `closeInJS_ret`.

No new premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at `L = 2^20`: at the deployed salted encoding of the
input commitment an opening logged in order is extracted (`SaltXJ.sOpenX_two`); failure fixture: at the empty log the
extractor returns nothing (`fx_epxAtS_nil`) and `CloseInJS` fails (`fx_closeInJS_nil`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SaltXJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StgClJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify ZK60.StageX
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind (cbRet_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The checked salted extractor -/

section Ext

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **THE CHECKED SALTED EXTRACTOR AT A ROOT**: the tag-checked salted opening at position `j` of the depth-`d` tree
with root `r`, read from the prover's log cut at `r`'s first absorption under `rd`, kept only if its column's entries are
all canonical (the row count is fixed by the salted leaf's decoder). -/
noncomputable def epxAtS (rd : List UInt8 → Option Dig) (d rows : ℕ) (hr : 32 + 8 * rows ≤ L) (r : Dig)
    (log : List (QB L × Dig)) (j : ℕ) : Option (MerkleOpening Dig Dig (ColR rows)) :=
  (sOpenX (saltedMerkleEncB tag L rows h64 hr) (cutAt (absMOf L key domain hs hL rd) r log) d j r).bind fun o =>
    if _hc : ∀ a ∈ o.col.1, a.Canon then some o else none

/-- **At the root the header's message at position `i` reads as** (under `rd`), at a position `j : ℕ`. -/
noncomputable def epxHnS (rd : List UInt8 → Option Dig) (d i rows : ℕ) (hr : 32 + 8 * rows ≤ L)
    (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) (j : ℕ) : Option (MerkleOpening Dig Dig (ColR rows)) :=
  match (Block.absAt hdr i).bind rd with
  | some r => epxAtS tag L h64 key domain hs hL rd d rows hr r log j
  | none => none

/-- The same at a position `j : Fin N`. -/
noncomputable def epxHS (rd : List UInt8 → Option Dig) (d i rows : ℕ) (hr : 32 + 8 * rows ≤ L) {N : ℕ}
    (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) (j : Fin N) : Option (MerkleOpening Dig Dig (ColR rows)) :=
  epxHnS tag L h64 key domain hs hL rd d i rows hr log hdr j.val

/-- **THE TEST'S COLUMN SET AT S** (`Xx`). -/
noncomputable def exXxS (rd : List UInt8 → Option Dig) (d i rows : ℕ) (hr : 32 + 8 * rows ≤ L) {N : ℕ}
    (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) : Finset (Fin N) :=
  exX (epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) log hdr)

/-- **THE TEST'S MATRIX AT S** (`Ux`), embedded in `K`. -/
noncomputable def exUxS {K : Type} [Field K] [Algebra GF K] (rd : List UInt8 → Option Dig) (d i rows : ℕ)
    (hr : 32 + 8 * rows ≤ L) {N : ℕ} (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) : Fin rows → Fin N → K :=
  fun r j => algebraMap GF K (exU (epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) log hdr) r j)

/-- **THE TOP THEOREM'S `ops` AT S**: the checked salted extractor at the statement's input root. -/
noncomputable def epxOpsS {Hdr : Type} (rd : List UInt8 → Option Dig) (d rows : ℕ) (hr : 32 + 8 * rows ≤ L) {N : ℕ}
    (log : List (QB L × Dig)) (s : ClsStmt Hdr) (j : Fin N) : Option (MerkleOpening Dig Dig (ColR rows)) :=
  epxAtS tag L h64 key domain hs hL rd d rows hr s.inRoot log j.val

/-- **The header reader is a cut reader.** -/
theorem epxHnS_cutEq (rd : List UInt8 → Option Dig) (d i rows : ℕ) (hr : 32 + 8 * rows ≤ L)
    (hdr : List (TItem × Dig)) (P P' : List (QB L × Dig))
    (h : CutEq (Block.absOfC (chainEncB key domain hs L hL)) hdr P P') (j : ℕ) :
    epxHnS tag L h64 key domain hs hL rd d i rows hr P hdr j
      = epxHnS tag L h64 key domain hs hL rd d i rows hr P' hdr j := by
  unfold epxHnS
  rcases hx : Block.absAt hdr i with _ | x
  · rfl
  · simp only [Option.bind_some]
    rcases hrd : rd x with _ | r
    · rfl
    · simp only
      have hc := h i
      rw [hx] at hc
      have hfg : ∀ y, Block.absOfC (chainEncB key domain hs L hL) y = some x → absMOf L key domain hs hL rd y = some r :=
        fun y hy => by rw [absMOf, hy, Option.bind_some, hrd]
      unfold epxAtS
      rw [ab_cut_coarse_eq _ _ x r hfg P P' hc]

/-- **`hXc` at S: the test's column set is a cut reader.** -/
theorem exXxS_cut (rd : List UInt8 → Option Dig) (d i rows N : ℕ) (hr : 32 + 8 * rows ≤ L) :
    CutReads (Exec.Block.absOfC (chainEncB key domain hs L hL))
      (fun P hdr => exXxS tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr) := by
  intro P P' hdr h
  have e : epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr
      = epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P' hdr :=
    funext fun j => epxHnS_cutEq tag L h64 key domain hs hL rd d i rows hr hdr P P' h j.val
  show exX (epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr)
    = exX (epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P' hdr)
  rw [e]

/-- **`hUc` at S: the test's matrix is a cut reader.** -/
theorem exUxS_cut {K : Type} [Field K] [Algebra GF K] (rd : List UInt8 → Option Dig) (d i rows N : ℕ)
    (hr : 32 + 8 * rows ≤ L) :
    CutReads (Exec.Block.absOfC (chainEncB key domain hs L hL))
      (fun P hdr => exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr) := by
  intro P P' hdr h
  have e : epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr
      = epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P' hdr :=
    funext fun j => epxHnS_cutEq tag L h64 key domain hs hL rd d i rows hr hdr P P' h j.val
  funext r j
  show algebraMap GF K (exU (epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr) r j)
    = algebraMap GF K (exU (epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P' hdr) r j)
  rw [e]

/-- **At a header that shows the root `r`, the header reader IS the extractor at `r`.** -/
theorem epxHnS_at_root (rd : List UInt8 → Option Dig) (d i rows : ℕ) (hr : 32 + 8 * rows ≤ L)
    (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) (r : Dig) (h : (Block.absAt hdr i).bind rd = some r)
    (j : ℕ) :
    epxHnS tag L h64 key domain hs hL rd d i rows hr log hdr j
      = epxAtS tag L h64 key domain hs hL rd d rows hr r log j := by
  simp only [epxHnS, h]

theorem epxHS_at_root (rd : List UInt8 → Option Dig) (d i rows : ℕ) (hr : 32 + 8 * rows ≤ L) {N : ℕ}
    (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) (r : Dig) (h : (Block.absAt hdr i).bind rd = some r) :
    epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) log hdr
      = fun j => epxAtS tag L h64 key domain hs hL rd d rows hr r log j.val := by
  funext j
  exact epxHnS_at_root tag L h64 key domain hs hL rd d i rows hr log hdr r h j.val

/-- **The checked salted extractor at a found opening** with canonical entries returns it. -/
theorem epxAtS_of_ext (rd : List UInt8 → Option Dig) (d rows : ℕ) (hr : 32 + 8 * rows ≤ L) (r : Dig)
    (log : List (QB L × Dig)) (j : ℕ) (o : MerkleOpening Dig Dig (ColR rows))
    (ho : sOpenX (saltedMerkleEncB tag L rows h64 hr) (cutAt (absMOf L key domain hs hL rd) r log) d j r = some o)
    (hc : ∀ a ∈ o.col.1, a.Canon) :
    epxAtS tag L h64 key domain hs hL rd d rows hr r log j = some o := by
  simp only [epxAtS, ho, Option.bind_some, dite_eq_left hc]

/-- **What the checked salted extractor returns has canonical entries.** -/
theorem epxAtS_canon (rd : List UInt8 → Option Dig) (d rows : ℕ) (hr : 32 + 8 * rows ≤ L) (r : Dig)
    (log : List (QB L × Dig)) (j : ℕ) (o : MerkleOpening Dig Dig (ColR rows))
    (h : epxAtS tag L h64 key domain hs hL rd d rows hr r log j = some o) : ∀ a ∈ o.col.1, a.Canon := by
  unfold epxAtS at h
  obtain ⟨o', -, hif⟩ := Option.bind_eq_some_iff.mp h
  by_cases hc : ∀ a ∈ o'.col.1, a.Canon
  · rw [dite_eq_left hc] at hif
    obtain rfl := Option.some.inj hif
    exact hc
  · rw [dite_eq_right hc] at hif
    cases hif

/-- **EVERY OPENING THE CHECKED SALTED EXTRACTOR RETURNS OPENS** against its root under the salted bounded encoding,
on a log consistent with the oracle (deterministically). -/
theorem epxAtS_opens (rd : List UInt8 → Option Dig) (d rows : ℕ) (hr : 32 + 8 * rows ≤ L) (G : QB L → Dig)
    (r : Dig) (log : List (QB L × Dig)) (hlog : ∀ e ∈ log, e.2 = G e.1) (j : ℕ)
    (o : MerkleOpening Dig Dig (ColR rows)) (h : epxAtS tag L h64 key domain hs hL rd d rows hr r log j = some o) :
    (saltedMerkleEncB tag L rows h64 hr).Opens G d r j o := by
  unfold epxAtS at h
  obtain ⟨o', ho', hif⟩ := Option.bind_eq_some_iff.mp h
  by_cases hc : ∀ a ∈ o'.col.1, a.Canon
  · rw [dite_eq_left hc] at hif
    obtain rfl := Option.some.inj hif
    exact sOpenX_opens _ G _ (fun e he => hlog e (List.mem_of_mem_take he)) d j r o' ho'
  · rw [dite_eq_right hc] at hif
    cases hif

/-- **`hops` AT S FOR `ops := epxOpsS`**: every opening it returns on the prover's log opens against the statement's
input root under the salted encoding, for every adversary and oracle. -/
theorem exS_hops {Hdr β : Type} (rd : List UInt8 → Option Dig) (d rows : ℕ) (hr : 32 + 8 * rows ≤ L) {N : ℕ} :
    ∀ (A : OC (QB L) Dig (ClsStmt Hdr × β)) (G : QB L → Dig) (j : Fin N)
      (o : MerkleOpening Dig Dig (ColR rows)),
      epxOpsS tag L h64 key domain hs hL rd d rows hr (A.runLog G).2 (A.runLog G).1.1 j = some o →
        (saltedMerkleEncB tag L rows h64 hr).Opens G d ((A.runLog G).1.1.inRoot) j.val o :=
  fun A G j o h => epxAtS_opens tag L h64 key domain hs hL rd d rows hr G _ _ (OC.runLog_answer G A) j.val o h

/-- **`hcan` AT S FOR `ops := epxOpsS`.** -/
theorem exS_hcan {Hdr : Type} (rd : List UInt8 → Option Dig) (d rows : ℕ) (hr : 32 + 8 * rows ≤ L) {N : ℕ} :
    ∀ (lg : List (QB L × Dig)) (s : ClsStmt Hdr) (j : Fin N) (o : MerkleOpening Dig Dig (ColR rows)),
      epxOpsS tag L h64 key domain hs hL rd d rows hr lg s j = some o → ∀ a ∈ o.col.1, a.Canon :=
  fun lg _ j o h => epxAtS_canon tag L h64 key domain hs hL rd d rows hr _ lg j.val o h

end Ext

/-! ## 2. IN-C's input closeness at S -/

section Term

variable (Hdr : Type) (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (hrS : 32 + 8 * 6 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (s : ClsStmt Hdr)

/-- **IN-C'S INPUT CLOSENESS ON A LOG, AT THE SALTED LEAF**: on all but at most `768` columns, all of them columns whose
salted opening the checked extractor `epxOpsS` finds in `lg` at `s.inRoot`, every row of the extracted matrix agrees
with a word of IN-C's input code. `StgClJ.CloseInJ` with `epxOps` replaced by `epxOpsS`. -/
def CloseInJS (lg : List (QB L × Dig)) : Prop :=
  let C := shdP_cin Hdr tag
  let eo := epxOpsS tag L h64 key domain hs hL abRdIn 11 6 hrS (N := 2 ^ 11) lg s
  CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX eo) (exU eo)

/-- **At the window prover `Ap.bind (ret ∘ f)` the closeness is the run prover's** (equal logs). -/
theorem closeInJS_ret {α β : Type} (Ap : OC (QB L) Dig α) (f : α → β) (G : QB L → Dig) :
    CloseInJS Hdr tag L h64 hrS key domain hs hL s (wLog (Ap.bind (fun a => OC.ret (f a))) G)
      ↔ CloseInJS Hdr tag L h64 hrS key domain hs hL s (Ap.runLog G).2 := by
  have h : wLog (Ap.bind (fun a => OC.ret (f a))) G = (Ap.runLog G).2 := cbRet_log Ap f G
  rw [h]

end Term

/-! ## 3. Non-vacuity -/

section Fx

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **Fixture.** At the empty log the salted extractor finds nothing (the descent's first lookup fails at height `> 0`,
and at height `0` the leaf lookup fails). -/
theorem fx_epxAtS_nil (rd : List UInt8 → Option Dig) (d rows : ℕ) (hr : 32 + 8 * rows ≤ L) (r : Dig) (j : ℕ) :
    epxAtS tag L h64 key domain hs hL rd d rows hr r [] j = none := by
  unfold epxAtS
  have hc : cutAt (absMOf L key domain hs hL rd) r ([] : List (QB L × Dig)) = [] := rfl
  rw [hc]
  have hn : sOpenX (saltedMerkleEncB tag L rows h64 hr) ([] : List (QB L × Dig)) d j r = none := by
    unfold sOpenX
    cases d with
    | zero => simp [sDescP, sLeaf, findPre]
    | succ d => simp [sDescP, sNode, findPre]
  rw [hn]
  rfl

/-- **Failure fixture.** At the empty log `CloseInJS` fails: the extracted column set is empty, and closeness at radius
`768` asks a set of at least `2^11 - 768` columns inside it. -/
theorem fx_closeInJS_nil (Hdr : Type) (hrS : 32 + 8 * 6 ≤ L) (s : ClsStmt Hdr) :
    ¬ CloseInJS Hdr tag L h64 hrS key domain hs hL s [] := by
  rintro ⟨S, hSX, hcard, -⟩
  have hX : exX (epxOpsS tag L h64 key domain hs hL abRdIn 11 6 hrS (N := 2 ^ 11) [] s) = ∅ := by
    unfold exX
    ext j
    simp [epxOpsS, fx_epxAtS_nil]
  have hS : S = ∅ := Finset.subset_empty.mp (hX ▸ hSX)
  have hc : Fintype.card (Fin (2 ^ 11)) ≤ S.card + 768 := hcard
  rw [hS, Finset.card_empty, Fintype.card_fin] at hc
  norm_num at hc

end Fx

/-- Premises: a query bound of at least `2^20` bytes (the deployed `hL20`). Honest: at the deployed salted encoding of the
input commitment (`6` rows), an opening logged in order is extracted (`SaltXJ.sOpenX_two`); control: at the empty log
`CloseInJS` fails (`fx_closeInJS_nil`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L
  honestAccepts L := (∀ (tag : MTag) (h64 : 64 ≤ L) (hrS : 32 + 8 * 6 ≤ L) (s ℓ sib root : Dig) (c : ColR 6),
      ℓ ≠ root →
        sOpenX (saltedMerkleEncB tag L 6 h64 hrS)
          [((saltedMerkleEncB tag L 6 h64 hrS).leafQ s c, ℓ), ((saltedMerkleEncB tag L 6 h64 hrS).nodeQ ℓ sib, root)]
          1 0 root = some ⟨c, s, [sib]⟩)
    ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
      (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hrS : 32 + 8 * 6 ≤ L)
      (s : ClsStmt Unit), ¬ CloseInJS Unit tag L h64 hrS key domain hs hL s []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), (le_rfl : 2 ^ 20 ≤ 2 ^ 20), fun tag h64 hrS s ℓ sib root c hne => sOpenX_two _ s c ℓ sib root hne,
    fun tag h64 key domain hs hL hrS s => fx_closeInJS_nil tag (2 ^ 20) h64 key domain hs hL Unit hrS s⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ
