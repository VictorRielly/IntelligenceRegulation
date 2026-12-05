/-
D102 step 7, lane J7 tower soundness, the claims reader by option (A) (finding 2026-12-05T05:26:19Z), pieces A1b
and A2 (session 14): **J's block operations through `M` parse uniquely, and equal chain readings give equal
operations and equal transcript runs.**

* A1b: `jRootOps_cancel` (J's sixteen root operations have a fixed length), `mHead_mStps`, `mHead_append` (`M`'s
  operations, with anything after them, start like `M`), **`allOpsM_prefix`**: when the operations of one output
  through `M`'s end, followed by any `Z`, are another's (headers of equal length), the headers, the root operations
  and the slot proofs are equal.
* A2: `opOfT`, `opTrace_ops` (a trace determines its operations), `keyT_inj`, `keyE_inj`, `map_prefix_of_inj`,
  **`opTrace_prefix`** (a trace that is a prefix of another's: the operations extend, the traces agree on the
  shorter list); the transcript steps `ab_step`, `sq_step` (equal trace entries give equal transcripts, from any two
  starts with the same key and counter), **`ops_same`** (equal traces from one transcript: equal runs, and equal
  traces of every part), **`ops_start`** (the same from two starts that differ only in the state, once a first
  operation has run).

No probability bound. Witness `nonVacuity`: `ops_same`'s premise holds with two different hash functions that agree
on the one query of a one-absorb list (the constant functions), and `keyT` separates an absorb from a squeeze.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.SlotParse
import ZK60Formal.Lib.SegmentRun.JTowerSound.NestOps
import ZK60Formal.JBlockM

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk

/-! ## A1b. J's operations through `M`'s end -/

section HdrParse

/-- J's sixteen root operations followed by anything parse: equal lists give equal root operations and tails. -/
theorem jRootOps_cancel (sA sH : SrcShape) (c c' : Core) (X X' : List Op)
    (h : jRootOps sA sH c ++ X = jRootOps sA sH c' ++ X') : jRootOps sA sH c = jRootOps sA sH c' ∧ X = X' :=
  List.append_inj h (by rw [jRootOps_length, jRootOps_length])

/-- Equal root operations give equal `absorb_source(A)`-and-`M` parts and equal `absorb_source(H)` parts. -/
theorem jRootOps_parts (sA sH : SrcShape) (c c' : Core) (h : jRootOps sA sH c = jRootOps sA sH c') :
    jRootOpsA sA c = jRootOpsA sA c' ∧ jRootOpsH sH c = jRootOpsH sH c' := by
  unfold jRootOps at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [jRootOpsA_length, jRootOpsA_length])
  exact ⟨h1, List.append_cancel_left h2⟩

/-- **`M`'s operations start with one squeeze, then the `mask-q` absorb.** -/
theorem mHead_mStps (S : ℕ) (mo : Block.MaskOpening) : MHead (Link.stpsOps (Link.mStps S mo)) :=
  ⟨mo.q.flatMap Fp2.toBytes, Link.stpsOps ([Link.Stp.sq (2 * S + 2), .ab labMaskProx (mo.prox.flatMap Fp2.toBytes)]
    ++ [Link.Stp.sq 64]), by
      rw [Link.mStps, Link.mPre, List.cons_append, List.cons_append, Link.stpsOps_cons, Link.stpsOps_cons]
      rfl⟩

/-- `MHead` survives anything appended. -/
theorem mHead_append (M Z : List Op) (h : MHead M) : MHead (M ++ Z) := by
  obtain ⟨b, rest, rfl⟩ := h
  exact ⟨b, rest ++ Z, rfl⟩

/-- **J's operations through `M`'s end parse uniquely** (A1b): when one output's operations through `M`'s end,
followed by any `Z`, are another's, and the headers have equal length, the headers, the root operations and the slot
proofs are equal (and `M`'s operations with `Z` are the other's `M` operations). -/
theorem allOpsM_prefix (P : BlockParams) (sA sH : SrcShape) (o o' : JOut) (S : ℕ) (Z : List Op)
    (hl : o.1.1.length = o'.1.1.length)
    (h : jAllOps P sA sH o ++ Link.stpsOps (Link.mStps S o.2.maskOpen) ++ Z
      = jAllOps P sA sH o' ++ Link.stpsOps (Link.mStps S o'.2.maskOpen)) :
    o.1.1 = o'.1.1 ∧ jRootOps sA sH o.2 = jRootOps sA sH o'.2 ∧ o.2.slots = o'.2.slots
      ∧ Link.stpsOps (Link.mStps S o.2.maskOpen) ++ Z = Link.stpsOps (Link.mStps S o'.2.maskOpen) := by
  unfold jAllOps at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  obtain ⟨h3, h4⟩ := jRootOps_cancel sA sH o.2 o'.2 _ _ h2
  obtain ⟨h5, h6⟩ := fullOps_inj P 0 o.2.slots o'.2.slots _ _ (mHead_append _ Z (mHead_mStps S _))
    (mHead_mStps S _) h4
  exact ⟨h1, h3, h5, h6⟩

end HdrParse

/-! ## A2. Chain readings, operations and transcript runs -/

section Trace

/-- The operation of a code item. -/
def opOfT : TItem → Op
  | .absorb l x => .absorb l x
  | .squeeze _ => .squeeze

/-- **A trace determines its operations.** -/
theorem opTrace_ops (H : HIn → Dig) : ∀ (t : Tr) (ops : List Op), (opTrace H t ops).map (fun e => opOfT e.1) = ops
  | _, [] => rfl
  | t, .absorb l x :: ops => by
    rw [opTrace, List.map_cons, opTrace_ops H (t.absorb H l x) ops]
    rfl
  | t, .squeeze :: ops => by
    rw [opTrace, List.map_cons, opTrace_ops H (t.squeeze H).2 ops]
    rfl

/-- `keyT` is injective (for one key and offset). -/
theorem keyT_inj (k : Option Dig) (off : Option Dig → UInt64) : Function.Injective (keyT k off) := by
  intro a b h
  cases a with
  | absorb l x =>
    cases b with
    | absorb l' x' =>
      simp only [keyT, TItem.absorb.injEq] at h
      rw [List.append_cancel_left h.1, h.2]
    | squeeze c => simp [keyT] at h
  | squeeze c =>
    cases b with
    | absorb l' x' => simp [keyT] at h
    | squeeze c' =>
      simp only [keyT, TItem.squeeze.injEq] at h
      rw [(UInt64.add_left_inj _).mp h]

/-- `keyE` is injective (for one key and offset). -/
theorem keyE_inj (k : Option Dig) (off : Option Dig → UInt64) : Function.Injective (keyE k off) := by
  intro a b h
  simp only [keyE, Prod.mk.injEq] at h
  exact Prod.ext (keyT_inj k off h.1) h.2

/-- A prefix of mapped lists, under an injective map, is a prefix of the lists. -/
theorem map_prefix_of_inj {α β : Type} (f : α → β) (hf : Function.Injective f) (l l' : List α)
    (h : l.map f <+: l'.map f) : l <+: l' := by
  have hlen : l.length ≤ l'.length := by
    have := h.length_le
    simpa only [List.length_map] using this
  have ht : (l'.take l.length).map f = l.map f := by
    rw [List.map_take]
    obtain ⟨r, hr⟩ := h
    rw [← hr, List.take_left' (List.length_map _)]
  have e := (List.map_injective_iff.mpr hf) ht
  rw [← e]
  exact List.take_prefix _ _

/-- **A trace that is a prefix of another's**: the operations extend, and the traces agree on the shorter list. -/
theorem opTrace_prefix (H H' : HIn → Dig) (t t' : Tr) (X X' : List Op) (h : opTrace H t X <+: opTrace H' t' X') :
    ∃ Z, X' = X ++ Z ∧ opTrace H t X = opTrace H' t' X := by
  obtain ⟨R, hR⟩ := h
  have hX : X' = X ++ R.map (fun e => opOfT e.1) := by
    have := congrArg (List.map (fun e : TItem × Dig => opOfT e.1)) hR
    rw [opTrace_ops, List.map_append, opTrace_ops] at this
    exact this.symm
  refine ⟨_, hX, ?_⟩
  rw [hX, opTrace_append] at hR
  exact (List.append_inj hR (by rw [opTrace_length, opTrace_length])).1

/-- **An absorb's trace entry**: equal entries from two transcripts with the same key and counter give equal
transcripts after the absorb, and the rest of the traces agree from there. -/
theorem ab_step (H H' : HIn → Dig) (t t' : Tr) (l x : List UInt8) (ops : List Op) (hk : t.key = t'.key)
    (hc : t.counter = t'.counter) (h : opTrace H t (.absorb l x :: ops) = opTrace H' t' (.absorb l x :: ops)) :
    t.absorb H l x = t'.absorb H' l x ∧ opTrace H (t.absorb H l x) ops = opTrace H' (t.absorb H l x) ops := by
  simp only [opTrace, List.cons.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨-, hs⟩, hr⟩ := h
  have e : t.absorb H l x = t'.absorb H' l x := by
    obtain ⟨s, c, k⟩ := t
    obtain ⟨s', c', k'⟩ := t'
    dsimp only at hk hc
    subst hk hc
    simp only [Tr.absorb] at hs ⊢
    rw [hs]
  rw [← e] at hr
  exact ⟨e, hr⟩

/-- **A squeeze's trace entry**: equal entries from two transcripts with the same key and counter give equal
squeezes (output and transcript), and the rest of the traces agree from there. -/
theorem sq_step (H H' : HIn → Dig) (t t' : Tr) (ops : List Op) (hk : t.key = t'.key) (hc : t.counter = t'.counter)
    (h : opTrace H t (.squeeze :: ops) = opTrace H' t' (.squeeze :: ops)) :
    t.squeeze H = t'.squeeze H' ∧ opTrace H (t.squeeze H).2 ops = opTrace H' (t.squeeze H).2 ops := by
  simp only [opTrace, List.cons.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨-, hs⟩, hr⟩ := h
  have e : t.squeeze H = t'.squeeze H' := by
    obtain ⟨s, c, k⟩ := t
    obtain ⟨s', c', k'⟩ := t'
    dsimp only at hk hc
    subst hk hc
    simp only [Tr.squeeze] at hs ⊢
    rw [hs]
  rw [← e] at hr
  exact ⟨e, hr⟩

/-- **Equal traces from one transcript** (two hash functions): the runs of every prefix are equal, and the traces
of the prefix and of the rest agree. -/
theorem ops_same (H H' : HIn → Dig) : ∀ (t : Tr) (a b : List Op), opTrace H t (a ++ b) = opTrace H' t (a ++ b) →
    runOps H t a = runOps H' t a ∧ opTrace H (runOps H t a) b = opTrace H' (runOps H t a) b
      ∧ opTrace H t a = opTrace H' t a
  | t, [], b, h => ⟨rfl, h, rfl⟩
  | t, .absorb l x :: a, b, h => by
    rw [List.cons_append] at h
    obtain ⟨e, hr⟩ := ab_step H H' t t l x (a ++ b) rfl rfl h
    obtain ⟨h1, h2, h3⟩ := ops_same H H' (t.absorb H l x) a b hr
    refine ⟨?_, h2, ?_⟩
    · show runOps H (t.absorb H l x) a = runOps H' (t.absorb H' l x) a
      rw [← e]
      exact h1
    · show (TItem.absorb l x, (t.absorb H l x).state) :: opTrace H (t.absorb H l x) a
        = (TItem.absorb l x, (t.absorb H' l x).state) :: opTrace H' (t.absorb H' l x) a
      rw [← e, h3]
  | t, .squeeze :: a, b, h => by
    rw [List.cons_append] at h
    obtain ⟨e, hr⟩ := sq_step H H' t t (a ++ b) rfl rfl h
    obtain ⟨h1, h2, h3⟩ := ops_same H H' (t.squeeze H).2 a b hr
    refine ⟨?_, h2, ?_⟩
    · show runOps H (t.squeeze H).2 a = runOps H' (t.squeeze H').2 a
      rw [← e]
      exact h1
    · show (TItem.squeeze t.counter, (t.squeeze H).1) :: opTrace H (t.squeeze H).2 a
        = (TItem.squeeze t.counter, (t.squeeze H').1) :: opTrace H' (t.squeeze H').2 a
      rw [← e, h3]

/-- **Equal traces from two starts with the same key and counter** (the states may differ: the start state is not
a chain entry): once a first operation has run, the runs are equal and the rest's traces agree. -/
theorem ops_start (H H' : HIn → Dig) (t t' : Tr) (hk : t.key = t'.key) (hc : t.counter = t'.counter)
    (op : Op) (a b : List Op) (h : opTrace H t (op :: a ++ b) = opTrace H' t' (op :: a ++ b)) :
    runOps H t (op :: a) = runOps H' t' (op :: a)
      ∧ opTrace H (runOps H t (op :: a)) b = opTrace H' (runOps H t (op :: a)) b := by
  cases op with
  | absorb l x =>
    rw [List.cons_append] at h
    obtain ⟨e, hr⟩ := ab_step H H' t t' l x (a ++ b) hk hc h
    obtain ⟨h1, h2, -⟩ := ops_same H H' (t.absorb H l x) a b hr
    refine ⟨?_, h2⟩
    show runOps H (t.absorb H l x) a = runOps H' (t'.absorb H' l x) a
    rw [← e]
    exact h1
  | squeeze =>
    rw [List.cons_append] at h
    obtain ⟨e, hr⟩ := sq_step H H' t t' (a ++ b) hk hc h
    obtain ⟨h1, h2, -⟩ := ops_same H H' (t.squeeze H).2 a b hr
    refine ⟨?_, h2⟩
    show runOps H (t.squeeze H).2 a = runOps H' (t'.squeeze H').2 a
    rw [← e]
    exact h1

end Trace

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.HdrParse

open ZK60.Exec ZK60.Exec.Block ZK60.Lib.SegmentRun.JTower

/-- The fixture's start transcript: the zero state, counter `0`, no key. -/
def nvT : Tr := ⟨⟨List.replicate 32 0, by simp⟩, 0, none⟩

/-- The fixture's two hash functions: constant, both the zero digest (they differ as functions only in name; the
premise is about their answers). -/
def nvH0 : HIn → Dig := fun _ => ⟨List.replicate 32 0, by simp⟩

/-- The component's non-vacuity (gate convention): `ops_same`'s premise holds on a one-absorb list (two traces of
the absorb `[7]` under `[1]`), so its conclusion is reached; `keyT` separates an absorb from a squeeze. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := opTrace nvH0 nvT ([Op.absorb [7] [1]] ++ []) = opTrace nvH0 nvT ([Op.absorb [7] [1]] ++ [])
  honestAccepts _ := runOps nvH0 nvT [Op.absorb [7] [1]] = runOps nvH0 nvT [Op.absorb [7] [1]]
    ∧ keyT none (fun _ => 0) (.absorb [7] [1]) ≠ keyT none (fun _ => 0) (.squeeze 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, ⟨(ops_same nvH0 nvH0 nvT [Op.absorb [7] [1]] [] rfl).1, by simp [keyT]⟩⟩

end ZK60.Lib.SegmentRun.JTowerSound.HdrParse
