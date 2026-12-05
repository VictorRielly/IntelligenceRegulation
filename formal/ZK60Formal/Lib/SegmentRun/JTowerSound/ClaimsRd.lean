/-
D102 step 7, lane J7 tower soundness, the claims reader by option (A) (finding 2026-12-05T05:26:19Z), piece A4
(session 14): **J's claims reader `clJ`, a function of the header chain alone, returns the executable's
accumulator on every accepted run.**

* `rdJ pr key domain off G o`: J's chain reading of an output under an oracle (the trace of J's verifier's
  operations through `M`'s end, `vSJ`, from the keyed start, read through `keyE`, as `seg1_state` reads the chain's
  block part); `rdJ_prefix` (it is a prefix of the reading of any longer run, e.g. through the bind).
* `ConsJ`: an oracle, an output and an accumulator are consistent with a header when `JAccW` holds for them and
  their reading is a prefix of the header.
* **`acc_eq_of_rd_prefix`**: two acceptances one of whose readings is a prefix of the other's have equal
  accumulators (A1b `allOpsM_prefix` + A2 `opTrace_prefix`/`ops_start`/`ops_same` + A3 `accW_eq`);
  **`consJ_acc_eq`** (uniqueness: every consistent triple of one header has the same accumulator).
* **`clJ`** (the accumulator of any consistent triple, by choice; `{}` when there is none) and **`clJ_run`**: on an
  acceptance whose reading is a prefix of the header, `clJ` returns its accumulator. `clJ` reads the header only,
  so `first_fs_adapt3`'s freeze premise holds for `xOfJ key labA labH s (clJ ..)` as for any header reader.

No probability bound. Witness `nonVacuity`: at the closure lane's fixture parameters `BlkRep.ncJP` (with a profile
`crPr`), no triple is consistent with the empty header (every reading has `M`'s `2S + 69` entries), so `clJ` returns
`{}` there: the reader's fallback branch is reached, and the consistency premise of `clJ_run` is not vacuous in the
sense that it can fail.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.TrAgree

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk

section Reader

variable {L : ℕ} {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **J's chain reading of an output under an oracle**: the trace of J's verifier's operations through `M`'s end
from the keyed start, read through `keyE`. -/
def rdJ (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (G : QB L → Dig) (o : JOut) :
    List (TItem × Dig) :=
  (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (vSJ pr o))).map (keyE key off)

/-- The reading is a prefix of the reading of any longer run (J's steps followed by any steps `Y`). -/
theorem rdJ_prefix (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (G : QB L → Dig) (o : JOut)
    (Y : List Link.Stp) :
    rdJ pr key domain off G o <+:
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (vSJ pr o ++ Y))).map (keyE key off) := by
  rw [Link.stpsOps_append, opTrace_append, List.map_append]
  exact List.prefix_append _ _

/-- **Consistency with a header**: `JAccW` holds for the oracle, output and accumulator, and their reading is a
prefix of the header. -/
def ConsJ (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (k hdrLen : ℕ)
    (hdr : List (TItem × Dig)) (x : (QB L → Dig) × JOut × Acc) : Prop :=
  (∃ bga rs, JAccW key domain J k hdrLen x.1 x.2.1 bga rs x.2.2) ∧ rdJ pr key domain off x.1 x.2.1 <+: hdr

theorem stpsOps_vSJ (o : JOut) :
    Link.stpsOps (vSJ pr o) = jAllOps J.P J.srcA J.srcH o ++ Link.stpsOps (Link.mStps pr.S o.2.maskOpen) := by
  rw [vSJ, Link.stpsOps_append, Link.stpsOps_opsStps]

/-- **Readings in prefix order give equal accumulators** (A1b + A2 + A3). -/
theorem acc_eq_of_rd_prefix (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (k hdrLen : ℕ)
    (G G' : QB L → Dig) (o o' : JOut) (bga bga' : Fp2 × Fp2 × Fp2) (rs rs' : List SlotRec) (acc acc' : Acc)
    (hW : JAccW key domain J k hdrLen G o bga rs acc) (hW' : JAccW key domain J k hdrLen G' o' bga' rs' acc')
    (h : rdJ pr key domain off G o <+: rdJ pr key domain off G' o') : acc' = acc := by
  have hp := map_prefix_of_inj _ (keyE_inj key off) _ _ h
  obtain ⟨Z, hX, htr⟩ := opTrace_prefix _ _ _ _ _ _ hp
  rw [stpsOps_vSJ, stpsOps_vSJ] at hX
  have hl : o.1.1.length = o'.1.1.length := by rw [hW.1.1, hW'.1.1]
  obtain ⟨h1, h2, h3, -⟩ := allOpsM_prefix J.P J.srcA J.srcH o o' pr.S Z hl hX.symm
  rw [stpsOps_vSJ] at htr
  have hs : jAllOps J.P J.srcA J.srcH o ++ Link.stpsOps (Link.mStps pr.S o.2.maskOpen)
      = (o.1.1 ++ jRootOpsA J.srcA o.2) ++ (([.squeeze, .squeeze, .squeeze] ++ jRootOpsH J.srcH o.2
        ++ fullOps J.P 0 o.2.slots) ++ Link.stpsOps (Link.mStps pr.S o.2.maskOpen)) := by
    simp only [jAllOps, jRootOps, List.append_assoc]
  rw [hs] at htr
  have hne : o.1.1 ++ jRootOpsA J.srcA o.2 ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [List.length_append, jRootOpsA_length] at this
    simp at this
  obtain ⟨op, a, hoa⟩ := List.exists_cons_of_ne_nil hne
  rw [hoa] at htr
  obtain ⟨hu, hrest⟩ := ops_start (liftH G) (liftH G') (Tr.newKeyed (liftH G) domain key)
    (Tr.newKeyed (liftH G') domain key) rfl rfl op a _ htr
  rw [← hoa] at hu hrest
  obtain ⟨-, -, htr'⟩ := ops_same (liftH G) (liftH G') _ _ _ hrest
  exact accW_eq key domain J k hdrLen G G' o o' bga bga' rs rs' acc acc' hW hW' h1.symm h2.symm h3.symm hu htr'

/-- **Uniqueness**: every triple consistent with one header has the same accumulator. -/
theorem consJ_acc_eq (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (k hdrLen : ℕ)
    (hdr : List (TItem × Dig)) (x x' : (QB L → Dig) × JOut × Acc) (hx : ConsJ pr key domain off k hdrLen hdr x)
    (hx' : ConsJ pr key domain off k hdrLen hdr x') : x.2.2 = x'.2.2 := by
  obtain ⟨⟨bga, rs, hW⟩, hp⟩ := hx
  obtain ⟨⟨bga', rs', hW'⟩, hp'⟩ := hx'
  rcases le_total (rdJ pr key domain off x.1 x.2.1).length (rdJ pr key domain off x'.1 x'.2.1).length with hle | hle
  · exact (acc_eq_of_rd_prefix pr key domain off k hdrLen _ _ _ _ _ _ _ _ _ _ hW hW'
      (List.prefix_of_prefix_length_le hp hp' hle)).symm
  · exact acc_eq_of_rd_prefix pr key domain off k hdrLen _ _ _ _ _ _ _ _ _ _ hW' hW
      (List.prefix_of_prefix_length_le hp' hp hle)

/-- **J's claims reader** (option (A)): the accumulator of any oracle and output consistent with the header (by
choice), `{}` when there is none. It reads the header only. -/
noncomputable def clJ (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (k hdrLen : ℕ)
    (hdr : List (TItem × Dig)) : Acc :=
  haveI := Classical.propDecidable (∃ x : (QB L → Dig) × JOut × Acc, ConsJ pr key domain off k hdrLen hdr x)
  if h : ∃ x : (QB L → Dig) × JOut × Acc, ConsJ pr key domain off k hdrLen hdr x then (Classical.choose h).2.2
  else {}

/-- **The reader returns the executable's accumulator** on every acceptance whose reading is a prefix of the
header. -/
theorem clJ_run (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (k hdrLen : ℕ)
    (hdr : List (TItem × Dig)) (G : QB L → Dig) (o : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hW : JAccW key domain J k hdrLen G o bga rs acc) (hp : rdJ pr key domain off G o <+: hdr) :
    clJ (L := L) pr key domain off k hdrLen hdr = acc := by
  have hx : ConsJ pr key domain off k hdrLen hdr (G, o, acc) := ⟨⟨bga, rs, hW⟩, hp⟩
  have hex : ∃ x : (QB L → Dig) × JOut × Acc, ConsJ pr key domain off k hdrLen hdr x := ⟨_, hx⟩
  unfold clJ
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact consJ_acc_eq pr key domain off k hdrLen hdr _ _ (Classical.choose_spec hex) hx

/-- No triple is consistent with the empty header: every reading has `M`'s entries. -/
theorem not_consJ_nil (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (k hdrLen : ℕ)
    (x : (QB L → Dig) × JOut × Acc) : ¬ ConsJ pr key domain off k hdrLen [] x := by
  rintro ⟨-, hp⟩
  have h0 := congrArg List.length (List.prefix_nil.mp hp)
  rw [rdJ, List.length_map, opTrace_length, stpsOps_vSJ, List.length_append, Link.stpsOps_mStps_length] at h0
  simp at h0

/-- The reader at the empty header is `{}`. -/
theorem clJ_nil (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (k hdrLen : ℕ) :
    clJ (L := L) pr key domain off k hdrLen [] = {} := by
  unfold clJ
  rw [dite_eq_right_of_eq_false (eq_false (fun ⟨x, hx⟩ => not_consJ_nil pr key domain off k hdrLen x hx))]

end Reader

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.ClaimsRd

open ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (ncJP)

/-- The fixture's `M` profile at the closure lane's fixture parameters: `S = 0`, an empty header. -/
def crPr : JMProf ncJP := ⟨MTag.legacy, 0, 0, 0, by norm_num, by decide, by decide⟩

/-- The component's non-vacuity (gate convention): at `ncJP`/`crPr` (`L = 256`, no key, zero offset) no triple is
consistent with the empty header, and the reader returns `{}` there (its fallback branch). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ x : (QB 256 → Dig) × JOut × Acc, ¬ ConsJ crPr none [] (fun _ => 0) 0 0 [] x
  honestAccepts _ := clJ (L := 256) crPr none [] (fun _ => 0) 0 0 [] = {}

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), not_consJ_nil crPr none [] (fun _ => 0) 0 0, clJ_nil crPr none [] (fun _ => 0) 0 0⟩

end ZK60.Lib.SegmentRun.JTowerSound.ClaimsRd
