/-
Route (b1), piece [D], joint census: the selected terminal's refusal and its public fields do not depend on the
private data.

`OwnedSlot.terminalFor plane p rho es` is the selected terminal of a joint site (`p` the selected private table,
`rho` the slot point, `es` the slot's round challenges, `plane` the site's data plane of the sealed source). Its only
refusals are `es[p.extRound]?` (the challenge count) and `evalPlaneTable`'s guards, which read the point's length and
the plane's LENGTH, never a word. The joint planes all have the same length (`sourcePlane_length`: the sealed message
has `planes * width` words, so each plane has `width`). Hence:

* **`terminalFor_isSome`**: at two planes of the same length the terminal exists at both or at neither;
* **`terminalFor_public`**: when both exist, they agree on the slices, the log, the point and the three challenge
  lists (everything but `eval`), so the census's `hpubJ` (`SameChallenges`) holds by construction;
* **`terminalFor_sourcePlane`**: both facts at two prepared sources.

So a failed `terminalFor` is a function of the challenges and the public table only: no data-dependent refusal here.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a one-word table the plane evaluation exists at `[0]` and agrees in
existence at `[1]`; failure control: the empty plane refuses.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDSched

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDTerm

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (evalPlaneTable terminalFor sourcePlane)

/-- `evalPlaneTable` refuses at one plane iff it refuses at any plane of the same length. -/
theorem evalPlaneTable_isSome (plane plane' : List Fp) (h : plane.length = plane'.length) (p : Priv)
    (point : List Fp2) :
    (evalPlaneTable plane p point).isSome = (evalPlaneTable plane' p point).isSome := by
  unfold evalPlaneTable
  rw [h]
  dsimp only
  split_ifs <;> simp only [Option.isSome_some, Option.isSome_none]

/-- `terminalFor` exists iff its challenge is present and the plane evaluation exists. -/
theorem terminalFor_isSome_eq (plane : List Fp) (p : Priv) (rho es : List Fp2) :
    (terminalFor plane p rho es).isSome =
      ((es[p.extRound]?).isSome && (evalPlaneTable plane p (claimPoint p rho)).isSome) := by
  unfold terminalFor
  cases he : es[p.extRound]? with
  | none => simp only [Option.bind_eq_bind, Option.bind_none, Option.isSome_none, Bool.false_and]
  | some e =>
    cases hv : evalPlaneTable plane p (claimPoint p rho) with
    | none => simp only [Option.bind_eq_bind, Option.bind_some, hv, Option.bind_none, Option.isSome_none,
        Bool.and_false]
    | some ev => simp only [Option.bind_eq_bind, Option.bind_some, hv, Option.isSome_some, Bool.and_self]

/-- **The selected terminal exists at both planes or at neither** (equal lengths). -/
theorem terminalFor_isSome (plane plane' : List Fp) (h : plane.length = plane'.length) (p : Priv)
    (rho es : List Fp2) :
    (terminalFor plane p rho es).isSome = (terminalFor plane' p rho es).isSome := by
  rw [terminalFor_isSome_eq, terminalFor_isSome_eq, evalPlaneTable_isSome plane plane' h]

/-- **Two existing terminals agree on everything but the evaluation.** -/
theorem terminalFor_public (plane plane' : List Fp) (p : Priv) (rho es : List Fp2) (T T' : SelectedTerminal)
    (hT : terminalFor plane p rho es = some T) (hT' : terminalFor plane' p rho es = some T') :
    T.slices = T'.slices ∧ T.log = T'.log ∧ T.point = T'.point ∧ T.before = T'.before ∧ T.own = T'.own ∧
      T.after = T'.after := by
  unfold terminalFor at hT hT'
  cases he : es[p.extRound]? with
  | none => rw [he] at hT; cases hT
  | some e =>
    rw [he] at hT hT'
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hT hT'
    obtain ⟨ev, _, rfl⟩ := hT
    obtain ⟨ev', _, rfl⟩ := hT'
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every joint plane of a prepared source has `width` words. -/
theorem sourcePlane_length (P : PreparedPairSource) (site : ℕ) (hs : site < sites) :
    (sourcePlane P site).length = width := by
  have hr : siteRow site < planes := by
    simp only [siteRow, sites] at hs ⊢
    omega
  have hmul : (siteRow site + 1) * width ≤ planes * width :=
    Nat.mul_le_mul_right width (Nat.succ_le_of_lt hr)
  unfold sourcePlane
  rw [List.length_take, List.length_drop, P.messageLength]
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- **At two prepared sources** the site's terminal exists at both or neither, and agrees on its public fields. -/
theorem terminalFor_sourcePlane (P P' : PreparedPairSource) (site : ℕ) (hs : site < sites) (p : Priv)
    (rho es : List Fp2) :
    (terminalFor (sourcePlane P site) p rho es).isSome = (terminalFor (sourcePlane P' site) p rho es).isSome ∧
      ∀ T T', terminalFor (sourcePlane P site) p rho es = some T →
        terminalFor (sourcePlane P' site) p rho es = some T' →
          T.before = T'.before ∧ T.own = T'.own ∧ T.after = T'.after :=
  ⟨terminalFor_isSome _ _ (by rw [sourcePlane_length P site hs, sourcePlane_length P' site hs]) p rho es,
    fun T T' hT hT' =>
      let h := terminalFor_public _ _ p rho es T T' hT hT'
      ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-! ## Non-vacuity -/

/-- A one-word table read at the empty point. -/
def nvPriv : Priv := ⟨.inp, [(0, Fp2.one)], 0, [], 0, 0⟩

theorem nv_some : (evalPlaneTable [Fp.zero] nvPriv []).isSome = true := by
  unfold evalPlaneTable
  dsimp only
  rw [if_neg (by decide)]
  rfl

theorem nv_none : (evalPlaneTable [] nvPriv []).isSome = false := by
  unfold evalPlaneTable
  dsimp only
  rw [if_pos (by decide)]
  rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ([Fp.zero] : List Fp).length = ([Fp.one] : List Fp).length
  honestAccepts _ :=
    (evalPlaneTable [Fp.zero] nvPriv []).isSome = true ∧
    (evalPlaneTable [Fp.zero] nvPriv []).isSome = (evalPlaneTable [Fp.one] nvPriv []).isSome ∧
    (evalPlaneTable [] nvPriv []).isSome = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, nv_some, evalPlaneTable_isSome [Fp.zero] [Fp.one] rfl nvPriv [], nv_none⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDTerm
