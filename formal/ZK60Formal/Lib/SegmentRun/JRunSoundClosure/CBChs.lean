/-
D102 step 7, J7 closure B (the coordinator's 12:48:33Z ruling on FINDING 15, item (1)): **the run chain listed as the
replay's own chain, and every block window's heads an item prefix of it**, for `hwin` at the replay's chains and
`BvJ.hB_pfx`'s `hpfx`.

`CBHdr.parseR` is all-or-nothing: when the whole operation list has no well-stepped parse (a run stopped inside a wide
squeeze run) it returns the single steps, and a block window's wide-step heads are then NOT a prefix. The run chain is
therefore read as the parse of the LONGEST well-stepped prefix of the run's operations:

* **`stpOK_pfx`** (well-stepped parses of comparable operation lists are comparable: the parse is left-determined);
* `lpN` (the longest prefix with a well-stepped parse, `Nat.findGreatest`), **`lpParse`** (its parse), `lpParse_ok`,
  `lpParse_ops`;
* **`lp_pfx`**: every well-stepped parse of a prefix of the operations is a prefix of `lpParse`;
* `runHd` (the run chain's heads: the lifted step heads of `lpParse`), **`heads_lp_pfx`** (the lifted step heads of any
  well-stepped parse of a prefix of the operations are a prefix of `runHd`), **`headsRB_pfx`** (a bounded block
  window's heads `CBBRB.headsRB` are a prefix of `runHd` of the run's operations whenever the block's parse
  `Zh jo ++ ownStps pr jo` is well stepped and its operations are a prefix of the run's: on any other output the
  guard makes them `[]`, also a prefix), `items_runHd_pfx` (the item form `BvJ.hB_pfx` reads).

Named premises (none carrying a conclusion): the block's parse is well stepped and its operations are a prefix of the
run's operations (`hok`, `hpre`), properties of one output.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `CBHdr.fxPW` (width `2` at counter `0`, else `1`) three squeezes have
the well-stepped parse `[sq 2, sq 1]`, so `[sq 2]` is a prefix of `lpParse` (`fxLp_pfx`); failure fixture `fxLp_fail`:
the two squeezes and an absorb `[sq, sq, ab]` stopped after one squeeze, `[sq]`, have no well-stepped parse at
counter `0`, so `parseR` returns the single step `[sq 1]`, which does NOT extend `[sq 2]` (the plain `parseR` of the
whole list does not give `hwin`). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBPfx
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (parseR parseR_eq parseR_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (ownStps)

/-! ## 1. Well-stepped parses are left-determined -/

section Pfx

/-- **Well-stepped parses of comparable operation lists are comparable.** -/
theorem stpOK_pfx (W : UInt64 → ℕ) : ∀ (c : UInt64) (Z1 Z2 : List Link.Stp), Link.StpOK W c Z1 →
    Link.StpOK W c Z2 → Link.stpsOps Z1 <+: Link.stpsOps Z2 → Z1 <+: Z2
  | _, [], _, _, _, _ => List.nil_prefix
  | _, .ab l x :: Z1, [], _, _, he => by
    simp [Link.stpsOps_cons, Link.stpsOps_nil, Link.Stp.ops] at he
  | c, .ab l x :: Z1, .ab l' x' :: Z2, h1, h2, he => by
    rw [Link.stpsOps_cons, Link.stpsOps_cons] at he
    simp only [Link.Stp.ops, List.singleton_append, List.cons_prefix_cons, Op.absorb.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, he⟩ := he
    exact List.cons_prefix_cons.mpr ⟨rfl, stpOK_pfx W c Z1 Z2 h1 h2 he⟩
  | c, .ab l x :: Z1, .sq m :: Z2, _, h2, he => by
    obtain ⟨-, hm, -⟩ := h2
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [Link.stpsOps_cons, Link.Stp.ops, List.replicate_succ, List.cons_prefix_cons] at he
  | c, .sq n :: Z1, [], h1, _, he => by
    obtain ⟨-, hn, -⟩ := h1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [Link.stpsOps_cons, Link.stpsOps_nil, Link.Stp.ops, List.replicate_succ] at he
  | c, .sq n :: Z1, .ab l x :: Z2, h1, _, he => by
    obtain ⟨-, hn, -⟩ := h1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [Link.stpsOps_cons, Link.Stp.ops, List.replicate_succ, List.cons_prefix_cons] at he
  | c, .sq n :: Z1, .sq m :: Z2, h1, h2, he => by
    obtain ⟨hn1, -, h1⟩ := h1
    obtain ⟨hm1, -, h2⟩ := h2
    have e : n = m := hn1.symm.trans hm1
    subst e
    rw [Link.stpsOps_cons, Link.stpsOps_cons, List.prefix_append_right_inj] at he
    exact List.cons_prefix_cons.mpr ⟨rfl, stpOK_pfx W _ Z1 Z2 h1 h2 he⟩

/-- The prefixes of `ops` with a well-stepped parse. -/
def HasP (W : UInt64 → ℕ) (ops : List Op) (n : ℕ) : Prop :=
  ∃ Z : List Link.Stp, Link.stpsOps Z = ops.take n ∧ Link.StpOK W 0 Z

theorem hasP_zero (W : UInt64 → ℕ) (ops : List Op) : HasP W ops 0 :=
  ⟨[], by rw [List.take_zero]; rfl, trivial⟩

open Classical in
/-- **The longest prefix of `ops` with a well-stepped parse.** -/
noncomputable def lpN (W : UInt64 → ℕ) (ops : List Op) : ℕ :=
  Nat.findGreatest (HasP W ops) ops.length

/-- **The parse of the longest well-stepped prefix.** -/
noncomputable def lpParse (W : UInt64 → ℕ) (ops : List Op) : List Link.Stp :=
  parseR W (ops.take (lpN W ops))

theorem lpN_spec (W : UInt64 → ℕ) (ops : List Op) : HasP W ops (lpN W ops) := by
  classical
  unfold lpN
  exact Nat.findGreatest_spec (Nat.zero_le _) (hasP_zero W ops)

theorem lpParse_ok (W : UInt64 → ℕ) (ops : List Op) : Link.StpOK W 0 (lpParse W ops) := by
  obtain ⟨Z, hZ, hok⟩ := lpN_spec W ops
  unfold lpParse
  rw [parseR_eq W _ Z hZ hok]
  exact hok

theorem lpParse_ops (W : UInt64 → ℕ) (ops : List Op) : Link.stpsOps (lpParse W ops) <+: ops := by
  unfold lpParse
  rw [parseR_ops]
  exact List.take_prefix _ _

/-- **Every well-stepped parse of a prefix of the operations is a prefix of `lpParse`.** -/
theorem lp_pfx (W : UInt64 → ℕ) (ops : List Op) (Z1 : List Link.Stp) (hok : Link.StpOK W 0 Z1)
    (hp : Link.stpsOps Z1 <+: ops) : Z1 <+: lpParse W ops := by
  classical
  have ht : ops.take (Link.stpsOps Z1).length = Link.stpsOps Z1 := (List.prefix_iff_eq_take.mp hp).symm
  have hP : HasP W ops (Link.stpsOps Z1).length := ⟨Z1, ht.symm, hok⟩
  have hle : (Link.stpsOps Z1).length ≤ lpN W ops := by
    unfold lpN
    exact Nat.le_findGreatest hp.length_le hP
  refine stpOK_pfx W 0 Z1 _ hok (lpParse_ok W ops) ?_
  obtain ⟨Z, hZ, hokZ⟩ := lpN_spec W ops
  have e : lpParse W ops = Z := by
    unfold lpParse
    exact parseR_eq W _ Z hZ hokZ
  have h3 : (ops.take (lpN W ops)).take (Link.stpsOps Z1).length = ops.take (Link.stpsOps Z1).length := by
    rw [List.take_take, Nat.min_eq_left hle]
  rw [e, hZ, ← ht, ← h3]
  exact List.take_prefix _ _

end Pfx

/-! ## 2. The run chain's heads -/

section Run

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)

/-- **The run chain's heads**: the lifted step heads of the longest well-stepped prefix's parse. -/
noncomputable def runHd (kS : Option Dig) (hk : Ks kS) (W : UInt64 → ℕ) (ops : List Op) : List (ItF R Ks L) :=
  liftF R Ks L kS hk (Link.stpHeads 0 (lpParse W ops))

/-- **The lifted step heads of a well-stepped parse of a prefix are a prefix of the run chain's heads.** -/
theorem heads_lp_pfx (kS : Option Dig) (hk : Ks kS) (W : UInt64 → ℕ) (ops : List Op) (Z1 : List Link.Stp)
    (hok : Link.StpOK W 0 Z1) (hp : Link.stpsOps Z1 <+: ops) :
    liftF R Ks L kS hk (Link.stpHeads 0 Z1) <+: runHd R Ks L kS hk W ops := by
  obtain ⟨t, ht⟩ := lp_pfx W ops Z1 hok hp
  unfold runHd
  rw [← ht]
  obtain ⟨u, hu⟩ := CBPfx.stpHeads_pfx 0 Z1 t
  rw [← hu]
  exact CBPfx.liftF_pfx R Ks L kS hk _ _

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **A bounded block window's heads are a prefix of the run chain's heads** when the block's parse is well stepped and
its operations are a prefix of the run's (on any other output the guard gives `[]`). -/
theorem headsRB_pfx (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
    (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH sI eI : ℕ) (jo : JOut)
    (ops : List Op)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Zh jo ++ ownStps pr jo))
    (hpre : Link.stpsOps (Zh jo ++ ownStps pr jo) <+: ops) :
    CBBRB.headsRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo
      <+: runHd R Ks L kB hk (fun c => Wf (c + o)) ops := by
  classical
  unfold CBBRB.headsRB
  split_ifs
  · exact heads_lp_pfx R Ks L kB hk _ ops _ hok hpre
  · exact List.nil_prefix

/-- The item form (`BvJ.hB_pfx`'s `hpfx`). -/
theorem items_runHd_pfx (S : Steps (ItF R Ks L)) {hd : List (ItF R Ks L)} (kS : Option Dig) (hk : Ks kS)
    (W : UInt64 → ℕ) (ops : List Op) (h : hd <+: runHd R Ks L kS hk W ops) :
    hd.flatMap S.items <+: (runHd R Ks L kS hk W ops).flatMap S.items :=
  CBPfx.items_pfx S h

end Run

/-! ## Non-vacuity -/

section NonVac

theorem fxLp_ok : Link.StpOK CBHdr.fxPW 0 [Link.Stp.sq 2, Link.Stp.sq 1] := ⟨rfl, by decide, rfl, by decide, trivial⟩

/-- **`[sq 2]` is a prefix of the longest well-stepped parse of three squeezes.** -/
theorem fxLp_pfx : [Link.Stp.sq 2] <+: lpParse CBHdr.fxPW [Op.squeeze, Op.squeeze, Op.squeeze] :=
  lp_pfx CBHdr.fxPW _ [Link.Stp.sq 2] CBHdr.fxP_ok ⟨[Op.squeeze], rfl⟩

/-- **Failure fixture**: one squeeze has no well-stepped parse at counter `0` (width `2` there), so `parseR` gives the
single step `[sq 1]`, which does not extend `[sq 2]`. -/
theorem fxLp_fail : parseR CBHdr.fxPW [Op.squeeze] = [Link.Stp.sq 1] ∧ ¬ [Link.Stp.sq 2] <+: [Link.Stp.sq 1] := by
  refine ⟨?_, by simp⟩
  unfold parseR
  rw [dite_eq_right]
  · rfl
  · rintro ⟨Z, hZ, hok⟩
    match Z, hZ, hok with
    | .sq n :: Z', hZ, hok =>
      obtain ⟨h1, -, -⟩ := hok
      have h2 : n = 2 := h1.symm
      subst h2
      simp [Link.stpsOps_cons, Link.Stp.ops] at hZ
    | .ab l x :: Z', hZ, _ => simp [Link.stpsOps_cons, Link.Stp.ops] at hZ
    | [], hZ, _ => simp [Link.stpsOps_nil] at hZ

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := [Link.Stp.sq 2] <+: lpParse CBHdr.fxPW [Op.squeeze, Op.squeeze, Op.squeeze]
  honestAccepts _ := parseR CBHdr.fxPW [Op.squeeze] = [Link.Stp.sq 1] ∧ ¬ [Link.Stp.sq 2] <+: [Link.Stp.sq 1]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxLp_pfx, fxLp_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs
