/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W7: **the slots' sumcheck window (`Sc`) on
block `k`'s chain, on J's steps `pr.W`** (Finding 2, option (1), agreement branch; `CountW16Slots.lean`,
`ExecComposeFS.lean`, `RunAliveSl.lean`, `FourCut/Sc.lean` untouched).

`Sc`'s chain lemma (`CountW16Slots.exec_sumchecks_fs_knowledge_pos`, used by `FourCut.Sc.block_sumchecks_fs_knowledge_posR4`)
reads the slots' schedule `csAt U sched A` on single-squeeze steps (`W1`, `stepsOne`). The forest reads block `k`'s
chain with J's step rule `pr.W` (heads `headsJ`, steps `stBJ`, `M`'s wide runs after the slots). Here the same schedule
is a `WinCs` window at ANY width rule, and its event is carried to J's chain under `pr.W`:

* **generic** (any `W`, any steps `S`, any prover): `scSk`, `scEps`, `scW_win`, **`scW_round`** (`hround`: the slots'
  rounds are round-by-round sound and released never, whatever `W`), **`scW_stab`** (`hstab`, from the statements'
  stability at `s` entries, by `allSt_slotsAt_congr` at `W`), `scW_start` (STARTS NOT ESCAPED at the first `s` heads);
* **the event on J's chain**: `scStpOK_left`, **`wAgree_opTrace`** (a trace parsed in single steps under `W` has `W = W1`
  at its squeezes), `slotsLen_take_le`, `raSlots_len`, **`scW_end_J`**: a slots' win (`SlotsWin`) on block `k`'s
  slot operations (`blockOpsR (jRootHdr ..)`), with J's output of the profile's shape (`GoodOJ`), is an ESCAPE of the
  slots' schedule under `pr.W` at the end of `headsJ` (agreement below `M`'s window counter, the readers complete before
  `M`'s runs: `RunAliveSl.ra_slots_alive` with one extra absorb, `WinFz.cRd_complete_of_absorb`, `WinFz.allSt_ext`,
  `WinFz.everSt_ext`); **`scW_end`**: the same at the window's state `csSt` at any log on which the block prover's log
  reads back (ruling (b): the run's own log, `WinM.mW_proverLog`);
* **J's four-cut instance** (`blockSchedXR4 (jRootHdr ..) J.P pr.hdrLen jpos absOf F4`, window start
  `s = hdrLen + posH + 1`): `scJ_win`, `scJ_stab0` (the statements' stability, `block_sumchecks_fs_knowledge_posR4`'s),
  `scJ_heads` (the first `s` heads of `headsJ` are single items), **`scJ_event`**: the four-cut slots' win
  (`BlockWinR`, the event `block_sumchecks_fs_knowledge_posR4` bounds) implies the window starts not escaped and ends
  escaped on block `k`'s chain under `pr.W`.

Added premise (named, strictly about the run's output, not a conclusion): `GoodOJ pr L (A.run G)` (J's output has the
profile's shape: header length and squeezes, the parse, the fit, at most `2^20` operations), the premise `M`'s chain
already reads (`headsJ` is empty off it).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the fixture profile `BridgeH.BlkM.ncPr`, one squeeze at counter `0`
parses in single steps (`sc_ok`) and `wAgree_opTrace` gives the agreement on its trace (`sc_agree`); failure fixture: at
counter `cM + 1` the single-step parse fails (`sc_fail_ok`, width `2`), so the parse premise is needed; and the slots'
per-position cap at J's largest degree (`5`) is strictly between `0` and `1` (`scEps_pos`, `scEps_lt_one`). The
probability bound `scW_round` is `WinCs.csW_round` at the slots' schedule, whose fixture (`WinCs.nonVacuity`) has a
member at an evaluated bound below `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinFz
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc
import ZK60Formal.RunAliveSl
import ZK60Formal.CountW16Slots

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinFz
open scoped ENNReal

/-! ## 1. The slots' window at any width rule -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}

/-- **The slots' skeleton** (the same at every log). -/
noncomputable def scSk (sched : List (SlotX K L)) : List CSk := (slotSubs U (slotsAt sched [])).map CSub.sk

/-- **The slots' per-position cap**: `dmax·fibC/|Dig|`. -/
noncomputable def scEps (dmax : ℕ) : ℝ≥0∞ := ((dmax * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig

/-- **The slots' windows start after `s` entries** (at every log). -/
theorem scW_win (sched : List (SlotX K L)) {β : Type} (A : OC (QB L) Dig β) (s : ℕ)
    (hwin : ∀ k sl, sched[k]? = some sl → s < slotsLenX (sched.take k) + sl.s) :
    ∀ P, ∀ c ∈ csAt U sched A P, s < c.a := by
  intro P c hc
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
  rw [csAt, slotSubs_getElem?] at hk
  obtain ⟨sl, hsl', rfl⟩ := Option.map_eq_some_iff.mp hk
  rw [slotsAt, List.getElem?_map] at hsl'
  obtain ⟨slx, hx, rfl⟩ := Option.map_eq_some_iff.mp hsl'
  rw [slotSub_a, slotsLen_take_at]
  exact hwin k slx hx

/-- **`hround` for the slots' window, at any width rule**: from a not-escaped chain of whole steps, a uniform step
escapes with probability at most the step's charge (each slot round `d·fibC/|Dig|`, capped by `scEps dmax`). -/
theorem scW_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (sched : List (SlotX K L)) (dmax : ℕ)
    (hsl : ∀ sl ∈ sched, sl.d < gP ∧ sl.d ≤ dmax) {β : Type} (A : OC (QB L) Dig β) (S : Steps (ItB L))
    (hS : StepsOK W (fun it : ItB L => it.1) S) (P : List (QB L × Dig)) (τ : List (ItB L × Dig)) (it : ItB L)
    (hbd : ∃ hs : List (ItB L), τ.map Prod.fst = hs.flatMap S.items)
    (hns : ¬ csSt W (csAt U sched A) (fun it : ItB L => it.1) P τ) :
    (PMF.uniformOfFintype (Fin (S.wd it) → Dig)).toOuterMeasure
      {b | csSt W (csAt U sched A) (fun it : ItB L => it.1) P (τ ++ S.ents it (List.ofFn b))}
      ≤ csE W (scSk U sched) (scEps dmax) (fun it : ItB L => it.1) τ it :=
  csW_round W hW (csAt U sched A) (scSk U sched) (fun P => slotSubs_sk_at U sched (proverLog A P) [])
    (scEps dmax)
    (fun P c hc => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
      rw [csAt, slotSubs_getElem?] at hk
      obtain ⟨sl, hsl', rfl⟩ := Option.map_eq_some_iff.mp hk
      rw [slotsAt, List.getElem?_map] at hsl'
      obtain ⟨slx, hx, rfl⟩ := Option.map_eq_some_iff.mp hsl'
      exact slotSub_rbr U hbij (slx.at _) (hsl slx (List.mem_of_getElem? hx)).1 _)
    (fun P c hc => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
      rw [csAt, slotSubs_getElem?] at hk
      obtain ⟨sl, hsl', rfl⟩ := Option.map_eq_some_iff.mp hk
      rw [slotsAt, List.getElem?_map] at hsl'
      obtain ⟨slx, hx, rfl⟩ := Option.map_eq_some_iff.mp hsl'
      exact ENNReal.div_le_div_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (hsl slx (List.mem_of_getElem? hx)).2)) _)
    (fun P k c _ _ _ _ hc _ _ _ _ hrel => by
      rw [csAt, slotSubs_getElem?] at hc
      obtain ⟨sl, -, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact absurd hrel id)
    _ S hS P τ it hbd hns

/-- **`hstab` for the slots' window, at any width rule** (step-local, on a logged chain of `chainEncB` in the window):
from the slots' statements' stability once the first `s` entries are logged (`exec_sumchecks_fs_knowledge_pos`'s). -/
theorem scW_stab (W : UInt64 → ℕ) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (sched : List (SlotX K L)) {β : Type} (A : OC (QB L) Dig β)
    (S : Steps (ItB L)) (s : ℕ) (hwin : ∀ k sl, sched[k]? = some sl → s < slotsLenX (sched.take k) + sl.s)
    (hstab : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) → ∀ sl ∈ sched, ∀ ext : List (TItem × Dig),
        sl.stmt (proverLog A P) (τ.map entB ++ ext) = sl.stmt (proverLog A P') (τ.map entB ++ ext))
    (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L))
    (hc : (chainEncB key domain hs L hL).Chain G τ qs) (hin : csIn s (τ.map Prod.fst))
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (hans : ∀ e ∈ P', e.2 = G e.1) :
    (csSt W (csAt U sched A) (fun it : ItB L => it.1) P τ ↔ csSt W (csAt U sched A) (fun it : ItB L => it.1) P' τ)
      ∧ ∀ (it : ItB L) (ds : List Dig),
        (csSt W (csAt U sched A) (fun it : ItB L => it.1) P (τ ++ S.ents it ds)
          ↔ csSt W (csAt U sched A) (fun it : ItB L => it.1) P' (τ ++ S.ents it ds)) :=
  csW_stab W (csAt U sched A) (fun it : ItB L => it.1) S (chainEncB key domain hs L hL) s (scW_win U sched A s hwin)
    (fun H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 ext => by
      unfold csAt
      refine allSt_slotsAt_congr U W sched _ _ _ (fun k sl hsl => ?_)
      have hlt := hwin k sl hsl
      have hτl : (τ1.map (toTE (fun it : ItB L => it.1))).length = s := by rw [List.length_map, hl1]
      have e : (τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take (slotsLenX (sched.take k) + sl.s)
          = τ1.map (toTE (fun it : ItB L => it.1)) ++ ext.take (slotsLenX (sched.take k) + sl.s - s) := by
        rw [List.take_append, List.take_of_length_le (by omega), hτl]
      rw [e]
      exact hstab H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sl (List.mem_of_getElem? hsl) _)
    G P P' τ qs hc hin hq hpre hans

/-- **STARTS NOT ESCAPED** for the slots' window, at the first `s` heads when they have at most `s` items. -/
theorem scW_start (W : UInt64 → ℕ) (sched : List (SlotX K L)) {β : Type} (A : OC (QB L) Dig β) (s : ℕ)
    (hwin : ∀ k sl, sched[k]? = some sl → s < slotsLenX (sched.take k) + sl.s) (S : Steps (ItB L))
    (E : ChainEnc (ItB L) (QB L) Dig) (P : List (QB L × Dig)) (H : QB L → Dig) (hd : List (ItB L))
    (hhd : ((hd.take s).flatMap S.items).length ≤ s) :
    ¬ csSt W (csAt U sched A) (fun it : ItB L => it.1) P (E.chainFrom H [] ((hd.take s).flatMap S.items)) :=
  csW_start_heads W _ _ S E s (scW_win U sched A s hwin) P H hd hhd

end Gen

/-! ## 2. The event on J's chain under `pr.W` -/

section Event

/-- A parse of `a ++ b` parses `a`. -/
theorem scStpOK_left (W : UInt64 → ℕ) : ∀ (c : UInt64) (a b : List Link.Stp), Link.StpOK W c (a ++ b) →
    Link.StpOK W c a
  | _, [], _, _ => trivial
  | c, .ab _ _ :: a, b, h => scStpOK_left W c a b h
  | _, .sq _ :: a, b, h => ⟨h.1, h.2.1, scStpOK_left W _ a b h.2.2⟩

/-- **A trace parsed in single steps under `W` has `W = W1` at its squeezes.** -/
theorem wAgree_opTrace (W : UInt64 → ℕ) (H : HIn → Dig) : ∀ (ops : List Op) (t : Tr),
    Link.StpOK W t.counter (Link.opsStps ops) → WAgree W W1 (opTrace H t ops)
  | [], _, _ => by
    intro e he
    cases he
  | .absorb l x :: ops, t, h => by
    intro e he k hk
    rcases List.mem_cons.mp he with rfl | he'
    · cases hk
    · exact wAgree_opTrace W H ops (t.absorb H l x) h e he' k hk
  | .squeeze :: ops, t, h => by
    obtain ⟨h1, -, h2⟩ := h
    intro e he k hk
    rcases List.mem_cons.mp he with rfl | he'
    · cases hk
      exact h1
    · exact wAgree_opTrace W H ops (t.squeeze H).2 h2 e he' k hk

/-- A slot's items end within the run's. -/
theorem slotsLen_take_le {K : Type} : ∀ (slots : List (Slot K)) (k : ℕ) (sl : Slot K), slots[k]? = some sl →
    slotsLen (slots.take k) + sl.len ≤ slotsLen slots
  | [], _, _, h => by simp at h
  | a :: slots, 0, sl, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.take_zero, slotsLen, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
    omega
  | a :: slots, k + 1, sl, h => by
    have ih := slotsLen_take_le slots k sl (by simpa using h)
    simp only [List.take_succ_cons, slotsLen, List.map_cons, List.sum_cons] at ih ⊢
    omega

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **An accepted run of slots has `slotsLen` operations.** -/
theorem raSlots_len (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8) (L : ℕ)
    (slots : List (Slot K)) (hsl : ∀ sl ∈ slots, 1 ≤ sl.d ∧ sl.d < gP ∧ 56 + 16 * (sl.d + 1) ≤ L) (G : QB L → Dig)
    (o : List (List Op × List (List Fp2))) (hacc : RaSlotsAcc U key domain L slots G o) :
    (slotsOps o).length = slotsLen slots := by
  obtain ⟨hlen, hall⟩ := hacc
  refine slotsOps_length o slots hlen (fun k sl ok h1 h2 => ⟨(hall k sl ok h1 h2).1, ?_⟩)
  obtain ⟨-, -, hrc, hcc, fin, rs, hok, hterm⟩ := hall k sl ok h1 h2
  have hsl1 := hsl sl (List.mem_of_getElem? h1)
  obtain ⟨-, hrs, hsc⟩ := (scVerify_accept_iff U (liftH G) hU sl.d sl.n hsl1.1 hsl1.2.1
    (sl.stmt (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (slotPre o k ok))).2 hcc ok.2 hrc
    (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (slotPre o k ok))
    (sl.stmt (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (slotPre o k ok))).1 rs).mp ⟨fin, hok, hterm⟩
  have h3 := scAccept_length _ _ _ _ hsc
  rw [scTau_length, hrs, scChal_length, min_self] at h3
  exact h3

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **A slots' win on block `k`'s slot operations is an escape on J's chain under `pr.W`**: the false slot enters its
window doomed inside the slot operations, every slot is alive and its reader complete by the end of J's operations
before `M` (`jAllOps`), on which `pr.W = W1`; `M`'s wide runs after that do not move the frozen readers. -/
theorem scW_end_J (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (L : ℕ) (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64)
    (hL48 : 48 ≤ L) (slots : List (Slot K)) (hsl : ∀ sl ∈ slots, 1 ≤ sl.d ∧ sl.d < gP ∧ 56 + 16 * (sl.d + 1) ≤ L)
    (G : QB L → Dig) (o : JOut) (hgood : GoodOJ pr L o)
    (hwin : SlotsWin U key domain L slots G (blockOpsR (jRootHdr J.srcA J.srcH) J.P o.1.1 o.2)) :
    everSt pr.W (slotSubs U slots)
      (cChain (chainEncB key domain hs L hL) (fun it => it.1) (stBJ pr L) G (headsJ pr L o)) := by
  have hheads := headsJ_good pr L o hgood
  obtain ⟨-, -, hok, hfit, -⟩ := hgood
  set X := jAllOps J.P J.srcA J.srcH o with hXdef
  set Mo := Link.stpsOps (Link.mStps pr.S o.2.maskOpen) with hMo
  set oS := blockOpsR (jRootHdr J.srcA J.srcH) J.P o.1.1 o.2 with hoS
  set t0 := Tr.newKeyed (liftH G) domain key with ht0
  have hvs : Link.stpsOps (vSJ pr o) = X ++ Mo := by
    rw [vSJ, Link.stpsOps_append, Link.stpsOps_opsStps]
  have hch : cChain (chainEncB key domain hs L hL) (fun it => it.1) (stBJ pr L) G (headsJ pr L o)
      = opTrace (liftH G) t0 X ++ opTrace (liftH G) (runOps (liftH G) t0 X) Mo := by
    rw [hheads, ← opTrace_append, ← hvs]
    exact Link.cChain_stps L pr.W pr.W_pos pr.W_le key domain hs hL hL64 G (vSJ pr o) hok hfit
  rw [hch]
  set τ₁ := opTrace (liftH G) t0 X with hτ₁
  set τ₂ := opTrace (liftH G) (runOps (liftH G) t0 X) Mo with hτ₂
  -- the slot operations, then the last `pb-term`
  obtain ⟨Q0, hQ0⟩ := ra_fullOps_split J.P (o.1.1 ++ (jRootHdr J.srcA J.srcH).ops o.2) 0 o.2.slots
  have hX : X = slotsOps oS ++ Q0 := hQ0
  have hfitX : ∀ op ∈ X, op.len ≤ L := fun op h => hfit op (by rw [hvs]; exact List.mem_append_left _ h)
  have hfitQ0 : ∀ op ∈ Q0, op.len ≤ L := fun op h => hfitX op (by rw [hX]; exact List.mem_append_right _ h)
  -- agreement below `M`
  have hok' : Link.StpOK pr.W 0 (Link.opsStps X ++ Link.mStps pr.S o.2.maskOpen) := hok
  have hagree : WAgree pr.W W1 τ₁ := wAgree_opTrace pr.W (liftH G) X t0 (scStpOK_left pr.W 0 _ _ hok')
  -- lengths
  have hacc : RaSlotsAcc U key domain L slots G oS := ⟨hwin.1, hwin.2.1⟩
  have hlenS : (slotsOps oS).length = slotsLen slots := raSlots_len U hU key domain L slots hsl G oS hacc
  have hlen1 : τ₁.length = (slotsOps oS).length + Q0.length := by
    rw [hτ₁, opTrace_length, hX, List.length_append]
  have hbound : ∀ (k : ℕ) (c : CSub Dig), (slotSubs U slots)[k]? = some c →
      c.a ≤ τ₁.length ∧ (c.R.lab = fun _ => scLabel) ∧ ¬ c.rel τ₁ := by
    intro k c hc
    rw [slotSubs_getElem?] at hc
    obtain ⟨sl, hsl', rfl⟩ := Option.map_eq_some_iff.mp hc
    have h := slotsLen_take_le slots k sl hsl'
    refine ⟨?_, rfl, fun h' => h'⟩
    rw [slotSub_a, hlen1, hlenS]
    unfold Slot.len at h
    omega
  -- alive at `τ₁`, and complete there (one more absorb under no round's label)
  have hal1 : allSt W1 (slotSubs U slots) τ₁ := by
    have h := ra_slots_alive U hU key domain hs L hL hL64 slots hsl G oS hacc Q0 hfitQ0
    rwa [← hX] at h
  have hal2 : allSt W1 (slotSubs U slots) (τ₁ ++ [(.absorb [] [], ((runOps (liftH G) t0 X).absorb (liftH G) [] []).state)]) := by
    have h := ra_slots_alive U hU key domain hs L hL hL64 slots hsl G oS hacc (Q0 ++ [.absorb [] []])
      (fun op h => by
        rcases List.mem_append.mp h with h1 | h1
        · exact hfitQ0 op h1
        · rw [List.mem_singleton] at h1
          subst h1
          show 48 + 0 + 0 ≤ L
          omega)
    rwa [← List.append_assoc, ← hX, opTrace_append] at h
  have hall : allSt pr.W (slotSubs U slots) (τ₁ ++ τ₂) := by
    refine allSt_ext pr.W W1 _ τ₁ τ₂ hagree (fun k c hk => ?_)
    obtain ⟨ha, hlab, hrel⟩ := hbound k c hk
    refine ⟨ha, ?_, ?_⟩
    · rcases hal2 k c hk with h1 | h1 | h1
      · rw [List.length_append, List.length_singleton] at h1
        omega
      · refine cRd_complete_of_absorb c.R W1 (τ₁.drop c.a) [] []
          ((runOps (liftH G) t0 X).absorb (liftH G) [] []).state (fun i hi => ?_) (fun hn => ?_)
        · rw [hlab] at hi
          simp [scLabel] at hi
        · have h2 := h1.2
          rw [List.drop_append_of_le_length ha, hn] at h2
          exact h2
      · exact absurd h1 (by
          rw [slotSubs_getElem?] at hk
          obtain ⟨sl, -, rfl⟩ := Option.map_eq_some_iff.mp hk
          exact id)
    · rcases hal1 k c hk with h1 | h1 | h1
      · omega
      · exact h1
      · exact absurd h1 hrel
  -- the doomed slot, inside the slot operations
  obtain ⟨hdoom, -⟩ := slotsWin_event U hU key domain hs L hL hL64 slots hsl G oS _ rfl hwin
  have hτs : cChain (chainEncB key domain hs L hL) (fun it => it.1) (stepsOne (ItB L)) G
      ((liftItems L (opItems 0 (slotsOps oS))).take (slotsLen slots)) = opTrace (liftH G) t0 (slotsOps oS) :=
    cChain_trace key domain hs hL hL64 (slotsOps oS) G
      (fun op h => hfitX op (by rw [hX]; exact List.mem_append_left _ h)) _ hlenS.le
  rw [hτs] at hdoom
  obtain ⟨k, c, hk, ha, -, hst, hrel⟩ := hdoom
  have hpfx : τ₁ = opTrace (liftH G) t0 (slotsOps oS) ++ opTrace (liftH G) (runOps (liftH G) t0 (slotsOps oS)) Q0 := by
    rw [hτ₁, hX, opTrace_append]
  have htk : τ₁.take c.a = (opTrace (liftH G) t0 (slotsOps oS)).take c.a := by
    rw [hpfx, List.take_append_of_le_length ha]
  refine everSt_ext pr.W W1 _ τ₁ τ₂ hagree ⟨k, c, hk, (hbound k c hk).1, tRem_W1 _, ?_, ?_⟩ hall
  · rw [htk]
    exact hst
  · rw [htk]
    exact hrel

/-- **The slots' window event on J's chain** (the window's state `csSt`): at any log `RL` on which the block prover's
log reads back, a slots' win on block `k`'s slot operations is an escape at the end of `headsJ`. -/
theorem scW_end (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (L : ℕ) (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64)
    (hL48 : 48 ≤ L) (sched : List (SlotX K L)) (hsl : ∀ sl ∈ sched, 1 ≤ sl.d ∧ sl.d < gP ∧ 56 + 16 * (sl.d + 1) ≤ L)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (RL : List (QB L × Dig)) (hP : proverLog A RL = (A.runLog G).2)
    (hgood : GoodOJ pr L (A.run G))
    (hwin : SlotsWin U key domain L (slotsAt sched (A.runLog G).2) G
      (blockOpsR (jRootHdr J.srcA J.srcH) J.P (A.run G).1.1 (A.run G).2)) :
    csSt pr.W (csAt U sched A) (fun it : ItB L => it.1) RL
      ((chainEncB key domain hs L hL).chainFrom G [] ((headsJ pr L (A.run G)).flatMap (stBJ pr L).items)) := by
  unfold csSt csAt
  rw [hP]
  exact scW_end_J U pr hU key domain hs L hL hL64 hL48 (slotsAt sched (A.runLog G).2)
    (fun sl h => by
      obtain ⟨slx, hx, rfl⟩ := List.mem_map.mp h
      exact hsl slx hx) G (A.run G) hgood hwin

end Event

/-! ## 3. J's four-cut instance -/

section J4

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The four-cut slots' windows start after `hdrLen + posH + 1` entries** (`block_sumchecks_fs_knowledge_posR4`'s). -/
theorem scJ_win (R : ZK60.Lib.RootHdr) (P : BlockParams) (hdrLen jpos : ℕ) (absOf : QB L → Option (List UInt8))
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) :
    ∀ k sl, (blockSchedXR4 R P hdrLen jpos absOf F4)[k]? = some sl →
      hdrLen + R.posH + 1 < slotsLenX ((blockSchedXR4 R P hdrLen jpos absOf F4).take k) + sl.s := by
  intro k sl h
  have hHl := R.posH_lt_len ZK60.Lib.core0
  have h0 : (blockSlotXR4 (K := K) R P hdrLen jpos absOf F4 0).s = hdrLen + R.len + (P.draws 0 + 3) := by
    simp [blockSlotXR4]
  simp only [blockSchedXR4, List.getElem?_map] at h
  obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk'
  rw [List.getElem_range] at hget
  subst k'
  rw [List.length_range] at hlt
  rcases Nat.eq_zero_or_pos k with hk0 | hpos
  · subst hk0
    rw [List.take_zero, h0]
    show hdrLen + R.posH + 1 < 0 + (hdrLen + R.len + (P.draws 0 + 3))
    omega
  · obtain ⟨m, hm⟩ : ∃ m, P.geom.slots.length = m + 1 := ⟨P.geom.slots.length - 1, by omega⟩
    obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 1 := ⟨k - 1, by omega⟩
    rw [blockSchedXR4, hm, List.range_succ_eq_map, List.map_cons, List.take_succ_cons]
    simp only [slotsLenX, List.map_cons, List.sum_cons]
    rw [h0]
    omega

/-- **The four-cut slots' statements are stable once the first `hdrLen + posH + 1` entries are logged**, for ANY
prover (`block_sumchecks_fs_knowledge_posR4`'s, by `cut4_stable` and `cutO_stable`). -/
theorem scJ_stab0 (R : ZK60.Lib.RootHdr) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (P : BlockParams) (hdrLen jpos : ℕ)
    (hjpos : jpos < hdrLen)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) {β : Type} (A : OC (QB L) Dig β) :
    ∀ (G : QB L → Dig) (P1 P1' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = hdrLen + R.posH + 1 →
      (∀ y ∈ qs, y ∈ P1.map Prod.fst) → P1 <+: P1' → (∀ e ∈ P1', e.2 = G e.1) →
      ∀ sl ∈ blockSchedXR4 R P hdrLen jpos (absOfC (chainEncB key domain hs L hL)) F4, ∀ ext : List (TItem × Dig),
        sl.stmt (proverLog A P1) (τ.map entB ++ ext) = sl.stmt (proverLog A P1') (τ.map entB ++ ext) := by
  intro G P1 P1' τ qs hc hl hq hpre _ sl hsl ext
  set absOf := absOfC (chainEncB key domain hs L hL) with habs
  simp only [blockSchedXR4, List.mem_map, List.mem_range] at hsl
  obtain ⟨k, -, rfl⟩ := hsl
  have hrt : rootsAtR R hdrLen (τ.map entB ++ ext) = rootsAtR R hdrLen (τ.map entB) :=
    rootsAtR_append R ZK60.Lib.core0 hdrLen _ ext (by rw [List.length_map, hl])
  have hcut : cuts3 absOf (proverLog A P1) (rootsAtR R hdrLen (τ.map entB))
      = cuts3 absOf (proverLog A P1') (rootsAtR R hdrLen (τ.map entB)) := by
    unfold cuts3 rootsAtR
    simp only
    rw [cutO_stable _ G τ qs hc P1 P1' hq hpre A (hdrLen + R.posA),
      cutO_stable _ G τ qs hc P1 P1' hq hpre A (hdrLen + R.posM),
      cutO_stable _ G τ qs hc P1 P1' hq hpre A (hdrLen + R.posH)]
  have h4 := cut4_stable (chainEncB key domain hs L hL) G τ qs hc P1 P1' hq hpre A jpos (by omega) ext
  show (blockSlotXR R P hdrLen absOf (F4At F4 (cutO absOf (absAt (τ.map entB ++ ext) jpos) (proverLog A P1))
      (absAt (τ.map entB ++ ext) jpos)) k).stmt (proverLog A P1) (τ.map entB ++ ext)
    = (blockSlotXR R P hdrLen absOf (F4At F4 (cutO absOf (absAt (τ.map entB ++ ext) jpos) (proverLog A P1'))
      (absAt (τ.map entB ++ ext) jpos)) k).stmt (proverLog A P1') (τ.map entB ++ ext)
  rw [h4]
  simp only [blockSlotXR]
  rw [hrt, hcut]

/-- **The first `hdrLen + posH + 1` heads of `headsJ` are single items** (J's header and root operations parse in
single steps). -/
theorem scJ_heads (hL64 : L < 2 ^ 64) (o : JOut) :
    (((headsJ pr L o).take (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1)).flatMap (stBJ pr L).items).length
      ≤ pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1 := by
  have hp : (jRootHdr J.srcA J.srcH).posH = 10 := (jRootHdr_pos J.srcA J.srcH).2.2.1
  by_cases h : GoodOJ pr L o
  · rw [headsJ_good pr L o h]
    unfold stBJ
    exact (Link.heads_single L pr.W pr.W_pos pr.W_le _ _ 0 _ (by
      simp only [jAllOps, List.length_append, h.1, jRootOps_length]; omega) h.2.2.1 (headsJ_fit pr L hL64 o h)).le
  · unfold headsJ
    rw [ite_eq_right h]
    simp

/-- **J's four-cut slots' window event**: the four-cut slots' win (`BlockWinR` at J's header, the event
`block_sumchecks_fs_knowledge_posR4` bounds) on J's output of the profile's shape implies, at any log `RL` on which the
block prover's log reads back, that the slots' window is not escaped at the first `hdrLen + posH + 1` heads and is
escaped at the end of `headsJ`, under `pr.W`. -/
theorem scJ_event [Fintype K] [DecidableEq K] (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (jpos : ℕ) (hjpos : jpos < pr.hdrLen)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (hgeom : ∀ k, k < J.P.geom.slots.length → 1 ≤ (slotShape J.P k).2.2 ∧ (slotShape J.P k).2.2 < gP
      ∧ 56 + 16 * ((slotShape J.P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P k ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (RL : List (QB L × Dig)) (hP : proverLog A RL = (A.runLog G).2)
    (hgood : GoodOJ pr L (A.run G))
    (hwin : BlockWinR (jRootHdr J.srcA J.srcH) U key domain L J.P pr.hdrLen
      (fun k sn => F4 (cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2))
        (cutO (absOfC (chainEncB key domain hs L hL)) (opAbs (A.run G).1.1 jpos) (A.runLog G).2)
        (opAbs (A.run G).1.1 jpos) (rootsOf (A.run G).2) k sn) G ((A.run G).1.1, (A.run G).2)) :
    ¬ csSt pr.W (csAt U (blockSchedXR4 (jRootHdr J.srcA J.srcH) J.P pr.hdrLen jpos
          (absOfC (chainEncB key domain hs L hL)) F4) A) (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G []
          (((headsJ pr L (A.run G)).take (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1)).flatMap
            (stBJ pr L).items))
      ∧ csSt pr.W (csAt U (blockSchedXR4 (jRootHdr J.srcA J.srcH) J.P pr.hdrLen jpos
          (absOfC (chainEncB key domain hs L hL)) F4) A) (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G [] ((headsJ pr L (A.run G)).flatMap (stBJ pr L).items)) := by
  refine ⟨scW_start U pr.W _ A _ (scJ_win (K := K) _ J.P pr.hdrLen jpos _ F4) (stBJ pr L) _ RL G _
    (scJ_heads pr hL64 (A.run G)), ?_⟩
  have hsw := blockWinXR4_slotsWin (jRootHdr J.srcA J.srcH) U key domain J.P pr.hdrLen jpos hjpos
    (absOfC (chainEncB key domain hs L hL)) F4 (fun k hk => ⟨(hgeom k hk).1, (hgeom k hk).2.2.2⟩) hgt hL81
    (fun c op hop => jRootOps_len J.srcA J.srcH c L hL81 op (by rw [jRootOps_eq]; exact hop)) G (A.runLog G).2
    ((A.run G).1.1, (A.run G).2) hwin
  refine scW_end U pr hU key domain hs L hL hL64 (by omega) _ (fun sl hsl => ?_) A G RL hP hgood hsw
  simp only [blockSchedXR4, List.mem_map, List.mem_range] at hsl
  obtain ⟨k, hk, rfl⟩ := hsl
  obtain ⟨h1, h2, h3, -⟩ := hgeom k hk
  exact ⟨h1, h2, h3⟩

end J4

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM (ncPr)

/-- A transcript at counter `0`. -/
def scT0 : Tr := ⟨dig0, 0, none⟩

/-- **One squeeze at counter `0` parses in single steps at `ncPr`** (`0 < cM`). -/
theorem sc_ok : Link.StpOK ncPr.W scT0.counter (Link.opsStps [.squeeze]) := by
  refine ⟨ncPr.W_lt 0 ncPr_cM, Nat.one_pos, trivial⟩

/-- **The agreement on its trace** (`wAgree_opTrace`), for every hash function. -/
theorem sc_agree (H : HIn → Dig) : WAgree ncPr.W W1 (opTrace H scT0 [.squeeze]) :=
  wAgree_opTrace ncPr.W H [.squeeze] scT0 sc_ok

/-- **Failure fixture**: one squeeze at counter `cM + 1` does not parse in single steps (`ncPr.W` is `2` there). -/
theorem sc_fail_ok : ¬ Link.StpOK ncPr.W agK (Link.opsStps [.squeeze]) := by
  rintro ⟨h, -, -⟩
  rw [ag_fail_W] at h
  exact absurd h (by decide)

theorem scEps_pos : (0 : ℝ≥0∞) < scEps 5 := by
  unfold scEps
  refine ENNReal.div_pos_iff.mpr ⟨?_, ENNReal.natCast_ne_top _⟩
  exact Nat.cast_ne_zero.mpr (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos _) 2)).ne'

theorem scEps_lt_one : scEps 5 < 1 := by
  unfold scEps
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [one_mul]
  rw [card_dig, Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast (show 5 * fibC < 2 ^ 128 * 2 ^ 128 by unfold fibC; norm_num [gP])

/-- The component's non-vacuity (gate convention): one squeeze at counter `0` parses in single steps at `ncPr` and
its trace meets the agreement (`sc_agree`); at counter `cM + 1` the parse fails (`sc_fail_ok`); the slots' cap at J's
largest degree is strictly between `0` and `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises ops := Link.StpOK ncPr.W scT0.counter (Link.opsStps ops)
  honestAccepts ops := (∀ H : HIn → Dig, WAgree ncPr.W W1 (opTrace H scT0 ops))
    ∧ ¬ Link.StpOK ncPr.W agK (Link.opsStps [.squeeze]) ∧ (0 : ℝ≥0∞) < scEps 5 ∧ scEps 5 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[.squeeze], sc_ok, sc_agree, sc_fail_ok, scEps_pos, scEps_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
