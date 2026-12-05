/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W10: **the guarded window state on the forest,
and the stage IN-C / OUT-C squeeze-run windows on the nest chain** (FINDING 3, option (a); Neon 2026-12-05T08:01:00Z).

On the forest a window reads the ADVERSARY'S chain from its root's start, which may contain items of other keys or
hand-offs; the sub-protocol states' stability is proved for one-key (`chainEncB`) chains. The window state is therefore
GUARDED: `gSt Rl s …` holds when the chain's first `s` entries are related to a one-key chain (a fact about the chain's
first `s` entries only, independent of the log) and the schedule's state `csSt` holds.

* **generic** (two encodings, related items, as `WinNest`): `chain_rel` (a chain of the second encoding related to entries
  of the first is a chain of the first, same queries); `gSt`; **`gW_round`** (`hround` from the unguarded round: past
  the first `s` entries a step does not change the guard); **`gW_stab`** (`hstab` from the one-key stability at `s`
  entries, `csW_stab`'s premise `hstab0` on the FIRST encoding); `gW_start`;
* **the stage windows on the nest chain** (a stage root of key `kS` at per-key offset `off kS = o`, the forest rule `Wf`,
  window rule `Wf (· + o)`, reader `toTO off o`, steps `stepsK off Wf`, heads the stage's operations lifted to
  `std kS` items): `stW_trace` (the squeeze-run event of `Stages.RunFS.jcsf_sq_alive` on the stage trace is an escape
  under any rule agreeing with `W1` on the trace), **`stW_event`** (that event is the window's start-not-escaped and
  end-escaped on the nest chain, at any log on which the prover's log reads back), with named premises: the offset
  (`off kS = o`), the forest rule `1` at the stage's counters after the offset (`StpOK (Wf (· + o)) 0 (opsStps ops)`,
  the per-key-offset ruling), the operations fitting `L`, no trace item rekey-shaped, `s ≤` the number of operations.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `gW_round`'s unguarded case at `WinRun`'s fixture is not needed; the
witness is the guard itself at `WinNest`'s fixture: the one-squeeze chain's first entry is related (`gd_ok`), and the
failure fixture `gd_fail`: a nest chain whose first item is a hand-off is not related to any one-key chain (`¬ RlN`),
so the guard is false there and the window state with it. The probability bound `gW_round` is `WinCs.csW_round`'s at
the schedule (`WinCs.nonVacuity`, member at bound `≤ 1/64`); its cap `WinSc.scEps` is strictly between `0` and `1` at `5`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinNest
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd

open ZK60.Sound
open ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open scoped ENNReal

/-! ## 1. Chains of related entries; the guarded state -/

section Gen

variable {I1 I2 Q D : Type} (C1 : ChainEnc I1 Q D) (C2 : ChainEnc I2 Q D) (Rl : I1 → I2 → Prop)

/-- **A chain related entry by entry to one of the first encoding IS one of the first encoding** (same queries). -/
theorem chain_rel (hst : C2.start = C1.start) (hl : ∀ d a b, Rl a b → C2.link d b = C1.link d a) (H : Q → D)
    {τ2 : List (I2 × D)} {qs : List Q} (hc : C2.Chain H τ2 qs) :
    ∀ τ1 : List (I1 × D), List.Forall₂ (RlE Rl) τ1 τ2 → C1.Chain H τ1 qs := by
  induction hc with
  | nil =>
    intro τ1 h
    rw [List.forall₂_nil_right_iff.mp h, hst]
    exact ChainEnc.Chain.nil
  | @snoc τ qs0 b _ ih =>
    intro τ1 h
    have h1 : List.Forall₂ (RlE Rl) (τ1.take τ.length) τ := by
      have := List.forall₂_take τ.length h
      rwa [List.take_left] at this
    have h2 : List.Forall₂ (RlE Rl) (τ1.drop τ.length) [(b, H (C2.link (C2.lastD H τ) b))] := by
      have := List.forall₂_drop τ.length h
      rwa [List.drop_left] at this
    obtain ⟨e1, u, he1, hu, hd⟩ := List.forall₂_cons_right_iff.mp h2
    rw [List.forall₂_nil_right_iff.mp hu] at hd
    have hq : C2.link (C2.lastD H τ) b = C1.link (C1.lastD H (τ1.take τ.length)) e1.1 := by
      rw [lastD_rel C1 C2 Rl hst H h1, hl _ _ _ he1.1]
    have hτ1 : τ1 = τ1.take τ.length ++ [(e1.1, H (C1.link (C1.lastD H (τ1.take τ.length)) e1.1))] := by
      conv_lhs => rw [← List.take_append_drop τ.length τ1, hd]
      rw [← hq]
      have h2' : e1.2 = H (C2.link (C2.lastD H τ) b) := he1.2
      rw [← h2']
    rw [hτ1, hq]
    exact (ih _ h1).snoc e1.1

/-- **The guarded window state**: the chain's first `s` entries are related to entries of the first encoding, and the
schedule's state holds. -/
def gSt (s : ℕ) (W : UInt64 → ℕ) (cs : List (Q × D) → List (CSub D)) (toT2 : I2 → TItem) (P : List (Q × D))
    (τ : List (I2 × D)) : Prop :=
  (∃ τ1 : List (I1 × D), List.Forall₂ (RlE Rl) τ1 (τ.take s)) ∧ csSt W cs toT2 P τ

/-- **`hround` for the guarded state**: past the first `s` entries a step does not change the guard. -/
theorem gW_round [Fintype D] [Nonempty D] (s : ℕ) (W : UInt64 → ℕ) (cs : List (Q × D) → List (CSub D)) (toT2 : I2 → TItem)
    (S : Steps I2) (e : ℝ≥0∞) (P : List (Q × D)) (τ : List (I2 × D)) (it : I2) (hin : csIn s (τ.map Prod.fst))
    (hr : ¬ csSt W cs toT2 P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure
        {b | csSt W cs toT2 P (τ ++ S.ents it (List.ofFn b))} ≤ e)
    (hns : ¬ gSt Rl s W cs toT2 P τ) :
    (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure
      {b | gSt Rl s W cs toT2 P (τ ++ S.ents it (List.ofFn b))} ≤ e := by
  have hs : s ≤ τ.length := by
    unfold csIn at hin
    rwa [List.length_map] at hin
  have htk : ∀ x : List (I2 × D), (τ ++ x).take s = τ.take s := fun x => List.take_append_of_le_length hs
  by_cases hg : ∃ τ1 : List (I1 × D), List.Forall₂ (RlE Rl) τ1 (τ.take s)
  · refine le_trans (MeasureTheory.measure_mono
      (fun b (hb : gSt Rl s W cs toT2 P (τ ++ S.ents it (List.ofFn b))) => hb.2)) (hr (fun h => hns ⟨hg, h⟩))
  · have hsub : {b : Fin (S.wd it) → D | gSt Rl s W cs toT2 P (τ ++ S.ents it (List.ofFn b))} ⊆ ∅ := by
      intro b hb
      obtain ⟨τ1, h1⟩ := hb.1
      rw [htk] at h1
      exact hg ⟨τ1, h1⟩
    refine le_trans (MeasureTheory.measure_mono hsub) ?_
    rw [MeasureTheory.measure_empty]
    exact zero_le

/-- **`hstab` for the guarded state**, from the one-key stability at chains of `s` entries of the FIRST encoding. -/
theorem gW_stab [Fintype D] [Nonempty D] [DecidableEq D] (hst : C2.start = C1.start) (hl : ∀ d a b, Rl a b → C2.link d b = C1.link d a)
    {toT1 : I1 → TItem} {toT2 : I2 → TItem} (hT : ∀ a b, Rl a b → toT2 b = toT1 a) (S : Steps I2)
    (W : UInt64 → ℕ) (cs : List (Q × D) → List (CSub D)) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a)
    (hstab0 : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (I1 × D)) (qs : List Q), C1.Chain H τ qs →
      τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ ext : List (TItem × D),
          allSt W (cs P) (τ.map (toTE toT1) ++ ext) ↔ allSt W (cs P') (τ.map (toTE toT1) ++ ext))
    (H : Q → D) (P P' : List (Q × D)) (τ : List (I2 × D)) (qs : List Q) (hc : C2.Chain H τ qs)
    (hin : csIn s (τ.map Prod.fst)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P')
    (hans : ∀ e ∈ P', e.2 = H e.1) :
    (gSt Rl s W cs toT2 P τ ↔ gSt Rl s W cs toT2 P' τ)
      ∧ ∀ (it : I2) (ds : List D),
        (gSt Rl s W cs toT2 P (τ ++ S.ents it ds) ↔ gSt Rl s W cs toT2 P' (τ ++ S.ents it ds)) := by
  have hs : s ≤ τ.length := by
    unfold csIn at hin
    rwa [List.length_map] at hin
  have key : ∀ ext : List (I2 × D), gSt Rl s W cs toT2 P (τ ++ ext) ↔ gSt Rl s W cs toT2 P' (τ ++ ext) := by
    intro ext
    unfold gSt
    rw [List.take_append_of_le_length hs]
    refine and_congr_right (fun hg => ?_)
    obtain ⟨τ1, hrel⟩ := hg
    obtain ⟨qs₀, hc₀, hq₀⟩ := chain_take C2 H hc s hs
    have hc1 := chain_rel C1 C2 Rl hst hl H hc₀ τ1 hrel
    have hl1 : τ1.length = s := by
      rw [hrel.length_eq, List.length_take]
      omega
    have hsplit : (τ ++ ext).map (toTE toT2)
        = τ1.map (toTE toT1) ++ ((τ.drop s ++ ext).map (toTE toT2)) := by
      rw [← map_toTE_rel Rl hT hrel, ← List.map_append, ← List.append_assoc, List.take_append_drop]
    unfold csSt
    rw [hsplit]
    exact everSt_congr_pre W (cs P) (cs P') s _ (by rw [List.length_map, hl1]) (hwin P) (hwin P')
      (hstab0 H P P' τ1 qs₀ hc1 hl1 (fun y hy => hq y (hq₀ y hy)) hpre hans) _
  refine ⟨?_, fun it ds => key _⟩
  have h := key []
  rwa [List.append_nil] at h

/-- **STARTS NOT ESCAPED** at the first `s` heads when they have at most `s` items. -/
theorem gW_start [Fintype D] [Nonempty D] [DecidableEq D] (W : UInt64 → ℕ) (cs : List (Q × D) → List (CSub D)) (toT2 : I2 → TItem) (S : Steps I2) (s : ℕ)
    (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) (P : List (Q × D)) (H : Q → D) (hd : List I2)
    (hhd : ((hd.take s).flatMap S.items).length ≤ s) :
    ¬ gSt Rl s W cs toT2 P (C2.chainFrom H [] ((hd.take s).flatMap S.items)) :=
  fun h => csW_start_heads W cs toT2 S C2 s hwin P H hd hhd h.2

end Gen

/-! ## 2. The stage squeeze-run windows on the nest chain -/

section Stage

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) {L : ℕ}

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_sq_event)

/-- **The stage's squeeze-run event on its trace is an escape** under any rule agreeing with `W1` on the trace. -/
theorem stW_trace (sxs : List (SqX K L)) (Lg : List (QB L × Dig)) (W : UInt64 → ℕ) (τ : List (TItem × Dig))
    (hag : WAgree W W1 τ) (h1 : ∃ sx ∈ sxs, sx.a ≤ τ.length ∧ ¬ sx.St Lg (τ.take sx.a) [])
    (h2 : ∀ sx ∈ sxs, subSt W1 (sqSub U sx Lg) τ) :
    everSt W (sxs.map (fun sx => sqSub U sx Lg)) τ := by
  obtain ⟨hdoom, hall⟩ := jcsf_sq_event U sxs Lg τ τ rfl h1 h2
  exact (everSt_agree W W1 _ τ hag).mpr (csW_end W1 _ τ hdoom hall)

/-- **THE STAGE WINDOW'S EVENT ON THE NEST CHAIN.** At a stage root of key `kS` with offset `off kS = o`, under the
forest rule `Wf` read at `Wf (· + o)`, the reader `toTO off o` and the nest steps `stepsK off Wf`, with heads the
stage's operations lifted to `std kS` items: the event of `Stages.RunFS.jcsf_sq_alive` on the stage trace (a sub-protocol
doomed at its window, every sub-protocol alive) implies that the guarded window is not escaped at the first `s` heads
and escaped at the end, at any log `RL` on which the prover's log reads back. -/
theorem stW_event (hL64 : L < 2 ^ 64) (kS : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
    (o : UInt64) (hoff : off kS = o) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (sxs : List (SqX K L)) {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (s : ℕ) (hwin : ∀ sx ∈ sxs, s < sx.a)
    (G : QB L → Dig) (RL : List (QB L × Dig)) (hP : proverLog A RL = (A.runLog G).2)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hfit : ∀ op ∈ ops (A.run G), op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) (hsl : s ≤ (ops (A.run G)).length)
    (h1 : ∃ sx ∈ sxs, sx.a ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))).length
      ∧ ¬ sx.St (A.runLog G).2 ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))).take sx.a) [])
    (h2 : ∀ sx ∈ sxs, subSt W1 (sqSub U sx (A.runLog G).2)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))) :
    ¬ gSt (RlN R L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTO R L off o) RL
        ((nestEncB R kS domain hs L hL).chainFrom G []
          (((liftNK R L kS (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).take s).flatMap
            (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items))
      ∧ gSt (RlN R L kS) s (fun c => Wf (c + o)) (sqAt U sxs A) (toTO R L off o) RL
        ((nestEncB R kS domain hs L hL).chainFrom G []
          ((liftNK R L kS (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).flatMap
            (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items)) := by
  have hss : Link.stpsOps (Link.opsStps (ops (A.run G))) = ops (A.run G) := Link.stpsOps_opsStps _
  have hfit' : ∀ op ∈ Link.stpsOps (Link.opsStps (ops (A.run G))), op.len ≤ L := by rw [hss]; exact hfit
  have hnr' : ∀ t ∈ opItems 0 (Link.stpsOps (Link.opsStps (ops (A.run G)))), ¬ rekeyShaped R t := by
    rw [hss]; exact hnr
  have hheads : ∀ t ∈ Link.stpHeads 0 (Link.opsStps (ops (A.run G))), ¬ rekeyShaped R t :=
    fun t ht => hnr' t (Link.stpHeads_mem _ 0 _ hok t ht)
  refine ⟨gW_start (nestEncB R kS domain hs L hL) (RlN R L kS) _ _ _ _ s (WinSq.sqW_win U sxs A s hwin) RL G _ ?_, ?_⟩
  · rw [liftNK_take_len R L kS off o hoff Wf hW hW64 _ hheads s]
    have hok' : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G)) ++ []) := by
      rw [List.append_nil]; exact hok
    have hfh : ∀ it ∈ Link.stpHeads 0 (Link.opsStps (ops (A.run G)) ++ []), it.Ok ∧ it.len ≤ L := by
      rw [List.append_nil]
      intro it hit
      exact opItems_fit L hL64 0 _ hfit' it (Link.stpHeads_mem _ 0 _ hok it hit)
    have := Link.heads_single L (fun c => Wf (c + o)) (fun _ => hW _) (fun _ => hW64 _) (ops (A.run G)) [] 0 s hsl
      hok' hfh
    rw [List.append_nil] at this
    exact this.le
  · refine ⟨⟨_, List.forall₂_take s (chainFrom_rel (chainEncB kS domain hs L hL) (nestEncB R kS domain hs L hL)
      (RlN R L kS) rfl (nest_link_rel R L kS domain hs hL) G _ _ [] [] List.Forall₂.nil
      (flatMap_rel (RlN R L kS) _ _ (stepsK_rel R L kS off o hoff Wf hW hW64)
        (liftNK_rel R L kS _ hheads)))⟩, ?_⟩
    unfold csSt
    have hc := cChainN_stps R L kS domain hs hL hL64 off o hoff Wf hW hW64 G _ hok hfit' hnr'
    unfold cChain at hc
    rw [hc, hss]
    unfold sqAt
    rw [hP]
    exact stW_trace U sxs _ _ _ (WinSc.wAgree_opTrace _ (liftH G) _ _ hok) h1 h2

end Stage

/-! ## Non-vacuity -/

section NonVac

/-- The guard holds at `WinNest`'s one-squeeze fixture: its lifted heads are related. -/
theorem gd_ok : ∃ τ1 : List (ItB 128 × Dig), List.Forall₂ (RlE (RlN rAll 128 none)) τ1
    ((liftNK rAll 128 none [.squeeze 0]).map (fun b => (b, dig0))) := by
  refine ⟨(liftItems 128 [.squeeze 0]).map (fun a => (a, dig0)), ?_⟩
  refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
  exact wn_ok.imp (fun _ _ h => ⟨h, rfl⟩)

/-- **Failure fixture**: a hand-off item is related to no one-key item, so the guard fails at a chain starting with
one. -/
theorem gd_fail (a : ItB 128) (h : (NIt.rekey none dig0 [] : NIt).Fits rAll 128) :
    ¬ RlN rAll 128 none a ⟨.rekey none dig0 [], h⟩ := by
  intro hr
  cases hr

/-- A hand-off item that fits (`rAll`, an empty label, `128` bytes). -/
theorem gdRkFits : (NIt.rekey none dig0 [] : NIt).Fits rAll 128 := ⟨rfl, by decide, by decide⟩

/-- The component's non-vacuity (gate convention): the guard holds at the one-squeeze fixture's lifted heads, and a
hand-off item is related to no one-key item (the guard can fail); the windows' cap at `5` is strictly between `0` and
`1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List TItem
  premises ts := ∀ t ∈ ts, ¬ rekeyShaped rAll t
  honestAccepts ts := (∃ τ1 : List (ItB 128 × Dig), List.Forall₂ (RlE (RlN rAll 128 none)) τ1
      ((liftNK rAll 128 none ts).map (fun b => (b, dig0))))
    ∧ (∀ a : ItB 128, ¬ RlN rAll 128 none a ⟨.rekey none dig0 [], gdRkFits⟩)
    ∧ (0 : ℝ≥0∞) < WinSc.scEps 5 ∧ WinSc.scEps 5 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[.squeeze 0], fun t ht => by
    rw [List.mem_singleton] at ht
    subst ht
    exact id, gd_ok, fun a => gd_fail a gdRkFits, WinSc.scEps_pos, WinSc.scEps_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
