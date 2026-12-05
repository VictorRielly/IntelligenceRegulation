/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L12 (record item 3, generic part):
**a hand-off chain of sub-protocols as ONE `WinCs` window** (the later rungs' window `[W2h, W2b, W3h, W3b, BL, BP]`
of block `k`, `RelInst.JBW`'s later-rung window).

`Hand3.handCs3` releases a sender once its receiver enters its window DOOMED (`CodeHandoff.handRel`): the doom is
handed on. Here the same for a list of any length (`handL`: sub-protocol `i` released by `handRel` of sub-protocol
`i + 1`, the last never), at ANY width rule `W` and steps `S` (the forest's rule on block roots, the tower's `wJ`
extended by the later runs, is the closure lane's), in the form `WinCs` and `AsmInst.run_sound_cover` take:

* `relOf`, `handL`, `handL_sk`, `handL_mem` (a member is a schedule member with its release replaced), `ANd`,
  `ANd_tail` (windows nondecreasing);
* **`handL_frame`** (`csW_round`'s `hframe`, windows nondecreasing);
* **`lrW_round`** (`hround`: `WinCs.csW_round` at `handL`; each member round-by-round sound, error `≤ εmax`),
  `lrW_stab` (`hstab`: the schedule does not read the log), `lrW_start` (STARTS NOT ESCAPED at the first `s` heads);
* `HandOK` (every receiver entered at a whole step before the chain's end, each hand-off "receiver's start claim ⇒
  sender alive", the last alive), **`allSt_handL`** (then every member is alive or released),
  **`handL_end`** (the window's cover: the FIRST member entering its window doomed, with `HandOK`, is an ESCAPE of the
  window at the end, `WinCs.csW_end`): `hEv`'s end half.

Premises: no premise carrying a conclusion; the hand-offs are the rungs' (`tail_hand`, `rung_hand_out`,
`base_hand_out`, `tailE_hand`), supplied at J's instance.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `WinCs`'s one-round fixture (`WinCs.c1`, digests `Fin 64`, window `1`,
error `1/64`), `handL w1 [c1]` is `WinCs.c1Cs`'s schedule; `lrW_round` at the doomed chain `tau0` and the next squeeze
bounds the escape set, which has a member (digest `0`), by a charge below `1`; and `handL_end` gives the escape at
`tau0 ++ [(sq1 1, 0)]` (`lw_end`, `lw_mem`). Failure fixture `lw_fail`: with a second member `cDead` (window `1`,
state false), at the one-entry chain `[(squeeze 0, 0)]` the receiver's window is not before the chain's end, so
`HandOK` fails there (the cover needs it).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCs
import ZK60Formal.Lib.SegmentRun.JTowerSound.Hand3

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterWin

open ZK60.Sound
open ZK60.Exec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open scoped ENNReal

/-! ## 1. The hand-off list -/

section Hand

variable {D : Type} (W : UInt64 → ℕ)

/-- **A member's release**: by `handRel` of the next member (the next member entered its window doomed); the last
member is never released. -/
def relOf : List (CSub D) → List (TItem × D) → Prop
  | [] => fun _ => False
  | c :: _ => handRel W c.a c.St

/-- **The hand-off schedule**: each member released by `relOf` of the members after it. -/
def handL : List (CSub D) → List (CSub D)
  | [] => []
  | c :: cs => withRel c (relOf W cs) :: handL cs

theorem handL_sk : ∀ cs : List (CSub D), (handL W cs).map CSub.sk = cs.map CSub.sk
  | [] => rfl
  | c :: cs => by
    rw [handL, List.map_cons, List.map_cons, handL_sk cs]
    rfl

theorem handL_mem : ∀ (cs : List (CSub D)) (c : CSub D), c ∈ handL W cs →
    ∃ c₀ ∈ cs, c.a = c₀.a ∧ c.R = c₀.R ∧ c.ε = c₀.ε ∧ c.St = c₀.St
  | [], _, h => by simp [handL] at h
  | c₀ :: cs, c, h => by
    rw [handL, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨c₀, List.mem_cons_self, rfl, rfl, rfl, rfl⟩
    · obtain ⟨c₁, h1, h2⟩ := handL_mem cs c h
      exact ⟨c₁, List.mem_cons_of_mem _ h1, h2⟩

/-- **The windows are nondecreasing** along the list. -/
def ANd : List (CSub D) → Prop
  | [] => True
  | [_] => True
  | c :: c' :: cs => c.a ≤ c'.a ∧ ANd (c' :: cs)

theorem ANd_tail : ∀ (c : CSub D) (cs : List (CSub D)), ANd (c :: cs) → ANd cs
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

/-- **`csW_round`'s frame at the hand-off schedule**, windows nondecreasing. -/
theorem handL_frame : ∀ (cs : List (CSub D)), ANd cs →
    ∀ (k : ℕ) (c : CSub D) (τ : List (TItem × D)) (h : TItem) (ks : List UInt64) (ds : List D),
      (handL W cs)[k]? = some c → tRem W τ = some 0 → ks.length + 1 = tWd W h →
      ds.length = ks.length + 1 → ¬ subSt W c τ → c.rel (τ ++ stE h ks ds) →
        ∃ k' c', k < k' ∧ (handL W cs)[k']? = some c' ∧ ¬ subSt W c' τ
  | [], _, k, c, _, _, _, _, hc, _, _, _, _, _ => by simp [handL] at hc
  | c₀ :: cs, hch, k, c, τ, h, ks, ds, hc, hτ, hk, hd, hns, hrel => by
    rcases k with _ | k
    · rw [handL, List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      rcases cs with _ | ⟨c₁, cs⟩
      · exact absurd hrel id
      · have h01 : c₀.a ≤ c₁.a := hch.1
        have hch1 : ANd (c₁ :: cs) := hch.2
        refine ⟨1, withRel c₁ (relOf W cs), Nat.zero_lt_one, rfl,
          sender_frame W c₀ c₁ (relOf W cs) (fun τ' hl hr => ?_) τ h ks ds hτ hk hd hns hrel⟩
        rcases cs with _ | ⟨c₂, cs⟩
        · exact hr
        · have h12 : c₁.a ≤ c₂.a := hch1.1
          have := hr.1
          omega
    · rw [handL, List.getElem?_cons_succ] at hc
      obtain ⟨k', c', hlt, hc', hn'⟩ := handL_frame cs (ANd_tail c₀ cs hch) k c τ h ks ds hc hτ hk hd hns hrel
      exact ⟨k' + 1, c', by omega, by rw [handL, List.getElem?_cons_succ]; exact hc', hn'⟩

/-- **The hand-offs hold at the chain `τ`**: every receiver entered its window at a whole step before `τ`'s end, its
start claim makes its sender alive, and the last member is alive at `τ`. -/
def HandOK (τ : List (TItem × D)) : List (CSub D) → Prop
  | [] => True
  | [c] => rdAlive W c τ
  | c :: c' :: cs => (c'.St (τ.take c'.a) [] → rdAlive W c τ) ∧ c'.a < τ.length ∧ tRem W (τ.take c'.a) = some 0
      ∧ HandOK τ (c' :: cs)

/-- **Every member is alive or released** when the hand-offs hold. -/
theorem allSt_handL (τ : List (TItem × D)) : ∀ cs : List (CSub D), HandOK W τ cs → allSt W (handL W cs) τ
  | [], _ => fun k c hc => by simp [handL] at hc
  | [c], h => fun k c' hc => by
    rcases k with _ | k
    · rw [handL, List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact Or.inr (Or.inl h)
    · simp [handL] at hc
  | c :: c' :: cs, h => fun k c'' hc => by
    obtain ⟨hhand, hlt, ht, hrest⟩ := h
    rcases k with _ | k
    · rw [handL, List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      by_cases hst : c'.St (τ.take c'.a) []
      · exact Or.inr (Or.inl (hhand hst))
      · exact Or.inr (Or.inr ⟨hlt, ht, hst⟩)
    · rw [handL, List.getElem?_cons_succ] at hc
      exact allSt_handL τ (c' :: cs) hrest k c'' hc

/-- **The window's cover (`hEv`'s end half)**: the first member entering its window doomed (at a whole step, within
the chain), with the hand-offs holding at the chain's end and the second window not before the first, is an ESCAPE of
the hand-off schedule at the end. -/
theorem handL_end [Fintype D] [Nonempty D] [DecidableEq D] (c : CSub D) (cs : List (CSub D)) (τ : List (TItem × D)) (hok : HandOK W τ (c :: cs))
    (ha : c.a ≤ τ.length) (ht : tRem W (τ.take c.a) = some 0) (hd : ¬ c.St (τ.take c.a) [])
    (hle : ∀ c' ∈ cs.head?, c.a ≤ c'.a) : everSt W (handL W (c :: cs)) τ := by
  refine csW_end W _ τ ⟨0, withRel c (relOf W cs), rfl, ha, ht, hd, fun hr => ?_⟩ (allSt_handL W τ _ hok)
  rcases cs with _ | ⟨c', cs⟩
  · exact hr
  · have h1 : c'.a < (τ.take c.a).length := hr.1
    have h2 := hle c' rfl
    rw [List.length_take] at h1
    omega

end Hand

/-! ## 2. The window core of a hand-off schedule -/

section Core

variable {D It' Q : Type} [Fintype D] [Nonempty D] [DecidableEq D]

/-- **`hround` at the hand-off schedule** (`WinCs.csW_round`): from a not-escaped chain of whole steps, a uniform step
escapes with probability at most the step's charge `csE` (each member round-by-round sound with error `≤ εmax`, the
windows nondecreasing). -/
theorem lrW_round (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (cs : List (CSub D))
    (hch : ANd cs) (hR : ∀ c ∈ cs, RbrWide c.R.n c.R.w c.St c.ε) (εmax : ℝ≥0∞)
    (hε : ∀ c ∈ cs, c.ε ≤ εmax) (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S) (P : List (Q × D))
    (τ : List (It' × D)) (it : It') (hbd : ∃ hs : List It', τ.map Prod.fst = hs.flatMap S.items)
    (hns : ¬ csSt W (fun _ : List (Q × D) => handL W cs) toT P τ) :
    (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure
        {b | csSt W (fun _ : List (Q × D) => handL W cs) toT P (τ ++ S.ents it (List.ofFn b))}
      ≤ csE W (cs.map CSub.sk) εmax toT τ it :=
  csW_round W hW (fun _ => handL W cs) (cs.map CSub.sk) (fun _ => handL_sk W cs) εmax
    (fun _ c hc => by
      obtain ⟨c₀, h0, ha, hRe, hεe, hSt⟩ := handL_mem W cs c hc
      rw [hRe, hεe, hSt]
      exact hR c₀ h0)
    (fun _ c hc => by
      obtain ⟨c₀, h0, -, -, hεe, -⟩ := handL_mem W cs c hc
      rw [hεe]
      exact hε c₀ h0)
    (fun _ => handL_frame W cs hch) toT S hS P τ it hbd hns

/-- **`hstab` at the hand-off schedule** (`WinCs.csW_stab`): the schedule does not read the log, so the state is the
same at two logs. -/
theorem lrW_stab (W : UInt64 → ℕ) (cs : List (CSub D)) (toT : It' → TItem) (S : Steps It') (E : ChainEnc It' Q D)
    (s : ℕ) (hwin : ∀ c ∈ cs, s < c.a) (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q)
    (hc : E.Chain H τ qs) (hin : csIn s (τ.map Prod.fst)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P')
    (hans : ∀ e ∈ P', e.2 = H e.1) :
    (csSt W (fun _ : List (Q × D) => handL W cs) toT P τ ↔ csSt W (fun _ : List (Q × D) => handL W cs) toT P' τ)
      ∧ ∀ (it : It') (ds : List D), (csSt W (fun _ : List (Q × D) => handL W cs) toT P (τ ++ S.ents it ds)
        ↔ csSt W (fun _ : List (Q × D) => handL W cs) toT P' (τ ++ S.ents it ds)) :=
  csW_stab W (fun _ => handL W cs) toT S E s
    (fun _ c hc => by
      obtain ⟨c₀, h0, ha, -⟩ := handL_mem W cs c hc
      rw [ha]
      exact hwin c₀ h0)
    (fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) H P P' τ qs hc hin hq hpre hans

/-- **STARTS NOT ESCAPED** at the first `s` heads, every window after the first `s` entries. -/
theorem lrW_start (W : UInt64 → ℕ) (cs : List (CSub D)) (toT : It' → TItem) (S : Steps It') (E : ChainEnc It' Q D)
    (s : ℕ) (hwin : ∀ c ∈ cs, s < c.a) (P : List (Q × D)) (H : Q → D) (hd : List It')
    (hhd : ((hd.take s).flatMap S.items).length ≤ s) :
    ¬ csSt W (fun _ : List (Q × D) => handL W cs) toT P (E.chainFrom H [] ((hd.take s).flatMap S.items)) :=
  csW_start_heads W (fun _ => handL W cs) toT S E s
    (fun _ c hc => by
      obtain ⟨c₀, h0, ha, -⟩ := handL_mem W cs c hc
      rw [ha]
      exact hwin c₀ h0) P H hd hhd

/-- **The window's escape at the end** (`hEv`'s end half on a chain of items): the first member entering its window
doomed, with the hand-offs holding at the chain's end. -/
theorem lrW_end (W : UInt64 → ℕ) (c : CSub D) (cs : List (CSub D)) (toT : It' → TItem) (P : List (Q × D))
    (τ : List (It' × D)) (hok : HandOK W (τ.map (toTE toT)) (c :: cs)) (ha : c.a ≤ τ.length)
    (ht : tRem W ((τ.map (toTE toT)).take c.a) = some 0) (hd : ¬ c.St ((τ.map (toTE toT)).take c.a) [])
    (hle : ∀ c' ∈ cs.head?, c.a ≤ c'.a) :
    csSt W (fun _ : List (Q × D) => handL W (c :: cs)) toT P τ :=
  handL_end W c cs _ hok (by rw [List.length_map]; exact ha) ht hd hle

end Core

end ZK60.Lib.SegmentRun.JTowerSound.LaterWin

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterWin

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs

/-- `handL` of `WinCs`'s one-round fixture is its schedule (`c1`'s release is already `False`). -/
theorem handL_c1 : handL w1 [c1] = [c1] := rfl

/-- **`lrW_round` at the fixture**: at the doomed chain `tau0` and the next squeeze. -/
theorem lw_round :
    (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
        {b | csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) []
          (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
      ≤ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) :=
  lrW_round w1 w1_pos [c1] trivial (fun c hc => by
      rw [List.mem_singleton] at hc; subst hc; exact c1_rbr) wcE1
    (fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact le_rfl) _ s1 c1_stepsOK [] tau0 (sq1 1) c1_hbd
    c1_tau0_not

/-- **`handL_end` at the fixture**: `c1`, doomed at its window, alive after the next squeeze with digest `0`. -/
theorem lw_end : csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) []
    (tau0 ++ [(sq1 1, 0)]) := by
  have hm : (tau0 ++ [(sq1 1, 0)]).map (toTE (fun it : ItB 64 => it.1))
      = [(TItem.squeeze 0, (0 : Fin 64)), (TItem.squeeze 1, 0)] := rfl
  refine lrW_end w1 c1 [] _ [] _ ?_ (by decide) (by rw [hm]; exact c1_tRem) (by rw [hm]; rintro ⟨m, hm'⟩; cases hm')
    (fun _ h => by cases h)
  rw [hm]
  refine ⟨c1_tRem, ?_⟩
  change liftC _ (cRd wcR1 w1 [(TItem.squeeze 1, (0 : Fin 64))])
  rw [c1_cRd_one]
  exact ⟨[], rfl⟩

/-- **Failure fixture**: a second member at window `1` that never holds (`St` false) and has no rounds; at the
doomed chain `[(squeeze 0, 0)]` its start is doomed and it is not alive at the end, so `HandOK` fails (the cover
needs the hand-offs and the last member alive). -/
noncomputable def cDead : CSub (Fin 64) := ⟨1, wcR1, wcE1, fun _ _ => False, fun _ => False⟩

theorem lw_fail : ¬ HandOK w1 [(TItem.squeeze 0, (0 : Fin 64))] [c1, cDead] := by
  rintro ⟨-, hlt, -⟩
  exact absurd hlt (by decide)

/-- The component's non-vacuity (gate convention): at `WinCs`'s one-round fixture, `lrW_round` bounds the escape set
at the doomed chain `tau0` and the next squeeze (`lw_round`), which has a member (digest `0`, by `lw_end`), at a charge
below `1` (`WinCs.c1_bound_lt_one`); failure fixture `lw_fail` (`HandOK` fails at the doomed chain). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := ¬ csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) [] tau0
    ∧ ¬ HandOK w1 [(TItem.squeeze 0, (0 : Fin 64))] [c1, cDead]
  honestAccepts b := b ∈ {b | csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) []
      (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
        {b | csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) []
          (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
      ≤ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1

/-- **The escape set has a member**: the digest `0`. -/
theorem lw_mem :
    (fun _ => 0 : Fin (s1.wd (sq1 1)) → Fin 64) ∈ {b | csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1])
      (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))} := by
  have he : s1.ents (sq1 1) (List.ofFn (fun _ => 0 : Fin (s1.wd (sq1 1)) → Fin 64)) = [(sq1 1, 0)] := rfl
  rw [Set.mem_ofPred_eq, he]
  exact lw_end

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, ⟨c1_tau0_not, lw_fail⟩, lw_mem, lw_round, c1_bound_lt_one⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterWin
