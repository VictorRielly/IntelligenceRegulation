/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L25: **the later rungs' window on
the tower chain's root, read with keys, and its stability on the step family.**

**Where the window sits.** At J the first replay, W2, W3 and BASE are ONE transcript chain under `kOpen` on the fresh
forest root `c_T = (some kOpen, startMsg firstOpeningProfile)` (closure lane's reading of the installed verifier): a
one-key chain, no rekey item. The later inclusion `LaterPos.ljSix_pos` concludes the window's escape on that chain READ
WITH KEYS (`toTK`: labels `keyBytes kOpen ++ l`, squeeze counters `c + off kOpen`, the rule `W` itself), the reading of
every J-level lemma feeding it (`LaterHrd.fL_readAll_J`'s label, `LaterCtr.ljHok`'s offset). `LaterPlug.IsLWin` reads
the forest with `toTF` (plain labels, counters `c + off k - o`), so it cannot host `ljSix_pos`'s conclusion; here is
its twin with the keyed reading.

**Why the stability is asked on the step family.** `LaterPlug.lPlug_stab` asks the schedule's one-key stability at the
start segment for EVERY extension `ext` (`hstab0`). That premise is FALSE for the later window's log readers: its
members read the log (W3's table `Vn`, U's row `un`, BASE's `Dn`/`Mn`, W2's message reader) at roots absorbed PAST the
start segment, i.e. inside `ext`, which is not logged; a reader cutting the prover's log at the root's first
absorption (`cutAt`) then changes with a longer log (fixture `lk_cutFail`: no absorption logged, one more entry moves
the cut). The tower lane met the same fact for the first rung's W2 message (`FirstFS.jfs_handoff_fam`). Here `hstab`
is derived from the stability on the step family `FirstFS.JFamEq` (prefixes of a logged chain, or of it and one more
step), the form a cut reader meets when the members read the log only at roots absorbed in completed rounds.

**What is proved.**
* `toTFK` (the forest item read with its key), **`stepsF_okK`** (the forest's steps are whole steps of the rule `Wf`
  read through `toTFK`);
* **`IsLWinK`** (data equations: root, range `csIn s`, state `gSt (RlF .. kB) s Wf (fun P => handL Wf (cs P)) toTFK`,
  start `s`, heads `hd`, error `csE Wf sk εmax toTFK`), **`lK_round`** (PROBABILITY BOUND: the per-step escape at
  most `csE`, through `LaterPlug.lrP_round`), `lK_e` (cap `≤ εmax`), **`lK_stabF`** (RunFS's `hstab` from `JFamEq` of
  the schedule's `allSt`), `lK_cov`, `lK_start`, **`lK_ev`** (the window's EVENT: not escaped at the first `s` heads,
  escaped at the end, from the keyed escape `everSt Wf (handL Wf (cs P)) τ` on the chain's keyed reading `τ`, the
  form `ljSix_pos` concludes).
Named premises (none carrying a conclusion): the members' round facts, window order and skeleton (as `lPlug_round`),
`hfam` (the step-family stability of the schedule's combined state), and for the event the chain identity `hτ` (the
keyed reading of the forest chain is `τ`: `NestOps.runSteps_nest` on the one-key chain), the header guard `hgd` (the
first `s` entries are one-key items under `kB`) and the start-heads bound `hhd`.

Witness (`nonVacuity`): the round bound's core `LaterPlug.lp_round` at `WinCs`'s one-round fixture bounds an escape set
with a member (`LaterWin.lw_mem`) by a charge below `1` (`WinCs.c1_bound_lt_one`); failure fixture `lk_cutFail` (the
any-extension stability fails for a cut reader at an unlogged root, so the family form is needed).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterPlug
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstFS

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterKWin

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start)
open ZK60.Lib.SegmentRun.JTower (JFam JFamEq toTK stepsK_ok)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (lrP_round handL_win)
open scoped ENNReal

/-! ## 1. The keyed forest reading -/

section Keyed

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)

/-- **A forest item read with its key** (`toTK` of the nest item). -/
def toTFK (it : ItF R Ks L) : TItem := toTK R L off it.1

/-- **The forest's steps are whole steps of `Wf` read with keys.** -/
theorem stepsF_okK (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) :
    StepsOK Wf (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) := by
  intro it
  obtain ⟨ks, h1, h2⟩ := stepsK_ok R L off Wf hW hW64 it.1
  refine ⟨ks, ?_, h2⟩
  have e : ((stepsF R Ks L off Wf hW hW64).items it).map (toTFK R Ks L off)
      = (((stepsF R Ks L off Wf hW hW64).items it).map Subtype.val).map (toTK R L off) := by
    rw [List.map_map]
    rfl
  rw [e, stepsF_items_val]
  exact h1

end Keyed

/-! ## 2. The later rungs' window, keyed reading -/

section Plug

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kB : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {W α : Type}

/-- **Window `w` IS a later-rung window on a root, read with keys** (data equations only): the hand-off schedule
`handL Wf (cs P)` at the log `P`, skeleton `sk`, cap `εmax`, start `s`, heads `hd`. -/
structure IsLWinK (cs : List (QB L × Dig) → List (CSub Dig)) (sk : List CSk) (εmax : ℝ≥0∞) (s : ℕ)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (hd : α → List (ItF R Ks L)) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kB, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn s
  St_eq : Wd.St w = gSt (RlF R Ks L kB) s Wf (fun P => handL Wf (cs P)) (toTFK R Ks L off)
  s_eq : Wd.s w = s
  heads_eq : Wd.heads w = hd
  e_eq : Wd.e w = csE Wf sk εmax (toTFK R Ks L off)

variable {R Ks st hinj hst kB domain hL off Wf hW hW64}
variable {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk} {εmax : ℝ≥0∞} {s : ℕ}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}

/-- **`hround` at a keyed later-rung window**: from the members' round facts, the window order and one skeleton
(`LaterPlug.lrP_round` at the keyed reading). -/
theorem lK_round (hsk : ∀ P, (cs P).map CSub.sk = sk) (hch : ∀ P, ANd (cs P))
    (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε) (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax)
    (hw : IsLWinK R Ks st kB domain hL off Wf cs sk εmax s Wd hd w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  exact gW_round (RlF R Ks L kB) s Wf (fun P => handL Wf (cs P)) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) _
    P τ it hin
    (fun hns' => lrP_round Wf hW cs sk hsk hch hR εmax hε (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64)
      (stepsF_okK R Ks L off Wf hW hW64) P τ it hbd hns') hns

/-- **The cap at a keyed later-rung window.** -/
theorem lK_e (hw : IsLWinK R Ks st kB domain hL off Wf cs sk εmax s Wd hd w) :
    ∀ τ it, Wd.e w τ it ≤ εmax := by
  intro τ it
  rw [hw.e_eq]
  exact csE_le _ _ _ _ τ it

/-- **`hstab` at a keyed later-rung window, from the stability on the step family** (`FirstFS.JFamEq` of the
schedule's combined state on the window's root chain). -/
theorem lK_stabF (hw : IsLWinK R Ks st kB domain hL off Wf cs sk εmax s Wd hd w)
    (hfam : JFamEq ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (toTFK R Ks L off)
      (stepsF R Ks L off Wf hW hW64) s (fun P X => allSt Wf (handL Wf (cs P)) X)) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  have hs : s ≤ τ.length := by
    unfold csIn at hin
    rwa [List.length_map] at hin
  have hX : ∀ X : List (ItF R Ks L × Dig),
      (∀ j, JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ ((X.map (toTE (toTFK R Ks L off))).take j)) →
        (Wd.St w P X ↔ Wd.St w P' X) := by
    intro X hj
    rw [hw.St_eq]
    unfold gSt csSt
    refine and_congr Iff.rfl (everSt_congr_prefixes _ _ _ _ (fun j => ?_))
    exact Iff.of_eq (hfam H P P' τ qs hc hs hq hpre hans _ (hj j))
  exact ⟨hX τ (fun j => Or.inl ⟨j, rfl⟩), fun it ds => hX _ (fun j => Or.inr ⟨it, ds, j, rfl⟩)⟩

/-- **`hcov` at a keyed later-rung window** (`WinCs.csW_cov`). -/
theorem lK_cov (hw : IsLWinK R Ks st kB domain hL off Wf cs sk εmax s Wd hd w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  exact csW_cov (stepsF R Ks L off Wf hW hW64) s (Wd.heads w a) pre it post h hsw

/-- **The keyed window is not escaped at its start** when no member starts within the first `s` entries and the first
`s` heads give at most `s` entries. -/
theorem lK_start (hwin : ∀ P, ∀ c ∈ cs P, s < c.a)
    (hw : IsLWinK R Ks st kB domain hL off Wf cs sk εmax s Wd hd w) (P : List (QB L × Dig)) (G : QB L → Dig)
    (a : α) (hhd : (((hd a).take s).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ s) :
    ¬ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  rw [hw.St_eq, hw.heads_eq, hw.s_eq]
  exact gW_start (C2 := (forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (RlF R Ks L kB) Wf
    (fun P => handL Wf (cs P)) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) s (handL_win Wf cs s hwin) P G
    (hd a) hhd

/-- **THE KEYED LATER WINDOW'S EVENT**: the keyed escape `everSt Wf (handL Wf (cs P)) τ` (the form
`LaterPos.ljSix_pos` concludes) on the keyed reading `τ` of the root's chain (`hτ`), with the header guard (`hgd`) and
the start-heads bound (`hhd`), is the window's event: not escaped at the first `s` heads, escaped at the end. -/
theorem lK_ev (hwin : ∀ P, ∀ c ∈ cs P, s < c.a)
    (hw : IsLWinK R Ks st kB domain hL off Wf cs sk εmax s Wd hd w) (P : List (QB L × Dig)) (G : QB L → Dig)
    (a : α) (hhd : (((hd a).take s).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ s)
    (τ : List (TItem × Dig))
    (hτ : (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off)) = τ)
    (hgd : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kB)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).take s))
    (hE : everSt Wf (handL Wf (cs P)) τ) :
    ¬ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  refine ⟨lK_start hwin hw P G a hhd, ?_⟩
  rw [hw.St_eq]
  refine ⟨hgd, ?_⟩
  unfold csSt
  rw [hτ]
  exact hE

end Plug

/-! ## 3. Fixtures -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs

/-- **Failure fixture (why the stability is asked on the step family)**: a reader cutting the log at a root's first
absorption, when no absorption of the root is logged, moves with one more log entry (`[]` vs `[(true, true)]`), so the
any-extension stability `hstab0` of `LaterPlug.lPlug_stab` fails for such readers at a root absorbed past the start. -/
theorem lk_cutFail :
    cutAt (fun _ : Bool => (none : Option ℕ)) 0 ([] : List (Bool × Bool))
      ≠ cutAt (fun _ : Bool => (none : Option ℕ)) 0 [(true, true)] := by
  decide

/-- The component's non-vacuity (gate convention): the round bound's core `LaterPlug.lp_round` at `WinCs`'s one-round
fixture bounds the escape set (member: digest `0`, `LaterWin.lw_mem`) by a charge below `1`
(`WinCs.c1_bound_lt_one`); failure fixture `lk_cutFail` (a cut reader at an unlogged root is not stable under a longer
log). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := ¬ csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) [] tau0
    ∧ cutAt (fun _ : Bool => (none : Option ℕ)) 0 ([] : List (Bool × Bool))
      ≠ cutAt (fun _ : Bool => (none : Option ℕ)) 0 [(true, true)]
  honestAccepts b := b ∈ {b | csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) []
      (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
        {b | csSt w1 (fun P : List (Unit × Fin 64) => handL w1 ((fun _ => [c1]) P)) (fun it : ItB 64 => it.1) []
          (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
      ≤ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, ⟨c1_tau0_not, lk_cutFail⟩, lw_mem, LaterPlug.lp_round, c1_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.LaterKWin
