/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L28: **the keyed later window
with a head start and an entry start** (coordinator ruling (a') on the over-long step-family finding).

**Why two starts.** `RunFS.Wins` reads a window's start twice: `Wd.s w` counts HEADS (`hcov`, the event's start
`(Wd.heads w a).take (Wd.s w)`), `Wd.inW w` counts ENTRIES (`hround`, `hstab`). `LaterKWin.IsLWinK` used one `s` for
both, so its start bound `hhd` (the first `s` heads give at most `s` entries) fails past wide squeeze steps. Here the
head start `sHd` and the entry start `sEnt` are separate: at J, `sEnt := a2 - 1` (one entry before W2's head), so
every reading in the window range has `a2 - 1 ≤ |τ|`, and W2's statement root at `a2 - 2` lies inside the LOGGED chain
`τ` whatever the step family appends (`FirstFS.JFam` admits over-long digest lists).

**What is proved** (the twins of `LaterKWin`'s plug-in facts, proofs unchanged up to the two starts):
* **`IsLWinK2`** (data equations: root, range `csIn sEnt`, state `gSt (RlF .. kB) sEnt ..`, head start `sHd`, heads,
  error), **`lK2_round`** (PROBABILITY BOUND: the per-step escape at most `csE`, via `LaterPlug.lrP_round`), `lK2_e`
  (cap `≤ εmax`), **`lK2_stabF`** (RunFS's `hstab` from `JFamEq` at the ENTRY start `sEnt`), **`lK2_cov`** (RunFS's
  `hcov` from the head-shape bound `hhdE`: when there are `sHd` heads, they give at least `sEnt` entries),
  **`lK2_start`** (not escaped at the first `sHd` heads when they give at most `sEnt` entries and every member's window
  is past `sEnt`), **`lK2_ev`** (the window's EVENT from the keyed escape on the chain's keyed reading).
Named premises (none carrying a conclusion): as `LaterKWin`, with the start bound split into `hhd` (at most `sEnt`
entries in the first `sHd` heads) and `hhdE` (at least `sEnt` when `sHd` heads exist); at J both are the one equality
`|first sHd heads' entries| = a2 - 1`.

Witness (`nonVacuity`): the round bound's core `LaterPlug.lp_round` at `WinCs`'s one-round fixture bounds an escape set
with a member (`LaterWin.lw_mem`) by a charge below `1` (`WinCs.c1_bound_lt_one`), and the split start bound holds at a
width-`2` squeeze head (`lk2_wideOk`: one head, two entries, `sHd = 1`, `sEnt = 2`); failure fixture `lk2_wideFail`:
at the same head the one-start bound (`sHd = sEnt = 1`) fails, so the two starts are needed.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterKWin

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFam JFamEq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (lrP_round handL_win)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK stepsF_okK)
open scoped ENNReal

section Plug

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kB : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {W α : Type}

/-- **Window `w` IS a keyed later-rung window with head start `sHd` and entry start `sEnt`** (data equations only). -/
structure IsLWinK2 (cs : List (QB L × Dig) → List (CSub Dig)) (sk : List CSk) (εmax : ℝ≥0∞) (sHd sEnt : ℕ)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (hd : α → List (ItF R Ks L)) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kB, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn sEnt
  St_eq : Wd.St w = gSt (RlF R Ks L kB) sEnt Wf (fun P => handL Wf (cs P)) (toTFK R Ks L off)
  s_eq : Wd.s w = sHd
  heads_eq : Wd.heads w = hd
  e_eq : Wd.e w = csE Wf sk εmax (toTFK R Ks L off)

variable {R Ks st hinj hst kB domain hL off Wf hW hW64}
variable {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk} {εmax : ℝ≥0∞} {sHd sEnt : ℕ}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}

/-- **`hround` at the two-start window** (`LaterPlug.lrP_round` at the keyed reading). -/
theorem lK2_round (hsk : ∀ P, (cs P).map CSub.sk = sk) (hch : ∀ P, ANd (cs P))
    (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε) (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt Wd hd w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  exact gW_round (RlF R Ks L kB) sEnt Wf (fun P => handL Wf (cs P)) (toTFK R Ks L off)
    (stepsF R Ks L off Wf hW hW64) _ P τ it hin
    (fun hns' => lrP_round Wf hW cs sk hsk hch hR εmax hε (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64)
      (stepsF_okK R Ks L off Wf hW hW64) P τ it hbd hns') hns

/-- **The cap at the two-start window.** -/
theorem lK2_e (hw : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt Wd hd w) :
    ∀ τ it, Wd.e w τ it ≤ εmax := by
  intro τ it
  rw [hw.e_eq]
  exact csE_le _ _ _ _ τ it

/-- **`hstab` at the two-start window, from the stability on the step family at the ENTRY start.** -/
theorem lK2_stabF (hw : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt Wd hd w)
    (hfam : JFamEq ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (toTFK R Ks L off)
      (stepsF R Ks L off Wf hW hW64) sEnt (fun P X => allSt Wf (handL Wf (cs P)) X)) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  have hs : sEnt ≤ τ.length := by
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

/-- **`hcov` at the two-start window**, from the head-shape bound `hhdE` (whenever there are `sHd` heads, the first
`sHd` give at least `sEnt` entries). -/
theorem lK2_cov (hw : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt Wd hd w)
    (hhdE : ∀ a, sHd ≤ (hd a).length →
      sEnt ≤ (((hd a).take sHd).flatMap (stepsF R Ks L off Wf hW hW64).items).length) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  rw [hw.heads_eq] at h
  have hlen : sHd ≤ (hd a).length := by
    rw [h, List.length_append]
    omega
  have htk : (hd a).take sHd = pre.take sHd := by
    rw [h]
    exact List.take_append_of_le_length hsw
  have h1 := hhdE a hlen
  rw [htk] at h1
  unfold csIn
  refine h1.trans ?_
  conv_rhs => rw [← List.take_append_drop sHd pre]
  rw [List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- **The two-start window is not escaped at its head start** when the first `sHd` heads give at most `sEnt` entries
and every member's window is past `sEnt`. -/
theorem lK2_start (hwin : ∀ P, ∀ c ∈ cs P, sEnt < c.a)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt Wd hd w) (P : List (QB L × Dig)) (G : QB L → Dig)
    (a : α) (hhd : (((hd a).take sHd).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ sEnt) :
    ¬ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  rw [hw.St_eq, hw.heads_eq, hw.s_eq]
  intro h
  exact csW_start Wf (fun P => handL Wf (cs P)) (toTFK R Ks L off) sEnt (handL_win Wf cs sEnt hwin) P _
    (by rw [ChainEnc.chainFrom_length, List.length_nil, zero_add]; exact hhd) h.2

/-- **THE TWO-START LATER WINDOW'S EVENT**: the keyed escape `everSt Wf (handL Wf (cs P)) τ` on the keyed reading `τ`
of the root's chain (`hτ`), with the header guard at the entry start (`hgd`) and the start bound (`hhd`). -/
theorem lK2_ev (hwin : ∀ P, ∀ c ∈ cs P, sEnt < c.a)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt Wd hd w) (P : List (QB L × Dig)) (G : QB L → Dig)
    (a : α) (hhd : (((hd a).take sHd).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ sEnt)
    (τ : List (TItem × Dig))
    (hτ : (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off)) = τ)
    (hgd : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kB)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).take sEnt))
    (hE : everSt Wf (handL Wf (cs P)) τ) :
    ¬ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  refine ⟨lK2_start hwin hw P G a hhd, ?_⟩
  rw [hw.St_eq]
  refine ⟨hgd, ?_⟩
  unfold csSt
  rw [hτ]
  exact hE

end Plug

/-! ## Fixtures -/

section NonVac

/-- Squeezes of width two. -/
def lk2W : UInt64 → ℕ := fun _ => 2

/-- The code's steps over items of at most `64` bytes, squeeze width two. -/
noncomputable def lk2S : Steps (ItB 64) :=
  stepsB 64 lk2W (fun _ => by show 0 < 2; norm_num) (fun _ => by show 2 ≤ 2 ^ 64; norm_num)

theorem lk2_len : (([sq1 0].take 1).flatMap lk2S.items).length = 2 := by
  rw [List.take_of_length_le (by simp), List.flatMap_singleton, Steps.items_length]
  rfl

/-- The split start bound at a width-`2` squeeze head: one head (`sHd = 1`), two entries (`sEnt = 2`). -/
theorem lk2_wideOk : (([sq1 0].take 1).flatMap lk2S.items).length ≤ 2 := by
  rw [lk2_len]

/-- **Failure fixture**: at the same head the one-start bound (`sHd = sEnt = 1`) fails, so the two starts are
needed past wide squeeze steps. -/
theorem lk2_wideFail : ¬ (([sq1 0].take 1).flatMap lk2S.items).length ≤ 1 := by
  rw [lk2_len]
  omega

/-- The component's non-vacuity (gate convention): the round bound's core `LaterPlug.lp_round` at `WinCs`'s one-round
fixture bounds the escape set (member: digest `0`, `LaterWin.lw_mem`) by a charge below `1`
(`WinCs.c1_bound_lt_one`); the split start bound holds at a wide head (`lk2_wideOk`); failure fixture `lk2_wideFail`
(the one-start bound fails there). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := ¬ csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) [] tau0
    ∧ ¬ (([sq1 0].take 1).flatMap lk2S.items).length ≤ 1
  honestAccepts b := b ∈ {b | csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) []
      (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
        {b | csSt w1 (fun P : List (Unit × Fin 64) => handL w1 ((fun _ => [c1]) P)) (fun it : ItB 64 => it.1) []
          (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
      ≤ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1
    ∧ (([sq1 0].take 1).flatMap lk2S.items).length ≤ 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, ⟨c1_tau0_not, lk2_wideFail⟩, lw_mem, LaterPlug.lp_round, c1_bound_lt_one, lk2_wideOk⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2
