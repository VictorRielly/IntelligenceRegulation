/-
Profile J v2 (D109), the reduction lane: **the census window-step predicate's transcript instance** (ruling J7b-anc1:
the census replay's no-step property, `SBRz.chgF_zero_of_trace`'s disjuncts).

The census forest (`forestJ1 kJ`) has one root, the joint opening's start query. A transcript step of a replay is a
forest link from the transcript's state; its charge is `0` when the state's trace-back fails (`chgF_zero_of_trace`'s
fourth disjunct). The trace-back fails for good when the state is the answer of a link query whose own source state
fails, down to a start query that is no root and no link: under collision freedom `findPre` returns that very query.
This is append-stable (`DeadS`: at every collision-free extension of the log, at every fuel).

* **`DeadS C lg d`**, `deadS_mono`, `findPre_of_mem`, `startOf_none`, **`deadS_link`**, **`deadS_start`**;
* the per-query predicate **`NCen C ℓ P y`** (`chgF_zero_of_trace`'s disjuncts without the window clause),
  **`chgF_zero_of_nCen`**;
* **`trStep_cen`**: `NoTrW.TrStep (NCen C ℓ) (DeadS of the state) (operation fits)`, so `NoTrW.jOpsOC_trpG`,
  `jcOpsN_trpG`, `posOC_trpG` and `inPreD_trpG` hold at the census predicate; **`cenStart`** (a start query of a
  non-root, non-linking domain: `jcNewOC_trpG`'s two inputs), `forestJ1_start_ne` (a key other than `some kJ` is no
  census root).

What this does NOT give: a query that decodes as a link whose source state traces back to the census root (a Merkle
or leaf query whose bytes the prover chose can decode as an absorb link from any digest) meets `NCen` only through the
window clause `eF = 0`, which stays with the census window (`chgF_zero_of_trace`'s last disjunct).

No premise carries a conclusion: `DeadS` and `NCen` are facts of the log; `hC` (the chain encoding decodes with
`ldecF`) holds by `rfl` at `forestJ1`. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `forestJ1` (`L = 512`), the fresh transcript of the empty domain
(key `none`) then one squeeze meets the triple at `NCen` from every log (`fx_cen`); failure control: the squeeze from
the census root's answer, against the log holding the root query, does not meet `NCen` (`fx_cen_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRz
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrF

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrW
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF chgF Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF ldecF ldecF_link ldecF_start)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (R_J Ks_J forestJ1 jointOpening_start_len)

/-! ## 1. Dead states -/

section Dead

variable {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)

/-- **A dead state**: at every collision-free extension of the log, at every fuel, its forest trace-back fails. -/
def DeadS (lg : Lg L) (d : Dig) : Prop :=
  ∀ (l' : Lg L) (f : ℕ), NoCollL (lg ++ l') → C.traceBackF (lg ++ l') f d = none

variable {C}

theorem deadS_mono {lg : Lg L} {d : Dig} (h : DeadS C lg d) (l : Lg L) : DeadS C (lg ++ l) d := by
  intro l' f hn
  rw [List.append_assoc] at hn ⊢
  exact h _ f hn

/-- Under collision freedom, a logged answer is found at its own query. -/
theorem findPre_of_mem {P : Lg L} {q : QB L} {o : Dig} (hm : (q, o) ∈ P) (hn : NoCollL P) :
    findPre P o = some q := by
  unfold findPre
  cases he : P.find? (fun e => decide (e.2 = o)) with
  | none =>
    have := List.find?_eq_none.mp he _ hm
    simp at this
  | some e =>
    have he1 := List.mem_of_find?_eq_some he
    have he2 : e.2 = o := by simpa using List.find?_some he
    simp only [Option.map_some, Option.some.injEq]
    by_contra hne
    exact hn e he1 (q, o) hm hne (by rw [he2])

theorem startOf_none {q : QB L} (h : ∀ c, C.start c ≠ q) : C.startOf q = none := by
  cases hs : C.startOf q with
  | none => rfl
  | some c => exact absurd (C.start_of_startOf q c hs) (h c)

/-- A link query is no start. -/
theorem start_ne_of_ldec {q : QB L} {p : Dig × ItF R_J Ks_J L} (hq : C.ldec q = some p) : ∀ c, C.start c ≠ q := by
  intro c hc
  rw [← hc, C.ldec_start] at hq
  cases hq

/-- **A link step from a dead state answers a dead state.** -/
theorem deadS_link {lg : Lg L} {q : QB L} {d : Dig} {it : ItF R_J Ks_J L} (hq : C.ldec q = some (d, it))
    (hd : DeadS C lg d) (o : Dig) : DeadS C (lg ++ [(q, o)]) o := by
  intro l' f hn
  cases f with
  | zero => rfl
  | succ f =>
    have hm : (q, o) ∈ lg ++ [(q, o)] ++ l' := by simp
    have hf := findPre_of_mem hm hn
    have hs := startOf_none (start_ne_of_ldec hq)
    have hd' : C.traceBackF (lg ++ [(q, o)] ++ l') f d = none := by
      have := hd ([(q, o)] ++ l') f (by rw [← List.append_assoc]; exact hn)
      rw [← List.append_assoc] at this
      exact this
    simp only [ChainEncF.traceBackF, hf, hs, hq, hd', Option.map_none]

/-- **A start query of no root that decodes as no link answers a dead state.** -/
theorem deadS_start {lg : Lg L} {q : QB L} (hr : ∀ c, C.start c ≠ q) (hl : C.ldec q = none) (o : Dig) :
    DeadS C (lg ++ [(q, o)]) o := by
  intro l' f hn
  cases f with
  | zero => rfl
  | succ f =>
    have hm : (q, o) ∈ lg ++ [(q, o)] ++ l' := by simp
    have hf := findPre_of_mem hm hn
    have hs := startOf_none hr
    simp only [ChainEncF.traceBackF, hf, hs, hl]

end Dead

/-! ## 2. The per-query predicate -/

section Q

variable {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)

/-- **THE CENSUS PER-QUERY PREDICATE** (`SBRz.chgF_zero_of_trace`'s disjuncts without the window clause): already
logged, a collision, no link, or the link's source state traces back to nothing. -/
def NCen (ℓ : ℕ) (P : Lg L) (y : QB L) : Prop :=
  y ∈ P.map Prod.fst ∨ ¬ NoCollL P ∨ C.ldec y = none ∨ ∃ p, C.ldec y = some p ∧ C.traceBackF P (ℓ + 1) p.1 = none

/-- **`NCen` is uncharged** at every window family. -/
theorem chgF_zero_of_nCen {W α : Type} [Fintype W] (Wd : Wins W ι (ItF R_J Ks_J L) (QB L) Dig α) (ℓ : ℕ)
    (P : Lg L) (y : QB L) (h : NCen C ℓ P y) : chgF C Wd ℓ P y = 0 := by
  refine SBRz.chgF_zero_of_trace C Wd ℓ P y ?_
  rcases h with h | h | h | ⟨p, hp, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨p, hp, Or.inl h⟩))

variable {C}

/-- A link from a dead state meets `NCen` at every fuel. -/
theorem nCen_link (ℓ : ℕ) {lg : Lg L} {q : QB L} {d : Dig} {it : ItF R_J Ks_J L} (hq : C.ldec q = some (d, it))
    (hd : DeadS C lg d) : NCen C ℓ lg q := by
  by_cases hn : NoCollL lg
  · refine Or.inr (Or.inr (Or.inr ⟨(d, it), hq, ?_⟩))
    have := hd [] (ℓ + 1) (by rw [List.append_nil]; exact hn)
    rw [List.append_nil] at this
    exact this
  · exact Or.inr (Or.inl hn)

variable (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
include hC

/-- **THE CENSUS TRANSCRIPT STEP**: `NoTrW.TrStep` at `NCen`, with the transcript invariant "the state is dead" and
the operations that fit. -/
theorem trStep_cen (hL64 : L < 2 ^ 64) (h47 : 47 ≤ L) (ℓ : ℕ) :
    TrStep (NCen C ℓ) (fun lg t => DeadS C lg t.state) (fun op => op.len ≤ L) where
  mono _ l' _ h := deadS_mono h l'
  fit _ h := h
  absQ _ t l x h _ ht := nCen_link ℓ (by rw [hC]; exact ldecF_abs t.key t.state l x hL64 h) ht
  absN _ t l x h o _ ht := deadS_link (by rw [hC]; exact ldecF_abs t.key t.state l x hL64 h) ht o
  sqQ _ t h ht := nCen_link ℓ (by rw [hC]; exact ldecF_sq t.key t.state t.counter h47 h) ht
  sqN _ t h o ht := deadS_link (by rw [hC]; exact ldecF_sq t.key t.state t.counter h47 h) ht o

/-- **THE FRESH TRANSCRIPT AT THE CENSUS** (`NoTrW.jcNewOC_trpG`'s two inputs): a start query of a non-linking domain
that is no census root meets `NCen` at every log and answers a dead state. -/
theorem cenStart (ℓ : ℕ) (domain : List UInt8) (key : Option Dig) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hr : ∀ c, C.start c ≠ (key, ⟨startMsg domain, hL⟩)) :
    (∀ lg, NCen C ℓ lg (key, ⟨startMsg domain, hL⟩)) ∧
      ∀ lg o, DeadS C (lg ++ [((key, ⟨startMsg domain, hL⟩), o)]) (⟨o, 0, key⟩ : Tr).state := by
  have hl : C.ldec (key, ⟨startMsg domain, hL⟩) = none := by rw [hC]; exact ldecF_start R_J Ks_J L _ hs
  exact ⟨fun _ => Or.inr (Or.inr (Or.inl hl)), fun _ o => deadS_start hr hl o⟩

end Q

/-- **A key other than `some kJ` is no census root.** -/
theorem forestJ1_start_ne {L : ℕ} (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L) (key : Option Dig)
    (m : {l : List UInt8 // l.length ≤ L}) (hk : key ≠ some kJ) : ∀ c, (forestJ1 kJ hLJ).start c ≠ (key, m) := by
  intro c h
  exact hk ((congrArg Prod.fst h).symm.trans rfl)

/-! ## 3. Non-vacuity -/

section NonVac

theorem hLJ512 : (startMsg (ascii jointOpening)).length ≤ 512 := jointOpening_start_len

/-- The census forest of the fixture. -/
noncomputable def cF (kJ : Dig) : ChainEncF Unit (ItF R_J Ks_J 512) (QB 512) Dig := forestJ1 kJ hLJ512

/-- The fixture: the fresh transcript of the empty domain (key `none`), then one squeeze, at `L = 512`. -/
def fxCen : OC (QB 512) Dig Tr := (jcNewOC [] none).bind fun t => jOpsOC t [Op.squeeze]

theorem fx_cen (kJ : Dig) : TrpG (NCen (cF kJ) 0) (fun _ => True) fxCen (fun _ _ => True) := by
  have hs : decodeLink (startMsg []) = none := by decide +kernel
  have hL : (startMsg ([] : List UInt8)).length ≤ 512 := by decide
  obtain ⟨hq, hn⟩ := cenStart (C := cF kJ) (fun _ => rfl) 0 [] none hs hL
    (forestJ1_start_ne kJ hLJ512 none _ (by simp))
  have hS := trStep_cen (C := cF kJ) (fun _ => rfl) (by norm_num) (by norm_num) 0
  refine trpG_bind (jcNewOC_trpG (TI := fun lg t => DeadS (cF kJ) lg t.state) (fun _ _ h => h) [] none hL
    (fun lg _ => hq lg) (fun lg o _ => hn lg o)) fun t => ?_
  refine trpG_mono (jOpsOC_trpG hS (by norm_num) (F := fun _ => True) (fun _ _ h => h) [Op.squeeze] t ?_)
    (fun lg h => ⟨trivial, h.2.1⟩) (fun _ _ _ => trivial)
  intro op hop
  simp only [List.mem_singleton] at hop
  subst hop
  simp [Op.len]

/-- The census root query and the squeeze from its answer. -/
def rootQ (kJ : Dig) : QB 512 := (some kJ, ⟨startMsg (ascii jointOpening), hLJ512⟩)

def sqQ0 : QB 512 := (none, ⟨squeezeMsg zeroDig 0, by rw [sqMsg_len]; omega⟩)

theorem fx_cen_fail (kJ : Dig) : ¬ NCen (cF kJ) 0 [(rootQ kJ, zeroDig)] sqQ0 := by
  have hsq : (cF kJ).ldec sqQ0 = some (zeroDig, itSq none 0 (by norm_num)) := by
    have := ldecF_sq (L := 512) none zeroDig 0 (by norm_num) (by rw [sqMsg_len]; omega)
    exact this
  have hst : (cF kJ).start () = rootQ kJ := rfl
  have hroot : (cF kJ).ldec (rootQ kJ) = none := by rw [← hst]; exact (cF kJ).ldec_start ()
  have hne : sqQ0 ≠ rootQ kJ := by
    intro h
    rw [h, hroot] at hsq
    cases hsq
  have hfind : findPre [(rootQ kJ, zeroDig)] zeroDig = some (rootQ kJ) := by
    unfold findPre
    simp
  have hso : (cF kJ).startOf (rootQ kJ) = some () := by rw [← hst]; exact (cF kJ).startOf_start ()
  have htb : (cF kJ).traceBackF [(rootQ kJ, zeroDig)] 1 zeroDig = some ((), []) := by
    simp only [ChainEncF.traceBackF, hfind, hso]
  rintro (h | h | h | ⟨p, hp, h⟩)
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
    exact hne h
  · apply h
    intro a ha b hb hab
    simp only [List.mem_singleton] at ha hb
    subst ha
    subst hb
    exact absurd rfl hab
  · rw [hsq] at h
    cases h
  · rw [hsq] at hp
    cases hp
    rw [htb] at h
    cases h

/-- Honest: the fixture meets the census triple from every log; control: a squeeze from the census root's answer does
not meet `NCen` (the trace-back clause is load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises _ := True
  honestAccepts kJ := TrpG (NCen (cF kJ) 0) (fun _ => True) fxCen (fun _ _ => True) ∧
    ¬ NCen (cF kJ) 0 [(rootQ kJ, zeroDig)] sqQ0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨zeroDig, trivial, fx_cen zeroDig, fx_cen_fail zeroDig⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrF
