/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (2), first piece: **the first rung's
statement on the tower root `c_T`, read through the log along the parent digest**, and its freezing on the step
family.

On `c_T := (some kOpen, startMsg firstOpeningProfile)` the first rung's chain starts with ONE absorb of its parent
digest (`b6b-native-rung-parent`); the bind's statement and draws are not on `c_T`. The parent is the tower plan's
digest (the plan, a fresh chain, absorbs the anchor's digest at its item `0`), the anchor's digest (the anchor, a fresh
chain, absorbs the run chain's state after the bind's draws at its item `1`), so the child's statement is read by
following that digest chain BACK through the log:

* `absAtR Lr i` (the digest a reading absorbs at position `i`), `trRd C toT P f d` (the reading of the chain the forest
  trace-back `RunFS.ChainEncF.traceBackF` finds for `d` in `P`), **`parRd`** (parent → plan → anchor → run chain);
* `ctMsg lbl Lr` (the parent message at position `0` under the keyed label `lbl`), `ctMsg_some`;
* **`ctSt A C toT iP iA f lbl xr P Lr`**: the statement `xr` reads on the run chain behind the parent, the trace done
  in the prover's log CUT at the parent's first absorption under `lbl` (`LaterCut.cutRd`); `none` when anything is
  missing; **`ctSt_fam`**: frozen on a forest root's step family from entry `1` on (`LaterCut.cutRd_hdr` at position
  `0`); **`ctStJ`**, `ctStJ_fam`: at J's first rung, `xr := JFirst.childX` (the bind's statement and draws on the
  traced run chain);
* the trace's uniqueness: **`traceBackF_uniq`**: under no collision in a log `Lg`, for a chain of root `c` whose
  queries are in `Lg`, the trace-back of its last digest in any sub-log `Pc` of `Lg` is the chain itself or nothing
  (`noColl_eq`: a logged answer of a logged query names that query). This is the run equation's core: on a run with no
  collision the reader returns the run chain's statement or `none` (and `none` is a false start, `JFirst.child_none_false`).

No probability bound. No premise carries a conclusion. Witness (`nonVacuity`): `crMsg_ok` (the parent message is read
at a one-entry reading under its label), `crAbs_ok` (`absAtR` reads the digest a 32-byte absorb names); failure
fixture `crMsg_fail` (under another label the message is not read: the label check is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterCut
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindEvJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFam JFamEq JFirst)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (cutRd cutRd_hdr)

/-! ## 1. The trace-back under no collision -/

section Trace

variable {ι It Q D : Type} [DecidableEq Q] [DecidableEq D] (C : ChainEncF ι It Q D)

/-- **A logged answer of a logged query names that query** (no collision). -/
theorem noColl_eq (H : Q → D) {Lg : List (Q × D)} (hLg : ∀ e ∈ Lg, e.2 = H e.1) (hnc : NoCollL Lg)
    {e : Q × D} (he : e ∈ Lg) {y : Q} (hy : y ∈ Lg.map Prod.fst) (h : e.2 = H y) : e.1 = y := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  by_contra hne
  exact hnc e he b hb hne (by rw [h, hLg b hb])

/-- **The trace-back is the chain or nothing**: under no collision in `Lg`, for a chain of root `c` whose queries are
in `Lg`, the trace-back of its last digest through any sub-log `Pc` of `Lg` returns the chain with its root, or
nothing. -/
theorem traceBackF_uniq (H : Q → D) {Lg Pc : List (Q × D)} (hLg : ∀ e ∈ Lg, e.2 = H e.1) (hnc : NoCollL Lg)
    (hsub : ∀ e ∈ Pc, e ∈ Lg) (c : ι) {τ : List (It × D)} {qs : List Q} (hc : (C.toEnc c).Chain H τ qs)
    (hq : ∀ y ∈ qs, y ∈ Lg.map Prod.fst) :
    ∀ f, C.traceBackF Pc f ((C.toEnc c).lastD H τ) = none
      ∨ C.traceBackF Pc f ((C.toEnc c).lastD H τ) = some (c, τ) := by
  induction hc with
  | nil =>
    intro f
    rcases f with _ | f
    · exact Or.inl rfl
    · rw [ChainEnc.lastD_nil]
      rcases hf : findPre Pc (H (C.toEnc c).start) with _ | y
      · left
        simp [ChainEncF.traceBackF, hf]
      · right
        obtain ⟨e, he, rfl, he2⟩ := findPre_some hf
        have hy : e.1 = (C.toEnc c).start :=
          noColl_eq H hLg hnc (hsub e he) (hq _ List.mem_cons_self) he2
        have hs : C.startOf e.1 = some c := by
          rw [hy]
          exact C.startOf_start c
        simp [ChainEncF.traceBackF, hf, hs]
  | @snoc τ qs it hc ih =>
    intro f
    have hq' : ∀ y ∈ qs, y ∈ Lg.map Prod.fst := fun y hy => hq y (List.mem_append_left _ hy)
    rw [ChainEnc.lastD_snoc]
    rcases f with _ | f
    · exact Or.inl rfl
    · rcases hf : findPre Pc (H ((C.toEnc c).link ((C.toEnc c).lastD H τ) it)) with _ | y
      · left
        simp [ChainEncF.traceBackF, hf]
      · obtain ⟨e, he, rfl, he2⟩ := findPre_some hf
        have hy : e.1 = (C.toEnc c).link ((C.toEnc c).lastD H τ) it :=
          noColl_eq H hLg hnc (hsub e he) (hq _ (List.mem_append_right _ List.mem_cons_self)) he2
        have hld : C.ldec e.1 = some ((C.toEnc c).lastD H τ, it) := by
          rw [hy]
          exact C.ldec_link _ _
        have hs : C.startOf e.1 = none := by
          rcases hso : C.startOf e.1 with _ | c'
          · rfl
          · exfalso
            have h1 := C.start_of_startOf _ c' hso
            have h2 := C.ldec_start c'
            rw [h1, hld] at h2
            cases h2
        rcases ih hq' f with h0 | h1
        · left
          simp [ChainEncF.traceBackF, hf, hs, hld, h0]
        · right
          simp [ChainEncF.traceBackF, hf, hs, hld, h1]

end Trace

/-! ## 2. The digest-chain reader -/

section Rd

variable {L : ℕ}

/-- **The digest a reading absorbs at position `i`** (its bytes read as a digest). -/
def absAtR (Lr : List (TItem × Dig)) (i : ℕ) : Option Dig :=
  match Lr[i]? with
  | some (TItem.absorb _ x, _) => digOf? x
  | _ => none

variable {ι It : Type} (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem)

/-- **The reading of the chain the forest trace-back finds** for `d` in `P` (fuel `f`). -/
def trRd (P : List (QB L × Dig)) (f : ℕ) (d : Dig) : Option (List (TItem × Dig)) :=
  (C.traceBackF P f d).map (fun r => r.2.map (toTE toT))

/-- **The run chain behind a parent digest**: the plan chain behind `r`, the digest it absorbs at `iP` (the anchor's),
the anchor chain behind it, the digest it absorbs at `iA` (the run state after the bind's draws), the run chain behind
it. -/
def parRd (iP iA f : ℕ) (P : List (QB L × Dig)) (r : Dig) : Option (List (TItem × Dig)) :=
  (trRd C toT P f r).bind fun Lp => (absAtR Lp iP).bind fun a =>
    (trRd C toT P f a).bind fun La => (absAtR La iA).bind fun b => trRd C toT P f b

/-- **The parent message** at position `0` of a reading, under the keyed label `lbl`. -/
def ctMsg (lbl : List UInt8) (Lr : List (TItem × Dig)) : Option (List UInt8) :=
  match Lr[0]? with
  | some (TItem.absorb l m, _) => if l = lbl then some m else none
  | _ => none

theorem ctMsg_some {lbl : List UInt8} {Lr : List (TItem × Dig)} {m : List UInt8} (h : ctMsg lbl Lr = some m) :
    ∃ d, Lr[0]? = some (TItem.absorb lbl m, d) := by
  unfold ctMsg at h
  rcases h0 : Lr[0]? with _ | ⟨t, d⟩
  · rw [h0] at h
    cases h
  · rw [h0] at h
    cases t with
    | absorb l x =>
      simp only at h
      split_ifs at h with hl
      cases h
      subst hl
      exact ⟨d, rfl⟩
    | squeeze c => cases h

variable {γ β : Type} (A : OC (QB L) Dig γ)

/-- **The statement on `c_T`**: `xr` read on the run chain behind the parent message, traced in the prover's log cut
at the parent's first absorption under `lbl`; `none` when anything is missing. -/
def ctSt (iP iA f : ℕ) (lbl : List UInt8) (xr : List (TItem × Dig) → Option β) (P : List (QB L × Dig))
    (Lr : List (TItem × Dig)) : Option β :=
  (ctMsg lbl Lr).bind fun m => cutRd A lbl (fun Pc r => (parRd C toT iP iA f Pc r).bind xr) none P m

end Rd

/-! ## 3. Its freezing on a forest root's step family -/

section Fam

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {γ β : Type} (A : OC (QB L) Dig γ)

/-- **The statement on `c_T` is frozen on a forest root's step family** from entry `1` on (the parent absorb at
position `0` is logged). -/
theorem ctSt_fam (iP iA f : ℕ) (lbl : List UInt8) (xr : List (TItem × Dig) → Option β) (c : ι) (s : ℕ)
    (hs : 1 ≤ s) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) s
      (fun P Lr => ctSt (forestJ R Ks L st hinj hst) (toTFK R Ks L off) A iP iA f lbl xr P Lr) := by
  intro H P P' τ qs hc hl hq hpre _ Lr hLr
  dsimp only
  unfold ctSt
  rcases hm : ctMsg lbl Lr with _ | m
  · rfl
  · obtain ⟨d, hd⟩ := ctMsg_some hm
    simp only [Option.bind_some]
    exact (cutRd_hdr A R Ks off st hinj hst Wf hW hW64 lbl _ none H c hc P P' hq hpre Lr hLr 0 (by omega) m d hd).symm

end Fam

/-! ## 4. At J's first rung -/

section J

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
variable (J : JFirst F μ ν Qc M₁ M₂ Sx Q)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {γ : Type} (A : OC (QB L) Dig γ)

/-- **The first rung's statement on `c_T` at J**: the bind's statement and draws (`JFirst.childX`) on the run chain
behind the parent. -/
noncomputable def ctStJ (iP iA f : ℕ) (lbl : List UInt8) (P : List (QB L × Dig)) (Lr : List (TItem × Dig)) :
    Option (Sx × (Qc → F)) :=
  ctSt (forestJ R Ks L st hinj hst) (toTFK R Ks L off) A iP iA f lbl J.childX P Lr

theorem ctStJ_fam (iP iA f : ℕ) (lbl : List UInt8) (c : ι) (s : ℕ) (hs : 1 ≤ s) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) s
      (fun P Lr => ctStJ J R Ks off st hinj hst A iP iA f lbl P Lr) :=
  ctSt_fam R Ks off st hinj hst Wf hW hW64 A iP iA f lbl J.childX c s hs

end J

/-! ## Fixtures -/

section NonVac

/-- **The parent message is read** at a one-entry reading under its label. -/
theorem crMsg_ok (d : Dig) : ctMsg [1] [(TItem.absorb [1] [7], d)] = some [7] := by
  simp [ctMsg]

/-- **Failure fixture**: under another label the message is not read. -/
theorem crMsg_fail (d : Dig) : ctMsg [2] [(TItem.absorb [1] [7], d)] = none := by
  simp [ctMsg]

/-- **`absAtR` reads the digest a 32-byte absorb names.** -/
theorem crAbs_ok (r d : Dig) : absAtR [(TItem.absorb [1] r.toList, d)] 0 = digOf? r.toList := rfl

/-- The component's non-vacuity (gate convention): the parent message read at its label (`crMsg_ok`), `absAtR` at a
digest absorb (`crAbs_ok`); failure fixture `crMsg_fail` (another label is not read). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises d := ctMsg [2] [(TItem.absorb [1] [7], d)] = none
  honestAccepts d := ctMsg [1] [(TItem.absorb [1] [7], d)] = some [7]
    ∧ absAtR [(TItem.absorb [1] d.toList, d)] 0 = digOf? d.toList

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨d⟩ := (inferInstance : Nonempty Dig)
  exact ⟨d, crMsg_fail d, crMsg_ok d, crAbs_ok d d⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd
