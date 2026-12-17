/-
Profile J v2 (D109), the J7 bundle at S, ruling J7b-3 (a), the `M` window, part 1: **`M`'s window core at the column
extractor** (twins of `WinM`'s and `WinBF`'s `M` lemmas at `SBMj.DmJG`).

`WinM` builds `M`'s window on block `k`'s chain over `JBlockM.DmJ` (v1's two-query leaf, `Link.colsM`). The schedule,
the round bound and the start/end facts never read the table except through `DmJ`, and the table's stability is the
log-cut stability `Block.cutO_stable` (the extractor is applied to the frozen cut). So every lemma holds verbatim at
`SBMj.DmJG U pr L cx …` for any column extractor `cx : SWExt.ColEx L` (S: `SWExt.cxS`).

* **`colsMG_stable`** (twin of `JBlockM.colsMJ_stable`, any extractor);
* **`mCsG`**, **`mSkG`** (the schedule and skeleton at `DmJG`), `mCsG_v1`, `mSkG_v1` (`= WinM.mCs`, `mSk` at `cxV1`),
  `mCsG_mem`;
* **`mW_winG`**, **`mW_roundG`**, `mW_e_leG`, **`mW_stabG`**, **`mW_startG`**, **`mW_endG`**, **`mW_eventG`** (twins
  of `WinM.mW_*`);
* **`evMJG_good`**, **`mFactsG`**, **`mStab0G`** (twins of `WinBF.evMJ_good`, `mFacts`, `mStab0`).

No premise carries a conclusion; the round bound is `WinCs.csW_round` at the schedule (the same charge `maskEps` as
v1); the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WinM`'s (the window's start premise `hdrLen + 8 < aM` at the fixture
profile, and `M`'s per-round error at J's parameters is positive).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMj
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinBF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw

open ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxV1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMj (colsMG DmJG GMJG EvMJG dmJG_v1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mCs mSk)
open scoped ENNReal

/-! ## 1. The table's stability at any extractor -/

section Stab

variable {L : ℕ} (cx : ColEx L) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **The extracted `M` table is frozen once the chain's first `s` entries are logged** (`hdrLen + 3 < s`), at any
extractor (twin of `JBlockM.colsMJ_stable`; L16's `cutO_stable`). -/
theorem colsMG_stable (S hdrLen s : ℕ) (hi : hdrLen + 3 < s) (G : QB L → Dig) (τ : List (ItB L × Dig))
    (qs : List (QB L)) (hc : (chainEncB key domain hs L hL).Chain G τ qs) (hτ : τ.length = s)
    (Pl Pl' : List (QB L × Dig)) (hq : ∀ y ∈ qs, y ∈ Pl.map Prod.fst) (hpre : Pl <+: Pl') {γ : Type}
    (A : OC (QB L) Dig γ) (ext : List (TItem × Dig)) (a : ℕ) (ha : s ≤ a) :
    colsMG cx key domain hs hL S hdrLen (proverLog A Pl) ((τ.map (toTE (fun it : ItB L => it.1)) ++ ext).take a)
      = colsMG cx key domain hs hL S hdrLen (proverLog A Pl')
          ((τ.map (toTE (fun it : ItB L => it.1)) ++ ext).take a) := by
  have habs : absAt ((τ.map (toTE (fun it : ItB L => it.1)) ++ ext).take a) (hdrLen + 3)
      = absAt (τ.map entB) (hdrLen + 3) := by
    unfold absAt
    have hl : hdrLen + 3 < (τ.map (toTE (fun it : ItB L => it.1))).length := by rw [List.length_map]; omega
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_left hl]
    rfl
  funext j
  unfold colsMG
  rw [habs, cutO_stable (chainEncB key domain hs L hL) G τ qs hc Pl Pl' hq hpre A (hdrLen + 3)]

end Stab

/-! ## 2. `M`'s window at the extractor -/

section M

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (cx : ColEx L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`M`'s schedule at the block prover `A` at the extractor `cx`** (`WinM.mCs` at `DmJG`). -/
noncomputable def mCsG (A : OC (QB L) Dig JOut) : List (QB L × Dig) → List (CSub Dig) :=
  maskCsAt U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega pr.S pr.aM (DmJG U pr L cx key domain hs hL)
    (Equiv.refl _) A

/-- **`M`'s skeleton at the extractor `cx`** (`WinM.mSk` at `DmJG`). -/
noncomputable def mSkG : List CSk :=
  [(maskCSubX U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega pr.S pr.aM (DmJG U pr L cx key domain hs hL [])
    (Equiv.refl _) (fun _ => False)).sk]

theorem mCsG_v1 (h64 : 64 ≤ L) (A : OC (QB L) Dig JOut) :
    mCsG U hbij pr L (cxV1 pr.tag L h64) key domain hs hL A = mCs U hbij pr L h64 key domain hs hL A := by
  unfold mCsG mCs
  rw [dmJG_v1]

theorem mSkG_v1 (h64 : 64 ≤ L) :
    mSkG U hbij pr L (cxV1 pr.tag L h64) key domain hs hL = mSk U hbij pr L h64 key domain hs hL := by
  unfold mSkG mSk
  rw [dmJG_v1]

theorem mCsG_mem (A : OC (QB L) Dig JOut) (P : List (QB L × Dig)) (c : CSub Dig)
    (hc : c ∈ mCsG U hbij pr L cx key domain hs hL A P) :
    c = maskCSubX U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega pr.S pr.aM
      (DmJG U pr L cx key domain hs hL (proverLog A P)) (Equiv.refl _) (fun _ => False) :=
  List.mem_singleton.mp hc

/-- **`M`'s window starts after `hdrLen + 8` entries** (twin of `WinM.mW_win`). -/
theorem mW_winG (A : OC (QB L) Dig JOut) :
    ∀ P, ∀ c ∈ mCsG U hbij pr L cx key domain hs hL A P, pr.hdrLen + 8 < c.a := by
  intro P c hc
  rw [mCsG_mem U hbij pr L cx key domain hs hL A P c hc]
  show pr.hdrLen + 8 < pr.aM
  unfold JMProf.aM
  omega

/-- **`hround` for `M`'s window at the extractor** (twin of `WinM.mW_round`; the same charge `maskEps`). -/
theorem mW_roundG (hk : 0 < J.P.nFunctionals) (A : OC (QB L) Dig JOut) (P : List (QB L × Dig))
    (τ : List (ItB L × Dig)) (it : ItB L)
    (hbd : ∃ hs : List (ItB L), τ.map Prod.fst = hs.flatMap (stBJ pr L).items)
    (hns : ¬ csSt pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) P τ) :
    (PMF.uniformOfFintype (Fin ((stBJ pr L).wd it) → Dig)).toOuterMeasure
      {b | csSt pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) P
        (τ ++ (stBJ pr L).ents it (List.ofFn b))}
      ≤ csE pr.W (mSkG U hbij pr L cx key domain hs hL) (maskEps (K := K) J.P.nFunctionals pr.S)
        (fun it : ItB L => it.1) τ it :=
  csW_round pr.W pr.W_pos (mCsG U hbij pr L cx key domain hs hL A) (mSkG U hbij pr L cx key domain hs hL)
    (fun _ => rfl) (maskEps (K := K) J.P.nFunctionals pr.S)
    (fun P c hc => by
      rw [mCsG_mem U hbij pr L cx key domain hs hL A P c hc]
      exact maskCSubX_rbr U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega_prim hk pr.S pr.aM _ (Equiv.refl _) _)
    (fun P c hc => by
      rw [mCsG_mem U hbij pr L cx key domain hs hL A P c hc]
      exact le_rfl)
    (fun P k' c τ h ks ds hc _ _ _ _ hrel => by
      rw [mCsG_mem U hbij pr L cx key domain hs hL A P c (List.mem_of_getElem? hc)] at hrel
      exact absurd hrel id)
    _ (stBJ pr L) (stepsB_ok L pr.W pr.W_pos pr.W_le) P τ it hbd hns

/-- `M`'s window error at the extractor is at most `maskEps`. -/
theorem mW_e_leG (τ : List (ItB L × Dig)) (it : ItB L) :
    csE pr.W (mSkG U hbij pr L cx key domain hs hL) (maskEps (K := K) J.P.nFunctionals pr.S) (fun it : ItB L => it.1)
      τ it ≤ maskEps (K := K) J.P.nFunctionals pr.S :=
  csE_le _ _ _ _ τ it

/-- **`hstab` for `M`'s window at the extractor** (twin of `WinM.mW_stab`, from `colsMG_stable`). -/
theorem mW_stabG (A : OC (QB L) Dig JOut) (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig))
    (qs : List (QB L)) (hc : (chainEncB key domain hs L hL).Chain G τ qs) (hin : csIn (pr.hdrLen + 8) (τ.map Prod.fst))
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (hans : ∀ e ∈ P', e.2 = G e.1) :
    (csSt pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) P τ
        ↔ csSt pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) P' τ)
      ∧ ∀ (it : ItB L) (ds : List Dig),
        (csSt pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) P (τ ++ (stBJ pr L).ents it ds)
          ↔ csSt pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) P'
            (τ ++ (stBJ pr L).ents it ds)) :=
  csW_stab pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) (stBJ pr L)
    (chainEncB key domain hs L hL) (pr.hdrLen + 8) (mW_winG U hbij pr L cx key domain hs hL A)
    (fun H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 ext => by
      unfold mCsG
      rw [maskCsAt, maskCsAt, allSt_singleton, allSt_singleton]
      refine subSt_congr pr.W _ _ _ rfl rfl Iff.rfl ?_
      have he : DmJG U pr L cx key domain hs hL (proverLog A P1)
            ((τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take pr.aM)
          = DmJG U pr L cx key domain hs hL (proverLog A P1')
            ((τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take pr.aM) := by
        unfold DmJG
        rw [colsMG_stable cx key domain hs hL pr.S (pr.hdrLen + 3) (pr.hdrLen + 8) (by omega) H τ1 qs1 hc1 hl1 P1 P1'
          hq1 hpre1 A ext pr.aM (by unfold JMProf.aM; omega)]
      simp only [maskCSubX, toCSub, he])
    G P P' τ qs hc hin hq hpre hans

/-- **STARTS NOT ESCAPED** at the extractor (twin of `WinM.mW_start`). -/
theorem mW_startG (hL64 : L < 2 ^ 64) (A : OC (QB L) Dig JOut) (P : List (QB L × Dig)) (G : QB L → Dig) (o : JOut) :
    ¬ csSt pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) P
      ((chainEncB key domain hs L hL).chainFrom G [] (((headsJ pr L o).take (pr.hdrLen + 8)).flatMap
        (stBJ pr L).items)) :=
  csW_start_heads pr.W _ _ (stBJ pr L) (chainEncB key domain hs L hL) (pr.hdrLen + 8)
    (mW_winG U hbij pr L cx key domain hs hL A) P G (headsJ pr L o) (headsJ_hd pr L hL64 o)

/-- **The block's bad event at the extractor is an escape at the end** (twin of `WinM.mW_end`). -/
theorem mW_endG (A : OC (QB L) Dig JOut) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hP : proverLog A RL = (A.runLog G).2) (hev : EvMJG U hbij pr L cx key domain hs hL A G) :
    csSt pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) RL
      ((chainEncB key domain hs L hL).chainFrom G [] ((headsJ pr L (A.run G)).flatMap (stBJ pr L).items)) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hev
  unfold csSt mCsG
  rw [maskCsAt, hP]
  refine csW_end pr.W _ _ ⟨0, _, rfl, h1, h2, h3, id⟩ ?_
  rw [allSt_singleton]
  exact h4

/-- **`M`'s window event at the extractor** (twin of `WinM.mW_event`). -/
theorem mW_eventG (hL64 : L < 2 ^ 64) (A : OC (QB L) Dig JOut) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hP : proverLog A RL = (A.runLog G).2) (hev : EvMJG U hbij pr L cx key domain hs hL A G) :
    ¬ csSt pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G [] (((headsJ pr L (A.run G)).take (pr.hdrLen + 8)).flatMap
          (stBJ pr L).items))
      ∧ csSt pr.W (mCsG U hbij pr L cx key domain hs hL A) (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G [] ((headsJ pr L (A.run G)).flatMap (stBJ pr L).items)) :=
  ⟨mW_startG U hbij pr L cx key domain hs hL hL64 A RL G (A.run G),
    mW_endG U hbij pr L cx key domain hs hL A G RL hP hev⟩

/-- **`M`'s event at the extractor forces the profile's shape** (twin of `WinBF.evMJ_good`). -/
theorem evMJG_good (A : OC (QB L) Dig JOut) (G : QB L → Dig) (hev : EvMJG U hbij pr L cx key domain hs hL A G) :
    GoodOJ pr L (A.run G) := by
  by_contra hg
  have h0 : chJ pr L key domain hs hL G (A.run G) = [] := by
    unfold chJ headsJ
    rw [ite_eq_right hg]
    rfl
  have h1 := hev.1.1
  rw [h0] at h1
  have : pr.hdrLen + 8 < pr.aM := by unfold JMProf.aM; omega
  simp only [List.length_nil] at h1
  omega

/-- **`M`'s round facts at the extractor** (twin of `WinBF.mFacts`). -/
theorem mFactsG (hk : 0 < J.P.nFunctionals) (A : OC (QB L) Dig JOut) :
    (∀ P, (mCsG U hbij pr L cx key domain hs hL A P).map CSub.sk = mSkG U hbij pr L cx key domain hs hL)
      ∧ (∀ P, ∀ c ∈ mCsG U hbij pr L cx key domain hs hL A P, RbrWide c.R.n c.R.w c.St c.ε)
      ∧ (∀ P, ∀ c ∈ mCsG U hbij pr L cx key domain hs hL A P, c.ε ≤ maskEps (K := K) J.P.nFunctionals pr.S)
      ∧ (∀ P, ∀ c ∈ mCsG U hbij pr L cx key domain hs hL A P, ∀ τ, ¬ c.rel τ) := by
  refine ⟨fun _ => rfl, fun P c hc => ?_, fun P c hc => ?_, fun P c hc τ => ?_⟩
  · rw [mCsG_mem U hbij pr L cx key domain hs hL A P c hc]
    exact maskCSubX_rbr U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega_prim hk pr.S pr.aM _ (Equiv.refl _) _
  · rw [mCsG_mem U hbij pr L cx key domain hs hL A P c hc]
    exact le_rfl
  · rw [mCsG_mem U hbij pr L cx key domain hs hL A P c hc]
    exact id

/-- **`M`'s one-key stability at any rule at the extractor** (twin of `WinBF.mStab0`). -/
theorem mStab0G (Wr : UInt64 → ℕ) (A : OC (QB L) Dig JOut) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain H τ qs → τ.length = pr.hdrLen + 8 → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
      P <+: P' → (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt Wr (mCsG U hbij pr L cx key domain hs hL A P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt Wr (mCsG U hbij pr L cx key domain hs hL A P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext) := by
  intro H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 _ ext
  unfold mCsG
  rw [maskCsAt, maskCsAt, allSt_singleton, allSt_singleton]
  refine subSt_congr Wr _ _ _ rfl rfl Iff.rfl ?_
  have he : DmJG U pr L cx key domain hs hL (proverLog A P1)
        ((τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take pr.aM)
      = DmJG U pr L cx key domain hs hL (proverLog A P1')
        ((τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take pr.aM) := by
    unfold DmJG
    rw [colsMG_stable cx key domain hs hL pr.S (pr.hdrLen + 3) (pr.hdrLen + 8) (by omega) H τ1 qs1 hc1 hl1 P1 P1'
      hq1 hpre1 A ext pr.aM (by unfold JMProf.aM; omega)]
  simp only [maskCSubX, toCSub, he]

end M

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := WinM.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := WinM.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw
