/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), closure C2: **the per-block probability premises of
`jrun_knowledge_c1` replaced by the existing J6/J7 block bounds, and J's opening term by `jopen_bound_wide`.**

`jrun_knowledge_c1` (C1) still asks, for every block `k < 26`, five probability bounds on J6's events at the block
instance `bi k`: `hM` (`evM`), `hSc` (`evSc`), `hRel` (`evRel`), `hLk` (`evLk`), and the chaining's `hIO` (`evIO` on an
accepted run), plus J's opening term `hJ`. Each is already a THEOREM one layer down, at a free prover `A` with
deterministic premises:
* `evM`: `jM_bound` (`JBlockM.lean`), error `jMEps nFunctionals S q`;
* `evSc`: `jblock_terminal_knowledge_pos` (`JBlockFS.lean`) and the pointwise inclusion of `jblock_knowledge`'s proof;
* `evRel`: `jrel_bound` (`JBlockRel.lean`), `nR` define schedules;
* `evLk`: `jlk_bound` (`JBlockRel.lean`), `nH` helper schedules and LogUp;
* `evIO`: `jio_bound_run` (`JRunChain.lean`), one IO define schedule, given extraction stability `hXs`;
* `hJ`: `jopen_bound_wide` (`JRunWide.lean`), J's joint tower's first rung `hFirstJ` and later rungs `hLaterJ`.

Here the deterministic premises of the five block bounds at block `k` are collected in one structure `JcBlk`
(each field is a premise of one of those theorems, verbatim at `bi`; no field states a probability or a conclusion);
the prover's query bound `q` is a parameter, and the bound itself (`bi.A.Bounded q`) and the frame decoder's
guarantee (`JcDec`) stay separate premises, so that the OC-adversary endpoint can prove them. The five errors are
named (`JcBlk.eM`, `eSc`, `eRel`, `eLk`, `eIO`, symbolic, through the one-schedule term `jcEpsDef`), the bridges
`jc_evM_bound` … `jc_evIO_bound` are proved, and **`jrun_knowledge_c2`** is `jrun_knowledge_c1` with `hM`, `hSc`,
`hRel`, `hLk`, `hIO` and `hJ` removed, in exchange for: per block `k < 26`, the query bound `q k` with `hA`, the
decoder guarantee `hdec`, the facts `f k : JcBlk … k (bi k) (q k)`, and the IO reading's extraction stability `hXs`
(D89, as `jio_bound_run`'s); and J's opening premises `hEv`, `hFirstJ`, `hLaterJ` (J's wide claims are `List SiteJ`).
The error is the same sum with each block's five terms replaced by the named formulas.

No new probability bound is proved here: every bound is an existing theorem applied at `bi k`. Still open after C2
(record): `hRp`, `hA`, `hdec`, `hcsIO`, `hXs` (the OC-adversary replay, next), `hIn`/`hOut` with fixed
`InSat`/`OutSat`, `hFirst`/`hLater`/`hFirstJ`/`hLaterJ` (tower lane), the construction of `bi` and of `f` at J's
installed instance, the numeric sum.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the one-schedule error formula `jcEpsDef`, which every block term
instantiates, evaluated at the smallest instance over the Goldilocks field is `1/|Dig|`, strictly positive and strictly
below `1` (`jcEpsDef_zero`, `jcEpsDef_zero_pos`, `jcEpsDef_zero_lt_one`); every instance's IO term is strictly positive
(`jcEpsIO_pos`); ruling flag `jcEpsRel_zero`: with no relation schedules (`nR = 0`) the relation term is `0`, and the
relation premise's strength then lies entirely in `hgdR`, so the final instance must fix `nR`, `DR` to W16R2's
schedules. The structure `JcBlk` itself is inhabited only at the concrete block instance (next steps); that is not
claimed here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure
import ZK60Formal.JRunChain
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw stgVw stgCuts VwLoc)
open scoped ENNReal

/-! ## 1. One block's deterministic facts -/

section Facts

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The frame decoder's guarantee at block `k`** (`hdec` of every J6 block bound): on block `k`'s acceptance, the
prover's frame core is canonical and of the block's shape. -/
abbrev JcDec (key : Option Dig) (domain : List UInt8) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) : Prop :=
  ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
    CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2

/-- **Block `k`'s deterministic facts** for the five block bounds at the block instance `bi` and the prover's query
bound `q` (the bound itself, `bi.A.Bounded q`, and the frame decoder's guarantee `JcDec` are separate premises of
the bridges, so that the OC-adversary endpoint can prove them): the slot geometry; `M`'s profile at the block's header (`jM_bound`);
the slot polynomials (`jblock_terminal_knowledge_pos`); the relation schedules with W16R2's per-outcome facts
(`jrel_bound`); the helper schedules, the LogUp tables and their per-outcome facts (`jlk_bound`); the IO reading and
its per-outcome fact (`jio_bound_run`). Each field is the premise of that theorem at `bi`, unchanged. -/
structure JcBlk (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (h64 : 64 ≤ L) (fams : List (ℕ × ℕ)) (πr : K → GF) (ix : Ct × Cw → ℕ)
    (ιL πL κL : Type) [Fintype ιL] [Fintype πL] [Fintype κL] (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (q : ℕ) where
  -- the slot geometry
  dmax : ℕ
  hdp : dmax < gP
  hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2 ∧ (slotShape bi.jp.P j).2.2 ≤ dmax
    ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L
  hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length
  -- `M` (`jM_bound`)
  pr : JMProf bi.jp
  hpr : pr.hdrLen = bi.hdrLen
  hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S
  hrowsM : 8 * (2 * pr.S + 4) ≤ L
  hk : 0 < bi.jp.P.nFunctionals
  hms : ∀ cu rt ts, bi.msX cu rt ts = Link.msOfTab U pr.S (Link.colsC pr.tag L h64 cu.2.1 rt.2.1) ts
  hsq : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
    Link.sqN (bi.A.run G).1.1 = pr.hdrSq
  -- the slot polynomials (`jblock_terminal_knowledge_pos`)
  hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), bi.jp.P.define j hist dr = .ok df →
    ∀ vs, (df.poly vs).Canon
  hEval : ∀ cu rt, SlotEval U bi.jp.P (bi.csX cu rt) (bi.msX cu rt) (bi.F cu rt)
  hdeg : ∀ cu rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (bi.F cu rt j sn)
  -- the relations (`jrel_bound`)
  nR : ℕ
  DR : ℕ → DefSched K L bi.jp.P
  ddR : ℕ
  NDdR : ℕ
  hksR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, j < bi.jp.P.geom.slots.length
  hdgR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, (DR i).dg j ≤ ddR
  hdegR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, ∀ cu rt h, IndDegLE ((DR i).dg j) ((DR i).Φ cu rt j h)
  hΦR : ∀ i, i < nR → ∀ cu rt j h, j ∈ (DR i).ks → (∀ x, (DR i).Φ cu rt j h x = 0) → (DR i).Gd cu rt j h
  hNDR : ∀ i, i < nR → defND bi.jp.P (DR i).ks (DR i).dg ≤ NDdR
  hvR : ∀ G bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
    ∀ i, i < nR → (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs
  hgdR : ∀ G bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
    (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
  -- the lookups (`jlk_bound`)
  HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop
  nH : ℕ
  DH : ℕ → DefSched K L bi.jp.P
  ddH : ℕ
  NDdH : ℕ
  hksH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, j < bi.jp.P.geom.slots.length
  hdgH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, (DH i).dg j ≤ ddH
  hdegH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, ∀ cu rt h, IndDegLE ((DH i).dg j) ((DH i).Φ cu rt j h)
  hΦH : ∀ i, i < nH → ∀ cu rt j h, j ∈ (DH i).ks → (∀ x, (DH i).Φ cu rt j h x = 0) → (DH i).Gd cu rt j h
  hNDH : ∀ i, i < nH → defND bi.jp.P (DH i).ks (DH i).dg ≤ NDdH
  hvH : ∀ G bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
    ∀ i, i < nH → (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs
  hgdH : ∀ G bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
    (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
  Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K
  T : κL → Tup K
  mlk : List (QB L × Dig) → κL → K
  hN : Fintype.card ιL + 2 * Fintype.card πL < ringChar K
  hbr : ∀ G bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
    ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
      fams →
    ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l
  hhr : ∀ G bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
    HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
    ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL bi.A G).1 l))
      (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL bi.A G).1) (bga.2.2.toK U)
        Hh
  -- the IO slots 21 and 22 (`jio_bound_run`)
  h22s : 22 < bi.jp.P.geom.slots.length
  n : ℕ
  h21 : n ≤ bi.jp.P.draws 21
  h22 : n ≤ bi.jp.P.draws 22
  aIn : Cuts3 L → RootsO → (Fin n → Bool) → K
  aOut : Cuts3 L → RootsO → (Fin n → Bool) → K
  bIn : Cuts3 L → RootsO → (Fin n → Bool) → K
  bOut : Cuts3 L → RootsO → (Fin n → Bool) → K
  pos : Ct × Cw → (Fin n → Bool)
  Xc : Cuts3 L → RootsO → ℕ → K
  hAr : ∀ cu rt c, (bi.xtE cu rt).X c = πr (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = πr (aOut cu rt (pos c))
  hBr : ∀ cu rt c, bIn cu rt (pos c) = Xc cu rt (k * width + ix c)
    ∧ bOut cu rt (pos c) = Xc cu rt ((k + 1) * width + ix c)
  hvIO : ∀ G bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
    SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut bIn bOut) (cutsOf key domain hs hL bi.A G)
      (rootsOf (bi.A.run G).2) bga rs

/-! ## 2. The five errors, symbolic -/

/-- The slots' per-position Fiat–Shamir factor `(1 + p/2^128)²`. -/
noncomputable abbrev jcFac : ℝ≥0∞ := (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2

/-- One define schedule's per-position Fiat–Shamir bound on J's header (`rel_of_definesJ_pos`): degree budget
`D`, transcript length `T`: `D/|K|·(1 + p/2^128)² + collBound (T + 1) + collBound (T + 2)`. -/
noncomputable def jcEpsDef (K : Type) [Fintype K] (D T : ℕ) : ℝ≥0∞ :=
  ((D : ℕ) : ℝ≥0∞) / Fintype.card K * jcFac + collBound (T + 1) Dig + collBound (T + 1 + 1) Dig

variable {U : K} {key : Option Dig} {domain : List UInt8} {hs : decodeLink (startMsg domain) = none}
  {hL : (startMsg domain).length ≤ L} {h64 : 64 ≤ L} {fams : List (ℕ × ℕ)} {πr : K → GF} {ix : Ct × Cw → ℕ}
  {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL] {k : ℕ} {bi : BlkInst K L SrcC FP S Lay} {q : ℕ}

/-- `M`'s term (`jM_bound`). -/
noncomputable def JcBlk.eM (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) : ℝ≥0∞ :=
  jMEps (K := K) bi.jp.P.nFunctionals f.pr.S q

/-- The slots' term (`jblock_terminal_knowledge_pos`). -/
noncomputable def JcBlk.eSc (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) : ℝ≥0∞ :=
  jcEpsDef K (q * f.dmax + blockND bi.jp.P.geom.slots)
    (q + blockLen bi.jp.P.draws bi.jp.P.geom.slots (bi.hdrLen + 6))

/-- The relations' term (`jrel_bound`): `nR` define schedules. -/
noncomputable def JcBlk.eRel (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) : ℝ≥0∞ :=
  (f.nR : ℝ≥0∞) * jcEpsDef K (q * f.ddR + f.NDdR) (q + defLen bi.jp.P (bi.hdrLen + 6))

/-- The lookups' term (`jlk_bound`): `nH` helper schedules and LogUp. -/
noncomputable def JcBlk.eLk (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) : ℝ≥0∞ :=
  (f.nH : ℝ≥0∞) * jcEpsDef K (q * f.ddH + f.NDdH) (q + defLen bi.jp.P (bi.hdrLen + 6))
    + jcEpsDef K (q * (Fintype.card ιL + 2 * Fintype.card πL + 2 * (Finset.univ.image f.T).card)
        + 3 * (Fintype.card ιL + 2 * Fintype.card πL + 2 * (Finset.univ.image f.T).card))
      (q + (bi.hdrLen + 16))

/-- The IO slots' term (`jio_bound_run`): one define schedule on slots 21 and 22. -/
noncomputable def JcBlk.eIO (_f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) : ℝ≥0∞ :=
  jcEpsDef K (q + defND bi.jp.P [21, 22] (fun _ => 1)) (q + defLen bi.jp.P (bi.hdrLen + 6))

omit [Fintype K] [DecidableEq K] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf] in
/-- `hgeom` without the degree cap (the form `jM_bound`, `jrel_bound`, `jlk_bound`, `jio_bound_run` read). -/
theorem JcBlk.hgeomL (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) :
    ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L :=
  fun j hj => ⟨(f.hgeom j hj).1, (f.hgeom j hj).2.2⟩

end Facts

/-! ## 3. The five block bridges -/

section Bridges

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (h64 : 64 ≤ L)
  {fams : List (ℕ × ℕ)} {πr : K → GF} {ix : Ct × Cw → ℕ}
  {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL] {k : ℕ} {bi : BlkInst K L SrcC FP S Lay} {q : ℕ}

include hU hK2 hL64

/-- **The run's `hM` at block `k`, a theorem** (`jM_bound` at `bi`, `M`'s profile at the block's header). -/
theorem jc_evM_bound (hL20 : 2 ^ 20 ≤ L) (hA : bi.A.Bounded q) (hdec : JcDec key domain k bi) (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) :
    prH (evM U key domain hs hL k bi) ≤ f.eM := by
  have h := jM_bound U hU hK2 f.pr L hL20 hL64 key domain hs hL k f.hPm f.hgt f.hgeomL f.hrowsM f.hk bi.msX f.hms
    q bi.A hA (by rw [f.hpr]; exact hdec) (by rw [f.hpr]; exact f.hsq)
  unfold evM JcBlk.eM
  rw [← f.hpr]
  exact h

omit [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **The run's `hSc` at block `k`, a theorem** (`jblock_terminal_knowledge_pos` at `bi`, through the pointwise
inclusion of `jblock_knowledge`'s proof). -/
theorem jc_evSc_bound (hL81 : 81 ≤ L) (hA : bi.A.Bounded q) (hdec : JcDec key domain k bi) (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) :
    prH (evSc U key domain hs hL k bi) ≤ f.eSc := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    (jblock_terminal_knowledge_pos U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen bi.F
      bi.csX bi.msX f.hpolyC f.hEval f.dmax f.hdp f.hgeom f.hgt q bi.A hA)
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  obtain ⟨bga, rs, acc, hw, ho, hncl⟩ := hG
  obtain ⟨hacc, hbga, t4, t5, bytes, t', hWl, -, -, -, -⟩ := hw
  obtain ⟨hcan, hsh⟩ := hdec G hacc
  obtain ⟨hl, hfit, -⟩ := hacc
  push Not at hncl
  obtain ⟨j, r, hr, hne⟩ := hncl
  subst hbga
  exact ⟨_, rs, acc, ⟨hl, hfit, hcan, hsh, t4, blockSlotsJ_of (liftH G) bi.jp (bi.A.run G).2 _ rs acc t4 hWl⟩,
    ho.1, ho.mfs, j, r, hr, f.hdeg _ _ _ _, hne⟩

/-- **The run's `hRel` at block `k`, a theorem** (`jrel_bound` at `bi`; its event is `evRel` by definition). -/
theorem jc_evRel_bound (hL81 : 81 ≤ L) (hA : bi.A.Bounded q) (hdec : JcDec key domain k bi) (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) :
    prH (evRel U key domain hs hL k bi) ≤ f.eRel :=
  jrel_bound U hU hK2 key domain hs hL hL64 hL81 bi.jp k bi.hdrLen bi.F bi.csX bi.msX f.hgeomL f.hgt bi.Pb Lay bi.Bp
    bi.xtE q bi.A hA hdec f.nR f.DR f.ddR f.NDdR f.hksR f.hdgR f.hdegR f.hΦR f.hNDR f.hvR f.hgdR

/-- **The run's `hLk` at block `k`, a theorem** (`jlk_bound` at `bi`; its event is `evLk` by definition). -/
theorem jc_evLk_bound (hL81 : 81 ≤ L) (hA : bi.A.Bounded q) (hdec : JcDec key domain k bi) (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) :
    prH (evLk U key domain hs hL fams k bi) ≤ f.eLk :=
  jlk_bound U hU hK2 key domain hs hL hL64 hL81 bi.jp k bi.hdrLen bi.F bi.csX bi.msX f.hgeomL f.hgt bi.Pb Lay bi.Bp
    fams bi.xtE q bi.A hA hdec f.HGd f.nH f.DH f.ddH f.NDdH f.hksH f.hdgH f.hdegH f.hΦH f.hNDH f.hvH f.hgdH
    f.Alk f.T f.mlk f.hN f.hbr f.hhr

/-- **The run's `hIO` at block `k`, a theorem** (`jio_bound_run` at `bi`): on any event `RA` on which the matrix the
IO reading takes from block `k`'s cuts is `X` (extraction stability `hXs`). -/
theorem jc_evIO_bound (hL81 : 81 ≤ L) (hA : bi.A.Bounded q) (hdec : JcDec key domain k bi) (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q)
    (RA : (QB L → Dig) → Prop) (X : (QB L → Dig) → ℕ → K)
    (hXs : ∀ G, RA G → f.Xc (bcu key domain hs hL bi G) (brt bi G) = X G) :
    prH (fun G : QB L → Dig => RA G ∧ evIO U key domain hs hL πr ix k bi (X G) G) ≤ f.eIO :=
  jio_bound_run U hU hK2 key domain hs hL hL64 hL81 k bi q hA f.hgeomL f.hgt f.h22s hdec f.n f.h21 f.h22 f.aIn
    f.aOut f.bIn f.bOut πr ix f.pos f.Xc f.hAr f.hBr f.hvIO RA X hXs

end Bridges

/-! ## 4. Run soundness with the block terms and J's opening term as theorems -/

section RunC2

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Blk JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS AT J'S INSTALLED INSTANCE, C2** (D102 step 7, J7 closure C2): `jrun_knowledge_c1` with the five
per-block probability premises `hM`, `hSc`, `hRel`, `hLk`, `hIO` replaced by J6/J7's block bounds at `bi k`
(`jc_evM_bound` … `jc_evIO_bound`, from the block facts `f k` and extraction stability `hXs`), and J's opening
premise `hJ` replaced by `jopen_bound_wide` (J's wide claims `List SiteJ`, `R`'s `evalClaims` J's `into_wide`
(`hEv`), J's joint tower's first rung `hFirstJ` and later rungs `hLaterJ`). The error is `jrun_knowledge_c1`'s with
`εJ = εJf + εJl` and block `k`'s five terms the named formulas `(f k).eM`, `.eSc`, `.eRel`, `.eLk`, `.eIO`. -/
theorem jrun_knowledge_c2 (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64)
    -- the statement's header
    {Hdr : Type} (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW) (s : ZK60.ProtocolClassify.ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    -- J's installed block parameters
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)
    -- the frame decoder's limits and expansion
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    -- the stages: W16R2's IN-C contract at J's IN-C verifier, OUT-C's verifier
    (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (I : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (epRoot : Dig)
    (Vo : OutcV)
    -- the run's components, installed
    (stmtD : (QB L → Dig) → Dig → Dig) (bdig : (QB L → Dig) → ℕ → Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk (List SiteJ) JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk (List SiteJ) JointProof))
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = ZK60.ProtocolClassify.clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) (stmtD G))
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) (bdig G))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (hEv : ∀ G, (R G).evalClaims = jEvalClaims)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (List SiteJ) JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k)
    (hhl : ∀ k, (bi k).hdrLen = (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs).hdrLen
      (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH) k)
    -- the replay (D89)
    (hRp : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l segs
        G) k (hk : k < ZK60.J.blocks),
      Replays (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs) (fun _ => 23)
        (bi k).A G T k hk)
    -- extraction stability (D89)
    (hcsIO : ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G → ∀ k < ZK60.J.blocks, ∀ c,
      (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .inp c = ioSem U ev (jcXr xJ absOf Lg E R segs G) (2 * k + 1) c
        ∧ (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .out c = ioSem U ev (jcXr xJ absOf Lg E R segs G) (2 * (k + 1)) c)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJf εJl εIn εOut : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    -- J's joint tower: the first rung (D89) and the later rungs
    (W2GoodJ : (QB L → Dig) → Prop)
    (hFirstJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ W2GoodJ G ∧ ¬ WideOK E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l segs
        U ev (jcXr xJ absOf Lg E R segs) G) ≤ εJf)
    (hLaterJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G ∧ ¬ W2GoodJ G) ≤ εJl)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev (jcXr xJ absOf Lg E R segs) G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l segs
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs) G
      ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev (jcXr xJ absOf Lg E R segs) G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l segs
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs) G
      ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < ZK60.J.blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < ZK60.J.blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    -- the chaining's common reading of J's planes
    (π : K → GF) (ix : Ct × Cw → ℕ)
    -- block `k`'s deterministic facts (`JcBlk`) and the IO reading's extraction stability (D89)
    {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (q : ℕ → ℕ) (hA : ∀ k < ZK60.J.blocks, (bi k).A.Bounded (q k))
    (hdec : ∀ k < ZK60.J.blocks, JcDec key domain k (bi k))
    (f : ∀ k, k < ZK60.J.blocks → JcBlk U key domain hs hL (by omega) fams π ix ιL πL κL k (bi k) (q k))
    (hXs : ∀ k (hk : k < ZK60.J.blocks), ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G →
      (f k hk).Xc (bcu key domain hs hL (bi k) G) (brt (bi k) G) = jcXr xJ absOf Lg E R segs G) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev (jcXr xJ absOf Lg E R segs) G ∧ InSat G ∧ OutSat G ∧ (∀ k < ZK60.J.blocks, BSat key domain hs hL (bi k) G)
          ∧ JChain key domain hs hL π ix bi (jcXr xJ absOf Lg E R segs) G))
      ≤ (εJf + εJl) + εIn + εOut
        + ∑ k ∈ Finset.range ZK60.J.blocks, (εfirst k + εlater k
          + (if h : k < ZK60.J.blocks then (f k h).eM else 0) + (if h : k < ZK60.J.blocks then (f k h).eSc else 0)
          + (if h : k < ZK60.J.blocks then (f k h).eRel else 0) + (if h : k < ZK60.J.blocks then (f k h).eLk else 0))
        + ∑ k ∈ Finset.range ZK60.J.blocks, (if h : k < ZK60.J.blocks then (f k h).eIO else 0) := by
  have hL81 : 81 ≤ L := by omega
  exact jrun_knowledge_c1 U hU key domain hs hL hL20 hw s hhf tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog
    first lim mLim expand maxTower Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs hRd JT l segs ev xJ absOf Lg epX
    fams hF hW h24 bi hjp hhl hRp hcsIO InSat OutSat (εJf + εJl) εIn εOut εfirst εlater
    (fun k => if h : k < ZK60.J.blocks then (f k h).eM else 0)
    (fun k => if h : k < ZK60.J.blocks then (f k h).eSc else 0)
    (fun k => if h : k < ZK60.J.blocks then (f k h).eRel else 0)
    (fun k => if h : k < ZK60.J.blocks then (f k h).eLk else 0)
    (jopen_bound_wide E R _ JT _ tags _ first l segs U hU ev _ hEv W2GoodJ εJf εJl hFirstJ hLaterJ)
    hIn hOut hFirst hLater
    (fun k hk => by
      simp only [hk, ↓reduceDIte]
      exact jc_evM_bound U hU hK2 key domain hs hL hL64 _ hL20 (hA k hk) (hdec k hk) (f k hk))
    (fun k hk => by
      simp only [hk, ↓reduceDIte]
      exact jc_evSc_bound U hU hK2 key domain hs hL hL64 _ hL81 (hA k hk) (hdec k hk) (f k hk))
    (fun k hk => by
      simp only [hk, ↓reduceDIte]
      exact jc_evRel_bound U hU hK2 key domain hs hL hL64 _ hL81 (hA k hk) (hdec k hk) (f k hk))
    (fun k hk => by
      simp only [hk, ↓reduceDIte]
      exact jc_evLk_bound U hU hK2 key domain hs hL hL64 _ hL81 (hA k hk) (hdec k hk) (f k hk))
    π ix (fun k => if h : k < ZK60.J.blocks then (f k h).eIO else 0)
    (fun k hk => by
      simp only [hk, ↓reduceDIte]
      exact jc_evIO_bound U hU hK2 key domain hs hL hL64 _ hL81 (hA k hk) (hdec k hk) (f k hk) _ _ (hXs k hk))

end RunC2

/-! ## 5. Fixtures and non-vacuity -/

section Fixture

/-- **The named error formula evaluated**: with no degree budget and an empty transcript, one define schedule's
term is the single collision term `1/|Dig|` (`collBound 1 = 0`, `collBound 2 = 1/|Dig|`). -/
theorem jcEpsDef_zero (K : Type) [Fintype K] :
    jcEpsDef K 0 0 = ((Fintype.card Dig : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold jcEpsDef collBound
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_mul, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
    Nat.reduceDiv, Nat.cast_one, one_div]

/-- The evaluated term is strictly positive (`|Dig|` is finite). -/
theorem jcEpsDef_zero_pos (K : Type) [Fintype K] : 0 < jcEpsDef K 0 0 := by
  rw [jcEpsDef_zero]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- The evaluated term is strictly below `1` (`|Dig| = 2^256 > 1`). -/
theorem jcEpsDef_zero_lt_one (K : Type) [Fintype K] : jcEpsDef K 0 0 < 1 := by
  rw [jcEpsDef_zero, ENNReal.inv_lt_one, card_dig, Fintype.card_prod, Fintype.card_fin]
  exact Nat.one_lt_cast.mpr (Nat.one_lt_mul_iff.mpr ⟨by positivity, by positivity, Or.inl (Nat.one_lt_two_pow (by norm_num))⟩)

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable {U : K} {key : Option Dig} {domain : List UInt8} {hs : decodeLink (startMsg domain) = none}
  {hL : (startMsg domain).length ≤ L} {h64 : 64 ≤ L} {fams : List (ℕ × ℕ)} {πr : K → GF} {ix : Ct × Cw → ℕ}
  {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL] {k : ℕ} {bi : BlkInst K L SrcC FP S Lay} {q : ℕ}

/-- **Ruling flag**: with no relation schedules the relation term is `0`; the relation premise's strength then lies
entirely in `hgdR` (every accepting outcome with true claims has `W16Rels`). The final instance must fix `nR` and
`DR` to W16R2's schedules. -/
theorem jcEpsRel_zero (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) (h : f.nR = 0) : f.eRel = 0 := by
  simp [JcBlk.eRel, h]

/-- The IO term is at least its last collision term, so it is strictly positive whatever the instance. -/
theorem jcEpsIO_pos (f : JcBlk U key domain hs hL h64 fams πr ix ιL πL κL k bi q) : 0 < f.eIO := by
  unfold JcBlk.eIO jcEpsDef collBound
  refine lt_of_lt_of_le ?_ (le_add_self)
  refine ENNReal.div_pos ?_ (ENNReal.natCast_ne_top _)
  have h2 : 1 ≤ (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) * (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1 - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : 2 ≤ q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1 := by omega
    have h1 : 1 ≤ q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1 - 1 := by omega
    nlinarith
  exact_mod_cast (Nat.one_le_iff_ne_zero.mp h2)

end Fixture

/-- The component's non-vacuity (gate convention): the named per-schedule error formula `jcEpsDef`, which every
block term of `jrun_knowledge_c2` instantiates, evaluated at the smallest instance (no degree budget, empty
transcript) over the Goldilocks field: it is `1/|Dig|`, strictly positive and strictly below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := jcEpsDef GF 0 0 = ((Fintype.card Dig : ℕ) : ℝ≥0∞)⁻¹
  honestAccepts _ := 0 < jcEpsDef GF 0 0 ∧ jcEpsDef GF 0 0 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcEpsDef_zero GF, jcEpsDef_zero_pos GF, jcEpsDef_zero_lt_one GF⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
