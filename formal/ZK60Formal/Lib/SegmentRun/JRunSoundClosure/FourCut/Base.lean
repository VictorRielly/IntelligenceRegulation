/-
D102 step 7, lane J7 CLOSURE, the FOUR-CUT LAYER (coordinator ruling 2026-12-05T01:59:00Z, item 1, Option (1)), part 1:
**the fourth cut, its stability, the four-cut block instance, and the relations' and lookups' bounds at it.**

The finding (log 01:53:08Z): J's per-block readings `csX`, `F` (and the IO reading `Xc`) are typed
`Cuts3 L → RootsO → …`: they see the prover's log cut at the BLOCK's three roots only. An adversary that absorbs a
block root before J's root makes every block cut end before J's root, so no such reading can return J's matrix; the
extraction-stability premises `hXs` and `hcsIO` are then false for that adversary. Here, additively (`JRunSound.lean`,
`JRunChain.lean`, `JBlockRel.lean` untouched):
* `opAbs`, `absAt_opTrace_eq`: the bytes an operation list absorbs at a position are the trace's (`absAt`);
* `jr4` (J's root as block `k`'s header shows it, at header position `jpos`) and `cut4` (the prover's log cut at its
  first absorption): THE FOURTH CUT;
* **`cut4_stable`** (the one new stability lemma of the ruling): the cut at the absorb that trace entry `jpos` shows is
  frozen once the chain up to any length `> jpos` is logged (`cutO_stable` at `jpos`), exactly like the root cuts;
* `BlkInst4`: `BlkInst` with the position `jpos` and the readings `F4`, `csX4` that take the fourth cut and J's root
  bytes besides the three block cuts and the roots (`msX`, `xtE` stay three-cut: `M` and the block's own extraction
  do not read J's matrix); `BlkInst4.at c4 jr` FIXES the fourth cut (a `BlkInst`); `BlkInst4.atG … G` is the instance
  at oracle `G` (the fourth cut and the root bytes read off `G`); `BlkInst4.base` (any fixed cut) for the predicates
  that do not read `F`/`csX` (`BAcc`, `BSat`, `BIO`, `JChain`; definitionally the same at every cut);
* the four-cut events are the existing events at `atG` (`evRel U … k (bi.atG … G) G`, …): J6's pointwise case splits
  (`jblock_cover`, `jblock_cover_io`) apply unchanged;
* **`jrel_bound4`**, **`jlk_bound4`**: `jrel_bound` / `jlk_bound` at the four-cut instance. Their schedules read only
  the three block cuts (`DefSched`, `Alk`, `mlk`, `HGd`), so the existing Fiat–Shamir layer (`rel_of_definesJ_pos`,
  `lk_of_logupJ_pos`) applies as is; the fourth cut enters only through `AccTJ` (true claims at `csX4`, claimed sums at
  `F4`) in the per-outcome premises, and the cover is pointwise (`cover_layersJ`).
* Fixture (`fc_counter`): the three-cut counterexample is CLOSED: two logs where a block root is absorbed first (so
  the block cut, the entries before that absorb, is empty for both) but whose data queried before J's root differ;
  every reading of the block cut takes one value on both, the four-cut reading returns each log's own data.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunChain
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The fourth cut and its stability -/

section Cut

/-- The bytes operation `i` of a list absorbs, if it is an absorb. -/
def opAbs (ops : List Op) (i : ℕ) : Option (List UInt8) :=
  match ops[i]? with
  | some (.absorb _ x) => some x
  | _ => none

/-- **The trace shows the operations' absorbs**: entry `i` of the trace of `ops` absorbs what operation `i` absorbs. -/
theorem absAt_opTrace_eq (H : HIn → Dig) : ∀ (t : Tr) (ops : List Op) (i : ℕ),
    absAt (opTrace H t ops) i = opAbs ops i
  | _, [], i => by simp [absAt, opAbs, opTrace]
  | t, .absorb l x :: ops, 0 => by simp [absAt, opAbs, opTrace]
  | t, .squeeze :: ops, 0 => by simp [absAt, opAbs, opTrace]
  | t, .absorb l x :: ops, i + 1 => by
    have h := absAt_opTrace_eq H (t.absorb H l x) ops i
    unfold absAt opAbs at h ⊢
    simpa [opTrace] using h
  | t, .squeeze :: ops, i + 1 => by
    have h := absAt_opTrace_eq H (t.squeeze H).2 ops i
    unfold absAt opAbs at h ⊢
    simpa [opTrace] using h

/-- An entry before the end of a trace reads the same after any extension. -/
theorem absAt_append_left4 (τ ext : List (TItem × Dig)) (i : ℕ) (h : i < τ.length) :
    absAt (τ ++ ext) i = absAt τ i := by
  unfold absAt
  rw [List.getElem?_append_left h]

/-- An operation before the end of a list reads the same after any extension. -/
theorem opAbs_append_left (ops ext : List Op) (i : ℕ) (h : i < ops.length) :
    opAbs (ops ++ ext) i = opAbs ops i := by
  unfold opAbs
  rw [List.getElem?_append_left h]

variable {L : ℕ}

/-- **J's root as block `k`'s header shows it**: the bytes the prover's header operation `jpos` absorbs. -/
def jr4 {β γ : Type} (jpos : ℕ) (A : OC (QB L) Dig ((List Op × β) × γ)) (G : QB L → Dig) : Option (List UInt8) :=
  opAbs (A.run G).1.1 jpos

/-- **The fourth cut**: the prover's log cut at the first absorption of J's root (as the header shows it). -/
def cut4 (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) {β γ : Type} (jpos : ℕ) (A : OC (QB L) Dig ((List Op × β) × γ))
    (G : QB L → Dig) : List (QB L × Dig) :=
  cutO (absOfC (chainEncB key domain hs L hL)) (jr4 jpos A G) (A.runLog G).2

/-- **The cut at the absorb that trace entry `jpos` shows is frozen once the chain up to any length beyond `jpos` is
logged** (`cutO_stable` at `jpos`): the fourth cut is stable exactly as the root cuts are. -/
theorem cut4_stable {Q : Type} (C : ChainEnc (ItB L) Q Dig) (G : Q → Dig) (τ : List (ItB L × Dig)) (qs : List Q)
    (hc : C.Chain G τ qs) (P P' : List (Q × Dig)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P')
    {γ : Type} (A : OC Q Dig γ) (jpos : ℕ) (hj : jpos < τ.length) (ext : List (TItem × Dig)) :
    cutO (absOfC C) (absAt (τ.map entB ++ ext) jpos) (proverLog A P)
      = cutO (absOfC C) (absAt (τ.map entB ++ ext) jpos) (proverLog A P') := by
  rw [absAt_append_left4 _ _ _ (by rw [List.length_map]; exact hj)]
  exact cutO_stable C G τ qs hc P P' hq hpre A jpos

end Cut

/-! ## 2. The four-cut block instance -/

section Inst

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}

/-- **One block's instance with a fourth cut**: `BlkInst` whose slot polynomials `F4` and claim semantics `csX4` also
read the prover's log cut at J's root (`List (QB L × Dig)`) and J's root bytes (`Option (List UInt8)`), the root shown
at the block's header position `jpos`. -/
structure BlkInst4 (K : Type) [Field K] [Algebra GF K] (L : ℕ) (SrcC FP : Type) (S : ZK60.Block.BlockShape)
    {Ct Cw Cg Cj Cd Cf : Type} (Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf) where
  jp : JParams SrcC FP
  hdrLen : ℕ
  jpos : ℕ
  A : OC (QB L) Dig JOut
  F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
    (Fin ((slotShape jp.P j).1 + (slotShape jp.P j).2.1) → K) → K
  csX4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K
  msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K
  Pb : ZK60.Block.BlockPublic S
  Bp : ZK60.Layout.W16Pub S Pb Lay
  xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data Ct Cw Cg Cj Cd Cf
  W2Good : (QB L → Dig) → Prop

variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The instance at a FIXED fourth cut `c4` and root bytes `jr`**: a three-cut `BlkInst`. -/
def BlkInst4.at (bi : BlkInst4 K L SrcC FP S Lay) (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) :
    BlkInst K L SrcC FP S Lay where
  jp := bi.jp
  hdrLen := bi.hdrLen
  A := bi.A
  F cu rt := bi.F4 cu c4 jr rt
  csX cu rt := bi.csX4 cu c4 jr rt
  msX := bi.msX
  Pb := bi.Pb
  Bp := bi.Bp
  xtE := bi.xtE
  W2Good := bi.W2Good

/-- **The instance at oracle `G`**: the fourth cut and J's root bytes read off the prover's run at `G`. -/
def BlkInst4.atG (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (bi : BlkInst4 K L SrcC FP S Lay) (G : QB L → Dig) :
    BlkInst K L SrcC FP S Lay :=
  bi.at (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)

/-- The instance at the empty fourth cut: for the predicates that read neither `F` nor `csX` (`BAcc`, `BSat`, `BIO`,
`JChain`, `evLater`, `evM`), which are definitionally the same at every fourth cut. -/
def BlkInst4.base (bi : BlkInst4 K L SrcC FP S Lay) : BlkInst K L SrcC FP S Lay := bi.at [] none

/-- The accepting outcomes of the four-cut instance at `G` (`AccTJ` at `atG`): J accepts with its W16R2 slot run,
the claims are true of `csX4` and the claimed sums are `F4`'s cube sums, both at the cuts read off `G`. -/
abbrev AccTJ4 (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay) (G : QB L → Dig)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) : Prop :=
  AccTJ U key domain hs hL bi.jp k bi.hdrLen (bi.atG key domain hs hL G).F (bi.atG key domain hs hL G).csX bi.msX
    bi.A G bga rs acc

end Inst

/-! ## 3. The relations' and the lookups' bounds at the four-cut instance -/

section RelLk

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hRel` at the four-cut instance, a theorem** (`jrel_bound` with the fourth cut): `evRel` at `atG` is at most
`nR` define schedules' per-position bound on J's header, given W16R2's per-outcome facts on `AccTJ4` (the schedules
read the three block cuts; the fourth cut enters only through the accepting outcomes). -/
theorem jrel_bound4 [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (q : ℕ) (hA : bi.A.Bounded q)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (nR : ℕ) (DR : ℕ → DefSched K L bi.jp.P) (dd NDd : ℕ)
    (hksR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, j < bi.jp.P.geom.slots.length)
    (hdgR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, (DR i).dg j ≤ dd)
    (hdegR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, ∀ cu rt h, IndDegLE ((DR i).dg j) ((DR i).Φ cu rt j h))
    (hΦR : ∀ i, i < nR → ∀ cu rt j h, j ∈ (DR i).ks → (∀ x, (DR i).Φ cu rt j h x = 0) → (DR i).Gd cu rt j h)
    (hNDR : ∀ i, i < nR → defND bi.jp.P (DR i).ks (DR i).dg ≤ NDd)
    (hvR : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc → ∀ i, i < nR →
      (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdR : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
      (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))) :
    prH (fun G : QB L → Dig => evRel U key domain hs hL k (bi.atG key domain hs hL G) G)
      ≤ (nR : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1) Dig
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) Dig) :=
  rel_of_definesJ_pos U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen hgeom hgt nR DR dd
    NDd hksR hdgR hdegR hΦR hNDR q bi.A hA _ (fun G hG => by
      obtain ⟨bga, rs, acc, hw, ho, hcl, hng⟩ := hG
      have hT : AccTJ4 U key domain hs hL k bi G bga rs acc := ⟨hw, ho, hcl⟩
      exact cover_layersJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen nR DR _ _ G (bi.A.run G) bga rs acc _
        (slotsAccJ_of_jAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc hw (hdec G hw.1))
        (hvR G bga rs acc hT) (hgdR G bga rs acc hT) hng)

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **`hLk` at the four-cut instance, a theorem** (`jlk_bound` with the fourth cut): `evLk` at `atG` is at most the
helpers' `nH` define schedules' bound plus LogUp's per-position bound on J's header, given W16R2's per-outcome facts
on `AccTJ4` (the helpers' layers, the lookup-list bridge, the helpers' LogUp relation; all reading the three block
cuts). -/
theorem jlk_bound4 [Fintype K] [DecidableEq K] {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ]
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (fams : List (ℕ × ℕ)) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (q : ℕ) (hA : bi.A.Bounded q)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop)
    (nH : ℕ) (DH : ℕ → DefSched K L bi.jp.P) (dd NDd : ℕ)
    (hksH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, j < bi.jp.P.geom.slots.length)
    (hdgH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, (DH i).dg j ≤ dd)
    (hdegH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, ∀ cu rt h, IndDegLE ((DH i).dg j) ((DH i).Φ cu rt j h))
    (hΦH : ∀ i, i < nH → ∀ cu rt j h, j ∈ (DH i).ks → (∀ x, (DH i).Φ cu rt j h x = 0) → (DH i).Gd cu rt j h)
    (hNDH : ∀ i, i < nH → defND bi.jp.P (DH i).ks (DH i).dg ≤ NDd)
    (hvH : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc → ∀ i, i < nH →
      (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdH : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (hN : Fintype.card ι + 2 * Fintype.card π < ringChar K)
    (hbr : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
      ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
        fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l)
    (hhr : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
      HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL bi.A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL bi.A G).1)
          (bga.2.2.toK U) Hh) :
    prH (fun G : QB L → Dig => evLk U key domain hs hL fams k (bi.atG key domain hs hL G) G)
      ≤ (nH : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1) Dig
          + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) Dig)
        + ((((q * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)
            + 3 * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + (bi.hdrLen + 16) + 1) Dig + collBound (q + (bi.hdrLen + 16) + 1 + 1) Dig) := by
  -- the helpers' event at the four-cut instance
  let EvH : (QB L → Dig) → Prop := fun G => ∃ bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc
    ∧ ¬ HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
  refine lk_of_logupJ_pos U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen Alk T mlk hN q
    bi.A hA _ EvH _
    (rel_of_definesJ_pos U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen hgeom hgt nH DH
      dd NDd hksH hdgH hdegH hΦH hNDH q bi.A hA EvH (fun G hG => ?_)) (fun G hG => ?_)
  · obtain ⟨bga, rs, acc, hT, hng⟩ := hG
    exact cover_layersJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen nH DH _ _ G (bi.A.run G) bga rs acc _
      (slotsAccJ_of_jAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc hT.1 (hdec G hT.1.1))
      (hvH G bga rs acc hT) (hgdH G bga rs acc hT) hng
  · obtain ⟨bga, rs, acc, hw, ho, hcl, hnl⟩ := hG
    have hT : AccTJ4 U key domain hs hL k bi G bga rs acc := ⟨hw, ho, hcl⟩
    by_cases hh : HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
    · exact Or.inr ⟨bga, rs, acc, slotsAccJ_of_jAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc hw
        (hdec G hw.1), hbr G bga rs acc hT hnl, hhr G bga rs acc hT hh⟩
    · exact Or.inl ⟨bga, rs, acc, hT, hh⟩

end RelLk

/-! ## 4. Fixtures -/

section Fix

/-- The fixture's absorbed bytes: query `0` absorbs a block root `[1]`, query `1` absorbs J's root `[2]`; every other
query (here query `2`, a query on J's committed data, e.g. a Merkle leaf) absorbs nothing. -/
def fcAbs : ℕ → Option (List UInt8)
  | 0 => some [1]
  | 1 => some [2]
  | _ => none

/-- A fixture log: the adversary absorbs the block root FIRST (query `0`), then queries J's data (query `2`, answer
`d`, standing for J's committed matrix), then absorbs J's root (query `1`). -/
def fcLog (d : ℕ) : List (ℕ × ℕ) := [(0, 7), (2, d), (1, 9)]

/-- The four-cut reading of J's data: the answer to J's data query in the fourth cut (`0` if absent). -/
def fcRead4 (c4 : List (ℕ × ℕ)) : ℕ := ((c4.find? (fun e => e.1 == 2)).map Prod.snd).getD 0

/-- **The three-cut counterexample, at the fixture**: the log cut at the block root (the entries before its first
absorption) is EMPTY for every `d`, since the block root is absorbed first; so every reading of that cut takes one
value on all of them. -/
theorem fc_blockcut (d : ℕ) : cutO fcAbs (some [1]) (fcLog d) = [] := rfl

/-- The fourth cut of the fixture: the entries before J's root's absorb, J's data query included. -/
theorem fc_cut4 (d : ℕ) : cutO fcAbs (some [2]) (fcLog d) = [(0, 7), (2, d)] := rfl

/-- **The counterexample is closed by the fourth cut**: the cut at J's root returns each log's own data, so for two
different data `d ≠ d'` the four-cut reading separates them, while no reading `f` of the block-root cut returns both. -/
theorem fc_counter (d d' : ℕ) (hd : d ≠ d') :
    fcRead4 (cutO fcAbs (some [2]) (fcLog d)) = d ∧ fcRead4 (cutO fcAbs (some [2]) (fcLog d')) = d'
      ∧ ∀ f : List (ℕ × ℕ) → ℕ,
        ¬ (f (cutO fcAbs (some [1]) (fcLog d)) = d ∧ f (cutO fcAbs (some [1]) (fcLog d')) = d') := by
  refine ⟨by rw [fc_cut4]; rfl, by rw [fc_cut4]; rfl, fun f ⟨h1, h2⟩ => hd ?_⟩
  rw [← h1, ← h2, fc_blockcut, fc_blockcut]

/-- The component's non-vacuity (gate convention): at the fixture (`d = 3`, `d' = 5`) the premises of the
counterexample hold (the block root is absorbed before J's root, so the block cut is empty; the data differ) and the
four-cut reading returns each log's data while no three-cut reading returns both. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x.1 ≠ x.2 ∧ cutO fcAbs (some [1]) (fcLog x.1) = [] ∧ cutO fcAbs (some [1]) (fcLog x.2) = []
  honestAccepts x := fcRead4 (cutO fcAbs (some [2]) (fcLog x.1)) = x.1
    ∧ fcRead4 (cutO fcAbs (some [2]) (fcLog x.2)) = x.2
    ∧ ∀ f : List (ℕ × ℕ) → ℕ,
      ¬ (f (cutO fcAbs (some [1]) (fcLog x.1)) = x.1 ∧ f (cutO fcAbs (some [1]) (fcLog x.2)) = x.2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(3, 5), ⟨by decide, fc_blockcut 3, fc_blockcut 5⟩, fc_counter 3 5 (by decide)⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
