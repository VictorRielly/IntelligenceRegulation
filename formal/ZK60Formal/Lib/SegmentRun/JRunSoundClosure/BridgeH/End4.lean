/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the H-INDEXED FIRST RUNG, part 8: **the four-cut endpoint
at the oracle-indexed first rung, one shape per block** (twin of `FourCut/EndN.jrun_knowledge_4cN`; `FourCut/*`
untouched).

* **`jrun_knowledge4H`**: `FourCut/Run.jrun_knowledge4` with block `k` at its own shape `S k` and layout `Lay k`, the
  run's block tower `jBlockTower (liftH G) tags cfg (fH (liftH G))` abstract (`BT`), and every block event read at
  `jcAt4H (bi k) fH G` (the four-cut instance with the first rung at the oracle; `atG` for the events reading `F`/`csX`,
  `base` for `evLater`, `evM`); `hBr` is `Run.JcBrH` at the bases (supplied by `Br.jBr_of_hdrH`). Proof: `Run.jrun_union`
  with the pointwise covers `jblock_cover`, `jblock_cover_io`, `jAccW_io`, `ioTrue_of_recs` at `(jcAt4H (bi k) fH G).atG`.
* `JcBlk4NH … k bi fH`: `JcBlk4N`'s fields with the per-outcome facts on `AccTJ4` at `jcAt4H bi fH G` (DIAGONAL, at
  the oracle of the outcome); the data fields (`dmax`, `nR`, `DR`, …, `aIn`, `pos`) and the terms `eSc`, `eRel`, `eLk`,
  `eIO` exactly `JcBlk4N`'s. `JcBlk4NH.ofConst`: a `JcBlk4N` at `bi` IS a `JcBlk4NH` at the constant family
  `fun _ => bi.jp.first` (the old model plugs in).
* **`jrun_knowledge_4cNH`**: `jrun_knowledge_4cN` at the oracle-indexed first rung, one shape per block: `hcsIO`
  DISCHARGED (`Rep4.jcHcsIO4H`), `hSc`, `hRel`, `hLk`, `hIO` DISCHARGED from `JcBlk4NH` (`Blk4.jsc_bound4NH`,
  `jrel_bound4H`, `jlk_bound4H`, `jio_bound_run4H` with `hXs4` by `Rep4.jcXr_fourH`), budgets as before. Same bound
  as `jrun_knowledge_4cN`. Its `hFirst`/`hLater` premises are, at J's installed rung
  `fH := fun H src => firstBlock H tags G kOpen nttLog allowZero src (BlockFirstWire.decode H tags G)`:
  `prH (fun G => evFirst U key domain hs hL k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G) ≤ εfirst k` and
  `prH (fun G => evLater key domain k (jcAt4H (bi k) fH G).base G) ≤ εlater k` (the tower lane's interface).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `Blk4`'s (constant family; the oracle-indexed parameters keep `P`,
`srcA`, `srcH` and move the first rung); `JcBlk4NH.ofConst` instantiates the structure from any `JcBlk4N`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.EndN
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Def
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.EndN
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotN
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. Run soundness over four-cut blocks at the oracle-indexed first rung -/

section Run4

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS FOR J AT THE FOUR-CUT INSTANCES AND THE ORACLE-INDEXED FIRST RUNG, ONE SHAPE PER BLOCK**
(`jrun_knowledge4`'s twin): the same bound, block `k` at `S k`/`Lay k`, every block event at `jcAt4H (bi k) fH G`. -/
theorem jrun_knowledge4H {Sg : Sig} (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams)
    (h24 : ∀ k, (S k).h24 = true) (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hBr : JcBrH key domain E R B I BT JT l segs (fun k => (bi k).base) fH)
    (hcsIO : ∀ G, RunAcc E R B I BT JT l segs G → ∀ k < blocks, ∀ c,
      ((bi k).atG key domain hs hL G).csX (bcu key domain hs hL ((bi k).atG key domain hs hL G) G)
          (brt ((bi k).atG key domain hs hL G) G) .inp c = ioSem U ev (X G) (2 * k + 1) c
        ∧ ((bi k).atG key domain hs hL G).csX (bcu key domain hs hL ((bi k).atG key domain hs hL G) G)
          (brt ((bi k).atG key domain hs hL G) G) .out c = ioSem U ev (X G) (2 * (k + 1)) c)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ ¬ CensusOK E R B I BT JT l segs U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks,
      prH (fun G => evFirst U key domain hs hL k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (fun G => evLater key domain k (jcAt4H (bi k) fH G).base G) ≤ εlater k)
    (hM : ∀ k < blocks, prH (fun G => evM U key domain hs hL k (jcAt4H (bi k) fH G).base G) ≤ εM k)
    (hSc : ∀ k < blocks,
      prH (fun G => evSc U key domain hs hL k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G) ≤ εsc k)
    (hRel : ∀ k < blocks,
      prH (fun G => evRel U key domain hs hL k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G) ≤ εrel k)
    (hLk : ∀ k < blocks,
      prH (fun G => evLk U key domain hs hL fams k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G) ≤ εlk k)
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < blocks, prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ evIO U key domain hs hL π ix k ((jcAt4H (bi k) fH G).atG key domain hs hL G) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
        ∧ ¬ (CensusOK E R B I BT JT l segs U ev X G ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChainD key domain hs hL π ix (fun k => (bi k).base) X G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range blocks, εio k := by
  -- the six block events at the oracle-indexed first rung
  let ev6 : ℕ → (QB L → Dig) → Prop := fun k G =>
    evFirst U key domain hs hL k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G
      ∨ evLater key domain k (jcAt4H (bi k) fH G).base G ∨ evM U key domain hs hL k (jcAt4H (bi k) fH G).base G
      ∨ evSc U key domain hs hL k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G
      ∨ evRel U key domain hs hL k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G
      ∨ evLk U key domain hs hL fams k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G
  have hB : ∀ k < blocks, prH (ev6 k) ≤ εfirst k + εlater k + εM k + εsc k + εrel k + εlk k := by
    intro k hk
    refine (jprH_or _ _).trans ?_
    rw [add_assoc, add_assoc, add_assoc, add_assoc]
    refine add_le_add (hFirst k hk) ((jprH_or _ _).trans (add_le_add (hLater k hk) ?_))
    refine (jprH_or _ _).trans (add_le_add (hM k hk) ?_)
    refine (jprH_or _ _).trans (add_le_add (hSc k hk) ?_)
    exact (jprH_or _ _).trans (add_le_add (hRel k hk) (hLk k hk))
  -- J6's `hEnd` event cannot occur on an accepted run with a true census
  have hnoEnd : ∀ G, RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G →
      ∀ k < blocks, ¬ evEnd U key domain hs hL k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G := by
    intro G hacc hc k hk h1
    obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
    obtain ⟨-, hios⟩ := hBr G T k hk
    obtain ⟨bga, rs, acc, hw, hnio⟩ := h1
    obtain ⟨ios, t', hv, hin, hout⟩ := jAccW_io key domain (jcJpH (bi k).jp fH G) k (bi k).hdrLen G _ bga rs acc hw
    have hrecs := hios ios t' hv
    obtain ⟨-, -, -, -, hblk⟩ := T.census_spec
    obtain ⟨ti, tO, hrk, hmi, hmo⟩ := hblk k hk
    have hcs := hcsIO G hacc k hk
    exact hnio (ioTrue_of_recs U hU ev (X G) (bi k).jp.P k _ (fun c => (hcs c).1) (fun c => (hcs c).2) ti tO
      (hc T _ hmi) (hc T _ hmo) acc ios (hrecs.trans hrk) hin hout)
  refine jrun_union E R B I BT JT l segs U ev X InSat OutSat (fun k G => BSat key domain hs hL (bi k).base G)
    (fun k G => BIO key domain hs hL π ix k (bi k).base (X G) G) ev6
    (fun k G => evIO U key domain hs hL π ix k ((jcAt4H (bi k) fH G).atG key domain hs hL G) (X G) G)
    ?_ ?_ εJ εIn εOut _ εio hJ hIn hOut hB hIO
  · intro G hacc hc k hk hns
    obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
    obtain ⟨hba, -⟩ := hBr G T k hk
    rcases jblock_cover U key domain hs hL fams hF (hW k) (h24 k) k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G
      hba hns with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact absurd h1 (hnoEnd G hacc hc k hk)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
  · intro G hacc hc k hk hnb
    obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
    obtain ⟨hba, -⟩ := hBr G T k hk
    rcases jblock_cover_io U key domain hs hL π ix k ((jcAt4H (bi k) fH G).atG key domain hs hL G) (X G) G hba hnb with
      h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
    · exact absurd h1 (hnoEnd G hacc hc k hk)
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inr h1

end Run4

/-! ## 2. Block `k`'s deterministic facts at the oracle-indexed first rung -/

section Blk

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **Block `k`'s deterministic facts at the four-cut instance and the oracle-indexed first rung**: `JcBlk4N`'s fields,
the per-outcome facts on `AccTJ4` stated at `jcAt4H bi fH G` for the outcome's oracle `G` (diagonal); every other
field, and every term, exactly `JcBlk4N`'s. -/
structure JcBlk4NH (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (fams : List (ℕ × ℕ)) (πr : K → GF) (ix : Ct × Cw → ℕ)
    (ιL πL κL : Type) [Fintype ιL] [Fintype πL] [Fintype κL]
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) where
  hjpos : bi.jpos < bi.hdrLen
  -- the slot geometry
  dmax : ℕ
  hdp : dmax < gP
  hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2 ∧ (slotShape bi.jp.P j).2.2 ≤ dmax
    ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L
  hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length
  -- the slot polynomials (`jsc_bound4NH`)
  hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), bi.jp.P.define j hist dr = .ok df →
    ∀ vs, (df.poly vs).Canon
  hEval : ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt)
  hdeg : ∀ cu c4 jr rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (bi.F4 cu c4 jr rt j sn)
  -- the relations (`jrel_bound4H`)
  nR : ℕ
  DR : ℕ → DefSched K L bi.jp.P
  ddR : ℕ
  NDdR : ℕ
  hksR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, j < bi.jp.P.geom.slots.length
  hdgR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, (DR i).dg j ≤ ddR
  hdegR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, ∀ cu rt h, IndDegLE ((DR i).dg j) ((DR i).Φ cu rt j h)
  hΦR : ∀ i, i < nR → ∀ cu rt j h, j ∈ (DR i).ks → (∀ x, (DR i).Φ cu rt j h x = 0) → (DR i).Gd cu rt j h
  hNDR : ∀ i, i < nR → defND bi.jp.P (DR i).ks (DR i).dg ≤ NDdR
  hvR : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc → ∀ i, i < nR →
    (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
    SchedVan U bi.jp.P (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs
  hgdR : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
    (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
    ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
  -- the lookups (`jlk_bound4H`)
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
  hvH : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc → ∀ i, i < nH →
    (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
    SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs
  hgdH : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
    (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
    HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
  Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K
  T : κL → Tup K
  mlk : List (QB L × Dig) → κL → K
  hN : Fintype.card ιL + 2 * Fintype.card πL < ringChar K
  hbr : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
    ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
      fams →
    ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l
  hhr : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
    HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
    ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL bi.A G).1 l))
      (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL bi.A G).1) (bga.2.2.toK U)
        Hh
  -- the IO slots 21 and 22 (`jio_bound_run4H`), the IO reading J's matrix at the fourth cut
  h22s : 22 < bi.jp.P.geom.slots.length
  n : ℕ
  h21 : n ≤ bi.jp.P.draws 21
  h22 : n ≤ bi.jp.P.draws 22
  aIn : Cuts3 L → RootsO → (Fin n → Bool) → K
  aOut : Cuts3 L → RootsO → (Fin n → Bool) → K
  bIn4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K
  bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K
  pos : Ct × Cw → (Fin n → Bool)
  hA : ∀ cu rt c, (bi.xtE cu rt).X c = πr (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = πr (aOut cu rt (pos c))
  hB : ∀ cu c4 jr rt c, bIn4 cu c4 jr rt (pos c) = xc4J xJ cu c4 jr rt (k * width + ix c)
    ∧ bOut4 cu c4 jr rt (pos c) = xc4J xJ cu c4 jr rt ((k + 1) * width + ix c)
  hvIO : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
    SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
        (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
        (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
      (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs

variable {U : K} {key : Option Dig} {domain : List UInt8} {hs : decodeLink (startMsg domain) = none}
  {hL : (startMsg domain).length ≤ L} {fams : List (ℕ × ℕ)} {πr : K → GF} {ix : Ct × Cw → ℕ}
  {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL] {xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K}
  {k : ℕ} {bi : BlkInst4 K L SrcC FP S Lay} {fH : (HIn → Dig) → SrcC → FirstBlock FP}

/-- The slots' term at budget `q` (`JcBlk4N.eSc`'s formula). -/
noncomputable def JcBlk4NH.eSc (f : JcBlk4NH U key domain hs hL fams πr ix ιL πL κL xJ k bi fH) (q : ℕ) : ℝ≥0∞ :=
  jcEpsDef K (q * f.dmax + blockND bi.jp.P.geom.slots) (q + blockLen bi.jp.P.draws bi.jp.P.geom.slots (bi.hdrLen + 6))

/-- The relations' term at budget `q` (`JcBlk4N.eRel`'s formula). -/
noncomputable def JcBlk4NH.eRel (f : JcBlk4NH U key domain hs hL fams πr ix ιL πL κL xJ k bi fH) (q : ℕ) : ℝ≥0∞ :=
  (f.nR : ℝ≥0∞) * jcEpsDef K (q * f.ddR + f.NDdR) (q + defLen bi.jp.P (bi.hdrLen + 6))

/-- The lookups' term at budget `q` (`JcBlk4N.eLk`'s formula). -/
noncomputable def JcBlk4NH.eLk (f : JcBlk4NH U key domain hs hL fams πr ix ιL πL κL xJ k bi fH) (q : ℕ) : ℝ≥0∞ :=
  (f.nH : ℝ≥0∞) * jcEpsDef K (q * f.ddH + f.NDdH) (q + defLen bi.jp.P (bi.hdrLen + 6))
    + jcEpsDef K (q * (Fintype.card ιL + 2 * Fintype.card πL + 2 * (Finset.univ.image f.T).card)
        + 3 * (Fintype.card ιL + 2 * Fintype.card πL + 2 * (Finset.univ.image f.T).card))
      (q + (bi.hdrLen + 16))

/-- The IO slots' term at budget `q` (`JcBlk4N.eIO`'s formula). -/
noncomputable def JcBlk4NH.eIO (_f : JcBlk4NH U key domain hs hL fams πr ix ιL πL κL xJ k bi fH) (q : ℕ) : ℝ≥0∞ :=
  jcEpsDef K (q + defND bi.jp.P [21, 22] (fun _ => 1)) (q + defLen bi.jp.P (bi.hdrLen + 6))

/-- **The old model plugs in**: a `JcBlk4N` at `bi` is a `JcBlk4NH` at the constant family `fun _ => bi.jp.first`
(`jcAt4H bi (fun _ => bi.jp.first) G` is `bi`), with the same terms. -/
def JcBlk4NH.ofConst (f : JcBlk4N U key domain hs hL fams πr ix ιL πL κL xJ k bi) :
    JcBlk4NH U key domain hs hL fams πr ix ιL πL κL xJ k bi (fun _ => bi.jp.first) where
  hjpos := f.hjpos
  dmax := f.dmax
  hdp := f.hdp
  hgeom := f.hgeom
  hgt := f.hgt
  hpolyC := f.hpolyC
  hEval := f.hEval
  hdeg := f.hdeg
  nR := f.nR
  DR := f.DR
  ddR := f.ddR
  NDdR := f.NDdR
  hksR := f.hksR
  hdgR := f.hdgR
  hdegR := f.hdegR
  hΦR := f.hΦR
  hNDR := f.hNDR
  hvR := f.hvR
  hgdR := f.hgdR
  HGd := f.HGd
  nH := f.nH
  DH := f.DH
  ddH := f.ddH
  NDdH := f.NDdH
  hksH := f.hksH
  hdgH := f.hdgH
  hdegH := f.hdegH
  hΦH := f.hΦH
  hNDH := f.hNDH
  hvH := f.hvH
  hgdH := f.hgdH
  Alk := f.Alk
  T := f.T
  mlk := f.mlk
  hN := f.hN
  hbr := f.hbr
  hhr := f.hhr
  h22s := f.h22s
  n := f.n
  h21 := f.h21
  h22 := f.h22
  aIn := f.aIn
  aOut := f.aOut
  bIn4 := f.bIn4
  bOut4 := f.bOut4
  pos := f.pos
  hA := f.hA
  hB := f.hB
  hvIO := f.hvIO

theorem JcBlk4NH.ofConst_eSc (f : JcBlk4N U key domain hs hL fams πr ix ιL πL κL xJ k bi) (q : ℕ) :
    (JcBlk4NH.ofConst f).eSc q = f.eSc q := rfl

theorem JcBlk4NH.ofConst_eRel (f : JcBlk4N U key domain hs hL fams πr ix ιL πL κL xJ k bi) (q : ℕ) :
    (JcBlk4NH.ofConst f).eRel q = f.eRel q := rfl

theorem JcBlk4NH.ofConst_eLk (f : JcBlk4N U key domain hs hL fams πr ix ιL πL κL xJ k bi) (q : ℕ) :
    (JcBlk4NH.ofConst f).eLk q = f.eLk q := rfl

theorem JcBlk4NH.ofConst_eIO (f : JcBlk4N U key domain hs hL fams πr ix ιL πL κL xJ k bi) (q : ℕ) :
    (JcBlk4NH.ofConst f).eIO q = f.eIO q := rfl

end Blk

/-! ## 3. The endpoint -/

section End

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS FOR J OVER FOUR-CUT BLOCKS AT THE ORACLE-INDEXED FIRST RUNG, ONE SHAPE PER BLOCK**
(`jrun_knowledge_4cN`'s twin): the run's block tower is `jBlockTower (liftH G) tags cfg (fH (liftH G))`, block `k` is
at `S k`/`Lay k`, its events at `jcAt4H (bi k) fH G`; `hcsIO`, `hSc`, `hRel`, `hLk`, `hIO` and the budgets DISCHARGED
as in `jrun_knowledge_4cN` (from `JcBlk4NH`, `JcBlkRepH`). Same bound. -/
theorem jrun_knowledge_4cNH (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (h99 : 99 ≤ L)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof) (l : ℕ)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    -- the run's schedule and the replay's components (`jcRep_runH`)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC)
    (o0 : JOut)
    -- the run adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams)
    (h24 : ∀ k, (S k).h24 = true)
    -- the 26 blocks, one shape each: the adversary then the replay, the fourth cut at J's root, J's IO there
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      decF blkOC o0 k))
    (hjpos : ∀ k, (bi k).jpos = Rt.hdr.length + 1)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (bi k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ))
    -- the run–block bridge at the oracle-indexed first rung (`Br.jBr_of_hdrH`)
    (hBr : JcBrH key domain E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv) (fun k => (bi k).base) fH)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv) G
      ∧ ¬ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G)))
        JT l (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G)))
        JT l (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ InSat G)
      ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G)))
        JT l (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ OutSat G)
      ≤ εOut)
    -- the tower lane's interface: the first rung's and the later rungs' events at the oracle-indexed first rung
    (hFirst : ∀ k < blocks,
      prH (fun G => evFirst U key domain hs hL k ((jcAt4H (bi k) fH G).atG key domain hs hL G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (fun G => evLater key domain k (jcAt4H (bi k) fH G).base G) ≤ εlater k)
    (hM : ∀ k < blocks, prH (fun G => evM U key domain hs hL k (jcAt4H (bi k) fH G).base G) ≤ εM k)
    (π : K → GF) (ix : Ct × Cw → ℕ) {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (hdec : ∀ k < blocks, ∀ G : QB L → Dig,
      JBlockAcc key domain (jcJpH (bi k).jp fH G) k (bi k).hdrLen G ((bi k).A.run G) →
      CoreCanon ((bi k).A.run G).2 ∧ CoreShape (bi k).jp.P.geom ((bi k).A.run G).2)
    (f : ∀ k, k < blocks → JcBlk4NH U key domain hs hL fams π ix ιL πL κL xJ k (bi k) fH) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G) J) I
            (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
            (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChainD key domain hs hL π ix (fun k => (bi k).base)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k
          + (if h : k < blocks then (f k h).eSc (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, qb j)))) else 0)
          + (if h : k < blocks then (f k h).eRel (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, qb j)))) else 0)
          + (if h : k < blocks then (f k h).eLk (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, qb j)))) else 0))
        + ∑ k ∈ Finset.range blocks, (if h : k < blocks then (f k h).eIO (qa + (1 + (Rt.hdr.length
            + ((2 + Rt.inLen) + ∑ j ∈ Finset.range k, qb j)))) else 0) := by
  -- block `k`'s query budget
  have hAq : ∀ k, (bi k).A.Bounded (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
      + ∑ j ∈ Finset.range k, qb j)))) := fun k => by
    rw [hbiA k]
    exact jcProver_bounded hAdv (fun s => jcRep_bounded domain key _ _ _ stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
      qb hblkB k s)
  -- the four-cut extraction stability on the accepted runs of the H-tower
  have hX4 : ∀ k < blocks, ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv) G →
      xc4J xJ (cutsOf key domain hs hL (bi k).A G) (cut4 key domain hs hL (bi k).jpos (bi k).A G)
        (jr4 (bi k).jpos (bi k).A G) (rootsOf ((bi k).A.run G).2)
        = jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R G := by
    intro k hk G hacc
    obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
    show xJ _ _ = _
    rw [hbiA k, hjpos k]
    exact jcXr_fourH xJ hs hL h99 Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv
      G T k hk
  refine jrun_knowledge4H U hU key domain hs hL E R (fun G => jBlockSteps (liftH G) J) I
    (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv) ev
    (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) fams hF hW h24 bi fH hBr
    (jcHcsIO4H U ev xJ hs hL h99 Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv bi
      hbiA hjpos csAH4 hcs)
    InSat OutSat εJ εIn εOut εfirst εlater εM _ _ _ hJ hIn hOut hFirst hLater hM ?_ ?_ ?_ π ix _ ?_
  · intro k hk
    simp only [hk, ↓reduceDIte]
    exact jsc_bound4NH U hU hK2 key domain hs hL hL64 hL81 k (bi k) fH (f k hk).hjpos _ (hAq k) (hdec k hk)
      (f k hk).hpolyC (f k hk).hEval (f k hk).hdeg (f k hk).dmax (f k hk).hdp (f k hk).hgeom (f k hk).hgt
  · intro k hk
    simp only [hk, ↓reduceDIte]
    exact jrel_bound4H U hU hK2 key domain hs hL hL64 hL81 k (bi k) fH
      (fun j hj => ⟨((f k hk).hgeom j hj).1, ((f k hk).hgeom j hj).2.2⟩) (f k hk).hgt _ (hAq k) (hdec k hk)
      (f k hk).nR (f k hk).DR (f k hk).ddR (f k hk).NDdR (f k hk).hksR (f k hk).hdgR (f k hk).hdegR (f k hk).hΦR
      (f k hk).hNDR (f k hk).hvR (f k hk).hgdR
  · intro k hk
    simp only [hk, ↓reduceDIte]
    exact jlk_bound4H U hU hK2 key domain hs hL hL64 hL81 fams k (bi k) fH
      (fun j hj => ⟨((f k hk).hgeom j hj).1, ((f k hk).hgeom j hj).2.2⟩) (f k hk).hgt _ (hAq k) (hdec k hk)
      (f k hk).HGd (f k hk).nH (f k hk).DH (f k hk).ddH (f k hk).NDdH (f k hk).hksH (f k hk).hdgH (f k hk).hdegH
      (f k hk).hΦH (f k hk).hNDH (f k hk).hvH (f k hk).hgdH (f k hk).Alk (f k hk).T (f k hk).mlk (f k hk).hN
      (f k hk).hbr (f k hk).hhr
  · intro k hk
    simp only [hk, ↓reduceDIte]
    exact jio_bound_run4H U hU hK2 key domain hs hL hL64 hL81 k (bi k) fH (f k hk).hjpos _ (hAq k)
      (fun j hj => ⟨((f k hk).hgeom j hj).1, ((f k hk).hgeom j hj).2.2⟩) (f k hk).hgt (f k hk).h22s (hdec k hk)
      (f k hk).n (f k hk).h21 (f k hk).h22 (f k hk).aIn (f k hk).aOut (f k hk).bIn4 (f k hk).bOut4 π ix (f k hk).pos
      (xc4J xJ) (f k hk).hA (f k hk).hB (f k hk).hvIO _ _ (hX4 k hk)

end End

/-! ## 4. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `Blk4`'s (the constant family gives the parameters back; the
oracle-indexed parameters keep `P`, `srcA`, `srcH` and move the first rung's W2 root reader). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
