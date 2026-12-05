/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the H-INDEXED FIRST RUNG, part 3: **run soundness for J
with the first rung a function of the oracle and a block shape and layout PER BLOCK** (the twin of
`JRunSound.jrun_knowledge`; `JRunSound.lean` untouched).

Why a twin is needed (design note, log 2026-12-05T03:21:18Z): the first rung enters `JParams.first`, used by
`towerStep`, so it is inside every block's acceptance (`BAcc`, `JAccW`) and every block event; with J's installed rung
(`firstBlock H …`) a FIXED `jp` cannot accept what the run accepted. And J's 26 blocks have 26 pairwise distinct
`shieldShape` values (Astra, log 03:19:39Z), so one `S`/`Lay` for all blocks cannot be instantiated.

* `jcAtH bi fH G`: block instance `bi` with its first rung replaced by `fH (liftH G)` (per oracle); every other field
  unchanged, so `BSat`/`BIO` of `jcAtH bi fH G` are those of `bi` (`jcAtH_bsat`, `jcAtH_bio`, `rfl`), and a constant
  `fH` equal to `bi.jp.first` gives `bi` back (`jcAtH_const`).
* `jrun_union`: the run's union bound over ABSTRACT per-block predicates (`BS k`, `BI k`) and events (`evB k`,
  `evIO k`), given two pointwise covers on accepted runs with a true census; the probability part of
  `jrun_knowledge`'s argument, nothing about blocks.
* `jcNoEndH`, `jcCovB`, `jcCovI`: the covers at `bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)` and `fH`, from the
  EXISTING pointwise lemmas `jblock_cover`, `jblock_cover_io`, `jAccW_io`, `ioTrue_of_recs`, `accept_trace` applied at
  `jcAtH (bi k) fH G`; `hBr` is stated at `jcAtH (bi k) fH G`.
* **`jrun_knowledge_H`**: `jrun_knowledge` with per-block `S k`, `Lay k`, `hW k`, `h24 k`, and every block event read
  at `jcAtH (bi k) fH G` (e.g. `prH (fun G => evM … k (jcAtH (bi k) fH G) G) ≤ εM k`); the conclusion's chaining is
  `JChainD` (`JChain` for the dependent family). Same bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `BlkRep.ncJP`, the constant family gives the parameters back
(`jcJpH_const`, the old model), and an oracle-indexed rung whose W2 root reader returns the oracle's answer differs at
two oracles (`jcJpH_moves`: the H-indexing is not vacuous).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The block instance at the oracle-indexed first rung -/

section AtH

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **J's block parameters with the first rung at the oracle**: `first := fH (liftH G)`, all else unchanged. -/
def jcJpH (J : JParams SrcC FP) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) : JParams SrcC FP :=
  { J with first := fH (liftH G) }

/-- **Block instance `bi` with its first rung at the oracle**: `jp := jcJpH bi.jp fH G`, all else unchanged. -/
def jcAtH (bi : BlkInst K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) :
    BlkInst K L SrcC FP S Lay :=
  { bi with jp := jcJpH bi.jp fH G }

/-- The old model's parameters are the constant family. -/
theorem jcJpH_const (J : JParams SrcC FP) (G : QB L → Dig) : jcJpH J (fun _ => J.first) G = J := rfl

theorem jcAtH_A (bi : BlkInst K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) :
    (jcAtH bi fH G).A = bi.A := rfl

theorem jcAtH_bsat (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (bi : BlkInst K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (G : QB L → Dig) : BSat key domain hs hL (jcAtH bi fH G) G = BSat key domain hs hL bi G := rfl

theorem jcAtH_bio (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (π : K → GF) (ix : Ct × Cw → ℕ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (Xb : ℕ → K) (G : QB L → Dig) :
    BIO key domain hs hL π ix k (jcAtH bi fH G) Xb G = BIO key domain hs hL π ix k bi Xb G := rfl

/-- **The old model is the constant family**: a first rung that ignores the oracle and equals `bi.jp.first` gives `bi`
back. -/
theorem jcAtH_const (bi : BlkInst K L SrcC FP S Lay) (f : SrcC → FirstBlock FP) (hf : bi.jp.first = f)
    (G : QB L → Dig) : jcAtH bi (fun _ => f) G = bi := by
  subst hf
  rfl

end AtH

/-! ## 2. The run's union bound over abstract per-block events -/

section Union

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The run's union bound** (the probability part of `jrun_knowledge`): with per-block relations `BS k`, ties
`BI k` and events `evB k`, `evIO k`, if on every accepted run with a true census a failed `BS k` lands in `evB k` and a
failed `BI k` in `evB k` or `evIO k`, the run's bad event is bounded by the opening, the stage terms and the per-block
sums. -/
theorem jrun_union {Sg : Sig} (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg)
    (B : (QB L → Dig) → BlockSteps Sg) (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (InSat OutSat : (QB L → Dig) → Prop) (BS BI evB evIO : ℕ → (QB L → Dig) → Prop)
    (hcovB : ∀ G, RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G →
      ∀ k < blocks, ¬ BS k G → evB k G)
    (hcovI : ∀ G, RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G →
      ∀ k < blocks, ¬ BI k G → evB k G ∨ evIO k G)
    (εJ εIn εOut : ℝ≥0∞) (εB εio : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ ¬ CensusOK E R B I BT JT l segs U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G) ≤ εOut)
    (hB : ∀ k < blocks, prH (evB k) ≤ εB k)
    (hIO : ∀ k < blocks, prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G ∧ evIO k G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
        ∧ ¬ (CensusOK E R B I BT JT l segs U ev X G ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BS k G) ∧ (∀ k < blocks, BI k G)))
      ≤ εJ + εIn + εOut + ∑ k ∈ Finset.range blocks, εB k + ∑ k ∈ Finset.range blocks, εio k := by
  let ev2 : ℕ → (QB L → Dig) → Prop := fun k G => evB k G ∨ (RunAcc E R B I BT JT l segs G ∧ evIO k G)
  have h2 : ∀ k < blocks, prH (ev2 k) ≤ εB k + εio k := fun k hk =>
    (jprH_or _ _).trans (add_le_add (hB k hk) (hIO k hk))
  have hcov : ∀ G : QB L → Dig, (RunAcc E R B I BT JT l segs G
        ∧ ¬ (CensusOK E R B I BT JT l segs U ev X G ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BS k G) ∧ (∀ k < blocks, BI k G))) →
      (((RunAcc E R B I BT JT l segs G ∧ ¬ CensusOK E R B I BT JT l segs U ev X G)
        ∨ (RunAcc E R B I BT JT l segs G ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G))
        ∨ (RunAcc E R B I BT JT l segs G ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G))
        ∨ ∃ k < blocks, ev2 k G := by
    rintro G ⟨hacc, hn⟩
    by_cases hc : CensusOK E R B I BT JT l segs U ev X G
    · by_cases hi : InSat G
      · by_cases ho : OutSat G
        · right
          by_cases hbs : ∀ k < blocks, BS k G
          · have hex : ∃ k < blocks, ¬ BI k G := by
              by_contra hall
              exact hn ⟨hc, hi, ho, hbs, fun k hk => Classical.byContradiction fun h => hall ⟨k, hk, h⟩⟩
            obtain ⟨k, hk, hnb⟩ := hex
            refine ⟨k, hk, ?_⟩
            rcases hcovI G hacc hc k hk hnb with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ⟨hacc, h1⟩
          · have hex : ∃ k < blocks, ¬ BS k G := by
              by_contra hall
              exact hbs fun k hk => Classical.byContradiction fun h => hall ⟨k, hk, h⟩
            obtain ⟨k, hk, hns⟩ := hex
            exact ⟨k, hk, Or.inl (hcovB G hacc hc k hk hns)⟩
        · exact Or.inl (Or.inr ⟨hacc, hc, ho⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hacc, hc, hi⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hacc, hc⟩))
  refine (jprH_mono hcov).trans ((jprH_or _ _).trans ?_)
  rw [add_assoc (εJ + εIn + εOut), ← Finset.sum_add_distrib]
  refine add_le_add ((jprH_or _ _).trans (add_le_add ((jprH_or _ _).trans (add_le_add hJ hIn)) hOut))
    ((jprH_exists blocks ev2).trans ?_)
  exact Finset.sum_le_sum fun k hk => h2 k (Finset.mem_range.mp hk)

end Union

/-! ## 3. The covers at per-block shapes and the oracle-indexed first rung -/

section Cover

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **The chaining for a per-block family**: every block's extracted input and output planes are J's planes `k` and
`k + 1` (`JChain` with `bi` dependent on the block's shape). -/
def JChainD (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (π : K → GF) (ix : Ct × Cw → ℕ)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig) : Prop :=
  ∀ k < blocks, BIO key domain hs hL π ix k (bi k) (X G) G

/-- The six J6 block events of block `k`, read at the oracle-indexed first rung. -/
def jcEvB (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (fams : List (ℕ × ℕ)) (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k))
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (k : ℕ) (G : QB L → Dig) : Prop :=
  evFirst U key domain hs hL k (jcAtH (bi k) fH G) G ∨ evLater key domain k (jcAtH (bi k) fH G) G
    ∨ evM U key domain hs hL k (jcAtH (bi k) fH G) G ∨ evSc U key domain hs hL k (jcAtH (bi k) fH G) G
    ∨ evRel U key domain hs hL k (jcAtH (bi k) fH G) G ∨ evLk U key domain hs hL fams k (jcAtH (bi k) fH G) G

variable {Sg : Sig} (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
  (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)

/-- The run–block bridge at the oracle-indexed first rung: on an accepted run, block `k`'s prover passes J's block
verifier with the first rung `fH (liftH G)`, and the records it returns are the run's. -/
def JcBrH : Prop :=
  ∀ G (T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)) k (hk : k < blocks),
    BAcc key domain k (jcAtH (bi k) fH G) G ∧ ∀ ios t', jBlockVerify (liftH G) (jcAtH (bi k) fH G).jp k
      ((bi k).A.run G).2 ((bi k).A.run G).1.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((bi k).A.run G).1.1) = some (ios, t') → ios = (T.blk k hk).recs

/-- Extraction stability for the per-block family (as `jrun_knowledge`'s `hcsIO`). -/
def JcCsIOD : Prop :=
  ∀ G, RunAcc E R B I BT JT l segs G → ∀ k < blocks, ∀ c,
    (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .inp c = ioSem U ev (X G) (2 * k + 1) c
      ∧ (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .out c = ioSem U ev (X G) (2 * (k + 1)) c

include hU in
/-- **J6's `hEnd` cannot occur at the oracle-indexed first rung** on an accepted run with a true census. -/
theorem jcNoEndH (hBr : JcBrH key domain E R B I BT JT l segs bi fH)
    (hcsIO : JcCsIOD U key domain hs hL E R B I BT JT l segs ev X bi) (G : QB L → Dig)
    (hacc : RunAcc E R B I BT JT l segs G) (hc : CensusOK E R B I BT JT l segs U ev X G) (k : ℕ) (hk : k < blocks) :
    ¬ evEnd U key domain hs hL k (jcAtH (bi k) fH G) G := by
  intro h1
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨-, hios⟩ := hBr G T k hk
  obtain ⟨bga, rs, acc, hw, hnio⟩ := h1
  obtain ⟨ios, t', hv, hin, hout⟩ := jAccW_io key domain (jcAtH (bi k) fH G).jp k (bi k).hdrLen G _ bga rs acc hw
  have hrecs := hios ios t' hv
  obtain ⟨-, -, -, -, hblk⟩ := T.census_spec
  obtain ⟨ti, tO, hrk, hmi, hmo⟩ := hblk k hk
  have hcs := hcsIO G hacc k hk
  exact hnio (ioTrue_of_recs U hU ev (X G) (bi k).jp.P k _ (fun c => (hcs c).1) (fun c => (hcs c).2) ti tO
    (hc T _ hmi) (hc T _ hmo) acc ios (hrecs.trans hrk) hin hout)

include hU in
/-- **The block cover at per-block shapes**: a failed `BSat` of block `k` on an accepted run with a true census lands
in block `k`'s six events at the oracle-indexed first rung. -/
theorem jcCovB (hBr : JcBrH key domain E R B I BT JT l segs bi fH)
    (hcsIO : JcCsIOD U key domain hs hL E R B I BT JT l segs ev X bi) (fams : List (ℕ × ℕ))
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true) :
    ∀ G, RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G →
      ∀ k < blocks, ¬ BSat key domain hs hL (bi k) G → jcEvB U key domain hs hL fams bi fH k G := by
  intro G hacc hc k hk hns
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨hba, -⟩ := hBr G T k hk
  rcases jblock_cover U key domain hs hL fams hF (hW k) (h24 k) k (jcAtH (bi k) fH G) G hba hns with
    h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact absurd h1 (jcNoEndH U hU key domain hs hL E R B I BT JT l segs ev X bi fH hBr hcsIO G hacc hc k hk)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))

include hU in
/-- **The chaining cover at per-block shapes**: a failed tie of block `k` lands in its six events or its IO event. -/
theorem jcCovI (hBr : JcBrH key domain E R B I BT JT l segs bi fH)
    (hcsIO : JcCsIOD U key domain hs hL E R B I BT JT l segs ev X bi) (fams : List (ℕ × ℕ)) (π : K → GF)
    (ix : Ct × Cw → ℕ) :
    ∀ G, RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G →
      ∀ k < blocks, ¬ BIO key domain hs hL π ix k (bi k) (X G) G →
        jcEvB U key domain hs hL fams bi fH k G ∨ evIO U key domain hs hL π ix k (jcAtH (bi k) fH G) (X G) G := by
  intro G hacc hc k hk hnb
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨hba, -⟩ := hBr G T k hk
  rcases jblock_cover_io U key domain hs hL π ix k (jcAtH (bi k) fH G) (X G) G hba hnb with
    h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr (Or.inl h1))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
  · exact absurd h1 (jcNoEndH U hU key domain hs hL E R B I BT JT l segs ev X bi fH hBr hcsIO G hacc hc k hk)
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · exact Or.inr h1

end Cover

/-! ## 4. Run soundness at per-block shapes and the oracle-indexed first rung -/

section RunH

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS FOR J AT THE ORACLE-INDEXED FIRST RUNG, ONE SHAPE PER BLOCK** (twin of `jrun_knowledge`): the
same statement and bound, with block `k` at its own shape `S k` and layout `Lay k` (common coordinate types), and
every block event read at `jcAtH (bi k) fH G` (J's block verifier with the first rung `fH (liftH G)`). -/
theorem jrun_knowledge_H {Sg : Sig} (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams)
    (h24 : ∀ k, (S k).h24 = true) (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k))
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hBr : JcBrH key domain E R B I BT JT l segs bi fH)
    (hcsIO : JcCsIOD U key domain hs hL E R B I BT JT l segs ev X bi)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ ¬ CensusOK E R B I BT JT l segs U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks, prH (fun G => evFirst U key domain hs hL k (jcAtH (bi k) fH G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (fun G => evLater key domain k (jcAtH (bi k) fH G) G) ≤ εlater k)
    (hM : ∀ k < blocks, prH (fun G => evM U key domain hs hL k (jcAtH (bi k) fH G) G) ≤ εM k)
    (hSc : ∀ k < blocks, prH (fun G => evSc U key domain hs hL k (jcAtH (bi k) fH G) G) ≤ εsc k)
    (hRel : ∀ k < blocks, prH (fun G => evRel U key domain hs hL k (jcAtH (bi k) fH G) G) ≤ εrel k)
    (hLk : ∀ k < blocks, prH (fun G => evLk U key domain hs hL fams k (jcAtH (bi k) fH G) G) ≤ εlk k)
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < blocks, prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ evIO U key domain hs hL π ix k (jcAtH (bi k) fH G) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
        ∧ ¬ (CensusOK E R B I BT JT l segs U ev X G ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k) G) ∧ JChainD key domain hs hL π ix bi X G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range blocks, εio k := by
  have hB : ∀ k < blocks, prH (jcEvB U key domain hs hL fams bi fH k)
      ≤ εfirst k + εlater k + εM k + εsc k + εrel k + εlk k := by
    intro k hk
    refine (jprH_or _ _).trans ?_
    rw [add_assoc, add_assoc, add_assoc, add_assoc]
    refine add_le_add (hFirst k hk) ((jprH_or _ _).trans (add_le_add (hLater k hk) ?_))
    refine (jprH_or _ _).trans (add_le_add (hM k hk) ?_)
    refine (jprH_or _ _).trans (add_le_add (hSc k hk) ?_)
    exact (jprH_or _ _).trans (add_le_add (hRel k hk) (hLk k hk))
  exact jrun_union E R B I BT JT l segs U ev X InSat OutSat (fun k G => BSat key domain hs hL (bi k) G)
    (fun k G => BIO key domain hs hL π ix k (bi k) (X G) G) (jcEvB U key domain hs hL fams bi fH)
    (fun k G => evIO U key domain hs hL π ix k (jcAtH (bi k) fH G) (X G) G)
    (jcCovB U hU key domain hs hL E R B I BT JT l segs ev X bi fH hBr hcsIO fams hF hW h24)
    (jcCovI U hU key domain hs hL E R B I BT JT l segs ev X bi fH hBr hcsIO fams π ix)
    εJ εIn εOut _ εio hJ hIn hOut hB hIO

end RunH

/-! ## 5. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (ncJP)

/-- The empty hash input. -/
def ncQh : HIn := ⟨none, []⟩

/-- A digest other than `zeroDig`. -/
def ncOneDig : Dig := List.Vector.replicate 32 1

/-- An oracle-indexed first rung whose W2 root reader returns the oracle's answer on `ncQh`. -/
def ncFH (H : HIn → Dig) (_ : Unit) : FirstBlock Unit := ⟨fun _ _ _ => none, fun _ => H ncQh, fun _ _ _ _ _ => none⟩

/-- Two oracles. -/
def ncG0 : QB 256 → Dig := fun _ => zeroDig

def ncG1 : QB 256 → Dig := fun _ => ncOneDig

/-- **The oracle-indexed parameters really depend on the oracle** (failure fixture for a constant reading): at `ncG0`
and `ncG1` the first rung's W2 root reader differs. -/
theorem jcJpH_moves : ((jcJpH ncJP ncFH ncG0).first ()).w2Root () ≠ ((jcJpH ncJP ncFH ncG1).first ()).w2Root () := by
  have h0 : ((jcJpH ncJP ncFH ncG0).first ()).w2Root () = zeroDig := rfl
  have h1 : ((jcJpH ncJP ncFH ncG1).first ()).w2Root () = ncOneDig := rfl
  rw [h0, h1]
  decide

/-- The component's non-vacuity (gate convention): the old model is the constant family, and the oracle-indexed
parameters move with the oracle. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := jcJpH (L := 256) ncJP (fun _ => ncJP.first) ncG0 = ncJP
  honestAccepts _ := ((jcJpH ncJP ncFH ncG0).first ()).w2Root () ≠ ((jcJpH ncJP ncFH ncG1).first ()).w2Root ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcJpH_const _ _, jcJpH_moves⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
