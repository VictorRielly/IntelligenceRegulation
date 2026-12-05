/-
D102 step 7, lane J7 CLOSURE, the FOUR-CUT LAYER, part 4: **run soundness at the four-cut instances**
(`jrun_knowledge` with every block's `F`/`csX` read at its fourth cut).

`jrun_knowledge4`: `jrun_knowledge` (JRunSound, untouched) for blocks given as `BlkInst4`: each per-block event that
reads `F` or `csX` (`evFirst`, `evSc`, `evRel`, `evLk`, `evIO`, and `evEnd`, discharged as before) is taken at the
instance at oracle `G` (`atG`: the fourth cut and J's root bytes read off `G`); the events and predicates that read
neither (`evLater`, `evM`, `BAcc`, `BSat`, `BIO`, `JChain`) at `base` (definitionally the same at every cut). The
proof is `jrun_knowledge`'s, with J6's pointwise case splits (`jblock_cover`, `jblock_cover_io`, `ioTrue_of_recs`,
`jAccW_io`) applied at `atG` for each `G`. The four-cut hypotheses `hSc`, `hRel`, `hLk`, `hIO` are discharged by
`jsc_bound4`, `jrel_bound4`, `jlk_bound4`, `jio_bound_run4`; `hcsIO` (now about the fourth cut) is what the common log
prefix discharges (next step).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Run

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open scoped ENNReal

section Run

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS FOR J AT THE FOUR-CUT INSTANCES**: `jrun_knowledge`'s bound, with each block's slot polynomials
and claim semantics read at its fourth cut (`atG`). -/
theorem jrun_knowledge4 {Sg : Sig} (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes)
    -- J's matrix as extracted at J's root, and the data evaluation of J's wide claims
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    -- the 26 blocks' instances of J6's statement, with a common layout
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst4 K L SrcC FP S Lay)
    -- the run–block bridge (milestone 2: the concrete run transcript): on an accepted run, block `k`'s prover output
    -- passes J's block verifier, and the census records it returns are those the run pushed for block `k`
    (hBr : ∀ G (T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)) k (hk : k < blocks),
      BAcc key domain k (bi k).base G ∧ ∀ ios t', jBlockVerify (liftH G) (bi k).jp k ((bi k).A.run G).2
        ((bi k).A.run G).1.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) ((bi k).A.run G).1.1)
          = some (ios, t') → ios = (T.blk k hk).recs)
    -- extraction stability: block `k`'s IO semantics reads J's matrix, input at site `2k + 1`, output at `2(k + 1)`
    (hcsIO : ∀ G, RunAcc E R B I BT JT l segs G → ∀ k < blocks, ∀ c,
      ((bi k).atG key domain hs hL G).csX (bcu key domain hs hL ((bi k).atG key domain hs hL G) G) (brt ((bi k).atG key domain hs hL G) G) .inp c
          = ioSem U ev (X G) (2 * k + 1) c
        ∧ ((bi k).atG key domain hs hL G).csX (bcu key domain hs hL ((bi k).atG key domain hs hL G) G) (brt ((bi k).atG key domain hs hL G) G) .out c
          = ioSem U ev (X G) (2 * (k + 1)) c)
    -- the stages (W16R2's stage logic; their IO terminal is J's site 0 / site 53)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    -- J's opening (`jopen_bound`: J's first rung (D89) and later rungs, through `eval_claims`)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ ¬ CensusOK E R B I BT JT l segs U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G) ≤ εOut)
    -- J6's per-block events (each discharged by J6's lemmas: `jM_bound`, `jblock_terminal_knowledge_pos`,
    -- `jrel_bound`, `jlk_bound`; the first rung and the later rungs stay explicit)
    (hFirst : ∀ k < blocks, prH (fun G => evFirst U key domain hs hL k ((bi k).atG key domain hs hL G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (evLater key domain k (bi k).base) ≤ εlater k)
    (hM : ∀ k < blocks, prH (evM U key domain hs hL k (bi k).base) ≤ εM k)
    (hSc : ∀ k < blocks, prH (fun G => evSc U key domain hs hL k ((bi k).atG key domain hs hL G) G) ≤ εsc k)
    (hRel : ∀ k < blocks, prH (fun G => evRel U key domain hs hL k ((bi k).atG key domain hs hL G) G) ≤ εrel k)
    (hLk : ∀ k < blocks, prH (fun G => evLk U key domain hs hL fams k ((bi k).atG key domain hs hL G) G) ≤ εlk k)
    -- the chaining: the blocks' common reading `π`, `ix` of J's planes, and the IO slots' event on an accepted run
    -- (slots 21 and 22; `jio_bound_run` discharges it from the zero-checks' Fiat–Shamir layer)
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < blocks, prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ evIO U key domain hs hL π ix k ((bi k).atG key domain hs hL G) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
        ∧ ¬ (CensusOK E R B I BT JT l segs U ev X G ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChain key domain hs hL π ix (fun k => (bi k).base) X G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range blocks, εio k := by
  -- the seven per-block events
  let ev7 : ℕ → (QB L → Dig) → Prop := fun k G =>
    (evFirst U key domain hs hL k ((bi k).atG key domain hs hL G) G ∨ evLater key domain k (bi k).base G
      ∨ evM U key domain hs hL k (bi k).base G
      ∨ evSc U key domain hs hL k ((bi k).atG key domain hs hL G) G ∨ evRel U key domain hs hL k ((bi k).atG key domain hs hL G) G
      ∨ evLk U key domain hs hL fams k ((bi k).atG key domain hs hL G) G)
    ∨ (RunAcc E R B I BT JT l segs G ∧ evIO U key domain hs hL π ix k ((bi k).atG key domain hs hL G) (X G) G)
  have h7 : ∀ k < blocks, prH (ev7 k)
      ≤ (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k) + εio k := by
    intro k hk
    refine (jprH_or _ _).trans (add_le_add ?_ (hIO k hk))
    refine (jprH_or _ _).trans ?_
    rw [add_assoc, add_assoc, add_assoc, add_assoc]
    refine add_le_add (hFirst k hk) ((jprH_or _ _).trans (add_le_add (hLater k hk) ?_))
    refine (jprH_or _ _).trans (add_le_add (hM k hk) ?_)
    refine (jprH_or _ _).trans (add_le_add (hSc k hk) ?_)
    exact (jprH_or _ _).trans (add_le_add (hRel k hk) (hLk k hk))
  -- J6's `hEnd` event cannot occur on an accepted run with a true census
  have hnoEnd : ∀ G, RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G →
      ∀ k < blocks, ¬ evEnd U key domain hs hL k ((bi k).atG key domain hs hL G) G := by
    intro G hacc hc k hk h1
    obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
    obtain ⟨-, hios⟩ := hBr G T k hk
    obtain ⟨bga, rs, acc, hw, hnio⟩ := h1
    obtain ⟨ios, t', hv, hin, hout⟩ := jAccW_io key domain (bi k).jp k (bi k).hdrLen G _ bga rs acc hw
    have hrecs := hios ios t' hv
    obtain ⟨-, -, -, -, hblk⟩ := T.census_spec
    obtain ⟨ti, tO, hrk, hmi, hmo⟩ := hblk k hk
    have hcs := hcsIO G hacc k hk
    exact hnio (ioTrue_of_recs U hU ev (X G) (bi k).jp.P k _ (fun c => (hcs c).1) (fun c => (hcs c).2) ti tO
      (hc T _ hmi) (hc T _ hmo) acc ios (hrecs.trans hrk) hin hout)
  -- the pointwise cover
  have hcov : ∀ G : QB L → Dig, (RunAcc E R B I BT JT l segs G
        ∧ ¬ (CensusOK E R B I BT JT l segs U ev X G ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChain key domain hs hL π ix (fun k => (bi k).base) X G)) →
      (((RunAcc E R B I BT JT l segs G ∧ ¬ CensusOK E R B I BT JT l segs U ev X G)
        ∨ (RunAcc E R B I BT JT l segs G ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G))
        ∨ (RunAcc E R B I BT JT l segs G ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G))
        ∨ ∃ k < blocks, ev7 k G := by
    rintro G ⟨hacc, hn⟩
    by_cases hc : CensusOK E R B I BT JT l segs U ev X G
    · by_cases hi : InSat G
      · by_cases ho : OutSat G
        · right
          by_cases hbs : ∀ k < blocks, BSat key domain hs hL (bi k).base G
          · -- every block satisfied: some block's planes are not J's
            have hex : ∃ k < blocks, ¬ BIO key domain hs hL π ix k (bi k).base (X G) G := by
              by_contra hall
              exact hn ⟨hc, hi, ho, hbs, fun k hk => Classical.byContradiction fun h => hall ⟨k, hk, h⟩⟩
            obtain ⟨k, hk, hnb⟩ := hex
            obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
            obtain ⟨hba, -⟩ := hBr G T k hk
            refine ⟨k, hk, ?_⟩
            rcases jblock_cover_io U key domain hs hL π ix k ((bi k).atG key domain hs hL G) (X G) G hba hnb with h1 | h1 | h1 | h1 | h1 | h1
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr (Or.inl h1))
            · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
            · exact absurd h1 (hnoEnd G hacc hc k hk)
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · exact Or.inr ⟨hacc, h1⟩
          · have hex : ∃ k < blocks, ¬ BSat key domain hs hL (bi k).base G := by
              by_contra hall
              exact hbs fun k hk => Classical.byContradiction fun h => hall ⟨k, hk, h⟩
            obtain ⟨k, hk, hns⟩ := hex
            obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
            obtain ⟨hba, -⟩ := hBr G T k hk
            refine ⟨k, hk, Or.inl ?_⟩
            rcases jblock_cover U key domain hs hL fams hF hW h24 k ((bi k).atG key domain hs hL G) G hba hns with
              h1 | h1 | h1 | h1 | h1 | h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl h1))
            · exact absurd h1 (hnoEnd G hacc hc k hk)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
        · exact Or.inl (Or.inr ⟨hacc, hc, ho⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hacc, hc, hi⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hacc, hc⟩))
  refine (jprH_mono hcov).trans ((jprH_or _ _).trans ?_)
  rw [add_assoc (εJ + εIn + εOut), ← Finset.sum_add_distrib]
  refine add_le_add ((jprH_or _ _).trans (add_le_add ((jprH_or _ _).trans (add_le_add hJ hIn)) hOut))
    ((jprH_exists blocks ev7).trans ?_)
  exact Finset.sum_le_sum fun k hk => h7 k (Finset.mem_range.mp hk)

end Run

/-- The component's non-vacuity (gate convention): the fixture of the three-cut counterexample (`Base.fc_counter`,
data `3` and `5`): with a block root absorbed before J's root, the block cut is empty for both logs, so no reading of
it returns both data, while the fourth cut, the reading every `atG` instance of `jrun_knowledge4` takes, returns each
log's own data. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x.1 ≠ x.2 ∧ cutO fcAbs (some [1]) (fcLog x.1) = [] ∧ cutO fcAbs (some [1]) (fcLog x.2) = []
  honestAccepts x := fcRead4 (cutO fcAbs (some [2]) (fcLog x.1)) = x.1
    ∧ fcRead4 (cutO fcAbs (some [2]) (fcLog x.2)) = x.2
    ∧ ∀ f : List (ℕ × ℕ) → ℕ,
      ¬ (f (cutO fcAbs (some [1]) (fcLog x.1)) = x.1 ∧ f (cutO fcAbs (some [1]) (fcLog x.2)) = x.2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(3, 5), ⟨by decide, fc_blockcut 3, fc_blockcut 5⟩, fc_counter 3 5 (by decide)⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Run
