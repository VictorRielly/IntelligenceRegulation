/-
D102 step 7, lane J7 closure, the four-cut layer's `SlotEvalN` wrap (ruling 2026-12-05T03:16:15Z item 1, finding
L31-1): twins of `Sc.lean`'s `jblock_terminal_knowledge_pos4` and `jsc_bound4` with `hEval : SlotEvalN`, each with its
original's proof and only the cited lemma replaced (`SlotN.blockWinTR_blockWinRN`). `Sc.lean` is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SlotEvalN` at the four-cut layer's empty-slot reading holds for every
slot polynomial (`SlotN.ncSlotEvalN_empty`), and `oneSlotP` has a slot (`SlotN.ncOneSlot_pos`), the failure side.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SlotN
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.ScN

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotN

section Pos

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable [Fintype K] [DecidableEq K]

/-- **J's slots with four-cut polynomials and the claims' and `M`'s truth, per position** (`jblock_terminal_knowledge_pos`
with the fourth cut): the same bound. -/
theorem jblock_terminal_knowledge_pos4N (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen jpos : ℕ) (hjpos : jpos < hdrLen)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (csX4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : ∀ cu c4 jr rt, SlotEvalN U P (csX4 cu c4 jr rt) (msX cu rt) (F4 cu c4 jr rt)) (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ (slotShape P k).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => BlockWinTJ U key domain P sA sH hdrLen
        (F4 (cutsOf key domain hs hL A G) (cut4 key domain hs hL jpos A G) (jr4 jpos A G) (rootsOf (A.run G).2))
        (csX4 (cutsOf key domain hs hL A G) (cut4 key domain hs hL jpos A G) (jr4 jpos A G) (rootsOf (A.run G).2))
        (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) G (A.run G))
      ≤ (((q * dmax + blockND P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + blockLen P.draws P.geom.slots (hdrLen + 6) + 1) Dig
        + collBound (q + blockLen P.draws P.geom.slots (hdrLen + 6) + 1 + 1) Dig := by
  let A₀ : OC (QB L) Dig (List Op × Core) := A.bind (fun out => .ret (out.1.1, out.2))
  have hA₀ : A₀.Bounded q :=
    (hA.bind (fun out => (show (OC.ret (out.1.1, out.2) : OC (QB L) Dig (List Op × Core)).Bounded 0
      from trivial))).mono (by simp)
  have hrun : ∀ G, A₀.run G = ((A.run G).1.1, (A.run G).2) := fun G => by
    simp only [A₀, OC.run_bind]
    rfl
  have hlog : ∀ G, (A₀.runLog G).2 = (A.runLog G).2 := fun G => by
    simp only [A₀]
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have h := block_sumchecks_fs_knowledge_posR4 (jRootHdr sA sH) U hU hK2 key domain hs hL hL64 hL81 P hdrLen jpos
    hjpos F4 dmax hdp hgeom hgt (fun c op hop => jRootOps_len sA sH c L hL81 op (by rw [jRootOps_eq]; exact hop))
    q A₀ hA₀
  rw [blockLenR_jRootHdr] at h
  refine le_trans (MeasureTheory.measure_mono ?_) h
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  rw [hlog G, hrun G]
  rw [blockWinTJ_eqR] at hG
  exact blockWinTR_blockWinRN (jRootHdr sA sH) U hU key domain P hdrLen _ _ _ hpolyC (hEval _ _ _ _)
    (fun k hk => (hgeom k hk).1) G _ hG

end Pos

section Run

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The run's `hSc` at block `k`'s four-cut instance, a theorem** (`jc_evSc_bound` with the fourth cut): `evSc` at
`atG` is at most `(q·dmax + blockND)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`,
`T = q + blockLen … (hdrLen + 6) + 1`, given the slot polynomials' facts at every fourth cut. -/
theorem jsc_bound4N (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (hjpos : bi.jpos < bi.hdrLen) (q : ℕ) (hA : bi.A.Bounded q)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), bi.jp.P.define j hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt))
    (hdeg : ∀ cu c4 jr rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (bi.F4 cu c4 jr rt j sn))
    (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2 ∧ (slotShape bi.jp.P j).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length) :
    prH (fun G : QB L → Dig => evSc U key domain hs hL k (bi.atG key domain hs hL G) G)
      ≤ (((q * dmax + blockND bi.jp.P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + blockLen bi.jp.P.draws bi.jp.P.geom.slots (bi.hdrLen + 6) + 1) Dig
        + collBound (q + blockLen bi.jp.P.draws bi.jp.P.geom.slots (bi.hdrLen + 6) + 1 + 1) Dig := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    (jblock_terminal_knowledge_pos4N U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen
      bi.jpos hjpos bi.F4 bi.csX4 bi.msX hpolyC hEval dmax hdp hgeom hgt q bi.A hA)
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
    ho.1, ho.mfs, j, r, hr, hdeg _ _ _ _ _ _, hne⟩

end Run

/-! ## Non-vacuity -/

section NonVac

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.SlotN.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.SlotN.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.ScN
