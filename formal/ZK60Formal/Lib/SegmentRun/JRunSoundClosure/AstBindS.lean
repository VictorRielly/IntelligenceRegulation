/- Salted plane commitment binding at a unique-decoding radius.
The per-column reduction reuses PlaneCommit.atCol and the salted Merkle bound.
The union bound retains every column and fits the existing approved target. -/
import ZK60Formal.BindingU
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedSU
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2V

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Exec
open ZK60.Sound ZK60.Assembly
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSU
open scoped ENNReal
namespace PlaneCommit
variable {V St Salt : Type} (C : PlaneCommit V St Salt)

theorem opensSU_diff (L : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * C.R ≤ L) (e : ℕ) (he : 2 * e + (C.n + C.Q) ≤ C.N)
    (G : QB L → Dig) (s : St) {v v' : V} {r r' : Salt} (hne : v ≠ v') (h : OpensSU C L h64 hr e G s v r)
    (h' : OpensSU C L h64 hr e G s v' r') :
    ∃ j : Fin C.N, C.column v r j ≠ C.column v' r' j
      ∧ (saltedMerkleEncB C.tag L C.R h64 hr).Opens G C.depth (C.root s) j.val ⟨C.column v r j, C.salt r j, C.path r j⟩
      ∧ (saltedMerkleEncB C.tag L C.R h64 hr).Opens G C.depth (C.root s) j.val
          ⟨C.column v' r' j, C.salt r' j, C.path r' j⟩ := by
  classical
  obtain ⟨hv, J, hJ, hop⟩ := h
  obtain ⟨hv', J', hJ', hop'⟩ := h'
  by_contra hno
  apply hne
  have h1 := Finset.card_union_add_card_inter J J'
  have h2 : (J ∪ J').card ≤ C.N := by simpa using Finset.card_le_univ (J ∪ J')
  have hcard : C.n + C.Q ≤ (J ∩ J').card := by omega
  refine C.eq_of_columns_agree (r := r) (r' := r') hv hv' (J ∩ J') hcard (fun j hj => ?_)
  rw [Finset.mem_inter] at hj
  by_contra hd
  exact hno ⟨j, hd, hop j hj.1, hop' j hj.2⟩

theorem bindingSU_at (L : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * C.R ≤ L) (q : ℕ) (A : OC (QB L) Dig (St × V × Salt × V × Salt))
    (hA : A.Bounded q) (j : Fin C.N) :
    prH (fun G => C.column (A.run G).2.1 (A.run G).2.2.1 j ≠ C.column (A.run G).2.2.2.1 (A.run G).2.2.2.2 j
      ∧ (saltedMerkleEncB C.tag L C.R h64 hr).Opens G C.depth (C.root (A.run G).1) j.val
          ⟨C.column (A.run G).2.1 (A.run G).2.2.1 j, C.salt (A.run G).2.2.1 j, C.path (A.run G).2.2.1 j⟩
      ∧ (saltedMerkleEncB C.tag L C.R h64 hr).Opens G C.depth (C.root (A.run G).1) j.val
          ⟨C.column (A.run G).2.2.2.1 (A.run G).2.2.2.2 j, C.salt (A.run G).2.2.2.2 j, C.path (A.run G).2.2.2.2 j⟩)
      ≤ collBound (q + 2 * (C.depth + 1)) Dig := by
  let B : OC (QB L) Dig (Dig × ℕ × MerkleOpening Dig Dig (ColR C.R) × MerkleOpening Dig Dig (ColR C.R)) :=
    A.bind (fun o => .ret (C.atCol j o))
  have hB : B.Bounded q :=
    OC.Bounded.bind (q := 0) hA (fun o => (trivial : (OC.ret (C.atCol j o) : OC (QB L) Dig _).Bounded 0))
  refine le_trans (MeasureTheory.measure_mono ?_) ((saltedMerkleEncB C.tag L C.R h64 hr).merkle_binding C.depth q B hB)
  intro G hG
  have hBrun : B.run G = C.atCol j (A.run G) := by
    simp only [B, OC.run_bind]
    rfl
  show (B.run G).2.2.1.col ≠ (B.run G).2.2.2.col
    ∧ (saltedMerkleEncB C.tag L C.R h64 hr).Opens G C.depth (B.run G).1 (B.run G).2.1 (B.run G).2.2.1
    ∧ (saltedMerkleEncB C.tag L C.R h64 hr).Opens G C.depth (B.run G).1 (B.run G).2.1 (B.run G).2.2.2
  rw [hBrun]
  exact hG

theorem bindingSU (L : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * C.R ≤ L) (e : ℕ) (he : 2 * e + (C.n + C.Q) ≤ C.N) (q : ℕ)
    (A : OC (QB L) Dig (St × V × Salt × V × Salt)) (hA : A.Bounded q) :
    prH (fun G => let o := A.run G
      o.2.1 ≠ o.2.2.2.1 ∧ OpensSU C L h64 hr e G o.1 o.2.1 o.2.2.1 ∧ OpensSU C L h64 hr e G o.1 o.2.2.2.1 o.2.2.2.2)
      ≤ (C.N : ℝ≥0∞) * collBound (q + 2 * (C.depth + 1)) Dig := by
  classical
  have hsub : {G : QB L → Dig | let o := A.run G
        o.2.1 ≠ o.2.2.2.1 ∧ OpensSU C L h64 hr e G o.1 o.2.1 o.2.2.1 ∧ OpensSU C L h64 hr e G o.1 o.2.2.2.1 o.2.2.2.2}
      ⊆ ⋃ j : Fin C.N, {G : QB L → Dig |
          C.column (A.run G).2.1 (A.run G).2.2.1 j ≠ C.column (A.run G).2.2.2.1 (A.run G).2.2.2.2 j
          ∧ (saltedMerkleEncB C.tag L C.R h64 hr).Opens G C.depth (C.root (A.run G).1) j.val
              ⟨C.column (A.run G).2.1 (A.run G).2.2.1 j, C.salt (A.run G).2.2.1 j, C.path (A.run G).2.2.1 j⟩
          ∧ (saltedMerkleEncB C.tag L C.R h64 hr).Opens G C.depth (C.root (A.run G).1) j.val
              ⟨C.column (A.run G).2.2.2.1 (A.run G).2.2.2.2 j, C.salt (A.run G).2.2.2.2 j,
                C.path (A.run G).2.2.2.2 j⟩} := by
    intro G hG
    obtain ⟨hne, h1, h2⟩ := hG
    obtain ⟨j, hj⟩ := C.opensSU_diff L h64 hr e he G (A.run G).1 hne h1 h2
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  unfold prH
  refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun j _ => C.bindingSU_at L h64 hr q A hA j)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem bindingSU_target {L : ℕ} (h64 : 64 ≤ L) (hr : 32 + 8 * C.R ≤ L) (e : ℕ) (he : 2 * e + (C.n + C.Q) ≤ C.N)
    (hN : C.N ≤ 2 ^ 20) (hd : C.depth ≤ 64) (q : ℕ) (A : OC (QB L) Dig (St × V × Salt × V × Salt)) (hA : A.Bounded q) :
    prH (fun G => let o := A.run G
      o.2.1 ≠ o.2.2.2.1 ∧ OpensSU C L h64 hr e G o.1 o.2.1 o.2.2.1 ∧ OpensSU C L h64 hr e G o.1 o.2.2.2.1 o.2.2.2.2)
      ≤ εsTarget q := by
  by_cases hq : q ≤ 2 ^ 120
  · have hc : (C.N : ℝ≥0∞) * collBound (q + 2 * (C.depth + 1)) Dig ≤
        (C.N : ℝ≥0∞) * collBound (q + 2 * (C.depth + 2)) Dig :=
      mul_le_mul' le_rfl (collBound_mono (by omega))
    exact (C.bindingSU L h64 hr e he q A hA).trans (hc.trans (bindingU_le_target hN hd hq))
  · exact le_trans (prH_le_one _) (one_le_εsTarget (by
      have : (2 : ℕ) ^ 100 ≤ 2 ^ 120 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega))

end PlaneCommit
end ZK60.Exec

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AstBindS
open ZK60.Lib.SegmentRun.JPrivacy

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Sound ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.J ZK60.Lib.SegmentRun.JHonest
open Level1View DeployedV2 DeployedV2V JDeployedSU

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
    (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- Binding for the deployed SUV protocol at the approved target, for every query budget. -/
theorem jDeployedSUV_binding :
    Binding (classifyModelP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εsTarget := by
  let Cin := shdP_cin Hdr cfg.P₀.stageTag
  let h64 := le64_of_le20S hL20
  let hr := shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20
  refine ⟨fun q A hA => ?_, fun q A hA => ?_⟩
  · dsimp only [jDeployedShieldProtocolSUV, jDeployedShieldProtocolSV, jDeployedShieldProtocolS] at A hA
    let k : (Option (ClsStmt Hdr) × (classifyModelP R).Input × EpxSalt 6 × (classifyModelP R).Input × EpxSalt 6) →
        OC (QB Lq) Dig (ClsStmt Hdr × (shieldS0.Tok → ℕ) × EpxSalt 6 × (shieldS0.Tok → ℕ) × EpxSalt 6) :=
      fun o => OC.ret (o.1.getD cfg.refusedStmt, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2)
    let A' := A.bind k
    have hA' : A'.Bounded q := by
      have hk : ∀ o, (k o).Bounded 0 := fun _ => trivial
      simpa using hA.bind hk
    refine le_trans (MeasureTheory.measure_mono ?_)
      (Cin.bindingSU_target h64 hr 768 (by change 2 * 768 + (256 + 256) ≤ 2048; decide)
        (by change 2048 ≤ 2 ^ 20; decide) (by change 11 ≤ 64; decide) q A' hA')
    intro G hG
    obtain ⟨hne, h1, h2⟩ := hG
    have hrun : A'.run G = ((A.run G).1.getD cfg.refusedStmt, (A.run G).2.1, (A.run G).2.2.1,
        (A.run G).2.2.2.1, (A.run G).2.2.2.2) := by
      rw [OC.run_bind]
      rfl
    dsimp only [jDeployedShieldProtocolSUV, jDeployedShieldProtocolSV, jDeployedShieldProtocolS] at h1 h2
    cases hs : (A.run G).1 with
    | none =>
      rw [hs] at h1
      exact False.elim h1
    | some s =>
      rw [hs] at h1 h2
      show (A'.run G).2.1 ≠ (A'.run G).2.2.2.1 ∧
        OpensSU Cin Lq h64 hr 768 G (A'.run G).1 (A'.run G).2.1 (A'.run G).2.2.1 ∧
        OpensSU Cin Lq h64 hr 768 G (A'.run G).1 (A'.run G).2.2.2.1 (A'.run G).2.2.2.2
      rw [hrun, hs]
      exact ⟨hne, h1, h2⟩
  · refine le_trans (le_of_eq ?_) zero_le
    refine MeasureTheory.measure_mono_null (fun G hG => ?_) MeasureTheory.measure_empty
    exact hG.1 (by cases (A.run G).2.1; cases (A.run G).2.2.1; rfl)

#print axioms jDeployedSUV_binding

end ZK60.Lib.SegmentRun.JRunSoundClosure.AstBindS

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AstBindS
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60 ZK60.Exec ZK60.Sound ZK60.Assembly
open ZK60.Circuit (GF)
open JDeployedSU
open scoped ENNReal

/-- One coefficient and one column, with two admissible values. -/
noncomputable def fixturePlane : PlaneCommit Bool Unit Unit where
  n := 1
  Q := 0
  N := 1
  R := 1
  dR := 1
  hn := by decide
  hNQ := by decide
  form := coefForm (by decide)
  pts := fun _ => 0
  hpts := fun _ _ _ => Subsingleton.elim _ _
  ok := fun _ => True
  plane := fun v _ _ => if v then 1 else 0
  plane_inj := by
    intro v w _ _ h
    have he := congrFun (congrFun h 0) 0
    cases v <;> cases w <;> simp_all
  place := id
  msg := fun v _ _ _ => if v then 1 else 0
  msg_place := fun _ _ _ => rfl
  pad := fun _ _ i => Fin.elim0 i
  salt := fun _ _ => default
  path := fun _ _ => []
  root := fun _ => default
  tag := ⟨none, none, none⟩
  depth := 0

def fixtureBad (H : QB 64 → Dig) : Prop :=
  (false : Bool) ≠ true ∧
    OpensSU fixturePlane 64 (by decide) (by change 32 + 8 * 1 ≤ 64; decide) 0 H () false () ∧
    OpensSU fixturePlane 64 (by decide) (by change 32 + 8 * 1 ≤ 64; decide) 0 H () true ()

theorem fixture_member : fixtureBad (fun _ => default) := by
  refine ⟨Bool.false_ne_true, ?_, ?_⟩ <;>
    refine ⟨trivial, Finset.univ,
      by change 1 ≤ (Finset.univ : Finset (Fin 1)).card + 0; decide, fun j _ => ?_⟩ <;>
    exact ⟨rfl, rfl⟩

theorem fixture_positive : 0 < prH fixtureBad := by
  classical
  unfold prH
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have hcard : 0 < Fintype.card {H : QB 64 → Dig // fixtureBad H} :=
    Fintype.card_pos_iff.mpr ⟨⟨fun _ => default, fixture_member⟩⟩
  exact ENNReal.div_pos (by exact_mod_cast Nat.ne_of_gt hcard) (ENNReal.natCast_ne_top _)

theorem fixture_bound : prH fixtureBad ≤ εsTarget 0 :=
  fixturePlane.bindingSU_target (by decide) (by change 32 + 8 * 1 ≤ 64; decide) 0
    (by change 2 * 0 + (1 + 0) ≤ 1; decide)
    (by change 1 ≤ 2 ^ 20; decide) (by change 0 ≤ 64; decide) 0
    (.ret ((), false, (), true, ())) (by trivial)

theorem fixture_target_lt_one : εsTarget 0 < 1 := by
  rw [εsTarget_eq]
  norm_num

/-- The concrete bad event has positive probability within the proved strict bound.
Increasing the fixture's radius by one violates the code-distance premise. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises e := 2 * e + (fixturePlane.n + fixturePlane.Q) ≤ fixturePlane.N
  honestAccepts e := fixtureBad (fun _ => default) ∧ 0 < prH fixtureBad ∧
    prH fixtureBad ≤ εsTarget 0 ∧ εsTarget 0 < 1 ∧
    ¬ (2 * (e + 1) + (fixturePlane.n + fixturePlane.Q) ≤ fixturePlane.N)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), by change 2 * 0 + (1 + 0) ≤ 1; decide,
    fixture_member, fixture_positive, fixture_bound, fixture_target_lt_one,
    by change ¬ (2 * (0 + 1) + (1 + 0) ≤ 1); decide⟩

#print axioms nonVacuity
end ZK60.Lib.SegmentRun.JRunSoundClosure.AstBindS
