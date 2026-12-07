/-
Tower completeness at any Merkle leaf rule, part 9: `TowerWire` with the leaf generic.

The rung shapes the wire round trip needs, read off the leaf-generic verifiers' acceptance
(`laterOk_of_replayR`, `laterOk_of_firstJointR`, `baseOk_of_verifyBaseR`).

Each statement and proof here is its `TowerWire` original's, with the leaf spine replaced by the privacy lane's
leaf-generic twins (`LeafRuleExec`, `LeafRuleProver`: `authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, ...) and
the earlier tower lemmas by their twins (suffix `R`); declarations that do not mention the leaf are reused from
`TowerWire` unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerWire
import ZK60Formal.Lib.SegmentRun.JHonest.TowerSpecR
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleProver

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerWireR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerWire hiding nonVacuitySpec nonVacuity

open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.TowerSpecR
open ZK60.Lib.SegmentRun.JHonest.ProverTower (encodeSuffix encodeJointTower)
open private encBody encFold encLater encBase from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 4. The shapes from the rungs' acceptance -/

theorem colOk_of_authR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (q : ℕ) (c : Col)
    (h : authenticateR lr H tags s root q c = true) : q < 2 ^ s.codeLog ∧ WColOk s.cols c := by
  unfold authenticateR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- **An accepted later rung is read back.** -/
theorem laterOk_of_replayR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig)
    (b : Batch)
    (p : LaterP) (b' : Batch) (h : replayR lr H tags nttLog T root b p = some b') :
    LaterOk T.src.cols T.src.rowVars p := by
  obtain ⟨h1, -, h3, eps, t1, -, -, point, ptarget, t2, coeff, hfr, pos, t3, hidx, hpl, gens, hlc, -⟩ :=
    (replay_eq_some_iffR (lr := lr) H tags nttLog T root b p b').mp h
  have hposl := challengeIndices_length H _ _ _ _ _ hidx
  have hall : ∀ x ∈ List.zip pos p.cols, x.1 = x.2.pos ∧ authenticateR lr H tags T.src root x.1 x.2.col = true := by
    intro x hx
    obtain ⟨y, hy⟩ := (mapM_option_isSome _ _).mp ⟨gens, hlc⟩ x hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const] at hy
    exact ⟨hy.1, hy.2.1⟩
  refine ⟨h1, h3, foldRounds_canon H _ _ _ _ _ _ hfr, by rw [← hpl, hposl]; rfl, fun o ho => ?_⟩
  obtain ⟨q, hq⟩ := exists_mem_zip_right pos p.cols hpl o ho
  obtain ⟨hqo, ha⟩ := hall _ hq
  dsimp only at hqo ha
  rw [hqo] at ha
  exact colOk_of_authR (lr := lr) H tags T.src root o.pos o.col ha

/-- **An accepted J first rung is read back.** -/
theorem laterOk_of_firstJointR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg)
    (sites : List SiteJ) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) (b2 : Batch)
    (h : firstJointR lr H tags C sites child ws root fr = some b2) :
    LaterOk C.geo.src.cols C.geo.src.rowVars fr := by
  obtain ⟨-, tgt, ts, -, h1, h3, eps, t1, -, point, ptarget, t2, c', hfr, pos, t3, hidx, hpl, gens, hsc, -⟩ :=
    (firstJoint_eq_some_iffR (lr := lr) H tags C sites child ws root fr b2).mp h
  have hposl := challengeIndices_length H _ _ _ _ _ hidx
  have hall : ∀ x ∈ List.zip pos fr.cols, x.1 = x.2.pos ∧ authenticateR lr H tags C.geo.src root x.1 x.2.col = true := by
    intro x hx
    obtain ⟨y, hy⟩ := (mapM_option_isSome _ _).mp ⟨gens, hsc⟩ x hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const] at hy
    exact ⟨hy.1, hy.2.1⟩
  refine ⟨h1, h3, foldRounds_canon H _ _ _ _ _ _ hfr, by rw [← hpl, hposl]; rfl, fun o ho => ?_⟩
  obtain ⟨q, hq⟩ := exists_mem_zip_right pos fr.cols hpl o ho
  obtain ⟨hqo, ha⟩ := hall _ hq
  dsimp only at hqo ha
  rw [hqo] at ha
  exact colOk_of_authR (lr := lr) H tags C.geo.src root o.pos o.col ha

/-- **An accepted BASE rung is read back.** -/
theorem baseOk_of_verifyBaseR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch)
    (p : BaseP)
    (t : Tr) (h : verifyBaseR lr H tags s root b p = some t) (hrole : s.role = .w4) :
    BaseOk s.cols s.width s.pads p := by
  obtain ⟨-, h1, lam, t1, pos, -, ⟨h2, h3⟩, h4, hidx, hpl, -, hall⟩ :=
    (verifyBase_eq_some_iffR (lr := lr) H tags s root b p t).mp h
  have hposl := challengeIndices_length H _ _ _ _ _ hidx
  have hlanes : (s.withRole .baseMask).cols = s.cols := by
    simp [Shp.cols, Shp.withRole, Shp.lanes, hrole]
  refine ⟨h1, h2, h3, List.all_eq_true.mp h4, by rw [← hpl, hposl]; rfl, fun c hc => ?_⟩
  obtain ⟨q, hq⟩ := exists_mem_zip_right pos p.cols hpl c hc
  obtain ⟨⟨hqc, had, ham⟩, -⟩ := hall _ hq
  dsimp only at hqc had ham
  rw [hqc] at had ham
  obtain ⟨hp, hd⟩ := colOk_of_authR (lr := lr) H tags s root c.pos c.data had
  obtain ⟨-, hm⟩ := colOk_of_authR (lr := lr) H tags (s.withRole .baseMask) p.maskRoot c.pos c.mask ham
  rw [hlanes] at hm
  exact ⟨hp, hd, hm⟩

/-! ## Non-vacuity: this module adds no new premise; its premises are those of `TowerWire`,
whose witness is re-exported -/

def nonVacuitySpec : NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JHonest.TowerWire.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JHonest.TowerWire.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.TowerWireR
