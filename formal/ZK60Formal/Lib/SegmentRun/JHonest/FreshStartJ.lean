/-
J8 completeness, the squeeze-freshness premise, part 7 (item 2 of the session-41 plan, pieces (b), (c), (f)): **the
counter discipline of the tag-free state model** around the two stage models.

* the joint source commitment (`QLCommit.jointCommitOC` at the D109 leaf rule): `logBelow_treeOC`,
  `logBelow_commitRowsWithOC`, **`logBelow_jointCommitOC`** (below every counter under a key other than the tower
  tags' leaf and node keys); **`discX_startOC`**: the start keeps the start transcript;
* **`discX_enterTF`**: the IN-C entry's bind absorbs advance nothing;
* `disc_post` (a pure post-processing of the result), **`disc_emitInTF`**, **`disc_emitBlkTF`**, `disc_stepTF`,
  **`disc_stateFromTF`**: the state walk is disciplined whenever each stage model is, from the stage's start
  transcript to its ending transcript;
* **`disc_stateAtJTF`**, **`disc_stateAtS`** (at S's objects, `TagFreeStateSJ.stateAtS`): the tag-free state at every
  cursor, from counter `0` (the start transcript,
  `FreshTreeJ.clsStartOC_counter`), when the IN-C and block stage models are disciplined (`hin`, `hblk`: item 2 (d),
  (e)), the start message is not 47 bytes, and the plane, stage and tower tags' leaf and node keys differ from `k`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the walk at a list without the cursor names no state; failure control:
at the first cursor it names its input state at its own counter, so a log below a SMALLER counter would not follow.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshStepJ
import ZK60Formal.Lib.SegmentRun.JHonest.TagFreeStateSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshStartJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner)
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshTreeJ
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.TagFreeStepJ
open ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ (stateAtJTF stepJTF emitInJTF emitBlkJTF)
open ZK60.B6b.TowerExec (Role Shp)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind obind)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC commitRowsWithOC commitRowsOC commitSourceOC commitJointSourceOC
  jointCommitOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTrace (startOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incStageOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (blockStageOC)
open ZK60.ProtocolClassify (shdP_U shdP_hbij)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The joint source commitment and the start -/

section Commit

variable {L : ℕ} (G : QB L → Dig) {k : Option Dig} {n : ℕ}

/-- **A tower tree at the D109 leaf rule** is below every counter under a key other than its tag's leaf and node keys. -/
theorem logBelow_treeOC (tag : MTag) (hl : tag.leaf ≠ k) (hn : tag.node ≠ k) (s : Shp) (enc : List (Array Fp))
    (salts : ℕ → Dig) : LogBelow k n G (treeOC (lrV2OC (L := L)) tag s enc salts) := by
  unfold treeOC
  refine logBelow_bind (logBelow_ocMap _ _ fun i _ => ?_) (logBelow_treeLevelsOC G _ _ (fun _ _ => hn) _ _)
  exact logBelow_liftHashOC_key G k n _ hl

theorem logBelow_commitRowsWithOC (tags : Role → MTag) (s : Shp) (hl : (tags s.role).leaf ≠ k)
    (hn : (tags s.role).node ≠ k) (uWords : ℕ) (source : ProverCommit.SourceRows) (salts : ℕ → Dig) :
    LogBelow k n G (commitRowsWithOC (lrV2OC (L := L)) tags s uWords source salts) := by
  unfold commitRowsWithOC
  split_ifs
  · exact logBelow_bind (logBelow_treeOC G _ hl hn _ _ _) (logBelow_ret _)
  · exact logBelow_ret _
  · exact logBelow_ret _

/-- **The joint source commitment** is below every counter under a key other than the tower tags' keys. -/
theorem logBelow_jointCommitOC (tags : Role → MTag) (hl : ∀ r, (tags r).leaf ≠ k) (hn : ∀ r, (tags r).node ≠ k)
    (key : Dig) (nttLog : ℕ) (coin : TowerBackend.JointSample) (filled : List Fp) :
    LogBelow k n G (jointCommitOC (lrV2OC (L := L)) tags key nttLog coin filled) := by
  unfold jointCommitOC commitJointSourceOC commitSourceOC commitRowsOC
  exact logBelow_bind (logBelow_commitRowsWithOC G tags _ (hl _) (hn _) _ _ _) (logBelow_ret _)

/-- The run state's counter. -/
def tcS {σ : Type} (st : State σ) : ℕ := st.transcript.counter.toNat

/-- **The start keeps the start transcript.** -/
theorem discX_startOC (C : NativeConfig) (hl : ∀ r, (C.towerTags r).leaf ≠ k) (hn : ∀ r, (C.towerTags r).node ≠ k)
    (s : NativeSample) (binding : Dig) (t : Tr) (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) :
    DiscX k G t.counter.toNat 0 (oC (tcS (σ := Owner Committed))) (startOC (lrV2OC (L := L)) C s binding t p filler) := by
  unfold startOC
  refine discX_bind_free (fun m => logBelow_jointCommitOC G _ hl hn _ _ _ _) (discX_ret _ fun m hm => ?_)
  revert hm
  cases (jointCommitOC (lrV2OC (L := L)) C.towerTags C.jointKey C.nttLog s.joint (p.filled filler)).run G with
  | none => intro hm; cases hm
  | some src => intro hm; exact (Option.some.inj hm).symm

end Commit

/-! ## 2. The entry, the emitters and the state walk -/

section Walk

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)

theorem disc_n_eq {α : Type} {n n' e : ℕ} {ctr : α → Option ℕ} {A : OC (QB L) Dig α} (h : n = n')
    (hA : Disc k G n e ctr A) : Disc k G n' e ctr A := h ▸ hA

/-- **A pure post-processing** keeps the discipline when the new counter is the old one. -/
theorem disc_post {α β : Type} {n e : ℕ} {cA : α → Option ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} (post : α → β)
    (h : Disc k G n e cA A) (hc : ∀ m, cB (post (A.run G)) = some m → cA (A.run G) = some m) :
    Disc k G n e cB (A.bind fun x => .ret (post x)) := by
  intro m hm hw
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  have hq : (OC.queries G (OC.ret (post (A.run G)) : OC (QB L) Dig β)).length = 0 := rfl
  rw [hq] at hw ⊢
  obtain ⟨h1, h2, h3⟩ := h m (hc m hm) (by omega)
  exact ⟨h1, by omega, logBelow_bind h3 (logBelow_ret _)⟩

include h47

/-- **The IN-C entry advances nothing** (two absorbs). -/
theorem discX_enterTF {Source : Type} (stmtD : Dig → Dig) (s : State (Owner Source)) :
    DiscX k G (tcS s) 0 (eC (tcS (σ := Owner Source))) (enterTF (L := L) stmtD s) := by
  unfold enterTF
  split
  · refine discX_d_eq (show opSq (jBindOps (stmtD s.binding) s.owner.sourceSeal.root) + 0 = 0 from rfl)
      (discX_bindT (discX_jOpsOC G k h47 _ _) ?_)
    exact discX_ret _ fun m hm => (Option.some.inj hm).symm
  · exact discX_ret _ fun m hm => by cases hm

/-- **The tag-free IN-C emitter is disciplined** when its stage model is, from the stage's start transcript to its
ending transcript. -/
theorem disc_emitInTF {Source : Type} (stmtD : Dig → Dig)
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (hp : ∀ st, Disc k G (tcS st) 0 (eC fun r : StageSeg × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (proveOC st))
    (before : State (Owner Source)) :
    Disc k G (tcS before) 0 (eC (tcS (σ := Owner Source))) (emitInTF stmtD proveOC before) := by
  unfold emitInTF
  refine disc_post G k _ (disc_mono_e (Nat.zero_le _) (disc_ebind (discX_enterTF G k h47 stmtD before).disc
    fun st _ => disc_ebind (hp st) fun r _ =>
      disc_ret (ctr := eC (tcS (σ := Owner Source))) _ fun m hm => (Option.some.inj hm).symm)) fun m hm => ?_
  revert hm
  cases (ebind (enterTF (L := L) stmtD before) fun st => ebind (proveOC st) fun r =>
      (OC.ret (.ok (stateAfter st Cursor.inC.next r.2.1 r.2.2.1 r.2.2.2)) :
        OC (QB L) Dig (Except String (State (Owner Source))))).run G with
  | error x => intro hm; cases hm
  | ok st => intro hm; exact hm

/-- **The tag-free block emitter is disciplined** when its stage model is. -/
theorem disc_emitBlkTF {Source : Type} (bdig : ℕ → Dig)
    (proveOC : Fin blocks → WireRun.RunState Source →
      OC (QB L) Dig (Except String (ZK60.J.Blk.JFrame × LivePairs × Census × Tr)))
    (hp : ∀ j st, Disc k G (tcS st) 0 (eC fun r : ZK60.J.Blk.JFrame × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (proveOC j st))
    (j : Fin blocks) (before : WireRun.RunState Source) :
    Disc k G (tcS before) 0 (eC (tcS (σ := Owner Source))) (emitBlkTF bdig proveOC j before) := by
  unfold emitBlkTF
  split
  · exact disc_ret _ fun m hm => by cases hm
  · refine disc_mono_e (Nat.zero_le _) (disc_bindT (e2 := 0) (discX_jOpsOC G k h47 _ _).disc ?_)
    refine disc_post G k _ (hp j _) fun m hm => ?_
    revert hm
    cases (proveOC j { before with transcript := (jOpsOC (L := L) before.transcript
        (jStageOps j.val (bdig j.val))).run G }).run G with
    | error x => intro hm; cases hm
    | ok r => intro hm; exact hm

/-- The tag-free step is disciplined at every cursor when both emitters are. -/
theorem disc_stepTF {St : Type} (tc : St → ℕ) (emitIn : St → OC (QB L) Dig (Except Unit St))
    (emitBlk : Fin blocks → St → OC (QB L) Dig (Except Unit St))
    (hin : ∀ st, Disc k G (tc st) 0 (eC tc) (emitIn st)) (hblk : ∀ j st, Disc k G (tc st) 0 (eC tc) (emitBlk j st)) :
    ∀ c st, Disc k G (tc st) 0 (eC tc) (stepTF emitIn emitBlk c st)
  | .inC, st => hin st
  | .block j, st => hblk j st
  | .outC, _ => disc_ret _ fun m hm => by cases hm
  | .done, _ => disc_ret _ fun m hm => by cases hm

omit h47 in
/-- **The state walk is disciplined** when every step is. -/
theorem disc_stateFromTF {St : Type} (tc : St → ℕ) (step : Cursor → St → OC (QB L) Dig (Except Unit St)) (c : Cursor)
    (hstep : ∀ c' st, Disc k G (tc st) 0 (eC tc) (step c' st)) :
    ∀ (cs : List Cursor) (st : St), Disc k G (tc st) 0 (oC tc) (stateFromTF step cs st c)
  | [], _ => disc_ret _ fun m hm => by cases hm
  | c' :: cs, st => by
    unfold stateFromTF
    split
    · exact disc_ret _ fun m hm => (Option.some.inj hm).symm
    · refine disc_mono_e (Nat.zero_le _) (disc_bind (e2 := 0) (hstep c' st) fun m' hm' => ?_)
      revert hm'
      cases hr : (step c' st).run G with
      | error x => intro hm'; cases hm'
      | ok st' => intro _; exact ⟨tc st', rfl, disc_stateFromTF tc step c hstep cs st'⟩

end Walk

/-! ## 3. The state at a cursor -/

section State

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
include h47

/-- **The tag-free state model is disciplined from the start transcript** when the two stage models are. -/
theorem disc_stateAtJTF (C : NativeConfig) (hl : ∀ r, (C.towerTags r).leaf ≠ k) (hn : ∀ r, (C.towerTags r).node ≠ k)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig)) (s : NativeSample) (t0 : Tr) (c : Cursor)
    (hin : ∀ st, Disc k G (tcS st) 0 (eC fun r : StageSeg × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (incStageOC (lrV2OC (L := L)) shdP_U shdP_hbij C s lvTok 2 256 3 256 st))
    (hblk : ∀ j st, Disc k G (tcS st) 0
      (eC fun r : ZK60.J.Blk.JFrame × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (blockStageOC (lrV2OC (L := L)) shdP_U shdP_hbij C bad s j st)) :
    Disc k G t0.counter.toNat 0 (oC (tcS (σ := Owner Committed))) (stateAtJTF lrV2OC C bad lvTok s t0 c) := by
  unfold stateAtJTF
  refine disc_mono_e (Nat.zero_le _) (disc_obind (e2 := 0) (discX_startOC G C hl hn s _ t0 _ _).disc fun st0 _ => ?_)
  refine disc_stateFromTF G k tcS _ c (disc_stepTF G k h47 tcS _ _ (fun st => ?_) fun j st => ?_) orderedCursors st0
  · exact disc_emitInTF G k h47 _ _ hin st
  · exact disc_emitBlkTF G k h47 _ _ hblk j st

end State

/-! ## 4. The state at S's objects -/

section S

open ZK60.Circuit ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1 ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (stateAtS)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **The tag-free state of the v2 run at S's objects is disciplined from counter `0`**, at every oracle, coins and
cursor, when the start message is not 47 bytes, the plane, stage and tower tags' leaf and node keys differ from `k`, and
the IN-C and block stage models are disciplined at S's configuration (for every statement root and sample). -/
theorem disc_stateAtS (G : QB Lq → Dig) (k : Option Dig) (hd : (startMsg cfg.domain).length ≠ 47)
    (hpl : (shdP_cin Hdr cfg.P₀.stageTag).tag.leaf ≠ k) (hpn : (shdP_cin Hdr cfg.P₀.stageTag).tag.node ≠ k)
    (htl : ∀ x : Dig, (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.leaf ≠ k)
    (htn : ∀ x : Dig, (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.node ≠ k)
    (hwl : ∀ (x : Dig) r, ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).towerTags r).leaf ≠ k)
    (hwn : ∀ (x : Dig) r, ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).towerTags r).node ≠ k)
    (hin : ∀ (x : Dig) (s : NativeSample) (lvTok : List (Array Dig)) st, Disc k G (tcS st) 0
      (eC fun r : StageSeg × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (incStageOC (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
        s lvTok 2 256 3 256 st))
    (hblk : ∀ (x : Dig) (s : NativeSample) j st, Disc k G (tcS st) 0
      (eC fun r : ZK60.J.Blk.JFrame × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (blockStageOC (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
        (shieldBad (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) s j st))
    (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) :
    Disc k G 0 0 (oC (tcS (σ := Owner Committed)))
      (stateAtS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c) := by
  have h47 : 47 ≤ Lq := le_trans (by norm_num) hL20
  unfold stateAtS
  refine disc_bind_free (fun m => logBelow_planeTreeOC _ Lq _ _ G hpl hpn _ _) ?_
  refine disc_bind_free (fun m => logBelow_clsStartOC k m G _ _ _ _ hd) ?_
  refine disc_bind_free (fun m => logBelow_tableTreeOC G _ (htl _) (htn _) _ _) ?_
  refine disc_n_eq G k ?_ (disc_stateAtJTF G k h47 _ (hwl _) (hwn _) _ _ _ _ c (hin _ _ _) (hblk _ _))
  exact clsStartOC_counter _ _ _ _ G

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a natural-number state with its own counter; premise: the state is `5`; conclusion: the walk
over the empty list is disciplined from `5`, and at the first cursor it names counter `5` (failure control: so it is
NOT below `5`'s predecessor: the counter is the state's own). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 5
  honestAccepts n :=
    Disc (L := 64) none (fun _ => zeroDig) n 0 (oC id)
      (stateFromTF (St := ℕ) (fun _ _ => .ret (.error ())) [] n .inC) ∧
    (stateFromTF (L := 64) (St := ℕ) (fun _ _ => .ret (.error ())) [.inC] n .inC).run (fun _ => zeroDig) = some n ∧
    oC id (some n) ≠ some (n - 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(5 : ℕ), rfl, ?_⟩
  dsimp only [nonVacuitySpec]
  refine ⟨disc_ret (none : Option ℕ) (fun m hm => by cases hm), ?_, by decide⟩
  show (stateFromTF (L := 64) (St := ℕ) _ (.inC :: []) 5 .inC).run _ = _
  rw [stateFromTF]
  simp only [↓reduceIte]
  rfl

end ZK60.Lib.SegmentRun.JHonest.FreshStartJ
