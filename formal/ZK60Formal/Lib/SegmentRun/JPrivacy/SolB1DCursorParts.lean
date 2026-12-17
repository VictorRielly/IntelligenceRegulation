/-
Endpoint prefix cursor invariance and reference claim parts. These facts use
the original fixed-answer prefixes and their existing shape theorem.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DEndpointGeom

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DCursorParts

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.Exec.Link
open ZK60.Circuit (GF)
open ZK60.HonestShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.J.Run (jIncSel jOutcSel)
open ZK60.HonestClassify (slotN slotD)
open ZK60.ProtocolClassify (StgSame shdP_U shdP_hbij shdP_K)
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (ShieldInstance NativeConfig NativeSample)
open ProverTower (Committed)
open OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes hiding nonVacuitySpec nonVacuity trChallengeFp2VecKeyed_res
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks (claimParts)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg)
open private ownedSlotsFixedProg_res_shape_elog commitTableFixedProg_ptLen jBindOpsFixedProg_ptLen jBindOpsFixedProg_res from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

attribute [local irreducible] jIncBindProg jIncAMHeadProg jIncSlotsProg jOutcHeadProg jOutcSlotsProg

/-- All four endpoint claim lists retain exactly the same parts. -/
structure ClaimPartsEq (cl₁ cl₂ : Claims4) : Prop where
  a : claimParts cl₁.a = claimParts cl₂.a
  h : claimParts cl₁.h = claimParts cl₂.h
  inp : claimParts cl₁.inp = claimParts cl₂.inp
  out : claimParts cl₁.out = claimParts cl₂.out

theorem claimParts_of_cursor {a b : SlotCursor} (h : CursorShapeEq a b) :
    ClaimPartsEq a.acc.claims b.acc.claims :=
  ⟨zclaimShapeEq_map_parts h.acc.claims.a, zclaimShapeEq_map_parts h.acc.claims.h,
    zclaimShapeEq_map_parts h.acc.claims.inp, zclaimShapeEq_map_parts h.acc.claims.out⟩

private theorem input_slots_res {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (tidH : JTreeId) (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (H : QB Lq → Dig) (v : ℕ → Dig) (bSl : ℕ) :
    ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample)
    (bf : WireRun.RunState Committed) (act : Bool) (ar mr : Dig) (ch' : List Fp2) (tCh : Tr),
    (jIncSlotsProg Lq hL20 cs tidH C s bf act ar mr ch' tCh).res H v bSl =
      let treeH := (commitTableFixedProg Lq hL20 cs tidH (s.input.h ch')).res H v bSl
      let tH := (trAbsOpsFixedProg Lq hL20 .stage tCh (rootAbsPairs labH treeH.getRoot C.input.lay.hRows C.input.lay.logN)
        (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)
      let rOw := (ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch'))
        (incElog C.input.pub C.input.geo.bLogN) jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch')
        bf.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 act 0
        (slotStart ⟨ar, mr, treeH.getRoot, ch', tH⟩ bf.owner.pairs bf.joint.census)).res H v (bSl + treePtLen tidH + 3)
      (treeH, ⟨ar, mr, treeH.getRoot, ch', tH⟩, rOw.1, rOw.2) := by
  intro cs s bf act ar mr ch' tCh
  unfold jIncSlotsProg
  rw [PProg.res_andThen H v _ _ (treePtLen tidH) bSl (commitTableFixedProg_ptLen Lq hL20 cs tidH _)]
  rw [PProg.res_andThen H v _ _ 3 (bSl + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _)]
  have h167 : slotsFixedLen (C.input.bp (incCtx C.input.pub ch')) 0 4 = 167 := by
    rw [slotsFixedLen_of_stgSame (hStg _)]; exact slotsFixedLen_jIncP0
  rw [PProg.res_andThen H v _ _ 167 (bSl + treePtLen tidH + 3)
    (h167 ▸ ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 4 act 0 _)]
  rfl

private theorem output_slots_res {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (tidH : JTreeId) 
    (H : QB Lq → Dig) (v : ℕ → Dig) (bSl : ℕ) :
    ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
    (_hStg : StgSame C.output.bp cCfg.output.bp) (s : NativeSample)
    (bf : WireRun.RunState Committed) (act : Bool) (ar mr : Dig) (ch' : List Fp2) (tCh : Tr),
    (jOutcSlotsProg Lq hL20 cs tidH C s bf act ar mr ch' tCh).res H v bSl =
      let treeH := (commitTableFixedProg Lq hL20 cs tidH (s.output.h ch')).res H v bSl
      let tH := (trAbsOpsFixedProg Lq hL20 .stage tCh (rootAbsPairs labH treeH.getRoot C.output.bp.hRows C.output.bp.logCols)
        (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)
      let rOw := (ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
        ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) bf.owner.sourceSeal.prepared .outC
        (OutcV.bga ch').1 (OutcV.bga ch').2.1 (OutcV.bga ch').2.2 8 act 0
        (slotStart ⟨ar, mr, treeH.getRoot, ch', tH⟩ bf.owner.pairs bf.joint.census)).res H v (bSl + treePtLen tidH + 3)
      (treeH, ⟨ar, mr, treeH.getRoot, ch', tH⟩, rOw.1, rOw.2) := by
  intro cs C hStg s bf act ar mr ch' tCh
  unfold jOutcSlotsProg
  rw [PProg.res_andThen H v _ _ (treePtLen tidH) bSl (commitTableFixedProg_ptLen Lq hL20 cs tidH _)]
  rw [PProg.res_andThen H v _ _ 3 (bSl + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _)]
  have h290 : slotsFixedLen C.output.bp 0 8 = 290 := by rw [slotsFixedLen_of_stgSame hStg]; exact slotsFixedLen_cOutcP
  rw [PProg.res_andThen H v _ _ 290 (bSl + treePtLen tidH + 3)
    (h290 ▸ ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 8 act 0 _)]
  rfl

/-- At two actual input prefixes, private tables and roots may differ;
the head draws and complete endpoint cursor shape agree. -/
theorem input_prefix_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (s₁ s₂ : NativeSample) (active : Bool)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) (c₁ c₂ : InStageCuts)
    (hp₁ : InPrefixOk hL20 cs₁ C s₁ active before₁ H v base c₁)
    (hp₂ : InPrefixOk hL20 cs₂ C s₂ active before₂ H v base c₂) :
    c₁.am.2.2.1 = c₂.am.2.2.1 ∧
    CursorShapeEq (cursorOf before₁ c₁.slots.2.1 c₁.slots.2.2.1 c₁.slots.2.2.2)
      (cursorOf before₂ c₂.slots.2.1 c₂.slots.2.2.1 c₂.slots.2.2.2) ∧
    c₁.slots.2.2.1.isSome = c₂.slots.2.2.1.isSome := by
  rcases c₁ with ⟨rBind₁, rAM₁, rSl₁⟩
  rcases c₂ with ⟨rBind₂, rAM₂, rSl₂⟩
  rcases hp₁ with ⟨hrBind₁, hrAM₁, hrSl₁⟩
  rcases hp₂ with ⟨hrBind₂, hrAM₂, hrSl₂⟩
  dsimp only at hrBind₁ hrAM₁ hrSl₁ hrBind₂ hrAM₂ hrSl₂ ⊢
  let tidA : JTreeId := .inl .inA
  let tidM : JTreeId := .inl (.segM ⟨0, by decide⟩)
  let tidH : JTreeId := .inl .inH
  have hBindCtr : rBind₁.2.counter = rBind₂.2.counter ∧ rBind₁.2.key = JTrTag.stage.key ∧ rBind₂.2.key = JTrTag.stage.key := by
    have hb : ∀ (bf : WireRun.RunState Committed),
        ((jIncBindProg Lq hL20 C bf).res H v base).2.counter = bf.transcript.counter ∧
        ((jIncBindProg Lq hL20 C bf).res H v base).2.key = JTrTag.stage.key := by
      intro bf
      unfold jIncBindProg
      rw [PProg.res_andThen H v _ _ 2 base (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key bf.transcript)]
      rw [PProg.res_andThen H v _ _ 2 (base + 2) (jBindOpsFixedProg_ptLen Lq hL20 bf.transcript _ _)]
      rw [jBindOpsFixedProg_res Lq hL20 bf.transcript _ _ H v (base + 2)]
      exact ⟨rfl, rfl⟩
    have hb1 := hb before₁; rw [← hrBind₁] at hb1
    have hb2 := hb before₂; rw [← hrBind₂] at hb2
    exact ⟨hb1.1.trans (hbefore.ctr.trans hb2.1.symm), hb1.2, hb2.2⟩
  have hAM : rAM₁.2.2.1 = rAM₂.2.2.1 ∧ rAM₁.2.2.2.counter = rAM₂.2.2.2.counter ∧
      rAM₁.2.2.2.key = JTrTag.stage.key ∧ rAM₂.2.2.2.key = JTrTag.stage.key := by
    have ha : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (tb : Tr),
        ((jIncAMHeadProg Lq hL20 cs tidA tidM C s tb).res H v (base + 4)).2.2.1 =
          (List.range 15).map (fun j => challengeFp2Of (v (base + 4 + treePtLen tidA + treePtLen tidM + 6 + j))) ∧
        ((jIncAMHeadProg Lq hL20 cs tidA tidM C s tb).res H v (base + 4)).2.2.2.counter = tb.counter + UInt64.ofNat 15 ∧
        ((jIncAMHeadProg Lq hL20 cs tidA tidM C s tb).res H v (base + 4)).2.2.2.key = JTrTag.stage.key := by
      intro cs s tb
      unfold jIncAMHeadProg
      rw [PProg.res_andThen H v _ _ (treePtLen tidA) (base + 4) (commitTableFixedProg_ptLen Lq hL20 cs tidA _)]
      rw [PProg.res_andThen H v _ _ (treePtLen tidM) (base + 4 + treePtLen tidA) (commitTableFixedProg_ptLen Lq hL20 cs tidM _)]
      rw [PProg.res_andThen H v _ _ 6 (base + 4 + treePtLen tidA + treePtLen tidM) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tb _ _)]
      rw [trAbsOpsFixedProg_res Lq hL20 .stage H v tb _ _ (base + 4 + treePtLen tidA + treePtLen tidM)]
      rw [PProg.res_andThen H v _ _ 15 (base + 4 + treePtLen tidA + treePtLen tidM + 6) (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 15 _)]
      rw [trChallengeFp2VecKeyed_res Lq (by omega) JTrTag.stage.key H v 15 _ (base + 4 + treePtLen tidA + treePtLen tidM + 6)]
      have hne : ∀ ar mr, incHeadPairs C.input ar mr ≠ [] := fun _ _ => by simp [incHeadPairs]
      have h15 : (15 : ℕ) ≠ 0 := by decide
      simp only [PProg.res, hne, h15, ↓reduceIte, and_self]
    have h1 := ha cs₁ s₁ rBind₁.2; rw [← hrAM₁] at h1
    have h2 := ha cs₂ s₂ rBind₂.2; rw [← hrAM₂] at h2
    exact ⟨h1.1.trans h2.1.symm, by rw [h1.2.1, h2.2.1, hBindCtr.1], h1.2.2, h2.2.2⟩
  have hActEq :
      (active && decide (before₁.cursor = .inC ∧ before₁.root = none ∧ before₁.transcript.key.isSome = true) &&
        !incAlphaBad (incCtx C.input.pub rAM₁.2.2.1)) =
      (active && decide (before₂.cursor = .inC ∧ before₂.root = none ∧ before₂.transcript.key.isSome = true) &&
        !incAlphaBad (incCtx C.input.pub rAM₂.2.2.1)) := by
    have hroot : (before₁.root = none) ↔ (before₂.root = none) := by
      have hs := hbefore.rootIsSome
      cases hr1 : before₁.root <;> cases hr2 : before₂.root <;> rw [hr1, hr2] at hs <;> simp at hs ⊢
    rw [hbefore.cursor, hbefore.key, hAM.1]
    simp only [hroot]
  set ch := rAM₁.2.2.1
  set bSl := base + 4 + inputAMLen
  set slAct := active && decide (before₁.cursor = .inC ∧ before₁.root = none ∧ before₁.transcript.key.isSome = true) &&
    !incAlphaBad (incCtx C.input.pub ch)
  have hrSl₂' := hrSl₂
  rw [← hActEq, ← hAM.1] at hrSl₂'
  have hSl : rSl₁.2.2.2.counter = rSl₂.2.2.2.counter ∧ rSl₁.2.2.2.key = rSl₂.2.2.2.key ∧
      match rSl₁.2.2.1, rSl₂.2.2.1 with
      | none, none => True
      | some (sps₁, cur₁'), some (sps₂, cur₂') =>
          sps₁.length = 4 ∧ sps₂.length = 4 ∧
          (∀ j (hj : j < sps₁.length), SlotProofShape (slotShape (C.input.bp (incCtx C.input.pub ch)) (0 + j),
            slotTerms (C.input.bp (incCtx C.input.pub ch)) (0 + j)) sps₁[j]) ∧
          (∀ j (hj : j < sps₂.length), SlotProofShape (slotShape (C.input.bp (incCtx C.input.pub ch)) (0 + j),
            slotTerms (C.input.bp (incCtx C.input.pub ch)) (0 + j)) sps₂[j]) ∧
          CursorShapeEq cur₁' cur₂'
      | _, _ => False := by
    have hinv₁ := algorithmsR_slot_invariants C s₁
    have hinv₂ := algorithmsR_slot_invariants C s₂
    have heval := input_slots_res (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) hL20 (.inl .inH) C hStg H v bSl
    have he1 := heval cs₁ s₁ before₁ slAct rAM₁.1.getRoot rAM₁.2.1.getRoot ch rAM₁.2.2.2
    have he2 := heval cs₂ s₂ before₂ slAct rAM₂.1.getRoot rAM₂.2.1.getRoot ch rAM₂.2.2.2
    rw [hrSl₁, hrSl₂', he1, he2]
    dsimp only
    have htHctr :
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.input.h ch)).res H v bSl).getRoot C.input.lay.hRows C.input.lay.logN)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).counter =
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.input.h ch)).res H v bSl).getRoot C.input.lay.hRows C.input.lay.logN)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).counter ∧
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.input.h ch)).res H v bSl).getRoot C.input.lay.hRows C.input.lay.logN)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).key = JTrTag.stage.key ∧
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.input.h ch)).res H v bSl).getRoot C.input.lay.hRows C.input.lay.logN)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).key = JTrTag.stage.key := by
      rw [trAbsOpsFixedProg_res, trAbsOpsFixedProg_res]
      have hne : ∀ (r : Dig) (a b : ℕ), rootAbsPairs labH r a b ≠ [] := fun _ _ _ => by simp [rootAbsPairs]
      simp only [hne, ↓reduceIte, hAM.2.1, and_self]
    have hcur0 : CursorShapeEq
        (slotStart ⟨rAM₁.1.getRoot, rAM₁.2.1.getRoot, ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.input.h ch)).res H v bSl).getRoot, ch,
          (trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 _ _).res H v (bSl + treePtLen tidH)⟩ before₁.owner.pairs before₁.joint.census)
        (slotStart ⟨rAM₂.1.getRoot, rAM₂.2.1.getRoot, ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.input.h ch)).res H v bSl).getRoot, ch,
          (trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 _ _).res H v (bSl + treePtLen tidH)⟩ before₂.owner.pairs before₂.joint.census) :=
      ⟨rfl, accShapeEq_empty, htHctr.1, htHctr.2.1.trans htHctr.2.2.symm, hbefore.pairs, hbefore.census⟩
    have hdef : ∀ s hist dr,
        match (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN s)).define s hist dr,
              (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN s)).define s hist dr with
        | .error _, .error _ => True | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂ | _, _ => False := by
      intro s hist dr
      cases (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN s)).define s hist dr with
      | error _ => trivial
      | ok df => exact slotDefShapeEq_refl df
    exact ownedSlotsFixedProg_res_shape hL20
      (C.input.bp (incCtx C.input.pub ch)) (C.input.bp (incCtx C.input.pub ch))
      (blockParamsShapeEq_refl _) (incElog C.input.pub C.input.geo.bLogN) jIncSel
      ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₁ ch) ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₂ ch)
      before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero
      hdef (hinv₁.1 ch) (hinv₂.1 ch) (hinv₁.2.1 ch) (hinv₂.2.1 ch) (hinv₁.2.2.1 ch) (hinv₂.2.2.1 ch)
      H v 4 0 (bSl + treePtLen tidH + 3) slAct hcur0
  set bOpen := bSl + jIncSlotsLen tidH
  have hc : CursorShapeEq (cursorOf before₁ rSl₁.2.1 rSl₁.2.2.1 rSl₁.2.2.2)
      (cursorOf before₂ rSl₂.2.1 rSl₂.2.2.1 rSl₂.2.2.2) ∧
      rSl₁.2.2.1.isSome = rSl₂.2.2.1.isSome := by
    have h := hSl.2.2
    unfold cursorOf
    cases h1 : rSl₁.2.2.1 <;> cases h2 : rSl₂.2.2.1
    · exact ⟨⟨rfl, accShapeEq_empty, hSl.1, hSl.2.1, hbefore.pairs, hbefore.census⟩, rfl⟩
    · rw [h1, h2] at h; exact False.elim h
    · rw [h1, h2] at h; exact False.elim h
    · rw [h1, h2] at h; exact ⟨h.2.2.2.2, rfl⟩
  exact ⟨hAM.1, hc⟩

/-- Output prefixes also cover different public verdicts once their existing
one-sided parameter shape bridge is supplied. No source-value premise. -/
theorem output_prefix_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (C₁ C₂ : NativeConfig)
    (hStg₁ : StgSame C₁.output.bp cCfg.output.bp) (hStg₂ : StgSame C₂.output.bp cCfg.output.bp)
    (hOutBp : OutcBpShapeEq C₁.output C₂.output)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (s₁ s₂ : NativeSample) (active : Bool)
    {before₁ before₂ : WireRun.RunState Committed} (hbefore : RunStateShapeEq before₁ before₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) (c₁ c₂ : OutStageCuts)
    (hp₁ : OutPrefixOk hL20 cs₁ C₁ s₁ active before₁ H v base c₁)
    (hp₂ : OutPrefixOk hL20 cs₂ C₂ s₂ active before₂ H v base c₂) :
    c₁.am.2.2.1 = c₂.am.2.2.1 ∧
    CursorShapeEq (cursorOf before₁ c₁.slots.2.1 c₁.slots.2.2.1 c₁.slots.2.2.2)
      (cursorOf before₂ c₂.slots.2.1 c₂.slots.2.2.1 c₂.slots.2.2.2) ∧
    c₁.slots.2.2.1.isSome = c₂.slots.2.2.1.isSome := by
  rcases c₁ with ⟨rAM₁, rSl₁⟩
  rcases c₂ with ⟨rAM₂, rSl₂⟩
  rcases hp₁ with ⟨hrAM₁, hrSl₁⟩
  rcases hp₂ with ⟨hrAM₂, hrSl₂⟩
  dsimp only at hrAM₁ hrSl₁ hrAM₂ hrSl₂ ⊢
  let tidA : JTreeId := .inl .outA
  let tidM : JTreeId := .inl (.segM ⟨27, by decide⟩)
  let tidH : JTreeId := .inl .outH
  set bSl := base + outputAMLen
  set bOpen := bSl + jOutcSlotsLen tidH
  have hAM : rAM₁.2.2.1 = rAM₂.2.2.1 ∧ rAM₁.2.2.2.counter = rAM₂.2.2.2.counter ∧
      rAM₁.2.2.2.key = JTrTag.stage.key ∧ rAM₂.2.2.2.key = JTrTag.stage.key := by
    have ha : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig) (s : NativeSample) (bf : WireRun.RunState Committed),
        ((jOutcHeadProg Lq hL20 cs tidA tidM C s bf).res H v base).2.2.1 =
          (List.range 2).map (fun j => challengeFp2Of (v (base + treePtLen tidA + treePtLen tidM + 6 + j))) ∧
        ((jOutcHeadProg Lq hL20 cs tidA tidM C s bf).res H v base).2.2.2.counter = bf.transcript.counter + UInt64.ofNat 2 ∧
        ((jOutcHeadProg Lq hL20 cs tidA tidM C s bf).res H v base).2.2.2.key = JTrTag.stage.key := by
      intro cs C s bf
      unfold jOutcHeadProg
      rw [PProg.res_andThen H v _ _ (treePtLen tidA) base (commitTableFixedProg_ptLen Lq hL20 cs tidA _)]
      rw [PProg.res_andThen H v _ _ (treePtLen tidM) (base + treePtLen tidA) (commitTableFixedProg_ptLen Lq hL20 cs tidM _)]
      rw [PProg.res_andThen H v _ _ 6 (base + treePtLen tidA + treePtLen tidM) (trAbsOpsFixedProg_ptLen Lq hL20 .stage bf.transcript _ _)]
      rw [trAbsOpsFixedProg_res Lq hL20 .stage H v bf.transcript _ _ (base + treePtLen tidA + treePtLen tidM)]
      rw [PProg.res_andThen H v _ _ 2 (base + treePtLen tidA + treePtLen tidM + 6) (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 2 _)]
      rw [trChallengeFp2VecKeyed_res Lq (by omega) JTrTag.stage.key H v 2 _ (base + treePtLen tidA + treePtLen tidM + 6)]
      have hne : ∀ ar mr, outcHeadPairs C.output ar mr ≠ [] := fun _ _ => by simp [outcHeadPairs]
      have h2 : (2 : ℕ) ≠ 0 := by decide
      simp only [PProg.res, hne, h2, ↓reduceIte, and_self]
    have h1 := ha cs₁ C₁ s₁ before₁; rw [← hrAM₁] at h1
    have h2 := ha cs₂ C₂ s₂ before₂; rw [← hrAM₂] at h2
    exact ⟨h1.1.trans h2.1.symm, by rw [h1.2.1, h2.2.1, hbefore.ctr], h1.2.2, h2.2.2⟩
  set ch := rAM₁.2.2.1
  have hActEq :
      (active && decide (before₁.cursor = .outC ∧ before₁.root = some before₁.owner.sourceSeal.root) && !outcAlphaBad ch) =
      (active && decide (before₂.cursor = .outC ∧ before₂.root = some before₂.owner.sourceSeal.root) && !outcAlphaBad rAM₂.2.2.1) := by
    rw [← hAM.1, hbefore.cursor]; simp only [hbefore.rootEqSeal]
  set slAct := active && decide (before₁.cursor = .outC ∧ before₁.root = some before₁.owner.sourceSeal.root) && !outcAlphaBad ch
  have hrSl₂' := hrSl₂
  rw [← hActEq, ← hAM.1] at hrSl₂'
  have hSl : rSl₁.2.2.2.counter = rSl₂.2.2.2.counter ∧ rSl₁.2.2.2.key = rSl₂.2.2.2.key ∧
      match rSl₁.2.2.1, rSl₂.2.2.1 with
      | none, none => True
      | some (sps₁, cur₁'), some (sps₂, cur₂') =>
          sps₁.length = 8 ∧ sps₂.length = 8 ∧
          (∀ j (hj : j < sps₁.length), SlotProofShape (slotShape C₁.output.bp (0 + j), slotTerms C₁.output.bp (0 + j)) sps₁[j]) ∧
          (∀ j (hj : j < sps₂.length), SlotProofShape (slotShape C₂.output.bp (0 + j), slotTerms C₂.output.bp (0 + j)) sps₂[j]) ∧
          CursorShapeEq cur₁' cur₂'
      | _, _ => False := by
    have hinv₁ := algorithmsR_slot_invariants C₁ s₁
    have hinv₂ := algorithmsR_slot_invariants C₂ s₂
    have heval := output_slots_res (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) hL20 (.inl .outH) H v bSl
    rw [hrSl₁, hrSl₂',
      heval cs₁ C₁ hStg₁ s₁ before₁ slAct rAM₁.1.getRoot rAM₁.2.1.getRoot ch rAM₁.2.2.2,
      heval cs₂ C₂ hStg₂ s₂ before₂ slAct rAM₂.1.getRoot rAM₂.2.1.getRoot ch rAM₂.2.2.2]
    dsimp only
    have htHctr :
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.output.h ch)).res H v bSl).getRoot C₁.output.bp.hRows C₁.output.bp.logCols)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).counter =
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.output.h ch)).res H v bSl).getRoot C₂.output.bp.hRows C₂.output.bp.logCols)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).counter ∧
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.output.h ch)).res H v bSl).getRoot C₁.output.bp.hRows C₁.output.bp.logCols)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).key = JTrTag.stage.key ∧
        ((trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 (rootAbsPairs labH ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.output.h ch)).res H v bSl).getRoot C₂.output.bp.hRows C₂.output.bp.logCols)
            (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)).key = JTrTag.stage.key := by
      rw [trAbsOpsFixedProg_res, trAbsOpsFixedProg_res]
      have hne : ∀ (r : Dig) (a b : ℕ), rootAbsPairs labH r a b ≠ [] := fun _ _ _ => by simp [rootAbsPairs]
      simp only [hne, ↓reduceIte, hAM.2.1, and_self]
    have hcur0 : CursorShapeEq
        (slotStart ⟨rAM₁.1.getRoot, rAM₁.2.1.getRoot, ((commitTableFixedProg Lq hL20 cs₁ tidH (s₁.output.h ch)).res H v bSl).getRoot, ch,
          (trAbsOpsFixedProg Lq hL20 .stage rAM₁.2.2.2 _ _).res H v (bSl + treePtLen tidH)⟩ before₁.owner.pairs before₁.joint.census)
        (slotStart ⟨rAM₂.1.getRoot, rAM₂.2.1.getRoot, ((commitTableFixedProg Lq hL20 cs₂ tidH (s₂.output.h ch)).res H v bSl).getRoot, ch,
          (trAbsOpsFixedProg Lq hL20 .stage rAM₂.2.2.2 _ _).res H v (bSl + treePtLen tidH)⟩ before₂.owner.pairs before₂.joint.census) :=
      ⟨rfl, accShapeEq_empty, htHctr.1, htHctr.2.1.trans htHctr.2.2.symm, hbefore.pairs, hbefore.census⟩
    exact ownedSlotsFixedProg_res_shape_elog hL20 C₁.output.bp C₂.output.bp hOutBp.bp
      (fun _ => C₁.output.bp.endpointLogN) (fun _ => C₂.output.bp.endpointLogN)
      (funext fun _ => hOutBp.elog) jOutcSel
      ((algorithmsR lrV2 C₁ shdP_U shdP_hbij).outSlot s₁) ((algorithmsR lrV2 C₂ shdP_U shdP_hbij).outSlot s₂)
      before₁.owner.sourceSeal.prepared before₂.owner.sourceSeal.prepared .outC
      (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 hOutBp.defEq
      hinv₁.2.2.2.2.2.2.1 hinv₂.2.2.2.2.2.2.1
      hinv₁.2.2.2.2.2.2.2.1 hinv₂.2.2.2.2.2.2.2.1
      hinv₁.2.2.2.2.2.2.2.2 hinv₂.2.2.2.2.2.2.2.2
      H v 8 0 (bSl + treePtLen tidH + 3) slAct hcur0
  have hc : CursorShapeEq (cursorOf before₁ rSl₁.2.1 rSl₁.2.2.1 rSl₁.2.2.2)
      (cursorOf before₂ rSl₂.2.1 rSl₂.2.2.1 rSl₂.2.2.2) ∧
      rSl₁.2.2.1.isSome = rSl₂.2.2.1.isSome := by
    have h := hSl.2.2
    unfold cursorOf
    cases h1 : rSl₁.2.2.1 <;> cases h2 : rSl₂.2.2.1
    · exact ⟨⟨rfl, accShapeEq_empty, hSl.1, hSl.2.1, hbefore.pairs, hbefore.census⟩, rfl⟩
    · rw [h1, h2] at h; exact False.elim h
    · rw [h1, h2] at h; exact False.elim h
    · rw [h1, h2] at h; exact ⟨h.2.2.2.2, rfl⟩
  exact ⟨hAM.1, hc⟩


private theorem output_params_refl (C : NativeConfig) : OutcBpShapeEq C.output C.output := by
  refine ⟨blockParamsShapeEq_refl _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro s hist dr
  cases (atLog C.output.bp C.output.bp.endpointLogN).define s hist dr with
  | error _ => trivial
  | ok df => exact slotDefShapeEq_refl df

/-- Native input data using the reference prefix's claim metadata.
No claim-parts equality is requested from the caller. -/
noncomputable def inputDataFromPrefixes {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (s₁ s₂ : NativeSample)
    (active : Bool) {before₁ before₂ : WireRun.RunState Committed}
    (hbefore : RunStateShapeEq before₁ before₂) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (c₁ c₂ : InStageCuts)
    (hp₁ : InPrefixOk hL cs₁ (shieldConfigR lrV2 P) s₁ active before₁ H v base c₁)
    (hp₂ : InPrefixOk hL cs₂ (shieldConfigR lrV2 P) s₂ active before₂ H v base c₂)
    (hV : P.statement.inp.V = 131072) (verdict : ℕ) (o : OwnedEndpoints.Opened)
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA (shieldConfigR lrV2 P).input) (QLInC.geoH (shieldConfigR lrV2 P).input)
      s₁.input.m s₁.input.a (s₁.input.h c₁.am.2.2.1) c₁.am.2.1 c₁.am.1 c₁.slots.1
      (shieldConfigR lrV2 P).input.lay.nFunctionals false
      (shieldConfigR lrV2 P).input.lay.logupSumClaim c₁.slots.2.2.1.isSome
      (cursorOf before₁ c₁.slots.2.1 c₁.slots.2.2.1 c₁.slots.2.2.2)).res H v (inputEndBase base)).1 = some o) :
    PcsAHData GF shdP_K (AdmissibleFor P.statement verdict) ⟨shdP_incASpec, shdP_incHSpec⟩ 256 256 := by
  have hs := input_prefix_shape hL (shieldConfigR lrV2 P)
    (B1StageRunIn.shieldConfigR_inc_stgSame P) cs₁ cs₂ s₁ s₂ active hbefore H v base c₁ c₂ hp₁ hp₂
  have hp := claimParts_of_cursor hs.2.1
  exact SolB1DEndpointGeom.inputDataDeployedPhase hL P s₁ c₁.am.2.2.1 hV verdict
    c₁.am.2.1 c₁.am.1 c₁.slots.1 c₁.slots.2.2.1.isSome
    (cursorOf before₁ c₁.slots.2.1 c₁.slots.2.2.1 c₁.slots.2.2.2) H v (inputEndBase base) o
    (cursorOf before₂ c₂.slots.2.1 c₂.slots.2.2.1 c₂.slots.2.2.2).acc.claims.a
    (cursorOf before₂ c₂.slots.2.1 c₂.slots.2.2.1 c₂.slots.2.2.2).acc.claims.h hp.a hp.h hok

/-- The output factory derives reference parts from both actual prefixes at
one deployed configuration and pins its gamma/alpha to the actual head. -/
noncomputable def outputDataFromPrefixes {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (s₁ s₂ : NativeSample)
    (active : Bool) {before₁ before₂ : WireRun.RunState Committed}
    (hbefore : RunStateShapeEq before₁ before₂) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (c₁ c₂ : OutStageCuts)
    (hp₁ : OutPrefixOk hL cs₁ (shieldConfigR lrV2 P) s₁ active before₁ H v base c₁)
    (hp₂ : OutPrefixOk hL cs₂ (shieldConfigR lrV2 P) s₂ active before₂ H v base c₂)
    (hout : P.statement.out.Valid) (verdict : ℕ) (o : OwnedEndpoints.Opened)
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA (shieldConfigR lrV2 P).output) (QLOutC.geoH (shieldConfigR lrV2 P).output)
      s₁.output.m s₁.output.a (s₁.output.h c₁.am.2.2.1) c₁.am.2.1 c₁.am.1 c₁.slots.1
      (shieldConfigR lrV2 P).output.lay.nFunctionals true
      (shieldConfigR lrV2 P).output.lay.logupSumClaim c₁.slots.2.2.1.isSome
      (cursorOf before₁ c₁.slots.2.1 c₁.slots.2.2.1 c₁.slots.2.2.2)).res H v (outputEndBase base)).1 = some o) :
    PcsAHData GF shdP_K (AdmissibleFor P.statement verdict) ⟨shdP_outcASpec, shdP_outcHSpec⟩ 256 256 := by
  have hs := output_prefix_shape hL (shieldConfigR lrV2 P) (shieldConfigR lrV2 P)
    (B1StageRunIn.shieldConfigR_outc_stgSame P) (B1StageRunIn.shieldConfigR_outc_stgSame P)
    (output_params_refl (shieldConfigR lrV2 P)) cs₁ cs₂ s₁ s₂ active hbefore H v base c₁ c₂ hp₁ hp₂
  have hp := claimParts_of_cursor hs.2.1
  exact SolB1DEndpointGeom.outputDataDeployedPhase hL P s₁ c₁.am.2.2.1 hout verdict
    c₁.am.2.1 c₁.am.1 c₁.slots.1 c₁.slots.2.2.1.isSome
    (cursorOf before₁ c₁.slots.2.1 c₁.slots.2.2.1 c₁.slots.2.2.2) H v (outputEndBase base) o
    (cursorOf before₂ c₂.slots.2.1 c₂.slots.2.2.1 c₂.slots.2.2.2).acc.claims.a
    (cursorOf before₂ c₂.slots.2.1 c₂.slots.2.2.1 c₂.slots.2.2.2).acc.claims.h hp.a hp.h hok

/-- Values differ in every lane, while the actual reserved claim parts agree. -/
def fixtureClaims (value : Fp2) : Claims4 where
  a := (SolB1DAHData.fixtureClaims 33 3).map fun z => { z with value := value }
  h := (SolB1DAHData.fixtureClaims 68 3).map fun z => { z with value := value }
  inp := [{ SolB1DAHData.fixtureClaim 1 with value := value }]
  out := [{ SolB1DAHData.fixtureClaim 2 with value := value }]

def fixtureCursor (value : Fp2) : SlotCursor :=
  { SolB1DOpenProg.fixtureCursor with acc := { claims := fixtureClaims value } }

private theorem fixture_claim_shape (site : ℕ) :
    ZClaimShapeEq { SolB1DAHData.fixtureClaim site with value := Fp2.zero }
      { SolB1DAHData.fixtureClaim site with value := Fp2.one } :=
  ⟨rfl, by change ZK60.B6b.TowerExec.canon Fp2.zero = true; decide +kernel,
    by change ZK60.B6b.TowerExec.canon Fp2.one = true; decide +kernel⟩

set_option maxRecDepth 12000 in
theorem fixture_shape : CursorShapeEq (fixtureCursor Fp2.zero) (fixtureCursor Fp2.one) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, ?_⟩, rfl, rfl, ⟨rfl, rfl⟩, .nil⟩
  exact ⟨.cons (fixture_claim_shape 33) (.cons (fixture_claim_shape 35) (.cons (fixture_claim_shape 37) .nil)),
    .cons (fixture_claim_shape 68) (.cons (fixture_claim_shape 70) (.cons (fixture_claim_shape 72) .nil)),
    .cons (fixture_claim_shape 1) .nil, .cons (fixture_claim_shape 2) .nil⟩

theorem fixture_parts :
    ClaimPartsEq (fixtureCursor Fp2.zero).acc.claims (fixtureCursor Fp2.one).acc.claims :=
  claimParts_of_cursor fixture_shape

set_option maxRecDepth 12000 in
theorem fixture_audit_transfer :
    auditClaims (fixtureCursor Fp2.one).acc.claims.a (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok () := by
  rw [SolB1DClaimChecks.auditClaims_parts _ _ fixture_parts.a.symm]
  decide +kernel

def fixtureBroken : List Block.ZClaim :=
  [{ SolB1DAHData.fixtureClaim 33 with parts := [], value := Fp2.one },
    SolB1DAHData.fixtureClaim 35, SolB1DAHData.fixtureClaim 37]

set_option maxRecDepth 12000 in
theorem fixture_parts_refuse :
    claimParts (fixtureCursor Fp2.one).acc.claims.a ≠ claimParts fixtureBroken ∧
    auditClaims fixtureBroken (2 ^ 12) 41 (List.range' 33 6) none 39 ≠ .ok () := by
  refine ⟨?_, by decide +kernel⟩
  intro hp
  have hh := congrArg (fun cl : List (List Block.ZPart) => (cl.headD []).length) hp
  exact (by decide : (3 : ℕ) ≠ 0) hh

theorem fixture_value_changed :
    ((fixtureCursor Fp2.zero).acc.claims.a.getD 0 (SolB1DAHData.fixtureClaim 0)).value ≠
      ((fixtureCursor Fp2.one).acc.claims.a.getD 0 (SolB1DAHData.fixtureClaim 0)).value := by decide +kernel

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := CursorShapeEq (fixtureCursor Fp2.zero) (fixtureCursor Fp2.one) ∧
    ((fixtureCursor Fp2.zero).acc.claims.a.getD 0 (SolB1DAHData.fixtureClaim 0)).value ≠
      ((fixtureCursor Fp2.one).acc.claims.a.getD 0 (SolB1DAHData.fixtureClaim 0)).value
  honestAccepts _ :=
    ClaimPartsEq (fixtureCursor Fp2.zero).acc.claims (fixtureCursor Fp2.one).acc.claims ∧
    auditClaims (fixtureCursor Fp2.one).acc.claims.a (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok () ∧
    claimParts (fixtureCursor Fp2.one).acc.claims.a ≠ claimParts fixtureBroken ∧
    auditClaims fixtureBroken (2 ^ 12) 41 (List.range' 33 6) none 39 ≠ .ok ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fixture_shape, fixture_value_changed⟩, fixture_parts, fixture_audit_transfer, fixture_parts_refuse⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DCursorParts
