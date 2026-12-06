/-
J8 Option (c), Phase 1 Piece 2: the concrete 28-part run-state invariant (`RunReady`) and full
`Ready` discharge for `ReleaseRefusal.release_refusal_cover`.

* `expectedPairs` & `scheduledSlotTakes` arithmetic: IN-C takes 1 pair (`0 → 1`), each block `k`
  takes 2 pairs (`2k + 1 → 2k + 3`), OUT-C takes 1 pair (`53 → 54 = sites`);
* `Tr.key` preservation across every transcript operation, slot loop, PCS/mask check, block tower
  verifier, and joint tower verifier;
* `CensusInv` preservation across `OwnedSlot`, `OwnedSchedule`, `OwnedEndpoints`, and `OwnedBlock`,
  plus deterministic totality of `finishCensusProjection` and `WideExec.projectWide` at `sites = 54`;
* **`RunReady`**: the exact boundary invariant on `WireRun.RunState ProverTower.Committed`;
* **`startOf_runReady`**: any producer start (`ReleaseRefusal.startOf P s t0 = some st0`) with a
  keyed transcript satisfies `RunReady P s t0 .inC st0`;
* **`step_preserves_runReady`**: every returning step of `NativeWiring.shieldPlan P` on any cursor
  `c ∈ orderedCursors` preserves `RunReady` to `c.next`;
* **`ready_releaseParts_of_runReady`**: discharges `hr : Ready s ((releaseParts P L).map TracedSegment.erase) st0`
  for any `LocalReady` family whose `ready` predicates are implied by `RunReady`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CommitTotal
import ZK60Formal.Lib.SegmentRun.JHonest.ReleaseRefusal

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.RunReadyInv

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (selected jSlotStep jSlotsLoop jBlockSlots towerStep)
open ZK60.B6b.TowerExec (bindBlock towerVerify bindJoint jointVerify jointVerifyX absorbTerminal)
open JRunInterface (Cursor Frame State orderedCursors)

/-! ## 1. Expected pair count and `scheduledSlotTakes` arithmetic -/

/-- The exact number of pairs consumed before cursor `c` in the 28-frame schedule. -/
def expectedPairs : Cursor → ℕ
  | .inC => 0
  | .block k => 2 * k.val + 1
  | .outC => sites - 1
  | .done => sites

theorem expectedPairs_inC_next : expectedPairs Cursor.inC.next = expectedPairs .inC + 1 := rfl

theorem expectedPairs_block_next (k : Fin blocks) :
    expectedPairs (Cursor.block k).next = expectedPairs (.block k) + 2 := by
  by_cases h : k.val + 1 < blocks
  · simp [Cursor.next, expectedPairs, h]
    omega
  · simp [Cursor.next, expectedPairs, h]
    have hk : k.val < blocks := k.isLt
    have hb : blocks = 26 := rfl
    have hs : sites = 54 := rfl
    omega

theorem expectedPairs_outC_next : expectedPairs Cursor.outC.next = expectedPairs .outC + 1 := by
  decide

private theorem scheduledSlotTakes_zero_of_none (sel : ℕ → Option Lane) :
    ∀ n s, (∀ i, s ≤ i → i < s + n → sel i = none) →
      OwnedSchedule.scheduledSlotTakes sel n s = 0
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have h0 : sel s = none := h s (le_refl _) (by omega)
    have ih := scheduledSlotTakes_zero_of_none sel n (s + 1) (fun i hi1 hi2 => h i (by omega) (by omega))
    simp [OwnedSchedule.scheduledSlotTakes, h0, ih]

theorem scheduledSlotTakes_jIncSel (n : ℕ) (hn : 2 ≤ n) :
    OwnedSchedule.scheduledSlotTakes jIncSel n 0 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have htail := scheduledSlotTakes_zero_of_none jIncSel m 2 (fun i hi _ => by
    unfold jIncSel
    have hne : i ≠ 1 := by omega
    simp [hne])
  simp [OwnedSchedule.scheduledSlotTakes, jIncSel, htail]

theorem scheduledSlotTakes_jOutcSel (n : ℕ) (hn : 1 ≤ n) :
    OwnedSchedule.scheduledSlotTakes jOutcSel n 0 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have htail := scheduledSlotTakes_zero_of_none jOutcSel m 1 (fun i hi _ => by
    unfold jOutcSel
    have hne : i ≠ 0 := by omega
    simp [hne])
  simp [OwnedSchedule.scheduledSlotTakes, jOutcSel, htail]

theorem scheduledSlotTakes_selected (k n : ℕ) (hk : k < blocks) (hn : 23 ≤ n) :
    OwnedSchedule.scheduledSlotTakes (selected k) n 0 = 2 := by
  have aux : ∀ m s, s + m = n → 23 ≤ n →
      OwnedSchedule.scheduledSlotTakes (selected k) m s =
        (if s ≤ 21 then 1 else 0) + (if s ≤ 22 then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      intro s hsm hn'
      have hs : 23 ≤ s := by omega
      simp [OwnedSchedule.scheduledSlotTakes, show ¬ s ≤ 21 by omega, show ¬ s ≤ 22 by omega]
    | succ m ih =>
      intro s hsm hn'
      have hih := ih (s + 1) (by omega) hn'
      unfold OwnedSchedule.scheduledSlotTakes
      rw [hih]
      by_cases h21 : s = 21
      · subst h21
        have hsel : (selected k 21).isSome = true := by
          simp [selected, ZK60.J.Blk.scIoIn, Stage.site, hk]
        simp [hsel]
      · by_cases h22 : s = 22
        · subst h22
          have hsel : (selected k 22).isSome = true := by
            simp [selected, ZK60.J.Blk.scIoIn, ZK60.J.Blk.scIoOut, Stage.site, hk]
          simp [hsel]
        · have hsel : selected k s = none := by
            simp [selected, ZK60.J.Blk.scIoIn, ZK60.J.Blk.scIoOut, h21, h22]
          simp only [hsel, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          by_cases hlt21 : s ≤ 21
          · have h1 : s + 1 ≤ 21 := by omega
            have h2 : s ≤ 22 := by omega
            have h3 : s + 1 ≤ 22 := by omega
            simp [hlt21, h1, h2, h3]
          · have h1 : ¬ s + 1 ≤ 21 := by omega
            have h2 : ¬ s ≤ 22 := by omega
            have h3 : ¬ s + 1 ≤ 22 := by omega
            simp [hlt21, h1, h2, h3]
  simpa using aux n 0 (by omega) hn

theorem shdP_incV_ns (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    (ZK60.ProtocolClassify.shdP_incV tag Rp embDigest embFold bInRow).lay.ns = 4 := rfl

theorem shdP_outcV_ns (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (wDigest : Dig) (bOutRow v : ℕ) :
    (ZK60.ProtocolClassify.shdP_outcV tag Rp wDigest bOutRow v).lay.ns = 8 := rfl

theorem jPk_slots_length (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) :
    (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length = 23 := by
  rw [jPk_slots]
  rfl

/-! ## 2. Transcript key preservation across every verified step -/

section KeyPreservation

variable (H : HIn → Dig)

theorem challengeFp2Vec_key : ∀ n (t : Tr), (t.challengeFp2Vec H n).2.key = t.key
  | 0, _ => rfl
  | n + 1, t => by
    simp only [Tr.challengeFp2Vec]
    exact challengeFp2Vec_key n (t.challengeFp2 H).2

theorem idxLoop_key (bound : ℕ) : ∀ fuel (t : Tr) rem acc, (idxLoop H bound fuel t rem acc).2.key = t.key
  | 0, _, _, _ => rfl
  | fuel + 1, t, rem, acc => by
    unfold idxLoop
    split
    · rfl
    · split
      · rfl
      · exact idxLoop_key bound fuel (t.squeeze H).2 (rem - 4) _

theorem challengeIndices_key (t t' : Tr) (n bound : ℕ) (idx : List ℕ)
    (h : t.challengeIndices H n bound = some (idx, t')) : t'.key = t.key := by
  unfold Tr.challengeIndices at h
  split at h
  · have ht : (idxLoop H bound n t n []).2 = t' := congrArg Prod.snd (Option.some.inj h)
    rw [← ht]
    exact idxLoop_key H bound n t n []
  · cases h

theorem zkRhosAux_key (rows : ℕ) :
    ∀ (gs : List (List Fp2 × List (List Fp2 × Fp2))) (t : Tr), (zkRhosAux H rows gs t).2.2.key = t.key
  | [], t => challengeFp2Vec_key H rows t
  | g :: gs, t => by
    simp only [zkRhosAux]
    exact (zkRhosAux_key rows gs (t.challengeFp2Vec H g.2.length).2).trans
      (challengeFp2Vec_key H g.2.length t)

theorem absorbVecs_key : ∀ (vs : List (List Fp2)) (t : Tr), (absorbVecs H vs t).key = t.key
  | [], _ => rfl
  | v :: vs, t => by
    simp only [absorbVecs]
    exact absorbVecs_key vs _

theorem pcsVerify_key (tag : MTag) (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2)
    (hev : ∀ x vs, (ev x vs).length = vs.length) (root : Dig) (rows cmLogCols : ℕ)
    (claims : List ZK60.Exec.ZClaim) (op : ZK60.Exec.OpeningZk) (t t' : Tr)
    (h : pcsVerify H tag prm pt ev root rows cmLogCols claims op t = .ok t') : t'.key = t.key := by
  have hok := (pcsVerify_ok_iff H tag prm pt ev hev root rows cmLogCols claims op t t').mp h
  obtain ⟨_, _, _, _, _, _, idx, hidx, _⟩ := hok
  have h1 := challengeIndices_key H _ t' prm.nQ prm.nn idx hidx
  have h2 : (absorbVecs H op.groupVecs (zkRhosAux H rows (groupZclaims claims rows prm.logCols) t).2.2).key = t.key :=
    (absorbVecs_key H _ _).trans (zkRhosAux_key H rows _ t)
  exact h1.trans h2

theorem pcsAt_key (tag : MTag) (logN lr q : ℕ) (root : Dig) (rows : ℕ)
    (cl : List Block.ZClaim) (o : Block.OpeningZk) (t t' : Tr)
    (h : pcsAt tag logN lr q H root rows cl o t = .ok t') : t'.key = t.key := by
  unfold pcsAt at h
  cases hp : pcsVerify H tag ⟨logN, 2 ^ lr, q, q⟩ (cosetPt (rootFp (logN + lr)))
      (colEncLag (rootFp logN) (2 ^ logN) q) root rows logN (cl.map toZClaim) (toOZ o) t with
  | error e => simp [mapErr, hp] at h
  | ok tr =>
    have he : tr = t' := by simpa [mapErr, hp] using h
    subst he
    exact pcsVerify_key H tag ⟨logN, 2 ^ lr, q, q⟩ (cosetPt (rootFp (logN + lr)))
      (colEncLag (rootFp logN) (2 ^ logN) q) (fun x vs => by simp [colEncLag])
      root rows logN (cl.map toZClaim) (toOZ o) t tr hp

theorem maskVerify_key (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ)
    (fs : List ZK60.Exec.MaskFunctional) (op : ZK60.Exec.MaskOpening) (t t' : Tr)
    (h : maskVerify H tag ω512 ω4096 root S fs op t = .ok t') : t'.key = t.key := by
  have hok := (maskVerify_ok_iff H tag ω512 ω4096 root S fs op t t').mp h
  obtain ⟨_, _, _, idx, hidx, _⟩ := hok
  have h1 := challengeIndices_key H _ t' mQ mDom idx hidx
  have h2 : ((((t.challengeFp2 H).2.absorbFp2 H maskQLabel op.q).challengeFp2Vec H (2 * S + 2)).2).key = t.key :=
    challengeFp2Vec_key H (2 * S + 2) _
  exact h1.trans h2

theorem maskField_key (tag : MTag) (S : ℕ) (root : Dig) (fs : List Block.MaskFunctional)
    (mo : Block.MaskOpening) (t t' : Tr)
    (h : maskField tag S H root fs mo t = .ok t') : t'.key = t.key := by
  unfold maskField w16r2MCheck at h
  cases hm : maskVerify H tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) t with
  | error e => simp [mapErr, hm] at h
  | ok tr =>
    have he : tr = t' := by simpa [mapErr, hm] using h
    subst he
    exact maskVerify_key H tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) t tr hm

theorem scLoop_key (degree : ℕ) : ∀ j claim chs rounds (t : Tr),
    (scLoop H degree j claim chs rounds t).2.key = t.key
  | _, _, _, [], _ => rfl
  | j, claim, chs, s :: ss, t => by
    unfold scLoop
    split
    · rfl
    · split
      · split
        · rfl
        · exact scLoop_key degree (j + 1) _ _ ss _
      · rfl

theorem scVerify_key (claimed : Fp2) (degree nRounds : ℕ) (rounds : List (List Fp2)) (t : Tr) :
    (scVerify H claimed degree nRounds rounds t).2.key = t.key := by
  unfold scVerify
  split
  · rfl
  · exact scLoop_key H degree 0 claimed [] rounds t

theorem slotStep_key (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof)
    (acc acc' : Acc) (r : SlotRec) (t t' : Tr)
    (h : slotStep H P s hist sp acc t = .ok (r, acc', t')) : t'.key = t.key := by
  unfold slotStep at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨df, _, _, _, _, _, _, _, claimed, _, fr, _, vals, _, _, _, he⟩ := h
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨_, _, ht'⟩ := he
  rw [← ht']
  change (scVerify H _ _ _ sp.rounds _).2.key = t.key
  exact (scVerify_key H _ _ _ sp.rounds _).trans (challengeFp2Vec_key H (P.draws s) t)

theorem jStSlotStep_key (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof)
    (acc acc' : Acc) (r : SlotRec) (ios : List (Lane × TermClaim)) (t t' : Tr)
    (h : jStSlotStep H P sel s hist sp acc t = .ok (r, acc', ios, t')) : t'.key = t.key := by
  unfold jStSlotStep at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨_, _, ⟨r1, acc1, t1⟩, hstep, _, _, _, _, he⟩ := h
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨_, _, _, ht'⟩ := he
  rw [← ht']
  exact slotStep_key H P s hist sp acc acc1 r1 t t1 hstep

theorem jStSlotsLoop_key (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) :
    ∀ recs s slots acc ios t recs' acc' ios' t',
      jStSlotsLoop H P elog selOf b g a recs s slots acc ios t = .ok (recs', acc', ios', t') →
      t'.key = t.key
  | _, _, [], _, _, _, _, _, _, _, h => by
    simp only [jStSlotsLoop, Except.ok.injEq, Prod.mk.injEq] at h
    exact congrArg Tr.key h.2.2.2.symm
  | recs, s, sp :: sps, acc, ios, t, recs', acc', ios', t', h => by
    unfold jStSlotsLoop at h
    cases hs : jStSlotStep H (atLog P (elog s)) (selOf s) s (histOf b g a recs) sp acc t with
    | error e => simp [hs] at h
    | ok res =>
      obtain ⟨r, a1, ios1, t1⟩ := res
      simp only [hs] at h
      exact (jStSlotsLoop_key P elog selOf b g a _ (s + 1) sps a1 _ t1 recs' acc' ios' t' h).trans
        (jStSlotStep_key H _ _ s _ sp acc a1 r ios1 t t1 hs)

theorem jSlotStep_key (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof)
    (acc acc' : Acc) (r : SlotRec) (ios : List (Lane × TermClaim)) (t t' : Tr)
    (h : jSlotStep H P k s hist sp acc t = .ok (r, acc', ios, t')) : t'.key = t.key := by
  unfold jSlotStep at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨_, _, ⟨r1, acc1, t1⟩, hstep, _, _, _, _, he⟩ := h
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨_, _, _, ht'⟩ := he
  rw [← ht']
  exact slotStep_key H P s hist sp acc acc1 r1 t t1 hstep

theorem jSlotsLoop_key (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ recs s slots acc ios t recs' acc' ios' t',
      jSlotsLoop H P k b g a recs s slots acc ios t = .ok (recs', acc', ios', t') →
      t'.key = t.key
  | _, _, [], _, _, _, _, _, _, _, h => by
    simp only [jSlotsLoop, Except.ok.injEq, Prod.mk.injEq] at h
    exact congrArg Tr.key h.2.2.2.symm
  | recs, s, sp :: sps, acc, ios, t, recs', acc', ios', t', h => by
    unfold jSlotsLoop at h
    cases hs : jSlotStep H P k s (histOf b g a recs) sp acc t with
    | error e => simp [hs] at h
    | ok res =>
      obtain ⟨r, a1, ios1, t1⟩ := res
      simp only [hs] at h
      exact (jSlotsLoop_key P k b g a _ (s + 1) sps a1 _ t1 recs' acc' ios' t' h).trans
        (jSlotStep_key H P k s _ sp acc a1 r ios1 t t1 hs)

private theorem drawFields_key (allowZero : Bool) : ∀ n (tr tr2 : Tr) (vs : List Fp2),
    ZK60.B6b.TowerExec.drawFields H tr n allowZero = some (vs, tr2) → tr2.key = tr.key
  | 0, tr, tr2, vs, hd => by
    simp only [ZK60.B6b.TowerExec.drawFields, Option.some.injEq, Prod.mk.injEq] at hd
    exact congrArg Tr.key hd.2.symm
  | n + 1, tr, tr2, vs, hd => by
    unfold ZK60.B6b.TowerExec.drawFields at hd
    cases h1 : ZK60.B6b.TowerExec.drawField H tr allowZero with
    | none =>
      simp only [h1] at hd
      cases hd
    | some p1 =>
      obtain ⟨v, tr1⟩ := p1
      simp only [h1] at hd
      cases h2 : ZK60.B6b.TowerExec.drawFields H tr1 n allowZero with
      | none =>
        simp only [h2, Option.map_none] at hd
        cases hd
      | some p2 =>
        obtain ⟨vs1, tr2'⟩ := p2
        simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
        have h1k : tr1.key = tr.key := by
          unfold ZK60.B6b.TowerExec.drawField at h1
          dsimp only at h1
          split at h1
          · cases h1
          · have ht1 : (tr.challengeFp2 H).2 = tr1 := congrArg Prod.snd (Option.some.inj h1)
            rw [← ht1]
            rfl
        rw [← hd.2]
        exact (drawFields_key allowZero n tr1 tr2' vs1 h2).trans h1k

theorem bindBlock_key (key : Dig) (t outer : Tr) (ar hr : Dig) (va vh : List Fp2)
    (allowZero : Bool) (anchor : Dig) (ws : List Fp2)
    (h : bindBlock H key t ar hr va vh allowZero = some (outer, anchor, ws)) :
    outer.key = t.key := by
  unfold bindBlock at h
  cases hk : t.key with
  | none => simp [hk] at h
  | some pk =>
    simp only [hk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨pk', _, ⟨ws', tr'⟩, hdraw, he⟩ := h
    simp only [Pure.pure, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, _, _⟩ := he
    exact (drawFields_key H allowZero _ _ tr' ws' hdraw).trans (by change t.key = some pk; exact hk)

theorem towerStep_key {SrcC FP : Type} (J : ZK60.J.Blk.JParams SrcC FP) (aRoot hRoot : Dig)
    (ac hc : List Block.ZClaim) (bytes : List UInt8) (t t' : Tr)
    (h : towerStep H J aRoot hRoot ac hc bytes t = some t') : t'.key = t.key := by
  unfold towerStep at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨hs, bal⟩, _, _, _, sc, _, htv⟩ := h
  unfold towerVerify at htv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at htv
  obtain ⟨⟨first, tail⟩, _, ⟨outer, anchor, ws⟩, hb, _, _, _, _, he⟩ := htv
  simp only [Pure.pure, Option.some.injEq] at he
  rw [← he]
  exact bindBlock_key H J.cfg.kOpen t outer aRoot hRoot _ _ J.cfg.allowZero anchor ws hb

theorem bindJoint_key (key : Dig) (G : ZK60.B6b.TowerExec.JointGeo) (evalSites : ℕ)
    (t parent child : Tr) (root : Dig) (sitesJ : List ZK60.B6b.TowerExec.SiteJ) (ws : List Fp2)
    (h : bindJoint H key G evalSites t root sitesJ = some (parent, child, ws)) :
    parent.key = t.key := by
  unfold bindJoint at h
  cases hk : t.key with
  | none => simp [hk] at h
  | some pk =>
    simp only [hk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨pk', _, _, _, tr2, hfold, ⟨ws', tr3⟩, hdraw, he⟩ := h
    simp only [Pure.pure, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, _, _⟩ := he
    have hfoldk : ∀ (xs : List (ZK60.B6b.TowerExec.SiteJ × ℕ)) (tr0 tr1 : Tr),
        xs.foldlM (m := Option) (fun tr q => do
          guard (q.1.layoutOk = true ∧ q.1.kind = some q.2)
          guard (ZK60.B6b.TowerExec.canon q.1.value = true)
          pure (ZK60.B6b.TowerExec.absorbSite H tr q.2 q.1)) tr0 = some tr1 → tr1.key = tr0.key := by
      intro xs
      induction xs with
      | nil =>
        intro tr0 tr1 hf
        simp only [List.foldlM_nil, Pure.pure, Option.some.injEq] at hf
        exact congrArg Tr.key hf.symm
      | cons q xs ih =>
        intro tr0 tr1 hf
        simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
        obtain ⟨trm, hm, hr⟩ := hf
        have hmk : trm.key = tr0.key := by
          by_cases h1 : q.1.layoutOk = true ∧ q.1.kind = some q.2
          · by_cases h2 : ZK60.B6b.TowerExec.canon q.1.value = true
            · have htrm : ZK60.B6b.TowerExec.absorbSite H tr0 q.2 q.1 = trm := by
                simpa [h1, h2] using hm
              rw [← htrm]
              unfold ZK60.B6b.TowerExec.absorbSite
              have hterms : ∀ (ts : List ZK60.B6b.TowerExec.TermJ) (ta : Tr),
                  (ts.foldl (fun t m =>
                    let t := t.absorbU64 H (ascii "joint-classifier-term-row") (UInt64.ofNat m.row)
                    let t := t.absorbU64 H (ascii "joint-classifier-term-column") (UInt64.ofNat m.column)
                    let t := t.absorbU64 H (ascii "joint-classifier-term-log") (UInt64.ofNat m.log)
                    let t := t.absorbFp2 H (ascii "joint-classifier-term-coefficient") [m.coef]
                    let t := t.absorbU64 H (ascii "joint-classifier-term-is-evaluation") (if m.point.isSome then 1 else 0)
                    t.absorbFp2 H (ascii "joint-classifier-term-point") (m.point.getD [])) ta).key = ta.key := by
                intro ts
                induction ts with
                | nil => intro _; rfl
                | cons tm ts ih2 =>
                  intro ta
                  simp only [List.foldl_cons]
                  exact ih2 _
              exact hterms q.1.terms _
            · simp [h1, h2, guard] at hm
          · simp [h1, guard] at hm
        exact (ih trm tr1 hr).trans hmk
    have hdrawk : tr3.key = tr2.key := drawFields_key H true _ tr2 tr3 ws' hdraw
    exact hdrawk.trans ((hfoldk _ _ tr2 hfold).trans (by change t.key = some pk; exact hk))

theorem jointVerifyX_key (tags : ZK60.B6b.TowerExec.Role → MTag) (C : ZK60.B6b.TowerExec.JointCfg)
    (t t' : Tr) (root : Dig) (claims : List ZK60.B6b.TowerExec.SiteJ) (bytes : List UInt8)
    (h : jointVerifyX H tags C t root claims bytes = some t') : t'.key = t.key := by
  unfold jointVerifyX jointVerify at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨first, tail⟩, _, ⟨parent, child, ws⟩, hb, _, _, _, _, he⟩ := h
  simp only [Pure.pure, Option.some.injEq] at he
  rw [← he]
  exact bindJoint_key H C.kJoint C.geo C.evalSites t parent child root claims ws hb

end KeyPreservation

/-! ## 3. Census invariant preservation and deterministic projection at `sites = 54` -/

theorem proveOwnedSlot_censusInv (H : HIn → Dig) (P : BlockParams) (D : Fp2 → ZK60.HonestClassify.SlotData P)
    (plane : List Fp) (stage : Stage) (lane : Lane) (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr)
    (pairs : LivePairs) (census : Census) (out : OwnedSlot.OwnedRun)
    (hc : CensusInv census)
    (h : OwnedSlot.proveOwnedSlot H P D plane stage lane s hist acc tr pairs census = .ok out) :
    CensusInv out.census := by
  obtain ⟨_, _, _, _, hrec, hpush⟩ :=
    OwnedSlot.proveOwnedSlot_trace H P D plane stage lane s hist acc tr pairs census out h
  have h1 : pushOne census (stage, lane, out.selected.record) = some out.census := by
    simpa [hrec, pushAll, pushOne] using hpush
  exact pushOne_inv hc h1

theorem advance_censusInv (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ) (before next : OwnedSchedule.SlotCursor)
    (sp : SlotProof) (hc : CensusInv before.census)
    (h : OwnedSchedule.advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    CensusInv next.census := by
  unfold OwnedSchedule.advance at h
  dsimp only at h
  cases hs : sel s with
  | none =>
    rw [hs] at h
    obtain ⟨r, _, heq⟩ := RunInvariants.exMap_ok _ _ _ h
    have hn : (⟨before.recs ++ [r.2.1], r.2.2.1, before.emitted ++ r.2.2.2.1, r.2.2.2.2,
        before.pairs, before.census⟩ : OwnedSchedule.SlotCursor) = next := congrArg Prod.snd heq
    rw [← hn]
    exact hc
  | some lane =>
    rw [hs] at h
    obtain ⟨r, hr, heq⟩ := RunInvariants.exMap_ok _ _ _ h
    have hn : (⟨before.recs ++ [r.slot.2.1], r.slot.2.2.1, before.emitted ++ r.slot.2.2.2.1, r.slot.2.2.2.2,
        r.pairs, r.census⟩ : OwnedSchedule.SlotCursor) = next := congrArg Prod.snd heq
    rw [← hn]
    exact proveOwnedSlot_censusInv H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s
      (histOf beta gamma alpha before.recs) before.acc before.tr before.pairs before.census r hc hr

theorem proveLoop_censusInv (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) :
    ∀ n s before slots ending,
      CensusInv before.census →
      OwnedSchedule.proveLoop H P elog sel D prepared stage beta gamma alpha n s before = .ok (slots, ending) →
      CensusInv ending.census
  | 0, _, _, _, _, hc, h => by
    simp only [OwnedSchedule.proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact hc
  | n + 1, s, before, slots, ending, hc, h => by
    simp only [OwnedSchedule.proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, mid⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    rw [← heq.2]
    have hmid := advance_censusInv H P elog sel D prepared stage beta gamma alpha s before mid sp hc hf
    exact proveLoop_censusInv H P elog sel D prepared stage beta gamma alpha n (s + 1) mid tail last hmid hr

/-- **Deterministic totality of `finishCensusProjection` and `WideExec.projectWide` at `sites = 54`**:
whenever `pairs.next = sites = census.length` and `CensusInv census` hold, both census finalization
and wide projection succeed unconditionally with zero refusal events. -/
theorem finishCensus_and_projectWide_total (p : LivePairs) (c : Census)
    (hp : p.next = sites) (hcl : c.length = sites) (hinv : CensusInv c) :
    finishCensusProjection ⟨p.next, c⟩ = some c ∧
      WideExec.projectWide c = some (c.map WideExec.projectSite) := by
  refine ⟨?_, ?_⟩
  · simp [finishCensusProjection, censusFinish, hp, hcl]
  · have hidx : WideExec.censusIsIndexed c = true := (WideExec.censusIsIndexed_iff c).mpr hinv
    simp [WideExec.projectWide, hcl, hidx]

/-! ## 4. The concrete `RunReady` invariant and `Ready` discharge -/

/-- **Generic boundary invariant of any 28-frame `InstalledProducer.makePlan` run.** -/
structure StateReady {Source : Type} (prep : PreparedPairSource)
    (fill : Fin pairFillerCount → Fp) (t0 : Tr) (c : Cursor) (st : WireRun.RunState Source) : Prop where
  cursor : st.cursor = c
  binding : st.binding = t0.state
  prepared : st.owner.sourceSeal.prepared = prep
  filler : st.owner.sourceSeal.filler = fill
  keyed : st.transcript.key = t0.key
  keySome : st.transcript.key.isSome = true
  root : st.root = if c = .inC then none else some st.owner.sourceSeal.root
  pairsAgrees : st.owner.pairs.agrees prep
  pairsCount : st.owner.pairs.next = expectedPairs c
  jointNext : st.joint.nextPair = st.owner.pairs.next
  censusLen : st.owner.pairs.next = st.joint.census.length
  censusInv : CensusInv st.joint.census

/-- **Concrete boundary invariant of the installed 28-frame Shield3B producer run.** -/
abbrev RunReady (_P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (c : Cursor) (st : WireRun.RunState ProverTower.Committed) : Prop :=
  StateReady s.prepared s.unusedJoint t0 c st

/-- Any successful producer start (`startOf P s t0 = some st0`) with a keyed entry transcript
establishes `RunReady P s t0 .inC st0`. -/
theorem startOf_runReady (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (st0 : WireRun.RunState ProverTower.Committed)
    (hkey : t0.key.isSome = true) (hst0 : ReleaseRefusal.startOf P s t0 = some st0) :
    RunReady P s t0 .inC st0 := by
  unfold ReleaseRefusal.startOf InstalledProducer.start InstalledProducer.startWithCommit at hst0
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst0
  obtain ⟨sealed, hseal, heq⟩ := hst0
  simp only [Option.some.injEq] at heq
  subst st0
  obtain ⟨_, hprep, hfill⟩ := Bookends.sealJSource_reads_filled _ s.prepared s.unusedJoint sealed hseal
  refine
    { cursor := rfl
      binding := rfl
      prepared := hprep
      filler := hfill
      keyed := rfl
      keySome := hkey
      root := rfl
      pairsAgrees := hprep ▸ sealed.prepared.start_agrees
      pairsCount := rfl
      jointNext := rfl
      censusLen := rfl
      censusInv := censusInv_nil }

private theorem incVAt_maskVerify_key (H : HIn → Dig) (tag : MTag) (pub : IncPub) (geo : IncGeo)
    (blk ed : Dim) (lr elr q eq : ℕ) (r : Dig) (fs : List Block.MaskFunctional)
    (m : Block.MaskOpening) (t t' : Tr)
    (h : (incVAt tag pub geo blk ed lr elr q eq).maskVerify H r fs m t = .ok t') : t'.key = t.key :=
  maskField_key H tag 4 r fs m t t' h

private theorem incVAt_pcsVerify_key (H : HIn → Dig) (tag : MTag) (pub : IncPub) (geo : IncGeo)
    (blk ed : Dim) (lr elr q eq : ℕ) (cm : Block.Cm) (r : Dig) (cl : List Block.ZClaim)
    (o : Block.OpeningZk) (t t' : Tr)
    (h : (incVAt tag pub geo blk ed lr elr q eq).pcsVerify H cm r cl o t = .ok t') : t'.key = t.key :=
  pcsAt_key H tag pub.lt lr q r _ cl o t t' h

private theorem incVAt_epVerify_key (H : HIn → Dig) (tag : MTag) (pub : IncPub) (geo : IncGeo)
    (blk ed : Dim) (lr elr q eq : ℕ) (r : Dig) (cl : List Block.ZClaim)
    (o : Block.OpeningZk) (t t' : Tr)
    (h : (incVAt tag pub geo blk ed lr elr q eq).epVerify H r cl o t = .ok t') : t'.key = t.key :=
  pcsAt_key H tag pub.epLogN elr eq r geo.epRows cl o t t' h

private theorem outcVAt_maskVerify_key (H : HIn → Dig) (tag : MTag) (pub : OutcPub) (geo : OutcGeo)
    (blk bd : Dim) (stageIndex lr blr q bq : ℕ) (r : Dig) (fs : List Block.MaskFunctional)
    (m : Block.MaskOpening) (t t' : Tr)
    (h : (outcVAt tag pub geo blk bd stageIndex lr blr q bq).maskVerify H r fs m t = .ok t') : t'.key = t.key :=
  maskField_key H tag 8 r fs m t t' h

private theorem outcVAt_pcsVerify_key (H : HIn → Dig) (tag : MTag) (pub : OutcPub) (geo : OutcGeo)
    (blk bd : Dim) (stageIndex lr blr q bq : ℕ) (cm : Block.Cm) (r : Dig) (cl : List Block.ZClaim)
    (o : Block.OpeningZk) (t t' : Tr)
    (h : (outcVAt tag pub geo blk bd stageIndex lr blr q bq).pcsVerify H cm r cl o t = .ok t') : t'.key = t.key :=
  pcsAt_key H tag pub.lt lr q r _ cl o t t' h

private theorem liftLocal_ok {α : Type} {what : String} {e : Except Unit α} {a : α}
    (h : (match e with | .ok x => Except.ok x | .error _ => Except.error what) = Except.ok a) : e = .ok a := by
  cases e with
  | error u => cases h
  | ok x => exact congrArg Except.ok (Except.ok.inj h)

private theorem jOutcSlots_key (H : HIn → Dig) (V : OutcV) (core : Core) (t : Tr)
    (res : List Fp2 × List SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jOutcSlots H V core t = .ok res) : res.2.2.2.2.key = t.key := by
  rcases res with ⟨ch, recs, acc, ios, tr'⟩
  unfold jOutcSlots at h
  let ch0 := ((absorbRoot H t labA core.aRoot V.bp.aRows V.bp.logCols).absorb H labM core.maskRoot.toList).challengeFp2Vec H 2
  change (match jStSlotsLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel (OutcV.bga ch0.1).1
      (OutcV.bga ch0.1).2.1 (OutcV.bga ch0.1).2.2 [] 0 core.slots {} []
      (absorbRoot H ch0.2 labH core.hRoot V.bp.hRows V.bp.logCols) with
    | Except.ok r => Except.ok (ch0.1, r)
    | Except.error e => Except.error e) = Except.ok (ch, recs, acc, ios, tr') at h
  cases hl : jStSlotsLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel (OutcV.bga ch0.1).1
      (OutcV.bga ch0.1).2.1 (OutcV.bga ch0.1).2.2 [] 0 core.slots {} []
      (absorbRoot H ch0.2 labH core.hRoot V.bp.hRows V.bp.logCols) with
  | error e => rw [hl] at h; cases h
  | ok r =>
    rw [hl] at h
    rcases r with ⟨recs1, acc1, ios1, tr1⟩
    have htr : tr1 = tr' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Except.ok.inj h)).2).2).2).2
    rw [← htr]
    exact (jStSlotsLoop_key H V.bp (fun _ => V.bp.endpointLogN) jOutcSel _ _ _ [] 0 core.slots {} [] _
      recs1 acc1 ios1 tr1 hl).trans (challengeFp2Vec_key H 2 _)

private theorem jBlockSlots_key {SrcC FP : Type} (H : HIn → Dig) (J : ZK60.J.Blk.JParams SrcC FP)
    (k : ℕ) (core : Core) (t : Tr)
    (res : (Fp2 × Fp2 × Fp2) × List SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jBlockSlots H J k core t = .ok res) : res.2.2.2.2.key = t.key := by
  rcases res with ⟨bga, recs, acc, ios, tr'⟩
  unfold jBlockSlots at h
  let bga0 := (ZK60.J.Blk.jBga H J core t).1
  change (match jSlotsLoop H J.P k bga0.1 bga0.2.1 bga0.2.2 [] 0 core.slots {} [] (ZK60.J.Blk.jHdr H J core t) with
    | Except.ok r => Except.ok (bga0, r)
    | Except.error e => Except.error e) = Except.ok (bga, recs, acc, ios, tr') at h
  cases hl : jSlotsLoop H J.P k bga0.1 bga0.2.1 bga0.2.2 [] 0 core.slots {} [] (ZK60.J.Blk.jHdr H J core t) with
  | error e => rw [hl] at h; cases h
  | ok r =>
    rw [hl] at h
    rcases r with ⟨recs1, acc1, ios1, tr1⟩
    have htr : tr1 = tr' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Except.ok.inj h)).2).2).2).2
    rw [← htr]
    exact (jSlotsLoop_key H J.P k _ _ _ [] 0 core.slots {} [] _ recs1 acc1 ios1 tr1 hl).trans rfl

private theorem openM_A_H_key (D : OwnedEndpoints.LocalOpenings)
    (check : Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (verifyM : Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (verifyPCS : Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (head : EndpointSlotHead) (nFunctional : ℕ) (outStage : Bool) (logup : Block.ZClaim)
    (st : OwnedSchedule.SlotCursor) (opd : OwnedEndpoints.Opened)
    (hMaskKey : ∀ r fs m t t', verifyM r fs m t = .ok t' → t'.key = t.key)
    (hPcsKey : ∀ cm r cl o t t', verifyPCS cm r cl o t = .ok t' → t'.key = t.key)
    (hOpen : OwnedEndpoints.openM_A_H D check verifyM verifyPCS head nFunctional outStage logup st = .ok opd) :
    opd.afterH.key = st.tr.key := by
  unfold OwnedEndpoints.openM_A_H at hOpen
  dsimp only at hOpen
  split at hOpen
  · cases hOpen
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hOpen
    obtain ⟨m, _, afterM, hVM, hOutS⟩ := hOpen
    split at hOutS
    · cases hOutS
    · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hOutS
      obtain ⟨_, _, a, _, afterA, hVA, _, _, h, _, afterH, hVH, hEqO⟩ := hOutS
      simp only [Except.ok.injEq] at hEqO
      rw [← hEqO]
      exact (hPcsKey .h _ _ h afterA afterH hVH).trans
        ((hPcsKey .a _ _ a afterM afterA hVA).trans (hMaskKey _ _ m st.tr afterM hVM))

private theorem ownedOutcSlots_ok (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (src : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr)
    (slots : List SlotProof) (r1 : OwnedSchedule.SlotCursor)
    (h : OwnedSchedule.ownedOutcSlots H V roots D src pairs census t = .ok (slots, r1)) :
    let hd := jOutcSlotHead H V roots t
    let bga := OutcV.bga hd.draws
    OwnedSchedule.proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D src .outC
      bga.1 bga.2.1 bga.2.2 V.lay.ns 0 (OwnedSchedule.slotStart hd pairs census) = .ok (slots, r1) := by
  unfold OwnedSchedule.ownedOutcSlots at h
  by_cases hbad : outcAlphaBad (jOutcSlotHead H V roots t).draws = true
  · rw [ite_eq_left hbad] at h; cases h
  · rw [ite_eq_right hbad] at h; exact h

private theorem ownedIncSlots_ok (H : HIn → Dig) (V : IncV) (roots : EndpointSlotRoots)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (src : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr)
    (slots : List SlotProof) (r1 : OwnedSchedule.SlotCursor)
    (h : OwnedSchedule.ownedIncSlots H V roots D src pairs census t = .ok (slots, r1)) :
    let hd := jIncSlotHead H V roots t
    OwnedSchedule.proveLoop H (V.bp (incCtx V.pub hd.draws)) (incElog V.pub V.geo.bLogN) jIncSel
      (D hd.draws) src .inC Fp2.zero Fp2.zero Fp2.zero V.lay.ns 0
      (OwnedSchedule.slotStart hd pairs census) = .ok (slots, r1) := by
  unfold OwnedSchedule.ownedIncSlots at h
  by_cases hbad : incAlphaBad (incCtx V.pub (jIncSlotHead H V roots t).draws) = true
  · rw [ite_eq_left hbad] at h; cases h
  · rw [ite_eq_right hbad] at h; exact h

private theorem outc_local_props {Source : Type} (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (hMaskKey : ∀ r fs m t t', V.maskVerify H r fs m t = .ok t' → t'.key = t.key)
    (hPcsKey : ∀ cm r cl o t t', V.pcsVerify H cm r cl o t = .ok t' → t'.key = t.key)
    (st : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (afterEp : Tr)
    (hAg0 : st.owner.pairs.agrees st.owner.sourceSeal.prepared)
    (hLen0 : st.owner.pairs.next = st.joint.census.length) (hInv0 : CensusInv st.joint.census)
    (hLocal : OwnedEndpoints.outc H V roots openings D st = .ok (seg, pairs, claims, afterEp)) :
    pairs.agrees st.owner.sourceSeal.prepared ∧
    pairs.next = claims.length ∧
    pairs.next = st.owner.pairs.next + OwnedSchedule.scheduledSlotTakes jOutcSel V.lay.ns 0 ∧
    CensusInv claims ∧
    afterEp.key = st.transcript.key := by
  unfold OwnedEndpoints.outc at hLocal
  let hd := jOutcSlotHead H V roots st.transcript
  generalize hOwned : OwnedSchedule.ownedOutcSlots H V roots D st.owner.sourceSeal.prepared st.owner.pairs
      st.joint.census st.transcript = eo at hLocal
  cases eo with
  | error e => cases hLocal
  | ok sr =>
    rcases sr with ⟨slots, r1⟩
    have hLocal1 : (jOutcSlots H V (hd.slotCore slots) (V.frame H st.transcript) >>= fun native =>
        OwnedEndpoints.readSlots r1 native.2 >>= fun r2 =>
          OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
            hd V.lay.nFunctionals true V.lay.logupSumClaim r2 >>= fun opd =>
              if !r2.acc.claims.inp.isEmpty then .error "unexpected legacy OUT-C input boundary claim" else
                .ok (⟨none, opd.core hd slots, []⟩, r2.pairs, r2.census, opd.afterH)) =
        .ok (seg, pairs, claims, afterEp) := hLocal
    generalize hNative : jOutcSlots H V (hd.slotCore slots) (V.frame H st.transcript) = en at hLocal1
    cases en with
    | error e => cases hLocal1
    | ok native =>
      have hLocal2 : (OwnedEndpoints.readSlots r1 native.2 >>= fun r2 =>
          OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
            hd V.lay.nFunctionals true V.lay.logupSumClaim r2 >>= fun opd =>
              if !r2.acc.claims.inp.isEmpty then .error "unexpected legacy OUT-C input boundary claim" else
                .ok (⟨none, opd.core hd slots, []⟩, r2.pairs, r2.census, opd.afterH)) =
          .ok (seg, pairs, claims, afterEp) := hLocal1
      generalize hRead : OwnedEndpoints.readSlots r1 native.2 = er at hLocal2
      cases er with
      | error e => cases hLocal2
      | ok r2 =>
        have hLocal3 : (OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
            hd V.lay.nFunctionals true V.lay.logupSumClaim r2 >>= fun opd =>
              if !r2.acc.claims.inp.isEmpty then .error "unexpected legacy OUT-C input boundary claim" else
                .ok (⟨none, opd.core hd slots, []⟩, r2.pairs, r2.census, opd.afterH)) =
            .ok (seg, pairs, claims, afterEp) := hLocal2
        generalize hOpen : OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
            hd V.lay.nFunctionals true V.lay.logupSumClaim r2 = eop at hLocal3
        cases eop with
        | error e => cases hLocal3
        | ok opd =>
          have hLocal4 : (if !r2.acc.claims.inp.isEmpty then Except.error "unexpected legacy OUT-C input boundary claim" else
              Except.ok (⟨none, opd.core hd slots, []⟩, r2.pairs, r2.census, opd.afterH)) =
              Except.ok (seg, pairs, claims, afterEp) := hLocal3
          by_cases hinp : (!r2.acc.claims.inp.isEmpty) = true
          · rw [ite_eq_left hinp] at hLocal4; cases hLocal4
          · rw [ite_eq_right hinp] at hLocal4
            simp only [Except.ok.injEq, Prod.mk.injEq] at hLocal4
            obtain ⟨_, hPsEq, hCsEq, hTrEq⟩ := hLocal4
            have hOwned' := ownedOutcSlots_ok H V roots D st.owner.sourceSeal.prepared st.owner.pairs
              st.joint.census st.transcript slots r1 hOwned
            let bga := OutcV.bga hd.draws
            obtain ⟨_, hAg1, hLen1, hCnt1⟩ :=
              OwnedSchedule.proveLoop_pairCounts H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D
                st.owner.sourceSeal.prepared .outC bga.1 bga.2.1 bga.2.2 V.lay.ns 0
                (OwnedSchedule.slotStart hd st.owner.pairs st.joint.census) slots r1 hAg0 hLen0 hOwned'
            have hCInv1 := proveLoop_censusInv H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D
              st.owner.sourceSeal.prepared .outC bga.1 bga.2.1 bga.2.2 V.lay.ns 0
              (OwnedSchedule.slotStart hd st.owner.pairs st.joint.census) slots r1 hInv0 hOwned'
            obtain ⟨_, hPr2, hCr2, hTr2⟩ := OwnedEndpoints.readSlots_custody r1 r2 native.2 hRead
            have hKeyNat : native.2.2.2.2.key = st.transcript.key :=
              jOutcSlots_key H V (hd.slotCore slots) (V.frame H st.transcript) native hNative
            have hKeyOpen : opd.afterH.key = r2.tr.key :=
              openM_A_H_key openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
                hd V.lay.nFunctionals true V.lay.logupSumClaim r2 opd hMaskKey hPcsKey hOpen
            refine ⟨by rw [← hPsEq, hPr2]; exact hAg1, by rw [← hPsEq, ← hCsEq, hPr2, hCr2]; exact hLen1,
              by rw [← hPsEq, hPr2]; exact hCnt1, by rw [← hCsEq, hCr2]; exact hCInv1,
              by rw [← hTrEq]; exact hKeyOpen.trans (by rw [hTr2]; exact hKeyNat)⟩

private theorem block_local_props {Source SrcC FP : Type} (H : HIn → Dig)
    (J : Fin blocks → ZK60.J.Blk.JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks)
    (hMaskKey : ∀ r fs m t t', (J k).P.maskVerify H r fs m t = .ok t' → t'.key = t.key)
    (st : WireRun.RunState Source) (fr : ZK60.J.Blk.JFrame) (ps : LivePairs) (cs : Census) (ending : Tr)
    (hAg0 : st.owner.pairs.agrees st.owner.sourceSeal.prepared)
    (hLen0 : st.owner.pairs.next = st.joint.census.length) (hInv0 : CensusInv st.joint.census)
    (hLocal : OwnedBlock.prove H J roots openers data k st = .ok (fr, ps, cs, ending)) :
    ps.agrees st.owner.sourceSeal.prepared ∧
    ps.next = cs.length ∧
    ps.next = st.owner.pairs.next + OwnedSchedule.scheduledSlotTakes (selected k.val) (J k).P.geom.slots.length 0 ∧
    CensusInv cs ∧
    ending.key = st.transcript.key := by
  unfold OwnedBlock.prove at hLocal
  dsimp only at hLocal
  split at hLocal
  · cases hLocal
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hLocal
    obtain ⟨_, _, hTok⟩ := hLocal
    split at hTok
    · cases hTok
    · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hTok
      obtain ⟨⟨slots, r1⟩, hOwned, native, hNative, r2, hRead, hFs⟩ := hTok
      dsimp only at hFs
      split at hFs
      · cases hFs
      · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hFs
        obtain ⟨maskP, _, _, _, afterM, hVM, ⟨src, va, vh⟩, _, tBytes, _, hTow⟩ := hFs
        split at hTow
        · rename_i endTr ht
          dsimp only [Bind.bind, Except.bind] at hTow
          split at hTow
          · cases hTow
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hTow
            obtain ⟨_, hPsEq, hCsEq, hEndEq⟩ := hTow
            have hOwned' := liftLocal_ok hOwned
            let skim : Core := ⟨(roots k).a, (roots k).a, (roots k).m, [], ⟨[], [], []⟩, ZK60.J.Blk.emptyOZ, ZK60.J.Blk.emptyOZ⟩
            let bga := (ZK60.J.Blk.jBga H (J k) skim st.transcript).1
            let core : Core := ⟨(roots k).a, (roots k).h bga, (roots k).m, [], ⟨[], [], []⟩, ZK60.J.Blk.emptyOZ, ZK60.J.Blk.emptyOZ⟩
            let st0 : OwnedSchedule.SlotCursor :=
              ⟨[], {}, [], ZK60.J.Blk.jHdr H (J k) core st.transcript, st.owner.pairs, st.joint.census⟩
            obtain ⟨_, hAg1, hLen1, hCnt1⟩ :=
              OwnedSchedule.proveLoop_pairCounts H (J k).P (fun _ => (J k).P.endpointLogN) (selected k.val) (data k)
                st.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 (J k).P.geom.slots.length 0 st0
                slots r1 hAg0 hLen0 hOwned'
            have hCInv1 := proveLoop_censusInv H (J k).P (fun _ => (J k).P.endpointLogN) (selected k.val) (data k)
              st.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 (J k).P.geom.slots.length 0 st0
              slots r1 hInv0 hOwned'
            obtain ⟨_, hPr2, hCr2, hTr2⟩ := OwnedEndpoints.readSlots_custody r1 r2 native.2 hRead
            have hKeyNat : native.2.2.2.2.key = st.transcript.key := jBlockSlots_key H (J k) k.val _ _ native hNative
            have hKeyM : afterM.key = r2.tr.key := hMaskKey _ _ maskP r2.tr afterM hVM
            have hKeyT : endTr.key = afterM.key := towerStep_key H (J k) _ _ _ _ tBytes afterM endTr ht
            refine ⟨by rw [← hPsEq, hPr2]; exact hAg1,
              by rw [← hPsEq, ← hCsEq, hPr2, hCr2]; exact hLen1,
              by rw [← hPsEq, hPr2]; exact hCnt1,
              by rw [← hCsEq, hCr2]; exact hCInv1,
              by rw [← hEndEq]; exact hKeyT.trans (hKeyM.trans (by rw [hTr2]; exact hKeyNat))⟩
        · cases hTow

private theorem writeJOutFrame_state {Source Wide : Type}
    (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : ZK60.B6b.TowerExec.JointGeo)
    (evalClaims : Census → Option Wide) (attach : Source → Wide → Tr → Option (List UInt8 × Tr))
    (before : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (claims : Census)
    (afterEndpoint : Tr) (out : Bookends.FinalOut Source Wide)
    (h : Bookends.writeJOutFrame H tag g J evalClaims attach before seg pairs claims afterEndpoint = .ok out) :
    out.state = ⟨.done, out.finished.afterTower, before.binding, before.root,
      ⟨pairs.next, out.finished.census⟩, ⟨before.owner.sourceSeal, pairs⟩⟩ := by
  unfold Bookends.writeJOutFrame at h
  split at h
  · cases h
  · cases hs : InWire.validateStageWireShape g seg with
    | error e => simp [hs, Bind.bind, Except.bind] at h
    | ok u =>
      cases u
      cases hf : Bookends.finishJoint evalClaims attach before.owner.sourceSeal.source pairs claims afterEndpoint with
      | none => simp [hs, hf, Bind.bind, Except.bind] at h
      | some fin =>
        cases he : OutWire.encodeInstalledJOut g J (RetainedFrontier.packOut H tag g) seg fin.proof
            before.binding (posTag H before.transcript) (posTag H fin.afterTower) with
        | error e => simp [hs, hf, he, Bind.bind, Except.bind] at h
        | ok frame =>
          simp only [hs, hf, he, Bind.bind, Except.bind, Except.ok.injEq] at h
          rw [← h]
          rfl

private theorem inc_local_props {Source : Type} (H : HIn → Dig) (V : IncV) (roots : EndpointSlotRoots)
    (openings : OwnedEndpoints.LocalOpenings)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (tok : Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk)
    (hMaskKey : ∀ r fs m t t', V.maskVerify H r fs m t = .ok t' → t'.key = t.key)
    (hPcsKey : ∀ cm r cl o t t', V.pcsVerify H cm r cl o t = .ok t' → t'.key = t.key)
    (hEpKey : ∀ r cl o t t', V.epVerify H r cl o t = .ok t' → t'.key = t.key)
    (st : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (afterTok : Tr)
    (hAg0 : st.owner.pairs.agrees st.owner.sourceSeal.prepared)
    (hLen0 : st.owner.pairs.next = st.joint.census.length) (hInv0 : CensusInv st.joint.census)
    (hLocal : OwnedEndpoints.inc H V roots openings D epRoot tok st = .ok (seg, pairs, claims, afterTok)) :
    pairs.agrees st.owner.sourceSeal.prepared ∧
    pairs.next = claims.length ∧
    pairs.next = st.owner.pairs.next + OwnedSchedule.scheduledSlotTakes jIncSel V.lay.ns 0 ∧
    CensusInv claims ∧
    afterTok.key = st.transcript.key := by
  unfold OwnedEndpoints.inc at hLocal
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hLocal
  obtain ⟨⟨slots, r1⟩, hOwned, native, hNative, r2, hRead, opd, hOpen, _, _, close, _, tokTr, hEpV, hOutChk⟩ := hLocal
  by_cases hout : (!r2.acc.claims.out.isEmpty) = true
  · rw [ite_eq_left hout] at hOutChk; cases hOutChk
  · rw [ite_eq_right hout] at hOutChk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOutChk
    obtain ⟨_, hPsEq, hCsEq, hTrEq⟩ := hOutChk
    have hOwned' := ownedIncSlots_ok H V roots D st.owner.sourceSeal.prepared st.owner.pairs
      st.joint.census st.transcript slots r1 (liftLocal_ok hOwned)
    let hd := jIncSlotHead H V roots st.transcript
    obtain ⟨_, hAg1, hLen1, hCnt1⟩ :=
      OwnedSchedule.proveLoop_pairCounts H (V.bp (incCtx V.pub hd.draws)) (incElog V.pub V.geo.bLogN) jIncSel
        (D hd.draws) st.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero V.lay.ns 0
        (OwnedSchedule.slotStart hd st.owner.pairs st.joint.census) slots r1 hAg0 hLen0 hOwned'
    have hCInv1 := proveLoop_censusInv H (V.bp (incCtx V.pub hd.draws)) (incElog V.pub V.geo.bLogN) jIncSel
      (D hd.draws) st.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero V.lay.ns 0
      (OwnedSchedule.slotStart hd st.owner.pairs st.joint.census) slots r1 hInv0 hOwned'
    obtain ⟨_, hPr2, hCr2, hTr2⟩ := OwnedEndpoints.readSlots_custody r1 r2 native hRead
    have hKeyNat : native.2.2.2.key = st.transcript.key := by
      rcases native with ⟨recs', acc', ios', t'⟩
      unfold jIncSlots at hNative
      have hsl := jStSlotsLoop_key H _ _ _ _ _ _ _ _ _ _ _ _ recs' acc' ios' t' hNative
      exact hsl.trans (by
        unfold IncV.slotT IncV.headCh jIncFrame
        exact challengeFp2Vec_key H _ _)
    have hKeyOpen : opd.afterH.key = r2.tr.key :=
      openM_A_H_key openings _ _ _ _ _ _ _ r2 opd hMaskKey hPcsKey hOpen
    have hKeyTok : tokTr.key = opd.afterH.key := hEpKey _ _ close opd.afterH tokTr hEpV
    refine ⟨by rw [← hPsEq, hPr2]; exact hAg1,
      by rw [← hPsEq, ← hCsEq, hPr2, hCr2]; exact hLen1,
      by rw [← hPsEq, hPr2]; exact hCnt1,
      by rw [← hCsEq, hCr2]; exact hCInv1,
      by rw [← hTrEq]; exact hKeyTok.trans (hKeyOpen.trans (by rw [hTr2]; exact hKeyNat))⟩

/-- **Generic step preservation for any `InstalledProducer.makePlan`**: keeps `A` abstract so no
large Shield3B concrete constants are unfolded during proof checking. -/
theorem makePlan_step_preserves_stateReady {Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : ZK60.B6b.TowerExec.Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (hInMaskKey : ∀ r fs m t t', A.input.maskVerify H r fs m t = .ok t' → t'.key = t.key)
    (hInPcsKey : ∀ cm r cl o t t', A.input.pcsVerify H cm r cl o t = .ok t' → t'.key = t.key)
    (hInEpKey : ∀ r cl o t t', A.input.epVerify H r cl o t = .ok t' → t'.key = t.key)
    (hInNs : 2 ≤ A.input.lay.ns)
    (hOutMaskKey : ∀ r fs m t t', A.output.maskVerify H r fs m t = .ok t' → t'.key = t.key)
    (hOutPcsKey : ∀ cm r cl o t t', A.output.pcsVerify H cm r cl o t = .ok t' → t'.key = t.key)
    (hOutNs : 1 ≤ A.output.lay.ns)
    (hBlkMaskKey : ∀ (k : Fin blocks) r fs m t t', (A.middle k).P.maskVerify H r fs m t = .ok t' → t'.key = t.key)
    (hBlkSlots : ∀ k : Fin blocks, 23 ≤ (A.middle k).P.geom.slots.length)
    (ω : Ω) (prepared : PreparedPairSource) (filler : Fin pairFillerCount → Fp)
    (t0 : Tr) (c : Cursor) (st st' : WireRun.RunState Source) (f : Frame)
    (hr : StateReady prepared filler t0 c st)
    (hstep : (InstalledProducer.makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog).step c ω st = .ok (st', f)) :
    st'.cursor = c.next ∧ StateReady prepared filler t0 c.next st' := by
  cases c with
  | done =>
    simp [WireRun.Plan.step, Except.mapError] at hstep
  | inC =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [WireRun.Plan.step, InstalledProducer.makePlan] at h1
    unfold Bookends.emitJIn at h1
    simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
    obtain ⟨opened, hEnter, ⟨seg, pairs, claims, ending⟩, hLocal, raw, _, heq⟩ := h1
    obtain ⟨_, hRoot, hTrEnter, hBind, hOwn, hJoint⟩ := Bookends.enterJIn_cuts _ _ st opened hEnter
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨hst', _⟩ := heq
    have hPrepOp : opened.state.owner.sourceSeal.prepared = prepared := by
      rw [hOwn]; exact hr.prepared
    have hPairsAg : opened.state.owner.pairs.agrees opened.state.owner.sourceSeal.prepared := by
      rw [hOwn, hr.prepared]; exact hr.pairsAgrees
    have hPairsLen : opened.state.owner.pairs.next = opened.state.joint.census.length := by
      rw [hOwn, hJoint]; exact hr.censusLen
    have hCInv0 : CensusInv opened.state.joint.census := by
      rw [hJoint]; exact hr.censusInv
    obtain ⟨hAg1, hLen1, hCnt1, hCInv1, hKeyLoc⟩ :=
      inc_local_props H A.input (A.inRoots ω) (A.inOpen ω) (A.inSlot ω) tokenRoot (A.tokenOpen ω)
        hInMaskKey hInPcsKey hInEpKey opened.state seg pairs claims ending hPairsAg hPairsLen hCInv0 hLocal
    have hTakes : OwnedSchedule.scheduledSlotTakes jIncSel A.input.lay.ns 0 = 1 :=
      scheduledSlotTakes_jIncSel _ hInNs
    have hKeyEnd : ending.key = t0.key := hKeyLoc.trans (by rw [hTrEnter]; exact hr.keyed)
    have hStEq : st' = ⟨Cursor.inC.next, ending, opened.state.binding, opened.state.root,
        ⟨pairs.next, claims⟩, ⟨opened.state.owner.sourceSeal, pairs⟩⟩ := hst'.symm
    rw [hStEq]
    refine ⟨rfl,
      { cursor := rfl
        binding := hBind.trans hr.binding
        prepared := hPrepOp
        filler := by rw [hOwn]; exact hr.filler
        keyed := hKeyEnd
        keySome := by rw [hKeyEnd, ← hr.keyed]; exact hr.keySome
        root := by
          change opened.state.root = if Cursor.inC.next = .inC then none else some opened.state.owner.sourceSeal.root
          rw [hRoot, hOwn]
          rfl
        pairsAgrees := by rw [← hPrepOp]; exact hAg1
        pairsCount := by
          rw [hCnt1, hTakes, hOwn, hr.pairsCount]
          exact expectedPairs_inC_next.symm
        jointNext := rfl
        censusLen := hLen1
        censusInv := hCInv1 }⟩
  | block k =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [WireRun.Plan.step, InstalledProducer.makePlan] at h1
    unfold WireRun.emitBlock at h1
    split at h1
    · cases h1
    · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
      obtain ⟨⟨fr, ps, cs, ending⟩, hLocal, raw, _, hEq⟩ := h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at hEq
      obtain ⟨hst', _⟩ := hEq
      have hPrep : st.owner.sourceSeal.prepared = prepared := hr.prepared
      have hAg0 : st.owner.pairs.agrees st.owner.sourceSeal.prepared := by
        rw [hPrep]; exact hr.pairsAgrees
      obtain ⟨hAg1, hLen1, hCnt1, hCInv1, hKeyBlk⟩ :=
        block_local_props H A.middle (A.blockRoots ω) (A.blockOpen ω) (A.blockSlot ω) k
          (hBlkMaskKey k) { st with transcript := jStageAbsC H bdig k.val st.transcript }
          fr ps cs ending hAg0 hr.censusLen hr.censusInv hLocal
      have hTakes : OwnedSchedule.scheduledSlotTakes (selected k.val) (A.middle k).P.geom.slots.length 0 = 2 :=
        scheduledSlotTakes_selected k.val _ k.isLt (hBlkSlots k)
      have hKeyEnd : ending.key = t0.key := hKeyBlk.trans hr.keyed
      rw [← hst']
      refine ⟨rfl,
        { cursor := rfl
          binding := hr.binding
          prepared := hr.prepared
          filler := hr.filler
          keyed := hKeyEnd
          keySome := by rw [hKeyEnd, ← hr.keyed]; exact hr.keySome
          root := by
            have hrt : st.root = some st.owner.sourceSeal.root := by simpa using hr.root
            by_cases hk : k.val + 1 < blocks
            · simp only [Cursor.next, hk, ↓reduceDIte, reduceCtorEq, ↓reduceIte]; exact hrt
            · simp only [Cursor.next, hk, ↓reduceDIte, reduceCtorEq, ↓reduceIte]; exact hrt
          pairsAgrees := by rw [← hPrep]; exact hAg1
          pairsCount := by
            rw [hCnt1, hTakes, hr.pairsCount]
            exact (expectedPairs_block_next k).symm
          jointNext := rfl
          censusLen := hLen1
          censusInv := hCInv1 }⟩
  | outC =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [WireRun.Plan.step, InstalledProducer.makePlan] at h1
    obtain ⟨out, hOut, hEq⟩ := RunInvariants.exMap_ok _ _ _ h1
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨hst', _⟩ := hEq
    obtain ⟨seg, pairs, claims, afterEp, hLocal, hWrite⟩ := Bookends.emitJOut_local _ _ _ _ _ _ _ st out hOut
    obtain ⟨_, hFin, _, hSeal, hRoot, hTrOut, hBind, hCur⟩ :=
      Bookends.writeJOutFrame_cuts _ _ _ _ _ _ st seg pairs claims afterEp out hWrite
    obtain ⟨_, _, _, hAtt⟩ := Bookends.finishJoint_trace _ _ _ _ _ _ _ hFin
    have hPrep : st.owner.sourceSeal.prepared = prepared := hr.prepared
    have hAg0 : st.owner.pairs.agrees st.owner.sourceSeal.prepared := by
      rw [hPrep]; exact hr.pairsAgrees
    obtain ⟨hAg1, hLen1, hCnt1, hCInv1, hKeyEp⟩ :=
      outc_local_props H A.output (A.outRoots ω) (A.outOpen ω) (A.outSlot ω)
        hOutMaskKey hOutPcsKey st seg pairs claims afterEp hAg0 hr.censusLen hr.censusInv hLocal
    have hTakes : OwnedSchedule.scheduledSlotTakes jOutcSel A.output.lay.ns 0 = 1 :=
      scheduledSlotTakes_jOutcSel _ hOutNs
    have hKeyAtt : out.finished.afterTower.key = afterEp.key := by
      unfold InstalledProducer.attachVerified at hAtt
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hAtt
      obtain ⟨bytes, _, ended, hJV, he⟩ := hAtt
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.2]
      exact jointVerifyX_key H tags _ afterEp ended _ _ bytes hJV
    have hKeyEnd : out.state.transcript.key = t0.key := by
      rw [hTrOut]
      exact hKeyAtt.trans (hKeyEp.trans hr.keyed)
    have hOutState := writeJOutFrame_state _ _ _ _ _ _ st seg pairs claims afterEp out hWrite
    have hFinCen : out.finished.census = claims := by
      have hfc := (Bookends.finishJoint_trace _ _ _ _ _ _ _ hFin).1
      unfold finishCensusProjection censusFinish at hfc
      split at hfc
      · split at hfc
        · exact (Option.some.inj hfc).symm
        · cases hfc
      · cases hfc
    rw [← hst']
    refine ⟨hCur,
      { cursor := hCur
        binding := hBind.trans hr.binding
        prepared := by rw [hSeal]; exact hr.prepared
        filler := by rw [hSeal]; exact hr.filler
        keyed := hKeyEnd
        keySome := by rw [hKeyEnd, ← hr.keyed]; exact hr.keySome
        root := by
          have hrt : st.root = some st.owner.sourceSeal.root := by simpa using hr.root
          rw [hRoot, hSeal]
          simpa [Cursor.next] using hrt
        pairsAgrees := by rw [hOutState]; dsimp only; rw [← hPrep]; exact hAg1
        pairsCount := by
          rw [hOutState]; dsimp only
          rw [hCnt1, hTakes, hr.pairsCount]
          exact expectedPairs_outC_next.symm
        jointNext := by rw [hOutState]
        censusLen := by rw [hOutState, hFinCen]; exact hLen1
        censusInv := by rw [hOutState, hFinCen]; exact hCInv1 }⟩

/-- **Every returning step of `NativeWiring.shieldPlan P` preserves `RunReady` to `c.next`.** -/
theorem step_preserves_runReady (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (c : Cursor) (st st' : WireRun.RunState ProverTower.Committed) (f : Frame)
    (hr : RunReady P s t0 c st) (hstep : (NativeWiring.shieldPlan P).step c s st = .ok (st', f)) :
    st'.cursor = c.next ∧ RunReady P s t0 c.next st' := by
  exact makePlan_step_preserves_stateReady
    (NativeWiring.algorithms (NativeWiring.shieldConfig P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij)
    P.H P.stageTag P.towerTags P.statementDigest P.blockDigest P.tokenRoot P.jointKey 21
    (fun r fs m t t' h => incVAt_maskVerify_key P.H P.stageTag _ _ _ _ _ _ _ _ r fs m t t' h)
    (fun cm r cl o t t' h => incVAt_pcsVerify_key P.H P.stageTag _ _ _ _ _ _ _ _ cm r cl o t t' h)
    (fun r cl o t t' h => incVAt_epVerify_key P.H P.stageTag _ _ _ _ _ _ _ _ r cl o t t' h)
    (by change 2 ≤ (ZK60.ProtocolClassify.shdP_incV _ _ _ _ _).lay.ns; rw [shdP_incV_ns]; decide)
    (fun r fs m t t' h => outcVAt_maskVerify_key P.H P.stageTag _ _ _ _ _ _ _ _ _ r fs m t t' h)
    (fun cm r cl o t t' h => outcVAt_pcsVerify_key P.H P.stageTag _ _ _ _ _ _ _ _ _ cm r cl o t t' h)
    (by change 1 ≤ (ZK60.ProtocolClassify.shdP_outcV _ _ _ _ _).lay.ns; rw [shdP_outcV_ns]; decide)
    (fun k r fs m t t' h => by
      change (jPk P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).maskVerify P.H r fs m t = .ok t' at h
      rw [jPk_hPm] at h
      exact maskField_key P.H P.stageTag 23 r fs m t t' h)
    (fun k => by
      change 23 ≤ (jPk P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).geom.slots.length
      rw [jPk_slots_length])
    s s.prepared s.unusedJoint t0 c st st' f hr hstep

private theorem orderedCursors_chain :
    ∀ cs : List Cursor, (∀ i (h : i + 1 < cs.length), cs[i + 1] = (cs[i]).next) →
      (∀ c ∈ cs, c ≠ .done) →
      ∀ {Θ : Type} (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
        (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c),
        (∀ c, c ≠ .done → ∀ st, RunReady P s t0 c st → (L c).ready s st) →
        ∀ st, (match cs with | [] => True | c :: _ => RunReady P s t0 c st) →
        Ready s ((cs.map fun c => ScheduledTrace.scheduledPart c (WireRun.part (NativeWiring.shieldPlan P) c (L c))).map
          TracedSegment.erase) st
  | [], _, _, _, _, _, _, _, _, _, _ => trivial
  | c :: cs, hchain, hne, Θ, P, s, t0, L, hL, st, hr => by
    simp only [List.map_cons, Ready]
    refine ⟨⟨hr.cursor, hL c (hne c (by simp)) st hr⟩, ?_⟩
    intro stNext hStep
    change (if st.cursor = c then ((NativeWiring.shieldPlan P).step c s st).map
        (fun p => ({ p.1 with cursor := c.next }, p.2)) else .error ()).map Prod.fst = .ok stNext at hStep
    rw [ite_eq_left hr.cursor] at hStep
    cases hps : (NativeWiring.shieldPlan P).step c s st with
    | error e => simp [hps, Except.map] at hStep
    | ok pair =>
      obtain ⟨st1, fr⟩ := pair
      have hEq : { st1 with cursor := c.next } = stNext := by
        simpa [hps, Except.map] using hStep
      obtain ⟨hCur1, hNext⟩ := step_preserves_runReady P s t0 c st st1 fr hr hps
      have hSt1Eq : st1 = stNext := by
        rw [← hEq]
        cases st1
        simp only at hCur1 ⊢
        rw [hCur1]
      rw [← hSt1Eq]
      cases cs with
      | nil => trivial
      | cons c2 cs' =>
        have hc2 : c2 = c.next := hchain 0 (by simp)
        subst hc2
        exact orderedCursors_chain (c.next :: cs')
          (fun i hi => hchain (i + 1) (by simpa using hi))
          (fun x hx => hne x (by simp [hx])) P s t0 L hL st1 hNext

private theorem orderedCursors_is_chain :
    ∀ i (h : i + 1 < orderedCursors.length), orderedCursors[i + 1] = (orderedCursors[i]).next := by
  have hfin : ∀ i : Fin (orderedCursors.length - 1),
      orderedCursors[i.val + 1]'(by have := i.isLt; omega) =
        (orderedCursors[i.val]'(by have := i.isLt; omega)).next := by
    decide +kernel
  intro i hi
  exact hfin ⟨i, by omega⟩

theorem orderedCursors_ne_done : ∀ c ∈ orderedCursors, c ≠ .done := by
  decide +kernel

/-- **Full `Ready` discharge for `ReleaseRefusal.release_refusal_cover`** (active cursors only):
any `LocalReady` family `L` whose readiness predicates are implied by `RunReady P s t0 c` on
active cursors (`c ≠ .done`) is automatically ready on every reached edge of the 28-frame
installed release starting from any keyed `startOf P s t0 = some st0`! -/
theorem ready_releaseParts_of_runReady_active {Θ : Type}
    (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
    (st0 : WireRun.RunState ProverTower.Committed)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hkey : t0.key.isSome = true)
    (hst0 : ReleaseRefusal.startOf P s t0 = some st0)
    (hL : ∀ c, c ≠ .done → ∀ st, RunReady P s t0 c st → (L c).ready s st) :
    Ready s ((ReleaseRefusal.releaseParts P L).map TracedSegment.erase) st0 :=
  orderedCursors_chain orderedCursors orderedCursors_is_chain orderedCursors_ne_done P s t0 L hL st0
    (startOf_runReady P s t0 st0 hkey hst0)

/-- Backwards-compatible wrapper quantifying over all cursors `c`. -/
theorem ready_releaseParts_of_runReady {Θ : Type}
    (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
    (st0 : WireRun.RunState ProverTower.Committed)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hkey : t0.key.isSome = true)
    (hst0 : ReleaseRefusal.startOf P s t0 = some st0)
    (hL : ∀ c st, RunReady P s t0 c st → (L c).ready s st) :
    Ready s ((ReleaseRefusal.releaseParts P L).map TracedSegment.erase) st0 :=
  ready_releaseParts_of_runReady_active P s t0 st0 L hkey hst0 (fun c _ st hr => hL c st hr)

/-! ## 5. Non-vacuity and negative control -/

theorem pairCount_fixture :
    expectedPairs .inC = 0 ∧ expectedPairs Cursor.inC.next = 1 ∧
    expectedPairs (Cursor.block ⟨25, by decide⟩).next = 53 ∧ expectedPairs .done = 54 ∧
    OwnedSchedule.scheduledSlotTakes jIncSel 4 0 = 1 ∧
    OwnedSchedule.scheduledSlotTakes (selected 0) 23 0 = 2 ∧
    OwnedSchedule.scheduledSlotTakes jOutcSel 8 0 = 1 :=
  ⟨rfl, rfl, by decide, rfl, scheduledSlotTakes_jIncSel 4 (by decide),
    scheduledSlotTakes_selected 0 23 (by decide) (by decide),
    scheduledSlotTakes_jOutcSel 8 (by decide)⟩

/-- Negative control: `scheduledSlotTakes (selected 26) 23 0 = 0` (out-of-range block index selects no lane). -/
theorem pairCount_outOfRange_zero :
    OwnedSchedule.scheduledSlotTakes (selected blocks) 23 0 = 0 :=
  scheduledSlotTakes_zero_of_none (selected blocks) 23 0 (fun i _ _ => by
    simp [selected, Stage.site])

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 23
  honestAccepts n :=
    OwnedSchedule.scheduledSlotTakes (selected 0) n 0 = 2 ∧
    OwnedSchedule.scheduledSlotTakes (selected blocks) n 0 = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(23 : ℕ), rfl, pairCount_fixture.2.2.2.2.2.1, pairCount_outOfRange_zero⟩

end ZK60.Lib.SegmentRun.JHonest.RunReadyInv
