/-
Profile J v2 (D109), the reduction lane, the census key clause part 2: **`hPreK` and `hPreT` at S's replay
`SBX.PreOCS Lq cfg (KcS.kcS Lq cfg (XsS.XsS Lq cfg) Rp Bp)`**: no query of the replay is asked at the census key
`some cfg.P₀.jointKey`, and no transcript it returns is keyed so (`SBCz.J7CenOpZ`'s fields, `SBNs.hposC`'s inputs).

* per-oracle triples **`KeyO G Kp Q x`**, `ko_of_kw`, `ko_bind`, `ko_mono`, `ko_jcOBind`;
* the block tower: `kw_drawField`, `kw_drawFields`, **`kw_bindBlock`**, `kw_context`, `kw_absTerm`, `ko_firstReplay`,
  `ko_laterChain` (from `KeyTailS.ht_firstReplayT` / `ht_laterChainT` through `SBAuS.prj_firstReplayA` /
  `prj_laterChainA`), **`ko_tower`** (every query at the outer transcript's key, `some K_open` or a role tag key; an
  accepted check returns a transcript keyed like the outer one);
* the conversion **`trpK`** (per-oracle key facts give `NoTrW.TrpG` at `NoTrM.NK`);
* **`ntxK`**: all fourteen fields of `NoTrW.NTXG (NK kJ) (TK kJ) (XsS Lq cfg s)` at `kJ = cfg.P₀.jointKey`;
* `kcTailOC_trpGo` (`NoTrW.kcTailOC_trpG` with the output transcript), `trK_ops`, `inPreD_trpK` (the prefix at the key
  clause, with a post-condition on the value), **`preOCS_trpK`**;
* **`hPreK_S`**, **`hPreT_S`**.

Every input is public: `2^20 ≤ Lq` and the pinned keys (`NoTrJk.keySepJS`). No premise carries a conclusion. No
probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the zero oracle and `L = 64` a fresh transcript keyed `none` has a
nonempty log with every key meeting `KeyO` at `(· = none)`; failure control: not at `(· ≠ none)`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedKW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyTailS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedKT

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.StageV ZK60.ProtocolClassify ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC PureR PureB ofoldM blockStepOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcDrawFieldOC jcDrawFieldsOC jcBindBlockOC jcContextOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_mono KQ TagK RoleK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS (TwK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcS kcTailOC kcProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.XsS (XsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG (AppM Lg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrW
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrM (MQ NK TK trStep_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RedKW

/-! ## 1. Per-oracle triples -/

section KO

variable {L : ℕ} (G : QB L → Dig) (Kp : Option Dig → Prop)

/-- **At the oracle `G`**: every logged query is keyed in `Kp`, and the value meets `Q`. -/
def KeyO {α : Type} (Q : α → Prop) (x : OC (QB L) Dig α) : Prop :=
  (∀ e ∈ (x.runLog G).2, Kp e.1.1) ∧ Q (x.run G)

theorem ko_of_kw {α : Type} {Q : α → Prop} {x : OC (QB L) Dig α} (h : KeyW Kp Q x) : KeyO G Kp Q x :=
  kw_log Kp G h

theorem ko_mono {α : Type} {Q Q' : α → Prop} {x : OC (QB L) Dig α} (hQ : ∀ a, Q a → Q' a) (h : KeyO G Kp Q x) :
    KeyO G Kp Q' x := ⟨h.1, hQ _ h.2⟩

theorem ko_bind {α β : Type} {Q1 : α → Prop} {Q2 : β → Prop} {x : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hf : ∀ a, Q1 a → KeyO G Kp Q2 (f a)) (hx : KeyO G Kp Q1 x) : KeyO G Kp Q2 (x.bind f) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hf _ h2
  refine ⟨fun e he => ?_, ?_⟩
  · rw [OC.runLog_bind] at he
    rcases List.mem_append.mp he with he | he
    · exact h1 e he
    · exact h3 e he
  · rw [OC.run_bind]
    exact h4

theorem ko_jcOBind {α β : Type} {Q1 : α → Prop} {Q2 : Option β → Prop} {x : OC (QB L) Dig (Option α)}
    {k : α → OC (QB L) Dig (Option β)} (hn : Q2 none) (hk : ∀ a, Q1 a → KeyO G Kp Q2 (k a))
    (hx : KeyO G Kp (fun o => ∀ a, o = some a → Q1 a) x) : KeyO G Kp Q2 (jcOBind x k) := by
  unfold jcOBind
  refine ko_bind G Kp (fun o ho => ?_) hx
  cases o with
  | none => exact ⟨fun e he => by simp [OC.runLog] at he, hn⟩
  | some a => exact hk a (ho a rfl)

end KO

/-! ## 2. The block tower -/

section Tower

variable {L : ℕ} (Kp : Option Dig → Prop)

theorem kw_drawField (t : Tr) (z : Bool) (h : Kp t.key) :
    KeyW Kp (fun o : Option (Fp2 × Tr) => ∀ v, o = some v → v.2.key = t.key) (jcDrawFieldOC (L := L) t z) := by
  unfold jcDrawFieldOC
  refine kw_bindRet Kp (kw_sq Kp t h) fun r hr v hv => ?_
  split_ifs at hv <;> (cases hv; try exact hr)

theorem kw_drawFields : ∀ (t : Tr) (n : ℕ) (z : Bool), Kp t.key →
    KeyW Kp (fun o : Option (List Fp2 × Tr) => ∀ v, o = some v → v.2.key = t.key) (jcDrawFieldsOC (L := L) t n z)
  | t, 0, z, _ => by
    intro v hv
    cases hv
    rfl
  | t, n + 1, z, h => by
    rw [jcDrawFieldsOC]
    refine kw_bind Kp (fun o ho => ?_) (kw_drawField Kp t z h)
    rcases o with _ | ⟨w, t'⟩
    · intro v hv
      cases hv
    · have ht : t'.key = t.key := ho _ rfl
      dsimp only
      refine kw_bindRet Kp (kw_drawFields t' n z (kp_of Kp h ht)) fun r hr v hv => ?_
      rcases r with _ | x
      · cases hv
      · cases hv
        exact (hr x rfl).trans ht

/-- **The block's bind**: the run transcript's absorbs and draws, then a fresh anchor under `some kO`; an accepted
bind returns a transcript keyed like the outer one. -/
theorem kw_bindBlock (kO : Dig) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (z : Bool) (hO : Kp (some kO))
    (h : Kp outer.key) :
    KeyW Kp (fun o : Option (Tr × Dig × List Fp2) => ∀ v, o = some v → v.1.key = outer.key)
      (jcBindBlockOC (L := L) kO outer aRoot hRoot va vh z) := by
  unfold jcBindBlockOC
  split
  · intro v hv
    cases hv
  · refine kw_bind Kp (fun t1 h1 => ?_) (kw_ab Kp outer _ _ h)
    refine kw_bind Kp (fun t2 h2 => ?_) (kw_ab Kp t1 _ _ (kp_of Kp h h1))
    refine kw_bind Kp (fun t3 h3 => ?_) (kw_ab Kp t2 _ _ (kp_of Kp h (h2.trans h1)))
    refine kw_bind Kp (fun t4 h4 => ?_) (kw_ab Kp t3 _ _ (kp_of Kp h (h3.trans (h2.trans h1))))
    refine kw_bind Kp (fun o ho => ?_) (kw_drawFields Kp t4 _ z (kp_of Kp h (h4.trans (h3.trans (h2.trans h1)))))
    rcases o with _ | ⟨ws, t⟩
    · intro v hv
      cases hv
    · have ht : t.key = outer.key := (ho _ rfl).trans (h4.trans (h3.trans (h2.trans h1)))
      dsimp only
      refine kw_bind Kp (fun a0 ha0 => ?_) (kw_new Kp _ _ hO)
      refine kw_bind Kp (fun a1 ha1 => ?_) (kw_ab Kp a0 _ _ (by rw [ha0]; exact hO))
      refine kw_bind Kp (fun a2 ha2 => ?_) (kw_ab Kp a1 _ _ (by rw [ha1, ha0]; exact hO))
      refine kw_bind Kp (fun a3 _ => ?_) (kw_ab Kp a2 _ _ (by rw [ha2, ha1, ha0]; exact hO))
      intro v hv
      cases hv
      exact ht

theorem kw_context (kO : Dig) (Gm : LaterGeo) (parent : Dig) (hO : Kp (some kO)) :
    KeyW Kp (fun _ => True) (jcContextOC (L := L) kO Gm parent) := by
  rw [ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos.jcContextOC_eq]
  refine kw_bind Kp (fun t0 h0 => ?_) (kw_new Kp _ _ hO)
  exact kw_bindRet Kp (kw_ops Kp t0 _ (by rw [h0]; exact hO)) fun _ _ => trivial

theorem kw_absTerm (parent terminal : Tr) (h : Kp parent.key) :
    KeyW Kp (fun t' : Tr => t'.key = parent.key)
      (ZK60.Lib.SegmentRun.JPrivacy.QLJoint.absTermOC (L := L) parent terminal) := by
  unfold ZK60.Lib.SegmentRun.JPrivacy.QLJoint.absTermOC
  exact kw_ops Kp parent _ h

variable {Lq : ℕ} (G : QB Lq → Dig) (tags : Role → MTag) (kO : Dig) (hTw : ∀ k, TwK kO tags k → Kp k)
include hTw

theorem ko_firstReplay (Gf : FirstGeo) (nl : ℕ) (az : Bool) (src : BlockSrc) (parent : Dig) (ws : List Fp2)
    (aRoot hRoot : Dig) (p : FirstRungP) :
    KeyO G Kp (fun o : Option Batch => ∀ b, o = some b → b.tr.key = some kO)
      (ZK60.Lib.SegmentRun.JPrivacy.QLFirst.firstBlockReplayOC (lrV2OC (L := Lq)) tags Gf kO nl az src parent ws
        aRoot hRoot p) := by
  have h1 := KeyTailS.ht_firstReplayT G (auLeaf (lrV2OC (L := Lq)).oc) tags (KeyTailS.hauS Lq tags) kO Gf nl az src
    parent ws aRoot hRoot p
  have hp := SBAuS.prj_firstReplayA (lrV2OC (L := Lq)) tags Gf kO nl az src parent ws aRoot hRoot p
  refine ⟨fun e he => hTw _ (h1.1 e ?_), ?_⟩
  · rw [TwPrim.log_of_prj G _ _ hp]
    exact he
  · rw [← TwPrim.run_of_prj G _ _ hp]
    exact h1.2

theorem ko_laterChain (nl : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail)
    (hb : b2.tr.key = some kO) :
    KeyO G Kp (fun o : Option Tr => ∀ t, o = some t → t.key = some kO)
      (ZK60.Lib.SegmentRun.JPrivacy.QLAuth.laterChainOC (lrV2OC (L := Lq)) tags nl Gm w2Root b2 p) := by
  have h1 := KeyTailS.ht_laterChainT G (auLeaf (lrV2OC (L := Lq)).oc) tags (KeyTailS.hauS Lq tags) kO nl Gm w2Root
    b2 p hb
  have hp := SBAuS.prj_laterChainA (lrV2OC (L := Lq)) tags nl Gm w2Root b2 p
  refine ⟨fun e he => hTw _ (h1.1 e ?_), ?_⟩
  · rw [TwPrim.log_of_prj G _ _ hp]
    exact he
  · rw [← TwPrim.run_of_prj G _ _ hp]
    exact h1.2

/-- **THE BLOCK TOWER VERIFIER AT S'S LEAF**: every query at the outer transcript's key, `some kO` or a role tag key;
an accepted check returns a transcript keyed like the outer one. -/
theorem ko_tower (Gf : FirstGeo) (nl : ℕ) (src : BlockSrc) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2)
    (bytes : List UInt8) (h : Kp outer.key) :
    KeyO G Kp (fun o : Option Tr => ∀ t', o = some t' → t'.key = outer.key)
      (ZK60.Lib.SegmentRun.JPrivacy.QLFirstW.towerVerifyOC (lrV2OC (L := Lq)) tags Gf (jCfgV2 kO nl) src outer aRoot
        hRoot va vh bytes) := by
  have hO : Kp (some kO) := hTw _ (Or.inl rfl)
  unfold ZK60.Lib.SegmentRun.JPrivacy.QLFirstW.towerVerifyOC
  refine ko_jcOBind G Kp (Q1 := fun _ => True) (fun _ h' => by cases h') (fun d _ => ?_)
    (ko_of_kw G Kp (kw_allQ Kp (fun _ _ _ => trivial) (allQ_mono (fun z hz => hTw _ (Or.inr hz))
      (ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos.jcDecTowerOC_allQ _ _
        (fun x => KeyTailS.firstDecodeOC_keysQ (lrV2OC (L := Lq))
          (fun tag s b => ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS.lrV2OC_keysQ tag s b) tags Gf aRoot hRoot x)
        bytes))))
  refine ko_jcOBind G Kp (fun _ h' => by cases h') (fun r hr => ?_)
    (ko_of_kw G Kp (kw_bindBlock Kp kO outer aRoot hRoot va vh _ hO h))
  refine ko_bind G Kp (fun cx _ => ?_) (ko_of_kw G Kp (kw_context Kp kO _ r.2.1 hO))
  refine ko_jcOBind G Kp (fun _ h' => by cases h') (fun b2 hb2 => ?_) (ko_firstReplay Kp G tags kO hTw _ _ _ _ _ _ _ _ _)
  refine ko_jcOBind G Kp (fun _ h' => by cases h') (fun term _ => ?_)
    (ko_laterChain Kp G tags kO hTw _ _ _ b2 _ hb2)
  refine ko_of_kw G Kp (kw_bindRet Kp (kw_absTerm Kp r.1 term (kp_of Kp h hr)) fun t' ht' v hv => ?_)
  cases hv
  exact ht'.trans hr

end Tower

/-! ## 3. The conversion and the fourteen fields at `XsS` -/

section Fields

variable {L : ℕ}

theorem decodeBlockOC_kq (tag : MTag) (g : ZK60.Exec.Block.Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig)
    (bytes : List UInt8) : AllQ (KQ (L := L) (TagK tag))
      (ZK60.Lib.SegmentRun.JPrivacy.QLVDec.decodeBlockOC (lrV2OC (L := L)) tag g rev2 k binding start bytes) := by
  unfold ZK60.Lib.SegmentRun.JPrivacy.QLVDec.decodeBlockOC
  exact NoTrD.qvJDecode_q _ _ _ _ _ _ _ _ _ (fun m w => KeyDecS.expandOCR_keysQ (lrV2OC (L := L))
    (fun tag s b => KeyDecS.lrV2OC_keysQ tag s b) tag _ m w) bytes

/-- **S's block-frame decoder asks only at the instance's mask tag keys.** -/
theorem vDecFrameOC_kq {PB : Type} (V : ZK60.Lib.SegmentRun.JHonest.WireVerify.PublicInstance PB)
    (Pb : ℕ → ZK60.Exec.Block.BlockParams) (k : ℕ) (bytes : List UInt8) (binding start : Dig) :
    AllQ (KQ (L := L) (TagK V.maskTag))
      (ZK60.Lib.SegmentRun.JPrivacy.QLVerify.vDecFrameOC (lrV2OC (L := L)) V Pb k bytes binding start) := by
  unfold ZK60.Lib.SegmentRun.JPrivacy.QLVerify.vDecFrameOC
  split_ifs
  · exact allQ_bind (decodeBlockOC_kq _ _ _ _ binding start bytes) fun _ => trivial
  · trivial
  · trivial

/-- The census key predicate on keys. -/
def KJ (kJ : Dig) (k : Option Dig) : Prop := k ≠ some kJ

/-- **Per-oracle key facts give the triple at the key clause.** -/
theorem trpK (kJ : Dig) {F : Lg L → Prop} (hF : AppM F) {P : Lg L → Prop} {α : Type} {x : OC (QB L) Dig α}
    {Q : Lg L → α → Prop} (h : ∀ lg, P lg → ∀ G, KeyO G (KJ kJ) (Q (lg ++ (x.runLog G).2)) x) :
    TrpG (NK kJ) (fun lg => F lg ∧ P lg) x (fun lg o => F lg ∧ Q lg o) := by
  rintro G pre ⟨hFp, hP⟩
  obtain ⟨hk, hq⟩ := h pre hP G
  exact ⟨fun t ht => hk _ (List.getElem_mem ht), hF _ _ hFp, hq⟩

/-- An oracle-free key fact keeps every frame. -/
theorem trpK_allQ (kJ : Dig) {F : Lg L → Prop} (hF : AppM F) {α : Type} {x : OC (QB L) Dig α}
    (hx : AllQ (fun z : QB L => z.1 ≠ some kJ) x) : TrpG (NK kJ) F x (fun lg _ => F lg) :=
  trpG_allQ (Qp := fun z : QB L => z.1 ≠ some kJ) (fun _ _ h => h) hF x hx

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- The stage tag's Merkle queries are not at the joint key. -/
theorem mqK : ∀ q : QB Lq, MQ cfg.P₀.stageTag q → KJ cfg.P₀.jointKey q.1 :=
  fun q hq => NoTrJk.tagK_ne_joint cfg q.1 hq.2

/-- No tower-tail key of S is the joint key. -/
theorem twK_ne_joint (s : ClsStmt Hdr) :
    ∀ k, TwK (cfg.pubAt s).blockKey (cfg.pubAt s).tags k → KJ cfg.P₀.jointKey k := by
  rw [KeyTailS.pubAt_tags, KeyTailS.pubAt_blockKey]
  rintro k (rfl | ⟨r, hr⟩)
  · exact (NoTrJk.keySepJS cfg).2.2.2
  · exact NoTrJk.roleK_ne_joint cfg r k hr

/-- **ALL FOURTEEN FIELDS OF THE HASHING STEPS AT THE KEY CLAUSE** (`NoTrW.NTXG` at `NK`, `TK`, `XsS`). -/
theorem ntxK (hL20 : 2 ^ 20 ≤ Lq) (s : ClsStmt Hdr) :
    NTXG (NK cfg.P₀.jointKey) (TK cfg.P₀.jointKey) (XsS Lq cfg s) := by
  have h47 : 47 ≤ Lq := by omega
  have hT := mqK Lq cfg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun F hF t ht => posOC_trpG (trStep_key Lq cfg.P₀.jointKey) h47 hF t ht
  · intro F hF b r t
    refine trpK _ hF fun lg hP G => ko_of_kw G _ ?_
    show KeyW _ _ (jOpsOC t _)
    exact kw_mono _ (fun t' e => kp_of (KJ cfg.P₀.jointKey) hP e) (kw_ops (KJ cfg.P₀.jointKey) t _ hP)
  · intro F hF k b d s'
    refine trpK_allQ _ hF ?_
    exact allQ_mono (fun z hz => NoTrJk.tagK_ne_joint cfg z.1 hz) (vDecFrameOC_kq (cfg.pubAt s) _ k b d s')
  · intro F hF k t
    refine trpK _ hF fun lg hP G => ko_of_kw G _ ?_
    show KeyW _ _ (jOpsOC t _)
    exact kw_mono _ (fun t' e => kp_of (KJ cfg.P₀.jointKey) hP e) (kw_ops (KJ cfg.P₀.jointKey) t _ hP)
  · intro F hF b d s'
    refine trpK_allQ _ hF ?_
    exact allQ_bind (allQ_mono (fun z hz => NoTrJk.tagK_ne_joint cfg z.1 hz)
      (KeyFrS.decodeOutOC_keysQ (lrV2OC (L := Lq))
        (fun tag s b => KeyDecS.lrV2OC_keysQ tag s b) _ _ _ b d s')) fun _ => trivial
  · intro F hF k fr t
    refine trpK _ hF fun lg hP G => ko_of_kw G _ ?_
    show KeyW _ _ ((jOpsOC t _).bind fun t => .ret (some t))
    exact kw_bindRet _ (kw_ops (KJ cfg.P₀.jointKey) t _ hP) fun t' e t'' h' => by
      cases h'
      exact kp_of (KJ cfg.P₀.jointKey) hP e
  · intro F hF fr t
    refine trpK _ hF fun lg hP G => ko_of_kw G _ ?_
    show KeyW _ _ (jOpsOC t _)
    exact kw_mono _ (fun t' e => kp_of (KJ cfg.P₀.jointKey) hP e) (kw_ops (KJ cfg.P₀.jointKey) t _ hP)
  · intro F hF t
    refine trpK _ hF fun lg hP G => ko_of_kw G _ ?_
    show KeyW _ _ (ZK60.Lib.SegmentRun.JPrivacy.QLVComp.chalOC t)
    unfold ZK60.Lib.SegmentRun.JPrivacy.QLVComp.chalOC
    have hP' : KJ cfg.P₀.jointKey t.key := hP
    refine kw_bind _ (fun s1 h1 => ?_) (kw_sq _ t hP')
    refine kw_bind _ (fun s2 h2 => ?_) (kw_sq _ s1.2 (kp_of _ hP' h1))
    exact kw_bindRet _ (kw_sq _ s2.2 (kp_of _ hP' (h2.trans h1))) fun s3 h3 =>
      kp_of (KJ cfg.P₀.jointKey) hP' (h3.trans (h2.trans h1))
  · intro F hF k fr t
    refine trpK _ hF fun lg hP G => ko_of_kw G _ ?_
    show KeyW _ _ ((jOpsOC t _).bind fun t => .ret (some t))
    exact kw_bindRet _ (kw_ops (KJ cfg.P₀.jointKey) t _ hP) fun t' e t'' h' => by
      cases h'
      exact kp_of (KJ cfg.P₀.jointKey) hP e
  · intro F hF k blk fr ch t
    refine trpK _ hF fun lg hP G => ko_of_kw G _ ?_
    refine kw_bindRet _ (kw_slotsLoop (KJ cfg.P₀.jointKey) _ _ _ _ _ [] 0 _ {} [] t hP) fun x hx v hv => ?_
    rcases x with e | ⟨recs, acc, ios, t'⟩
    · cases hv
    · cases hv
      exact kp_of (KJ cfg.P₀.jointKey) hP (hx _ rfl)
  · exact NoTrM.xsS_maskVerifyK Lq cfg hL20 s
  · intro F hF a h sc pf t
    refine trpK _ hF fun lg hP G => ko_mono G _ (fun o ho t' h' => kp_of (KJ cfg.P₀.jointKey) hP (ho t' h'))
      (ko_tower _ G (cfg.pubAt s).tags (cfg.pubAt s).blockKey (twK_ne_joint cfg s) _ _ _ t _ _ _ _ _ hP)
  · intro F hF s' t
    refine trpK _ hF fun lg hP G => ko_of_kw G _ ?_
    refine kw_bindRet _ (kw_incVerify (KJ cfg.P₀.jointKey) _ cfg.P₀.stageTag hT _ _ _ _ _ _ t hP)
      fun x hx v hv => ?_
    rcases x with e | r
    · cases hv
    · cases hv
      exact kp_of (KJ cfg.P₀.jointKey) hP (hx r rfl)
  · intro F hF s' t
    refine trpK _ hF fun lg hP G => ko_of_kw G _ ?_
    refine kw_bindRet _ (kw_outcVerify (KJ cfg.P₀.jointKey) _ cfg.P₀.stageTag hT _ _ _ t hP) fun x hx v hv => ?_
    rcases x with e | r
    · cases hv
    · cases hv
      exact kp_of (KJ cfg.P₀.jointKey) hP (hx r rfl)

end Fields

/-! ## 4. The verifier's tail with its output, the prefix, the replay -/

section Replay

variable {L : ℕ} {S : Sig} (R : PureR S) (B : PureB S)

/-- **`NoTrW.kcTailOC_trpG` with the output transcript**: an accepted tail ends on a transcript meeting `Iv`. -/
theorem kcTailOC_trpGo {N : Lg L → QB L → Prop} {Iv : Lg L → S.TS → Prop} {X : StepsOC S (QB L) Dig}
    (hX : NTXG N Iv X) (hIv : ∀ lg l' t, Iv lg t → Iv (lg ++ l') t) (F : Lg L → Prop)
    (hF : AppM F) (segs : List S.Bytes) (tr0 : S.TS) (d : S.InSeg × S.Dig × S.Dig) :
    TrpG N (fun lg => F lg ∧ Iv lg tr0) (kcTailOC R B X segs tr0 d)
      (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1) := by
  have hn : ∀ lg, F lg → F lg ∧ ∀ v, (none : Option (S.TS × S.WideClaims × S.JointProof)) = some v → Iv lg v.1 :=
    fun lg h => ⟨h, fun _ hv => by cases hv⟩
  unfold kcTailOC
  refine trpG_bind (hX.bindRoot F hF _ _ tr0) fun tb => ?_
  refine trpG_obind (hX.inC F hF d.1 tb) (fun lg h => hn lg h.1) fun y => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ Iv lg y.1) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpG_obind_ret _ _ (fun lg h => hn lg h.1) fun c _ => ?_
  refine trpG_obind (ofoldM_trpG (blockStepOC R B X segs (R.state tr0)) F (fun lg st => F lg ∧ Iv lg st.1)
    (fun _ _ h => h.1) (fun st k => trpG_mono (blockStepOC_trpG R B hX hIv F hF segs (R.state tr0) st k)
      (fun _ h => h) (fun lg o h => ⟨h.1, fun v hv => ⟨h.1, h.2 v hv⟩⟩)) (y.1, c) (List.range blocks))
    (fun lg h => hn lg h.1) fun z => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ Iv lg z.1) ?_ (fun lg h => h.2 _ rfl) (fun _ _ h => h)
  have hFI : AppM (fun lg => F lg ∧ Iv lg z.1) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' z.1 h.2⟩
  refine trpG_obind_ret _ _ (fun lg h => hn lg h.1) fun rawO _ => ?_
  refine trpG_bind (hX.pos _ hFI z.1 (fun lg h => h.2)) fun p => ?_
  refine trpG_obind (hX.decodeOut _ hFI rawO _ p) (fun lg h => hn lg h.1) fun w => ?_
  refine trpG_obind (hX.outC F hF w.1 z.1) (fun lg h => hn lg h.1) fun u => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ Iv lg u.1) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpG_obind_ret _ _ (fun lg h => hn lg h.1) fun c' _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => hn lg h.1) fun cf _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => hn lg h.1) fun wc _ => ?_
  exact trpG_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv; exact h.2⟩)

/-- `jOpsOC` at the key clause, without any fit. -/
theorem trK_ops (kJ : Dig) {F : Lg L → Prop} (hF : AppM F) (t : Tr) (ops : List Op) :
    TrpG (NK kJ) (fun lg => F lg ∧ TK kJ lg t) (jOpsOC t ops)
      (fun lg t' => F lg ∧ TK kJ lg t' ∧ t'.key = t.key) := by
  refine trpK kJ hF fun lg hP G => ko_of_kw G _ ?_
  exact kw_mono _ (fun t' e => ⟨kp_of (KJ kJ) hP e, e⟩) (kw_ops (KJ kJ) t ops hP)

variable {Bytes InSeg : Type}

/-- **THE PREFIX `SBX.inPreD` AT THE KEY CLAUSE**, with a post-condition `Q` on its value: the fresh transcript
under a key other than `some kJ`, the header and the bind and IN-C operations (any sizes), the position tag and the
IN-C decoder (keeping every frame), and the continuation (from transcripts keyed outside `some kJ`). -/
theorem inPreD_trpK {β : Type} (kJ : Dig) (h47 : 47 ≤ L) (F : Lg L → Prop) (hF : AppM F)
    (domain : List UInt8) (key : Option Dig) (hk : key ≠ some kJ) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (hdec : ∀ F', AppM F' → ∀ raw s p, TrpG (NK kJ) F' (decInC raw s p) (fun lg _ => F' lg))
    (segs : List Bytes) (dflt : β) (Q : β → Prop) (hQ : Q dflt)
    (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β)
    (hcont : ∀ t0 d x, TrpG (NK kJ) (fun lg => F lg ∧ TK kJ lg t0 ∧ TK kJ lg x.1) (cont t0 d x)
      (fun lg o => F lg ∧ Q o)) :
    TrpG (NK kJ) F (inPreD domain key hdr inOps inLen stmtD0 st0 posOC decInC segs dflt cont)
      (fun lg o => F lg ∧ Q o) := by
  unfold inPreD
  refine trpG_bind (Mid := fun lg tn => F lg ∧ TK kJ lg tn)
    (trpG_mono (trpK kJ hF (P := fun _ => True) (Q := fun lg tn => TK kJ lg tn) fun _ _ G => ko_of_kw G _
      (kw_mono (KJ kJ) (fun t e => (by rw [e]; exact hk : t.key ≠ some kJ)) (kw_new (KJ kJ) domain key hk)))
      (fun lg h => ⟨h, trivial⟩) (fun _ _ h => h)) fun tn => ?_
  refine trpG_bind (trK_ops kJ hF tn hdr) fun t0 => ?_
  have hF0 : AppM (fun lg => F lg ∧ TK kJ lg t0) := fun lg l' h => ⟨hF lg l' h.1, h.2⟩
  refine trpG_mono (Pre := fun lg => F lg ∧ TK kJ lg t0) ?_ (fun lg h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)
  split
  · exact trpG_ret _ (fun lg h => ⟨h.1, hQ⟩)
  · rename_i raw0 _
    refine trpG_bind (posOC_trpG (trStep_key L kJ) h47 hF0 t0 (fun lg h => h.2)) fun p0 => ?_
    refine trpG_bind (hdec _ hF0 raw0 (st0 t0) p0) fun od => ?_
    cases od with
    | none => exact trpG_ret _ (fun lg h => ⟨h.1, hQ⟩)
    | some d =>
      refine trpG_bind (trpG_mono (trK_ops kJ hF0 t0 _) (fun lg h => ⟨h, h.2⟩) (fun _ _ h => h)) fun t1 => ?_
      exact trpG_mono (hcont t0 d (t1, _)) (fun lg h => ⟨h.1.1, h.1.2, h.2.1⟩) (fun _ _ h => h)

end Replay

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S'S REPLAY AT THE KEY CLAUSE**: from every log, no query at `some cfg.P₀.jointKey`, and every returned
transcript keyed outside it. -/
theorem preOCS_trpK (hL20 : 2 ^ 20 ≤ Lq) (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg))) (b : ClsStmt Hdr × JFrames) :
    TrpG (NK cfg.P₀.jointKey) (fun _ => True) (PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) Rp Bp) b)
      (fun _ o => True ∧ ∀ x, o = some x → x.1.key ≠ some cfg.P₀.jointKey) := by
  have h47 : 47 ≤ Lq := by omega
  unfold PreOCS
  refine inPreD_trpK cfg.P₀.jointKey h47 (fun _ => True) (fun _ _ h => h) cfg.domain cfg.key
    (NoTrJk.keySepJS cfg).2.2.1 _ _ _ _ _ (decOS Lq cfg b.1)
    (fun F' hF' raw s p => trpK_allQ _ hF' (allQ_mono (fun z hz => NoTrJk.tagK_ne_joint cfg z.1 hz)
      (KeyDecS.decOS_keysQ Lq cfg b.1 raw s p))) b.2 none _ (fun x hx => by cases hx) _ ?_
  intro t0 d x
  refine trpG_bind (Mid := fun lg z => True ∧ TK cfg.P₀.jointKey lg z.1) ?_
    fun z => trpG_ret _ (fun lg h => ⟨trivial, fun y hy => by cases hy; exact h.2⟩)
  unfold kcS
  refine trpG_bind (trpG_mono (kcTailOC_trpGo (Rp b.1) (Bp b.1) (ntxK Lq cfg hL20 b.1) (fun _ _ _ h => h)
    (fun lg => True ∧ TK cfg.P₀.jointKey lg t0) (fun _ _ h => h) b.2 t0 d) (fun lg h => ⟨⟨trivial, h.2.1⟩, h.2.1⟩)
    (fun _ _ h => h)) fun o => trpG_ret _ ?_
  intro lg h
  refine ⟨trivial, ?_⟩
  rcases o with _ | v
  · exact h.1.2
  · exact h.2 v rfl

/-- **`hPreK` AT S** (`SBCz.J7CenOpZ.hPreK`): no query of S's replay is asked at the census key. -/
theorem hPreK_S (hL20 : 2 ^ 20 ≤ Lq) (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg))) :
    ∀ b G, ∀ e ∈ ((PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) Rp Bp) b).runLog G).2, e.1.1 ≠ some cfg.P₀.jointKey := by
  intro b G e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have := (preOCS_trpK Lq cfg hL20 Rp Bp b G [] trivial).1 i hi
  exact this

/-- **`hPreT` AT S** (`SBCz.J7CenOpZ.hPreT`): no transcript S's replay returns is keyed by the census key. -/
theorem hPreT_S (hL20 : 2 ^ 20 ≤ Lq) (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg))) :
    ∀ b G x, (PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) Rp Bp) b).run G = some x → x.1.key ≠ some cfg.P₀.jointKey :=
  fun b G x hx => (preOCS_trpK Lq cfg hL20 Rp Bp b G [] trivial).2.2 x hx

end AtS

/-! ## 5. Non-vacuity -/

section NonVac

/-- The zero oracle. -/
def G0 : QB 64 → Dig := fun _ => zeroDig

theorem fx_ko : KeyO G0 (fun k => k = none) (fun t : Tr => t.key = none) (jcNewOC (L := 64) [] none) ∧
    ((jcNewOC (L := 64) [] none).runLog G0).2 ≠ [] := by
  refine ⟨ko_of_kw G0 _ (kw_new _ [] none rfl), ?_⟩
  unfold jcNewOC
  rw [dif_pos (by decide)]
  simp [OC.runLog]

theorem fx_ko_fail : ¬ KeyO G0 (fun k => k ≠ none) (fun _ : Tr => True) (jcNewOC (L := 64) [] none) := by
  intro h
  unfold jcNewOC at h
  rw [dif_pos (by decide)] at h
  have h1 := h.1
  simp [OC.runLog] at h1

/-- Honest: a fresh transcript keyed `none` asks a nonempty log keyed `none` at the zero oracle; control: not outside
`none`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (KeyO G0 (fun k => k = none) (fun t : Tr => t.key = none) (jcNewOC (L := 64) [] none) ∧
    ((jcNewOC (L := 64) [] none).runLog G0).2 ≠ []) ∧
    ¬ KeyO G0 (fun k => k ≠ none) (fun _ : Tr => True) (jcNewOC (L := 64) [] none)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, fx_ko, fx_ko_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedKT
