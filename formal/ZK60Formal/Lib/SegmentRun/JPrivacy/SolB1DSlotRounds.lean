/-
Original fixed-program round words from the current native mask and slot polynomial.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DMidCode
import ZK60Formal.Lib.SegmentRun.JHonest.MaskTrueJ

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotRounds

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound
open ZK60.HonestShield ZK60.HonestOpen ZK60.HonestClassify ZK60.ZKHonest ZK60.ProtocolClassify
open ZK60.Circuit (GF)
open ZK60.ZKW16 ZK60.ZKLinks
open ZK60.J (Lane)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMProof (nativeMTable)

/-- Pull an original polynomial to an equal segment variable count. -/
def pullSlotFun {N n : ℕ} (h : N = n + 1) (f : (Fin N → shdP_K) → shdP_K) :
    (Fin (n + 1) → shdP_K) → shdP_K := fun x => f (fun i => x (Fin.cast h i))

/-- Reindexing the SAME mask polynomial along a dimension equality. -/
theorem mask_pull_count {N n : ℕ} (h : N = n + 1) (rows : ℕ → ℕ → shdP_K) (s d : ℕ)
    (x : Fin (n + 1) → shdP_K) :
    Link.maskPoly rows s N d (fun i => x (Fin.cast h i)) = Link.maskPoly rows s (n + 1) d x := by
  subst h
  rfl

/-- The CURRENT committed-word reading at every segment's own mask table
is its original native CFS polynomial, at every evaluation vector. -/
theorem native_segment_mask (seg : Fin 28) (c : SegL2Coins GF shdP_K (shdP_L2Spec seg))
    (t : Fin (shdSegNS seg)) :
    Link.maskPoly (ConcreteSlots.committedMaskWords shdP_U (nativeMTable seg c)) t.val
      ((shdP_L2Spec seg).n t + 1) ((shdP_L2Spec seg).d t) = Hiding.cfsEval (c.1.1 t) := by
  have hW : ((shdP_L2Spec seg).n t + 1) * (shdP_L2Spec seg).d t + 2 ≤ 512 := by
    have h := (shdP_L2_slot_bounds seg t).2.2.2
    change (((shdP_L2Spec seg).n t + 1) * (shdP_L2Spec seg).d t + 2) + 256 ≤ 512 at h
    omega
  have he : ConcreteSlots.committedMaskWords shdP_U (nativeMTable seg c) =
      MaskWordsBridge.evalMaskWords shdP_U MaskWordsBridge.omegaK (nativeMTable seg c) :=
    funext₂ fun i j => MaskWordsBridge.committedMaskWords_eq_evalMaskWords _ i j
  rw [he]
  funext x
  exact (MaskWordsBridge.maskPoly_evalMaskWords (shdSegNS seg) (packSegMA seg c)
    (c.1.2.2.1 true) (c.1.2.2.1 false) (c.1.2.2.2 true) (c.1.2.2.2 false) (extSalt c.2)
    t.val _ _ t.isLt hW x).trans (congrFun (maskPoly_packSegMA_eq_cfsEval seg c t) x)

/-- The same native mask fact at an original stage's actual dimensions. -/
theorem native_mask_at_stage (seg : Fin 28) (c : SegL2Coins GF shdP_K (shdP_L2Spec seg))
    (t : Fin (shdSegNS seg)) (P : BlockParams)
    (hn : slotN P t.val = (shdP_L2Spec seg).n t + 1) (hd : slotD P t.val = (shdP_L2Spec seg).d t)
    (x : Fin ((shdP_L2Spec seg).n t + 1) → shdP_K) :
    Link.maskPoly (ConcreteSlots.committedMaskWords shdP_U (nativeMTable seg c)) t.val
      (slotN P t.val) (slotD P t.val) (fun i => x (Fin.cast hn i)) = Hiding.cfsEval (c.1.1 t) x := by
  rw [hd,mask_pull_count hn]
  exact congrFun (native_segment_mask seg c t) x

/-- Equal variable and degree indices transport the original honest writer
without changing any emitted round word or transcript input. -/
theorem honest_rounds_pull {N n d e L : ℕ} (hn : N = n + 1) (hd : d = e)
    (hL : 2 ^ 20 ≤ L) (key : Option Dig) (f : (Fin N → shdP_K) → shdP_K)
    (tr : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((scProveFixedProg L hL key N true (honestW shdP_U shdP_hbij d N f) tr).res H u base).1 =
      ((scProveFixedProg L hL key (n + 1) true
        (honestW shdP_U shdP_hbij e (n + 1) (pullSlotFun hn f)) tr).res H u base).1 := by
  subst hn
  subst hd
  rfl

/-- Exact original round-word recovery at CURRENT slotData and native mask
coins. The polynomial is the actual installed slotPolynomial, reindexed
only by its geometry equality; no strategy or mask-equality premise. -/
theorem native_slot_round_words {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (seg : Fin 28) (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (t : Fin (shdSegNS seg)) (P : BlockParams)
    (hn : slotN P t.val = (shdP_L2Spec seg).n t + 1) (hd : slotD P t.val = (shdP_L2Spec seg).d t)
    (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (select : ℕ → Option Lane) (plane : Lane → List Fp)
    (pair : Fp2) (hist : Hist) (acc : Acc) (df : SlotDef) (ch : Fp2)
    (hf : IndDegLE ((shdP_L2Spec seg).d t)
      (pullSlotFun hn (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select t.val) plane pair t.val df)))
    (tr : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let f := pullSlotFun hn (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select t.val) plane pair t.val df)
    let rho : Fin ((shdP_L2Spec seg).n t + 1) → shdP_K := fun j =>
      (challengeFp2Of (u (base + 2 * j.val + 1))).toK shdP_U
    let sv := slotView (maskedOfKind (shdSegKind seg t))
      (honestCo ((shdP_L2Spec seg).d t) ((shdP_L2Spec seg).n t) f rho) (ch.toK shdP_U) rho (c.1.1 t)
    ((scProveFixedProg L hL key (slotN P t.val) true
      ((ConcreteSlots.slotData shdP_U shdP_hbij P assign select plane (nativeMTable seg c) pair).strat
        t.val hist acc df ch) tr).res H u base).1 =
      List.ofFn (fun j : Fin ((shdP_L2Spec seg).n t + 1) => List.ofFn fun e : Fin ((shdP_L2Spec seg).d t + 1) =>
        ofK shdP_U shdP_hbij (Hiding.peval (sv.2.1 j) (e.val : shdP_K))) := by
  intro f rho sv
  let F : (Fin (slotN P t.val) → shdP_K) → shdP_K := fun x =>
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select t.val) plane pair t.val df x +
      ch.toK shdP_U * Link.maskPoly (ConcreteSlots.committedMaskWords shdP_U (nativeMTable seg c))
        t.val (slotN P t.val) (slotD P t.val) x
  have hs : (ConcreteSlots.slotData shdP_U shdP_hbij P assign select plane (nativeMTable seg c) pair).strat
      t.val hist acc df ch = honestW shdP_U shdP_hbij (slotD P t.val) (slotN P t.val) F := rfl
  have hF : pullSlotFun hn F = fun x => f x + ch.toK shdP_U * Hiding.cfsEval (c.1.1 t) x := by
    funext x
    dsimp only [pullSlotFun,F,f]
    rw [native_mask_at_stage seg c t P hn hd x]
  rw [hs,honest_rounds_pull hn hd,hF]
  exact scProve_honestW_eq_of_slotView (shdP_L2_slot_bounds seg t).1 (shdP_L2_slot_bounds seg t).2.2.1
    (maskedOfKind (shdSegKind seg t)) f hf (ch.toK shdP_U) (c.1.1 t) L hL key H u tr base

/-- Exact finite challenge vector at an original slot's own sumcheck base. -/
theorem original_round_rhos (P : BlockParams) (s n : ℕ) (hn : slotN P s = n + 1)
    (u : ℕ → Dig) (base : ℕ) :
    (fun j : Fin (n + 1) => (challengeFp2Of (u (base + P.draws s + 3 + 2 * j.val + 1))).toK shdP_U) =
      vecK shdP_U (n + 1) (ZkSD2Acc.slotRhoFull P u base s) := by
  funext j
  have hj : j.val < slotN P s := by have := j.isLt; omega
  unfold vecK ZkSD2Acc.slotRhoFull
  rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,List.getElem_range]
  rfl

/-- The field view's exact native round words, with canonical word encoding. -/
noncomputable def segmentRoundWords (seg : Fin 28) (t : Fin (shdSegNS seg))
    (f : (Fin ((shdP_L2Spec seg).n t + 1) → shdP_K) → shdP_K)
    (ch : shdP_K) (rho : Fin ((shdP_L2Spec seg).n t + 1) → shdP_K)
    (a : Hiding.CfsCoeffs shdP_K ((shdP_L2Spec seg).n t) ((shdP_L2Spec seg).d t)) : List (List Fp2) :=
  let sv := slotView (maskedOfKind (shdSegKind seg t)) (honestCo ((shdP_L2Spec seg).d t) ((shdP_L2Spec seg).n t) f rho) ch rho a
  List.ofFn (fun j : Fin ((shdP_L2Spec seg).n t + 1) => List.ofFn fun e : Fin ((shdP_L2Spec seg).d t + 1) =>
    ofK shdP_U shdP_hbij (Hiding.peval (sv.2.1 j) (e.val : shdP_K)))

/-- Original fixed slot success identifies the exact original sumcheck
writer, rather than an independently evaluated or ordinary-oracle run. -/
theorem original_slot_rounds {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (seg : Fin 28) (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (t : Fin (shdSegNS seg)) (P : BlockParams)
    (hn : slotN P t.val = (shdP_L2Spec seg).n t + 1) (hd : slotD P t.val = (shdP_L2Spec seg).d t)
    (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (select : ℕ → Option Lane) (plane : Lane → List Fp)
    (pair : Fp2) (hist : Hist) (acc : Acc) (df : SlotDef) (tr : Tr) (active : Bool)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (sp : SlotProof) (rec : SlotRec) (out : Acc)
    (hdef : P.define t.val hist (ZkSD2Def.slotDr P u base t.val) = .ok df)
    (hf : IndDegLE ((shdP_L2Spec seg).d t)
      (pullSlotFun hn (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select t.val) plane pair t.val df)))
    (hs : ((slotProveFixedProg L hL key P (ConcreteSlots.slotData shdP_U shdP_hbij P assign select plane
      (nativeMTable seg c) pair) t.val active hist acc tr).res H u base).1 = some (sp,rec,out)) :
    sp.rounds = segmentRoundWords seg t
      (pullSlotFun hn (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select t.val) plane pair t.val df))
      ((challengeFp2Of (u (base + P.draws t.val + 1))).toK shdP_U)
      (vecK shdP_U ((shdP_L2Spec seg).n t + 1) (ZkSD2Acc.slotRhoFull P u base t.val)) (c.1.1 t) := by
  obtain ⟨df',vals,_,_,hd',_,_,_,_,_,_,_,_,_,_,hr,_,_⟩ := slotProveFixedProg_res_some L hL key P
    (ConcreteSlots.slotData shdP_U shdP_hbij P assign select plane (nativeMTable seg c) pair)
    t.val active hist acc tr H u base sp rec out hs
  have he : df' = df := Except.ok.inj (hd'.symm.trans hdef)
  subst df'
  have hw := native_slot_round_words hL key seg c t P hn hd assign select plane pair hist acc df
    (challengeFp2Of (u (base + P.draws t.val + 1))) hf ⟨u (base + P.draws t.val + 2),0,key⟩ H u (base + P.draws t.val + 3)
  dsimp only at hw
  have hrv := original_round_rhos P t.val _ hn u base
  have hrv' : (fun j : Fin ((shdP_L2Spec seg).n t + 1) =>
      (challengeFp2Of (u (base + P.draws t.val + 3 + 2 * j.val + 1))).toK shdP_U) = _ := hrv
  have hv := hw
  change _ = segmentRoundWords seg t _ ((challengeFp2Of (u (base + P.draws t.val + 1))).toK shdP_U)
    (fun j => (challengeFp2Of (u (base + P.draws t.val + 3 + 2 * j.val + 1))).toK shdP_U) (c.1.1 t) at hv
  rw [hrv'] at hv
  exact hr.trans hv

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incBp incEl incB0 incDfU incAsgL1 incPlaneL1 incPairL1 incFL1)

/-- Round-word getter used by a pure builder on the retained Level-2 view. -/
noncomputable def roundWordsOfView (seg : Fin 28) (t : Fin (shdSegNS seg)) {q : ℕ}
    (vv : SegL2View GF shdP_K (shdP_L2Spec seg) q) : List (List Fp2) :=
  List.ofFn (fun j : Fin ((shdP_L2Spec seg).n t + 1) => List.ofFn fun e : Fin ((shdP_L2Spec seg).d t + 1) =>
    ofK shdP_U shdP_hbij (Hiding.peval ((vv.1.1 t).2.1 j) (e.val : shdP_K)))

/-- The round getter sees exactly the EXISTING segment data's native view. -/
theorem round_words_segment_view {Dt O V : Type} {X : Dt → O → V} {q : ℕ}
    (seg : Fin 28) (nu : ShdHostCoeffs shdP_K)
    (D : ShdSegL2Data GF shdP_K Dt O V X (shdSegKind seg) (shdSegHosts nu seg) shdP_U 7 (shdP_L2Spec seg) q)
    (y : Dt) (w : O) (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (t : Fin (shdSegNS seg)) :
    roundWordsOfView seg t (D.view y w c) = segmentRoundWords seg t (D.f y w t) (D.c t) (D.ρ t) (c.1.1 t) := rfl

/-- The selected wrapper preserves the actual scalar and round writer;
only the terminal-word callback is replaced. -/
theorem owned_scalar_strat (P : BlockParams) (D : Fp2 → SlotData P) (lane : Lane) (plane : List Fp) (pair : Fp2) :
    (OwnedSlot.ownSlotData P D lane plane pair).scalar = (D pair).scalar ∧
      (OwnedSlot.ownSlotData P D lane plane pair).strat = (D pair).strat := ⟨rfl,rfl⟩

variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Theta R) (vd : ℕ) {L : ℕ} (hL : 2 ^ 20 ≤ L)
  (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
  (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (v : Fin ZK60.Lib.SegmentRun.JPrivacy.Schedule.jZKShape.pts → Dig)
  (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
  (hPins : JConfigPinsS R cfg)

variable {rJV : JJointFirstRung} {tJV : JJointTailChain}
  {rBV : Fin ZK60.J.blocks → JBlkFirstRung} {tBV : Fin ZK60.J.blocks → JBlkTailChain}

/-- IN-C's whole unmasked polynomial ignores Level-2 table coins. -/
theorem input_poly_l2 (a b : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩))
    (u : ℕ → Dig) (y : AdmissibleFor R vd) (w : JNativeL1Coins jInstalledEpSpec rJV tJV rBV tBV)
    (t : Fin (shdSegNS ⟨0,by decide⟩)) :
    incFL1 hR hW hIn cfg hPins dBase a vd u y w t = incFL1 hR hW hIn cfg hPins dBase b vd u y w t := by
  have hr : incAsgL1 cfg dBase a vd y w u = incAsgL1 cfg dBase b vd y w u := rfl
  unfold ZkSD2IncF.incFL1 ZkSD2IncF.incPolyL1
  rw [hr]

include ha hx0 in
/-- At the installed IN-C objects, every original native sumcheck round
is the EXISTING D2 input polynomial's view word at the exact public
challenges. All degree/mask/strategy/point laws are discharged here. -/
theorem input_answer_rounds (y : AdmissibleFor R vd) (w : JNativeL1Coins jInstalledEpSpec rJV tJV rBV tBV)
    (c cRef : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (t : Fin (shdSegNS ⟨0,by decide⟩))
    (hist : Hist) (acc : Acc) (tr : Tr) (H : QB L → Dig) :
    let u := extend v
    let P := atLog (incBp cfg vd u) (incEl cfg vd t.val)
    let b := incB0 + slotsFixedLen (incBp cfg vd u) 0 t.val
    let f := incFL1 hR hW hIn cfg hPins dBase cRef vd u y w t
    ((scProveFixedProg L hL B1SliceCore.JTrTag.stage.key (slotN P t.val) true
      ((ConcreteSlots.slotData shdP_U shdP_hbij P (fun _ => incAsgL1 cfg dBase c vd y w u)
        ZK60.J.Run.jIncSel (incPlaneL1 hR hW hIn vd y w) (nativeMTable ⟨0,by decide⟩ c) (incPairL1 w)).strat
        t.val hist acc (incDfU cfg vd u t.val) (ZkSD2Rd.segCs u ⟨0,by decide⟩ t)) tr).res H u (b + P.draws t.val + 3)).1 =
      segmentRoundWords ⟨0,by decide⟩ t f ((ZkSD2Rd.segCs u ⟨0,by decide⟩ t).toK shdP_U)
        (vecK shdP_U ((shdP_L2Spec ⟨0,by decide⟩).n t + 1) (ZkSD2Rd.segRhos u ⟨0,by decide⟩ t)) (c.1.1 t) := by
  intro u P b f
  have hn := ZkSD2IncF.incN_eq cfg hPins vd u t
  have hd : slotD P t.val = (shdP_L2Spec ⟨0,by decide⟩).d t := by
    have hs := B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg vd) (incCtx (incCfg cfg vd).input.pub (ZkSD2IncF.incChU u))
    change (slotShape (incBp cfg vd u) t.val).2.2 = _
    rw [stg_slotShape hs]
    fin_cases t <;> decide
  obtain ⟨hbad,hdef⟩ := ZkSD2IncF.inc_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0
    rJ tJ rB tB v ha vd y
  have hf := (ZkSD2IncF.incFL1_facts hR hW hIn cfg hPins dBase c vd u hbad hdef y w t).1
  have hw := native_slot_round_words hL B1SliceCore.JTrTag.stage.key ⟨0,by decide⟩ c t P hn hd
    (fun _ => incAsgL1 cfg dBase c vd y w u) ZK60.J.Run.jIncSel (incPlaneL1 hR hW hIn vd y w) (incPairL1 w)
    hist acc (incDfU cfg vd u t.val) (ZkSD2Rd.segCs u ⟨0,by decide⟩ t) hf tr H u (b + P.draws t.val + 3)
  dsimp only at hw
  change _ = segmentRoundWords ⟨0,by decide⟩ t (incFL1 hR hW hIn cfg hPins dBase c vd u y w t)
    ((ZkSD2Rd.segCs u ⟨0,by decide⟩ t).toK shdP_U)
    (fun j => (challengeFp2Of (u (b + P.draws t.val + 3 + 2 * j.val + 1))).toK shdP_U) (c.1.1 t) at hw
  have hlist : ZkSD2Acc.slotRhoFull P u b t.val = ZkSD2Rd.segRhos u ⟨0,by decide⟩ t :=
    (SolB1DMaskCode.slot_rhos_atLog (incBp cfg vd u) (incEl cfg vd t.val) u b t.val).trans
      (SolB1DMaskCode.input_code_rhos cfg vd u t)
  have hp := (original_round_rhos P t.val _ hn u b).trans (congrArg (vecK shdP_U _) hlist)
  rw [hp,input_poly_l2 cfg vd hR hW hIn dBase hPins c cRef u y w t] at hw
  exact hw

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outBp outB0 outDfU outAsgL1 outPlaneL1 outFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg blkB0 blkDfU blkHistU blkW blkPlaneL1 pairAt drL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (blkFL1)

/-- OUT-C's whole unmasked polynomial ignores Level-2 table coins. -/
theorem output_poly_l2 (a b : ShdL2Coins GF shdP_K shdP_L2Spec) (u : ℕ → Dig) (y : AdmissibleFor R vd)
    (w : JNativeL1Coins jInstalledEpSpec rJV tJV rBV tBV) (t : Fin (shdSegNS ⟨27,by decide⟩)) :
    outFL1 hR hW hIn hOut cfg dBase a vd u y w t = outFL1 hR hW hIn hOut cfg dBase b vd u y w t := by
  have hr : outAsgL1 hOut dBase a vd y w u = outAsgL1 hOut dBase b vd y w u := rfl
  unfold ZkSD2OutF.outFL1 ZkSD2OutF.outPolyL1
  rw [hr]

include ha hx0 in
/-- Exact installed OUT-C round words against D2's fixed Level-2 source
coins, with the original mask coins and every exact public challenge. -/
theorem output_answer_rounds (y : AdmissibleFor R vd) (w : JNativeL1Coins jInstalledEpSpec rJV tJV rBV tBV)
    (a bRef : ShdL2Coins GF shdP_K shdP_L2Spec) (t : Fin (shdSegNS ⟨27,by decide⟩))
    (hist : Hist) (acc : Acc) (tr : Tr) (H : QB L → Dig) :
    let u := extend v
    let P := atLog (outBp cfg vd) (outBp cfg vd).endpointLogN
    let b := outB0 + slotsFixedLen (outBp cfg vd) 0 t.val
    let c := a ⟨27,by decide⟩
    let f := outFL1 hR hW hIn hOut cfg dBase bRef vd u y w t
    ((scProveFixedProg L hL B1SliceCore.JTrTag.stage.key (slotN P t.val) true
      ((ConcreteSlots.slotData shdP_U shdP_hbij P (fun _ => outAsgL1 hOut dBase a vd y w u)
        ZK60.J.Run.jOutcSel (outPlaneL1 hR hW hIn vd y w) (nativeMTable ⟨27,by decide⟩ c)
        (pairAt w .outC (ZK60.J.Run.jOutcSel t.val))).strat
        t.val hist acc (outDfU cfg vd u t.val) (ZkSD2Rd.segCs u ⟨27,by decide⟩ t)) tr).res H u (b + P.draws t.val + 3)).1 =
      segmentRoundWords ⟨27,by decide⟩ t f ((ZkSD2Rd.segCs u ⟨27,by decide⟩ t).toK shdP_U)
        (vecK shdP_U ((shdP_L2Spec ⟨27,by decide⟩).n t + 1) (ZkSD2Rd.segRhos u ⟨27,by decide⟩ t)) (c.1.1 t) := by
  intro u P b c f
  have hn := ZkSD2OutF.outN_eq (dInstStatic cfg vd) (outBp cfg vd).endpointLogN t
  have hd := ZkSD2OutF.outD_eq (dInstStatic cfg vd) t
  obtain ⟨hbad,hdef⟩ := ZkSD2OutF.out_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0
    rJ tJ rB tB v ha vd y
  have hf := (ZkSD2OutF.outFL1_facts hR hW hIn hOut cfg dBase a vd u hbad hdef y w t).1
  have hw := native_slot_round_words hL B1SliceCore.JTrTag.stage.key ⟨27,by decide⟩ c t P hn hd
    (fun _ => outAsgL1 hOut dBase a vd y w u) ZK60.J.Run.jOutcSel (outPlaneL1 hR hW hIn vd y w)
    (pairAt w .outC (ZK60.J.Run.jOutcSel t.val)) hist acc (outDfU cfg vd u t.val)
    (ZkSD2Rd.segCs u ⟨27,by decide⟩ t) hf tr H u (b + P.draws t.val + 3)
  dsimp only at hw
  change _ = segmentRoundWords ⟨27,by decide⟩ t (outFL1 hR hW hIn hOut cfg dBase a vd u y w t)
    ((ZkSD2Rd.segCs u ⟨27,by decide⟩ t).toK shdP_U)
    (fun j => (challengeFp2Of (u (b + P.draws t.val + 3 + 2 * j.val + 1))).toK shdP_U) (c.1.1 t) at hw
  have hlist : ZkSD2Acc.slotRhoFull P u b t.val = ZkSD2Rd.segRhos u ⟨27,by decide⟩ t :=
    (SolB1DMaskCode.slot_rhos_atLog (outBp cfg vd) (outBp cfg vd).endpointLogN u b t.val).trans
      (SolB1DHostCode.output_code_rhos cfg vd u t)
  have hp := (original_round_rhos P t.val _ hn u b).trans (congrArg (vecK shdP_U _) hlist)
  rw [hp,output_poly_l2 cfg vd hR hW hIn hOut dBase a bRef u y w t] at hw
  exact hw

include ha hx0 in
/-- Exact installed BLOCK round words against D2's fixed source coins.
The whole BLK-L2 law is USED, not replaced by claim-point equality. -/
theorem block_answer_rounds (y : AdmissibleFor R vd) (w : JNativeL1Coins jInstalledEpSpec rJV tJV rBV tBV)
    (a bRef : ShdL2Coins GF shdP_K shdP_L2Spec) (k : Fin ZK60.J.blocks) (t : Fin (shdSegNS (blkSeg k)))
    (acc : Acc) (tr : Tr) (H : QB L → Dig) :
    let u := extend v
    let P := atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN
    let b := blkB0 k + slotsFixedLen ((incCfg cfg vd).middle k) 0 t.val
    let c := a (blkSeg k)
    let f := blkFL1 hR hW hIn cfg dBase bRef vd u y w k t
    ((scProveFixedProg L hL B1SliceCore.JTrTag.stage.key (slotN P t.val) true
      ((ConcreteSlots.slotData shdP_U shdP_hbij P (fun hist => BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k)
          ((drL1 dBase a w).block k) ((drL1 dBase a w).compact k) hist)
        (ZK60.J.Blk.selected k.val) (blkPlaneL1 hR hW hIn vd y w k) (nativeMTable (blkSeg k) c)
        (pairAt w (.block k.val) (ZK60.J.Blk.selected k.val t.val))).strat
        t.val (blkHistU cfg vd u k t.val) acc (blkDfU cfg vd u k t.val) (ZkSD2Rd.segCs u (blkSeg k) t)) tr).res H u
        (b + P.draws t.val + 3)).1 =
      segmentRoundWords (blkSeg k) t f ((ZkSD2Rd.segCs u (blkSeg k) t).toK shdP_U)
        (vecK shdP_U ((shdP_L2Spec (blkSeg k)).n t + 1) (ZkSD2Rd.segRhos u (blkSeg k) t)) (c.1.1 t) := by
  intro u P b c f
  have hn := ZkSD2BlkG.blkN_eq (dInstStatic cfg vd) k ((incCfg cfg vd).middle k).endpointLogN t
  have hd := ZkSD2BlkG.blkD_eq (dInstStatic cfg vd) k t
  obtain ⟨hbad,hdef⟩ := ZkSD2BlkH.blk_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0
    rJ tJ rB tB v ha vd y k
  have hf := (ZkSD2BlkS.blkFL1_facts hR hW hIn cfg dBase a vd u k hbad hdef y w t).1
  have hw := native_slot_round_words hL B1SliceCore.JTrTag.stage.key (blkSeg k) c t P hn hd
    (fun hist => BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k) ((drL1 dBase a w).block k) ((drL1 dBase a w).compact k) hist)
    (ZK60.J.Blk.selected k.val) (blkPlaneL1 hR hW hIn vd y w k) (pairAt w (.block k.val) (ZK60.J.Blk.selected k.val t.val))
    (blkHistU cfg vd u k t.val) acc (blkDfU cfg vd u k t.val) (ZkSD2Rd.segCs u (blkSeg k) t) hf tr H u (b + P.draws t.val + 3)
  dsimp only at hw
  change _ = segmentRoundWords (blkSeg k) t (blkFL1 hR hW hIn cfg dBase a vd u y w k t)
    ((ZkSD2Rd.segCs u (blkSeg k) t).toK shdP_U)
    (fun j => (challengeFp2Of (u (b + P.draws t.val + 3 + 2 * j.val + 1))).toK shdP_U) (c.1.1 t) at hw
  have hlist : ZkSD2Acc.slotRhoFull P u b t.val = ZkSD2Rd.segRhos u (blkSeg k) t :=
    (SolB1DMaskCode.slot_rhos_atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN u b t.val).trans
      (SolB1DMidCode.middle_code_rhos cfg vd u k t)
  have hp := (original_round_rhos P t.val _ hn u b).trans (congrArg (vecK shdP_U _) hlist)
  rw [hp,ZkSD2BlkL2.blkFL1_l2 hR hW hIn cfg dBase a bRef vd u y w k t] at hw
  exact hw

/-- Native input slot geometry for the original-writer control. -/
def roundNVP : BlockParams := ZkSD2Code.specBP ⟨0,by decide⟩
def roundNVDf : SlotDef := ⟨[],fun _ => Fp2.zero,[]⟩

noncomputable def roundNVOut (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (u : ℕ → Dig) : List (List Fp2) :=
  ((scProveFixedProg (2^20) (by decide) none (slotN roundNVP 0) true
    ((ConcreteSlots.slotData shdP_U shdP_hbij roundNVP (fun _ _ _ => 0) (fun _ => none) (fun _ => [])
      (nativeMTable ⟨0,by decide⟩ c) Fp2.zero).strat 0 ⟨Fp2.zero,Fp2.zero,Fp2.zero,[]⟩ {} roundNVDf Fp2.one)
    ⟨zeroDig,0,none⟩).res (fun _ => zeroDig) u 0).1

noncomputable def roundNVWords (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (u : ℕ → Dig) : List (List Fp2) :=
  segmentRoundWords ⟨0,by decide⟩ ⟨0,by decide⟩ (fun _ => 0) 1
    (fun j => (challengeFp2Of (u (0 + 2 * j.val + 1))).toK shdP_U) (c.1.1 ⟨0,by decide⟩)

/-- The fixture runs the actual current native writer, at EVERY mask coin
and answer vector, and recovers every canonical round coefficient. -/
theorem round_nv_native (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (u : ℕ → Dig) :
    roundNVOut c u = roundNVWords c u := by
  have hn : slotN roundNVP 0 = (shdP_L2Spec ⟨0,by decide⟩).n ⟨0,by decide⟩ + 1 := by decide
  have hd : slotD roundNVP 0 = (shdP_L2Spec ⟨0,by decide⟩).d ⟨0,by decide⟩ := by decide
  have hz : pullSlotFun hn (ConcreteSlots.slotPolynomial shdP_U shdP_hbij roundNVP (fun _ _ => 0) none
      (fun _ => []) Fp2.zero 0 roundNVDf) = fun _ => 0 := by
    funext x
    change Fp2.zero.toK shdP_U = 0
    exact Fp2.toK_zero _
  have hf : IndDegLE ((shdP_L2Spec ⟨0,by decide⟩).d ⟨0,by decide⟩)
      (pullSlotFun hn (ConcreteSlots.slotPolynomial shdP_U shdP_hbij roundNVP (fun _ _ => 0) none
        (fun _ => []) Fp2.zero 0 roundNVDf)) := by
    rw [hz]
    intro i x
    refine ⟨0,by simp,?_⟩
    intro z
    simp
  have h := native_slot_round_words (L := 2^20) (by decide) none ⟨0,by decide⟩ c ⟨0,by decide⟩ roundNVP hn hd
    (fun _ _ _ => 0) (fun _ => none) (fun _ => []) Fp2.zero ⟨Fp2.zero,Fp2.zero,Fp2.zero,[]⟩ {} roundNVDf Fp2.one hf
    ⟨zeroDig,0,none⟩ (fun _ => zeroDig) u 0
  dsimp only at h
  rw [hz,Fp2.toK_one] at h
  exact h

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = (shdP_L2Spec ⟨0,by decide⟩).n ⟨0,by decide⟩ + 1
  honestAccepts n := ∀ c u, roundNVOut c u = roundNVWords c u ∧ (roundNVOut c u).length = n

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨((shdP_L2Spec ⟨0,by decide⟩).n ⟨0,by decide⟩ + 1 : ℕ),rfl,?_⟩
  intro c u
  refine ⟨round_nv_native c u,?_⟩
  rw [round_nv_native]
  exact List.length_ofFn

/-- Dropping every round fails the original native writer's wire geometry. -/
theorem nonVacuity_discriminates (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (u : ℕ → Dig) :
    roundNVOut c u ≠ [] := by
  intro h
  have hl := congrArg List.length ((round_nv_native c u).symm.trans h)
  change (List.ofFn _).length = 0 at hl
  rw [List.length_ofFn] at hl
  omega

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotRounds
