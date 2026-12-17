/-
Native scalar words from the same slot views, mask coins and preceding-slot challenges.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DSlotTerms

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotScalar

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound
open ZK60.HonestShield ZK60.HonestOpen ZK60.HonestClassify ZK60.ProtocolClassify
open ZK60.Circuit (GF)
open ZK60.ZKW16 ZK60.ZKLinks
open ZK60.J (Lane)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMProof (nativeMTable)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotRounds (pullSlotFun native_mask_at_stage)

/-- The original sum over the cube is invariant under an equal variable count. -/
theorem cubeSum_pullSlotFun {m n : ℕ} (h : m = n + 1) (f : (Fin m → shdP_K) → shdP_K) :
    cubeSum (pullSlotFun h f) = cubeSum f := by
  subst h
  rfl

/-- The sum of the CURRENT native committed mask is the original CFS total. -/
theorem native_mask_total (seg : Fin 28) (c : SegL2Coins GF shdP_K (shdP_L2Spec seg))
    (P : BlockParams) (t : Fin (shdSegNS seg))
    (hn : slotN P t.val = (shdP_L2Spec seg).n t + 1) (hd : slotD P t.val = (shdP_L2Spec seg).d t) :
    cubeSum (Link.maskPoly (ConcreteSlots.committedMaskWords shdP_U (nativeMTable seg c)) t.val
      (slotN P t.val) (slotD P t.val)) = Hiding.cfsTotal (c.1.1 t) := by
  have he : pullSlotFun hn (Link.maskPoly (ConcreteSlots.committedMaskWords shdP_U (nativeMTable seg c)) t.val
      (slotN P t.val) (slotD P t.val)) = Hiding.cfsEval (c.1.1 t) :=
    funext fun x => native_mask_at_stage seg c t P hn hd x
  rw [← cubeSum_pullSlotFun hn, he]
  exact Exec.cubeSum_cfsEval _

/-- The field scalar before encoding, with the SAME mask and hosted challenges. -/
noncomputable def scalarMaskFormula (seg : Fin 28) (nu : ShdHostCoeffs shdP_K)
    (ch : Fin (shdSegNS seg) → shdP_K)
    (f : (t : Fin (shdSegNS seg)) → (Fin ((shdP_L2Spec seg).n t + 1) → shdP_K) → shdP_K)
    (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (t : Fin (shdSegNS seg)) : shdP_K :=
  match shdSegKind seg t with
  | .standalone => ch t * Hiding.cfsTotal (c.1.1 t)
  | .priv => cubeSum (f t) + ch t * Hiding.cfsTotal (c.1.1 t)
  | .host => ch t * Hiding.cfsTotal (c.1.1 t) -
      ((shdSegHosts nu seg t).map fun p => p.2 * (ch p.1 * Hiding.cfsTotal (c.1.1 p.1))).sum

/-- Read a canonical scalar word from all slot views, retaining the original hosted order. -/
noncomputable def segmentScalarWord (seg : Fin 28) (nu : ShdHostCoeffs shdP_K)
    (ch : Fin (shdSegNS seg) → shdP_K)
    (sv : (t : Fin (shdSegNS seg)) →
      shdP_K × (Fin ((shdP_L2Spec seg).n t + 1) → Fin ((shdP_L2Spec seg).d t + 1) → shdP_K) × shdP_K)
    (t : Fin (shdSegNS seg)) : Fp2 :=
  ofK shdP_U shdP_hbij (match shdSegKind seg t with
    | .standalone => ch t * (sv t).1
    | .priv => (sv t).1
    | .host => (sv t).1 - ((shdSegHosts nu seg t).map fun p => p.2 * (sv p.1).1).sum)

/-- A pure getter from the EXISTING retained Level-2 view. -/
noncomputable def scalarWordOfView (seg : Fin 28) (nu : ShdHostCoeffs shdP_K)
    (ch : Fin (shdSegNS seg) → shdP_K) {q : ℕ}
    (vv : SegL2View GF shdP_K (shdP_L2Spec seg) q) (t : Fin (shdSegNS seg)) : Fp2 :=
  segmentScalarWord seg nu ch vv.1.1 t

/-- The existing slot-view scalar law, applied to each original kind and host list. -/
theorem scalar_formula_view (seg : Fin 28) (nu : ShdHostCoeffs shdP_K)
    (ch : Fin (shdSegNS seg) → shdP_K)
    (rho : (t : Fin (shdSegNS seg)) → Fin ((shdP_L2Spec seg).n t + 1) → shdP_K)
    (f : (t : Fin (shdSegNS seg)) → (Fin ((shdP_L2Spec seg).n t + 1) → shdP_K) → shdP_K)
    (hf : ∀ t, IndDegLE ((shdP_L2Spec seg).d t) (f t))
    (hhost : ∀ t, shdSegKind seg t = .host →
      cubeSum (f t) = ((shdSegHosts nu seg t).map fun p => p.2 * cubeSum (f p.1)).sum)
    (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (t : Fin (shdSegNS seg)) :
    ofK shdP_U shdP_hbij (scalarMaskFormula seg nu ch f c t) =
      segmentScalarWord seg nu ch (fun j => slotView (maskedOfKind (shdSegKind seg j))
        (honestCo ((shdP_L2Spec seg).d j) ((shdP_L2Spec seg).n j) (f j) (rho j)) (ch j) (rho j) (c.1.1 j)) t := by
  exact congrArg (ofK shdP_U shdP_hbij) (slotScalar_eq_slotProofRecon (shdSegKind seg) (shdSegHosts nu seg)
    (fun j => (shdP_L2_slot_bounds seg j).2.2.1) (shdSeg_hhosted nu seg) ch rho f hf hhost c.1.1 t)

/-- The getter at the existing data's view has exactly the native mask formula. -/
theorem scalar_words_segment_view {Dt O V : Type} {X : Dt → O → V} {q : ℕ}
    (seg : Fin 28) (nu : ShdHostCoeffs shdP_K)
    (D : ShdSegL2Data GF shdP_K Dt O V X (shdSegKind seg) (shdSegHosts nu seg) shdP_U 7 (shdP_L2Spec seg) q)
    (y : Dt) (w : O) (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (t : Fin (shdSegNS seg)) :
    scalarWordOfView seg nu D.c (D.view y w c) t =
      ofK shdP_U shdP_hbij (scalarMaskFormula seg nu D.c (D.f y w) c t) :=
  (scalar_formula_view seg nu D.c D.ρ (D.f y w) (D.hf y w) (D.hsumH y w) c t).symm

/-- Every native hosted term uses the earlier slot's SAME CFS challenge and total. -/
theorem native_hosted_total (seg : Fin 28) (nu : ShdHostCoeffs shdP_K)
    (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (P : BlockParams)
    (hn : ∀ j : Fin (shdSegNS seg), slotN P j.val = (shdP_L2Spec seg).n j + 1)
    (hd : ∀ j : Fin (shdSegNS seg), slotD P j.val = (shdP_L2Spec seg).d j)
    (ch : ℕ → Fp2) (acc : Acc) (t : Fin (shdSegNS seg)) (df : SlotDef)
    (hcs : acc.cs = (List.range t.val).map ch)
    (hdf : df.hosted = (ZkSD2Code.specDfs seg nu t).hosted) :
    (df.hosted.map fun hk => hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U *
      cubeSum (Link.maskPoly (ConcreteSlots.committedMaskWords shdP_U (nativeMTable seg c)) hk.1
        (slotN P hk.1) (slotD P hk.1))).sum =
    ((shdSegHosts nu seg t).map fun p => p.2 * ((ch p.1.val).toK shdP_U * Hiding.cfsTotal (c.1.1 p.1))).sum := by
  rw [hdf]
  change (((shdSegHosts nu seg t).map fun p => (p.1.val,ofK shdP_U shdP_hbij p.2)).map _).sum = _
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  change (ofK shdP_U shdP_hbij p.2).toK shdP_U * (acc.cs.getD p.1.val Fp2.zero).toK shdP_U *
    cubeSum (Link.maskPoly (ConcreteSlots.committedMaskWords shdP_U (nativeMTable seg c)) p.1.val
      (slotN P p.1.val) (slotD P p.1.val)) = _
  rw [toK_ofK, hcs, SolB1DMaskCode.prefix_cs_getD,
    ite_eq_left (ZkSD2Code.shdSegHosts_lt nu seg t p hp), native_mask_total seg c P p.1 (hn p.1) (hd p.1)]
  exact mul_assoc _ _ _

/-- A generic normal form for the CURRENT native scalar callback. The prefix,
geometry, polynomial sum and hosted-list inputs are intermediate facts. -/
theorem native_scalar_formula (seg : Fin 28) (nu : ShdHostCoeffs shdP_K)
    (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (P : BlockParams)
    (hn : ∀ j : Fin (shdSegNS seg), slotN P j.val = (shdP_L2Spec seg).n j + 1)
    (hd : ∀ j : Fin (shdSegNS seg), slotD P j.val = (shdP_L2Spec seg).d j)
    (assign : Hist → Cm → Block.ZClaim → shdP_K) (sel : ℕ → Option Lane) (plane : Lane → List Fp)
    (pair : Fp2) (hist : Hist) (acc : Acc) (t : Fin (shdSegNS seg)) (df : SlotDef) (ch : ℕ → Fp2)
    (hcs : acc.cs = (List.range t.val).map ch)
    (hk : P.kind t.val = ZkSD2Code.slotKindOf (shdSegKind seg t))
    (hdf : shdSegKind seg t = .host → df.hosted = (ZkSD2Code.specDfs seg nu t).hosted)
    (f : (j : Fin (shdSegNS seg)) → (Fin ((shdP_L2Spec seg).n j + 1) → shdP_K) → shdP_K)
    (hpoly : cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (sel t.val) plane pair t.val df) = cubeSum (f t)) :
    (ConcreteSlots.slotData shdP_U shdP_hbij P assign sel plane (nativeMTable seg c) pair).scalar
      t.val hist acc df (ch t.val) =
    ofK shdP_U shdP_hbij (scalarMaskFormula seg nu (fun j => (ch j.val).toK shdP_U) f c t) := by
  unfold ConcreteSlots.slotData polySlotData
  dsimp only
  rw [hk]
  unfold scalarMaskFormula
  cases hkind : shdSegKind seg t with
  | standalone =>
    change ofK shdP_U shdP_hbij (_ * _) = ofK shdP_U shdP_hbij (_ * _)
    rw [native_mask_total seg c P t (hn t) (hd t)]
  | priv =>
    change ofK shdP_U shdP_hbij (_ + _ * _) = ofK shdP_U shdP_hbij (_ + _ * _)
    rw [hpoly,native_mask_total seg c P t (hn t) (hd t)]
  | host =>
    change ofK shdP_U shdP_hbij (_ * _ - _) = ofK shdP_U shdP_hbij (_ * _ - _)
    rw [native_mask_total seg c P t (hn t) (hd t), native_hosted_total seg nu c P hn hd ch acc t df hcs (hdf hkind)]

/-- Public preceding challenges at an original loop prefix; other fields are irrelevant to scalars. -/
def scalarPrefixAcc (P : BlockParams) (u : ℕ → Dig) (base n : ℕ) : Acc :=
  { cs := (List.range n).map (SolB1DMaskCode.codeCs P u base) }

/-- The native scalar reads the accumulator only through preceding challenges. -/
theorem native_scalar_cs_congr (P : BlockParams) (assign : Hist → Cm → Block.ZClaim → shdP_K)
    (sel : ℕ → Option Lane) (plane : Lane → List Fp) (M : MTable) (pair : Fp2)
    (s : ℕ) (hist : Hist) (a b : Acc) (df : SlotDef) (ch : Fp2) (hcs : a.cs = b.cs) :
    (ConcreteSlots.slotData shdP_U shdP_hbij P assign sel plane M pair).scalar s hist a df ch =
      (ConcreteSlots.slotData shdP_U shdP_hbij P assign sel plane M pair).scalar s hist b df ch := by
  unfold ConcreteSlots.slotData polySlotData
  dsimp only
  rw [hcs]

/-- Scalar read from exactly the same honest slot-view constructor as D2.view. -/
noncomputable def scalarWordFromProgram (seg : Fin 28) (nu : ShdHostCoeffs shdP_K)
    (u : ℕ → Dig)
    (f : (j : Fin (shdSegNS seg)) → (Fin ((shdP_L2Spec seg).n j + 1) → shdP_K) → shdP_K)
    (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (t : Fin (shdSegNS seg)) : Fp2 :=
  segmentScalarWord seg nu (fun j => (ZkSD2Rd.segCs u seg j).toK shdP_U)
    (fun j => slotView (maskedOfKind (shdSegKind seg j))
      (honestCo ((shdP_L2Spec seg).d j) ((shdP_L2Spec seg).n j) (f j)
        (vecK shdP_U ((shdP_L2Spec seg).n j + 1) (ZkSD2Rd.segRhos u seg j)))
      ((ZkSD2Rd.segCs u seg j).toK shdP_U)
      (vecK shdP_U ((shdP_L2Spec seg).n j + 1) (ZkSD2Rd.segRhos u seg j)) (c.1.1 j)) t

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

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outBp outB0 outDfU outAsgL1 outPlaneL1 outFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg blkB0 blkDfU blkHistU blkW blkPlaneL1 pairAt drL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (blkFL1)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DHostCode (answerHosts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotRounds (input_poly_l2 output_poly_l2)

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


include ha hx0 in
/-- The installed IN-C scalar at its public prefix is the scalar of the SAME slot views.
All acceptance, geometry, degree, hosted-sum and mask facts are discharged here. -/
theorem input_prefix_scalar (y : AdmissibleFor R vd) (w : JNativeL1Coins jInstalledEpSpec rJV tJV rBV tBV)
    (c cRef : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩))  (t : Fin (shdSegNS ⟨0,by decide⟩)) (hist : Hist) :
    let u := extend v
    let P := atLog (incBp cfg vd u) (incEl cfg vd t.val)
    let c := c
    let f := incFL1 hR hW hIn cfg hPins dBase cRef vd u y w
    (ConcreteSlots.slotData shdP_U shdP_hbij P (fun _ => incAsgL1 cfg dBase c vd y w u) ZK60.J.Run.jIncSel (incPlaneL1 hR hW hIn vd y w) (nativeMTable ⟨0,by decide⟩ c) (incPairL1 w)).scalar
      t.val hist (scalarPrefixAcc (incBp cfg vd u) u incB0 t.val) (incDfU cfg vd u t.val)
      (ZkSD2Rd.segCs u ⟨0,by decide⟩ t) = scalarWordFromProgram ⟨0,by decide⟩ (answerHosts cfg u) u f c t := by
  intro u P c f
  have hn : ∀ j : Fin (shdSegNS ⟨0,by decide⟩), slotN P j.val = (shdP_L2Spec ⟨0,by decide⟩).n j + 1 := by
    intro j
    exact ZkSD2IncF.incN_eq cfg hPins vd u j
  have hd : ∀ j : Fin (shdSegNS ⟨0,by decide⟩), slotD P j.val = (shdP_L2Spec ⟨0,by decide⟩).d j := by
    intro j
    have hs := B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg vd) (incCtx (incCfg cfg vd).input.pub (ZkSD2IncF.incChU u))
    change (slotShape (incBp cfg vd u) j.val).2.2 = _
    rw [stg_slotShape hs]
    fin_cases j <;> decide
  obtain ⟨hbad,hdef⟩ := ZkSD2IncF.inc_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ha vd y
  have hf : ∀ j, IndDegLE ((shdP_L2Spec ⟨0,by decide⟩).d j) (f j) := fun j => (ZkSD2IncF.incFL1_facts hR hW hIn cfg hPins dBase cRef vd u hbad hdef y w j).1
  have hsums : ∀ j, shdSegKind ⟨0,by decide⟩ j = .host →
      cubeSum (f j) = ((shdSegHosts (answerHosts cfg u) ⟨0,by decide⟩ j).map fun p => p.2 * cubeSum (f p.1)).sum := by
    exact ZkSD2IncF.incFL1_hsumH hR hW hIn cfg hPins dBase cRef vd u (answerHosts cfg u) y w
  have hpoly : cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (incAsgL1 cfg dBase c vd y w u) (ZK60.J.Run.jIncSel t.val)
      (incPlaneL1 hR hW hIn vd y w) (incPairL1 w) t.val (incDfU cfg vd u t.val)) = cubeSum (f t) := by
    have he := (cubeSum_pullSlotFun (hn t)
      (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (incAsgL1 cfg dBase c vd y w u) (ZK60.J.Run.jIncSel t.val) (incPlaneL1 hR hW hIn vd y w) (incPairL1 w) t.val (incDfU cfg vd u t.val))).symm
    change cubeSum _ = cubeSum (incFL1 hR hW hIn cfg hPins dBase c vd u y w t) at he
    rw [input_poly_l2 cfg vd hR hW hIn dBase hPins c cRef u y w t] at he
    exact he
  have hnative := native_scalar_formula ⟨0,by decide⟩ (answerHosts cfg u) c P hn hd (fun _ => incAsgL1 cfg dBase c vd y w u) ZK60.J.Run.jIncSel (incPlaneL1 hR hW hIn vd y w) (incPairL1 w) hist
    (scalarPrefixAcc (incBp cfg vd u) u incB0 t.val) t (incDfU cfg vd u t.val) (SolB1DMaskCode.codeCs (incBp cfg vd u) u incB0) rfl
    (by fin_cases t <;> rfl) (by intro hk; rw [ZkSD2IncF.seg0_kind t] at hk; cases hk) f hpoly
  have hch : (fun j : Fin (shdSegNS ⟨0,by decide⟩) => (SolB1DMaskCode.codeCs (incBp cfg vd u) u incB0 j.val).toK shdP_U) =
      (fun j => (ZkSD2Rd.segCs u ⟨0,by decide⟩ j).toK shdP_U) := funext fun j => congrArg (Fp2.toK shdP_U) (SolB1DMaskCode.input_code_cs cfg vd u j)
  rw [hch,SolB1DMaskCode.input_code_cs cfg vd u t] at hnative
  exact hnative.trans (scalar_formula_view ⟨0,by decide⟩ (answerHosts cfg u)
    (fun j => (ZkSD2Rd.segCs u ⟨0,by decide⟩ j).toK shdP_U)
    (fun j => vecK shdP_U ((shdP_L2Spec ⟨0,by decide⟩).n j + 1) (ZkSD2Rd.segRhos u ⟨0,by decide⟩ j)) f hf hsums c t)

include ha hx0 in
/-- The installed OUT-C scalar at its public prefix is the scalar of the SAME slot views.
All acceptance, geometry, degree, hosted-sum and mask facts are discharged here. -/
theorem output_prefix_scalar (y : AdmissibleFor R vd) (w : JNativeL1Coins jInstalledEpSpec rJV tJV rBV tBV)
    (a bRef : ShdL2Coins GF shdP_K shdP_L2Spec)  (t : Fin (shdSegNS ⟨27,by decide⟩)) (hist : Hist) :
    let u := extend v
    let P := atLog (outBp cfg vd) (outBp cfg vd).endpointLogN
    let c := a ⟨27,by decide⟩
    let f := outFL1 hR hW hIn hOut cfg dBase bRef vd u y w
    (ConcreteSlots.slotData shdP_U shdP_hbij P (fun _ => outAsgL1 hOut dBase a vd y w u) ZK60.J.Run.jOutcSel (outPlaneL1 hR hW hIn vd y w) (nativeMTable ⟨27,by decide⟩ c) (pairAt w .outC (ZK60.J.Run.jOutcSel t.val))).scalar
      t.val hist (scalarPrefixAcc (outBp cfg vd) u outB0 t.val) (outDfU cfg vd u t.val)
      (ZkSD2Rd.segCs u ⟨27,by decide⟩ t) = scalarWordFromProgram ⟨27,by decide⟩ (answerHosts cfg u) u f c t := by
  intro u P c f
  have hn : ∀ j : Fin (shdSegNS ⟨27,by decide⟩), slotN P j.val = (shdP_L2Spec ⟨27,by decide⟩).n j + 1 := by
    intro j
    exact ZkSD2OutF.outN_eq (dInstStatic cfg vd) (outBp cfg vd).endpointLogN j
  have hd : ∀ j : Fin (shdSegNS ⟨27,by decide⟩), slotD P j.val = (shdP_L2Spec ⟨27,by decide⟩).d j := by
    intro j; exact ZkSD2OutF.outD_eq (dInstStatic cfg vd) j
  obtain ⟨hbad,hdef⟩ := ZkSD2OutF.out_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ha vd y
  have hf : ∀ j, IndDegLE ((shdP_L2Spec ⟨27,by decide⟩).d j) (f j) := fun j => (ZkSD2OutF.outFL1_facts hR hW hIn hOut cfg dBase bRef vd u hbad hdef y w j).1
  have hsums : ∀ j, shdSegKind ⟨27,by decide⟩ j = .host →
      cubeSum (f j) = ((shdSegHosts (answerHosts cfg u) ⟨27,by decide⟩ j).map fun p => p.2 * cubeSum (f p.1)).sum := by
    exact ZkSD2OutF.outFL1_hsumH hR hW hIn hOut cfg dBase bRef vd u hbad hdef (answerHosts cfg u) rfl rfl y w
  have hpoly : cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (outAsgL1 hOut dBase a vd y w u) (ZK60.J.Run.jOutcSel t.val)
      (outPlaneL1 hR hW hIn vd y w) (pairAt w .outC (ZK60.J.Run.jOutcSel t.val)) t.val (outDfU cfg vd u t.val)) = cubeSum (f t) := by
    have he := (cubeSum_pullSlotFun (hn t)
      (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (outAsgL1 hOut dBase a vd y w u) (ZK60.J.Run.jOutcSel t.val) (outPlaneL1 hR hW hIn vd y w) (pairAt w .outC (ZK60.J.Run.jOutcSel t.val)) t.val (outDfU cfg vd u t.val))).symm
    change cubeSum _ = cubeSum (outFL1 hR hW hIn hOut cfg dBase a vd u y w t) at he
    rw [output_poly_l2 cfg vd hR hW hIn hOut dBase a bRef u y w t] at he
    exact he
  have hnative := native_scalar_formula ⟨27,by decide⟩ (answerHosts cfg u) c P hn hd (fun _ => outAsgL1 hOut dBase a vd y w u) ZK60.J.Run.jOutcSel (outPlaneL1 hR hW hIn vd y w) (pairAt w .outC (ZK60.J.Run.jOutcSel t.val)) hist
    (scalarPrefixAcc (outBp cfg vd) u outB0 t.val) t (outDfU cfg vd u t.val) (SolB1DMaskCode.codeCs (outBp cfg vd) u outB0) rfl
    (by fin_cases t <;> rfl) (SolB1DHostCode.output_hosted_spec cfg vd u hdef t) f hpoly
  have hch : (fun j : Fin (shdSegNS ⟨27,by decide⟩) => (SolB1DMaskCode.codeCs (outBp cfg vd) u outB0 j.val).toK shdP_U) =
      (fun j => (ZkSD2Rd.segCs u ⟨27,by decide⟩ j).toK shdP_U) := funext fun j => congrArg (Fp2.toK shdP_U) (SolB1DHostCode.output_code_cs cfg vd u j)
  rw [hch,SolB1DHostCode.output_code_cs cfg vd u t] at hnative
  exact hnative.trans (scalar_formula_view ⟨27,by decide⟩ (answerHosts cfg u)
    (fun j => (ZkSD2Rd.segCs u ⟨27,by decide⟩ j).toK shdP_U)
    (fun j => vecK shdP_U ((shdP_L2Spec ⟨27,by decide⟩).n j + 1) (ZkSD2Rd.segRhos u ⟨27,by decide⟩ j)) f hf hsums c t)

include ha hx0 in
/-- The installed BLOCK scalar at its public prefix is the scalar of the SAME slot views.
All acceptance, geometry, degree, hosted-sum and mask facts are discharged here. -/
theorem block_prefix_scalar (y : AdmissibleFor R vd) (w : JNativeL1Coins jInstalledEpSpec rJV tJV rBV tBV)
    (a bRef : ShdL2Coins GF shdP_K shdP_L2Spec) (k : Fin ZK60.J.blocks) (t : Fin (shdSegNS (blkSeg k)))  :
    let u := extend v
    let P := atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN
    let c := a (blkSeg k)
    let f := blkFL1 hR hW hIn cfg dBase bRef vd u y w k
    (ConcreteSlots.slotData shdP_U shdP_hbij P (fun hist => BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k) ((drL1 dBase a w).block k) ((drL1 dBase a w).compact k) hist) (ZK60.J.Blk.selected k.val) (blkPlaneL1 hR hW hIn vd y w k) (nativeMTable (blkSeg k) c) (pairAt w (.block k.val) (ZK60.J.Blk.selected k.val t.val))).scalar
      t.val (blkHistU cfg vd u k t.val) (scalarPrefixAcc ((incCfg cfg vd).middle k) u (blkB0 k) t.val) (blkDfU cfg vd u k t.val)
      (ZkSD2Rd.segCs u (blkSeg k) t) = scalarWordFromProgram (blkSeg k) (answerHosts cfg u) u f c t := by
  intro u P c f
  have hn : ∀ j : Fin (shdSegNS (blkSeg k)), slotN P j.val = (shdP_L2Spec (blkSeg k)).n j + 1 := by
    intro j
    exact ZkSD2BlkG.blkN_eq (dInstStatic cfg vd) k ((incCfg cfg vd).middle k).endpointLogN j
  have hd : ∀ j : Fin (shdSegNS (blkSeg k)), slotD P j.val = (shdP_L2Spec (blkSeg k)).d j := by
    intro j; exact ZkSD2BlkG.blkD_eq (dInstStatic cfg vd) k j
  obtain ⟨hbad,hdef⟩ := ZkSD2BlkH.blk_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ha vd y k
  have hf : ∀ j, IndDegLE ((shdP_L2Spec (blkSeg k)).d j) (f j) := fun j => (ZkSD2BlkS.blkFL1_facts hR hW hIn cfg dBase bRef vd u k hbad hdef y w j).1
  have hsums : ∀ j, shdSegKind (blkSeg k) j = .host →
      cubeSum (f j) = ((shdSegHosts (answerHosts cfg u) (blkSeg k) j).map fun p => p.2 * cubeSum (f p.1)).sum := by
    exact ZkSD2BlkH.blkFL1_hsumH hR hW hIn cfg dBase bRef vd u k hbad hdef (answerHosts cfg u) rfl y w
  have hpoly : cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P ((fun hist => BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k) ((drL1 dBase a w).block k) ((drL1 dBase a w).compact k) hist) (blkHistU cfg vd u k t.val)) ((ZK60.J.Blk.selected k.val) t.val)
      (blkPlaneL1 hR hW hIn vd y w k) (pairAt w (.block k.val) (ZK60.J.Blk.selected k.val t.val)) t.val (blkDfU cfg vd u k t.val)) = cubeSum (f t) := by
    have he := (cubeSum_pullSlotFun (hn t)
      (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P ((fun hist => BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k) ((drL1 dBase a w).block k) ((drL1 dBase a w).compact k) hist) (blkHistU cfg vd u k t.val)) ((ZK60.J.Blk.selected k.val) t.val) (blkPlaneL1 hR hW hIn vd y w k) (pairAt w (.block k.val) (ZK60.J.Blk.selected k.val t.val)) t.val (blkDfU cfg vd u k t.val))).symm
    change cubeSum _ = cubeSum (blkFL1 hR hW hIn cfg dBase a vd u y w k t) at he
    rw [ZkSD2BlkL2.blkFL1_l2 hR hW hIn cfg dBase a bRef vd u y w k t] at he
    exact he
  have hnative := native_scalar_formula (blkSeg k) (answerHosts cfg u) c P hn hd (fun hist => BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k) ((drL1 dBase a w).block k) ((drL1 dBase a w).compact k) hist) (ZK60.J.Blk.selected k.val) (blkPlaneL1 hR hW hIn vd y w k) (pairAt w (.block k.val) (ZK60.J.Blk.selected k.val t.val)) (blkHistU cfg vd u k t.val)
    (scalarPrefixAcc ((incCfg cfg vd).middle k) u (blkB0 k) t.val) t (blkDfU cfg vd u k t.val) (SolB1DMaskCode.codeCs ((incCfg cfg vd).middle k) u (blkB0 k)) rfl
    (by
      change ((incCfg cfg vd).middle k).kind t.val = _
      rw [SolB1DMidCode.middle_kind_nf cfg vd k]
      have ht' : t.val < 23 := by simpa only [ZkSD2BlkG.segOf_ns] using t.isLt
      have hkind : shdP_slotKind t.val = ZkSD2Code.slotKindOf (ZK60.Exec.Slot.W16R2.kindOf t.val) := by
        have hh : ∀ t : Fin 23, shdP_slotKind t.val = ZkSD2Code.slotKindOf (ZK60.Exec.Slot.W16R2.kindOf t.val) := by decide
        exact hh ⟨t.val,ht'⟩
      rw [hkind]
      unfold shdSegKind
      rw [dite_eq_right (by simp [blkSeg]),dite_eq_right (by have := ZkSD2BlkF.blk_lt k; simp [blkSeg]; omega)]
      rfl) (fun _ => SolB1DMidCode.middle_hosted_spec cfg vd u k hdef t) f hpoly
  have hch : (fun j : Fin (shdSegNS (blkSeg k)) => (SolB1DMaskCode.codeCs ((incCfg cfg vd).middle k) u (blkB0 k) j.val).toK shdP_U) =
      (fun j => (ZkSD2Rd.segCs u (blkSeg k) j).toK shdP_U) := funext fun j => congrArg (Fp2.toK shdP_U) (SolB1DMidCode.middle_code_cs cfg vd u k j)
  rw [hch,SolB1DMidCode.middle_code_cs cfg vd u k t] at hnative
  exact hnative.trans (scalar_formula_view (blkSeg k) (answerHosts cfg u)
    (fun j => (ZkSD2Rd.segCs u (blkSeg k) j).toK shdP_U)
    (fun j => vecK shdP_U ((shdP_L2Spec (blkSeg k)).n j + 1) (ZkSD2Rd.segRhos u (blkSeg k) j)) f hf hsums c t)

section OriginalLoop
open ZK60.J ZK60.ZKHonest
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskTerms (maskAccData)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskCode (maskPrefixData codeCs codeRhos codeDfs owned_step_code slotsLen_succ_last)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (loopDr)

/-- Split the ORIGINAL loop, retaining the exact emitted proof-list head. -/
theorem scalar_loop_cons {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (n : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (sps : List SlotProof) (last : SlotCursor)
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha (n + 1) active s cur).res H v base).1 = some (sps,last)) :
    ∃ sp next tail,
      ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base).1 = some (sp,next) ∧
      ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).res H v (base + slotFixedLen P s)).1 = some (tail,last) ∧ sps = sp :: tail := by
  unfold ownedSlotsFixedProg at h
  rw [PProg.res_andThen H v _ _ (slotFixedLen P s) base
    (B1StageShape.ownedSlotStepProg_ptLen L hL P elog sel D prepared stage beta gamma alpha s active cur)] at h
  let raw := (ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base
  cases hs : raw.1 with
  | none =>
    change ((match raw.1 with
      | none => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n false (s + 1)
          {cur with tr := raw.2}).andThen (fun rest => .ret (none,rest.2))
      | some (sp,next) => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).andThen
          (fun rest => match rest.1 with | none => .ret (none,rest.2) | some (tail,end_) => .ret (some (sp :: tail,end_),rest.2))).res
        H v (base + slotFixedLen P s)).1 = some (sps,last) at h
    rw [hs,PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) n) _
      (B1StageShape.ownedSlotsFixedProg_ptLen L hL P elog sel D prepared stage beta gamma alpha n false (s + 1) _)] at h
    change none = some (sps,last) at h
    cases h
  | some p =>
    rcases p with ⟨sp,next⟩
    change ((match raw.1 with
      | none => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n false (s + 1)
          {cur with tr := raw.2}).andThen (fun rest => .ret (none,rest.2))
      | some (sp,next) => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).andThen
          (fun rest => match rest.1 with | none => .ret (none,rest.2) | some (tail,end_) => .ret (some (sp :: tail,end_),rest.2))).res
        H v (base + slotFixedLen P s)).1 = some (sps,last) at h
    rw [hs,PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) n) _
      (B1StageShape.ownedSlotsFixedProg_ptLen L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next)] at h
    let rest := (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).res
      H v (base + slotFixedLen P s)
    change (PProg.res H v (match rest.1 with
      | none => PProg.ret (none,rest.2)
      | some (tail,end_) => PProg.ret (some (sp :: tail,end_),rest.2))
      (base + slotFixedLen P s + slotsFixedLen P (s + 1) n)).1 = some (sps,last) at h
    cases ht : rest.1 with
    | none => rw [ht] at h; change none = some (sps,last) at h; cases h
    | some p =>
      rcases p with ⟨tail,end_⟩
      rw [ht] at h
      change some (sp :: tail,end_) = some (sps,last) at h
      cases Option.some.inj h
      exact ⟨sp,next,tail,rfl,ht,rfl⟩


/-- Visit every ORIGINAL step with its internally propagated public prefix
and its exact position in the emitted list. -/
theorem scalar_loop_prefix_visit {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : ZK60.J.Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ∀ n s active cur sps last j, j < n →
      cur.recs.map SlotRec.draws = loopDr P u base 0 s →
      maskAccData cur.acc = maskPrefixData P (codeCs P u base) (codeRhos P u base)
        (codeDfs P elog u beta gamma alpha base) s →
      ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H u
        (base + slotsFixedLen P 0 s)).1 = some (sps,last) →
      ∃ (before after : SlotCursor) (sp : SlotProof) (act : Bool),
        ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha (s + j) act before).res H u
          (base + slotsFixedLen P 0 (s + j))).1 = some (sp,after) ∧
        before.recs.map SlotRec.draws = loopDr P u base 0 (s + j) ∧
        before.acc.cs = (scalarPrefixAcc P u base (s + j)).cs ∧ sps[j]? = some sp
  | 0,_,_,_,_,_,_,hj,_,_,_ => by omega
  | n + 1,s,active,cur,sps,last,j,hj,hd,hm,h => by
    obtain ⟨sp,next,tail,hs,ht,hlist⟩ := scalar_loop_cons hL P elog sel D prepared stage beta gamma alpha
      n active s cur H u (base + slotsFixedLen P 0 s) sps last h
    cases j with
    | zero =>
      refine ⟨cur,next,sp,active,?_,?_,?_,?_⟩
      · simpa only [Nat.add_zero] using hs
      · simpa only [Nat.add_zero] using hd
      · exact congrArg Prod.fst hm
      · rw [hlist]; rfl
    | succ j =>
      have hn := owned_step_code hL P elog sel D prepared stage beta gamma alpha H u base s active cur (sp,next) hd hm hs
      have hpos : base + slotsFixedLen P 0 (s + 1) = base + slotsFixedLen P 0 s + slotFixedLen P s := by
        rw [slotsLen_succ_last]
        simp only [Nat.zero_add,Nat.add_assoc]
      have ht' : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).res H u
          (base + slotsFixedLen P 0 (s + 1))).1 = some (tail,last) := by rw [hpos]; exact ht
      obtain ⟨before,after,sp',act,hstep,hdraw,hcs,hitem⟩ := scalar_loop_prefix_visit hL P elog sel D prepared stage
        beta gamma alpha H u base n (s + 1) true next tail last j (by omega) hn.1 hn.2 ht'
      refine ⟨before,after,sp',act,?_,?_,?_,?_⟩
      · simpa only [Nat.add_succ,Nat.succ_add] using hstep
      · simpa only [Nat.add_succ,Nat.succ_add] using hdraw
      · simpa only [Nat.add_succ,Nat.succ_add] using hcs
      · rw [hlist]
        exact hitem

/-- Starting at the original slotStart derives the actual prefix internally;
no prefix invariant is a premise of this indexed visit. -/
theorem original_scalar_prefix_visit {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (head : EndpointSlotHead) (pairs : LivePairs) (census : Census)
    (H : QB L → Dig) (u : ℕ → Dig) (base n : ℕ) (active : Bool)
    (sps : List SlotProof) (last : SlotCursor) (j : ℕ) (hj : j < n)
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active 0
      (OwnedSchedule.slotStart head pairs census)).res H u base).1 = some (sps,last)) :
    ∃ (before after : SlotCursor) (sp : SlotProof) (act : Bool),
      ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha j act before).res H u
        (base + slotsFixedLen P 0 j)).1 = some (sp,after) ∧
      before.recs.map SlotRec.draws = loopDr P u base 0 j ∧
      before.acc.cs = (scalarPrefixAcc P u base j).cs ∧ sps[j]? = some sp := by
  simpa only [Nat.zero_add] using scalar_loop_prefix_visit hL P elog sel D prepared stage beta gamma alpha H u base
    n 0 active (OwnedSchedule.slotStart head pairs census) sps last j hj rfl rfl h

/-- Extract an ORIGINAL emitted scalar, at its original CFS challenge offset. -/
theorem original_slot_scalar_word {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (tr : Tr) (active : Bool)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (sp : SlotProof) (rec : SlotRec) (out : Acc)
    (hdef : P.define s hist (ZkSD2Def.slotDr P u base s) = .ok df)
    (hrun : ((slotProveFixedProg L hL key P D s active hist acc tr).res H u base).1 = some (sp,rec,out)) :
    sp.scalar = D.scalar s hist acc df (challengeFp2Of (u (base + P.draws s + 1))) := by
  obtain ⟨df',vals,_,_,hd',_,_,_,_,_,_,_,_,_,ht,_,_,_⟩ :=
    slotProveFixedProg_res_some L hL key P D s active hist acc tr H u base sp rec out hrun
  have he : df' = df := Except.ok.inj (hd'.symm.trans hdef)
  subst df'
  exact ht

end OriginalLoop

/-- A nonzero CFS total at every original OUT slot; pads and salts are fixed. -/
noncomputable def scalarFixtureCoins : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27,by decide⟩) :=
  ((fun _ => (0,1,fun _ _ => 0), (fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0)), fun _ => zeroDig)

/-- The actual OUT host at slot 2 points to slot 1 with nonzero coefficient. -/
noncomputable def scalarFixtureHosts : ShdHostCoeffs shdP_K := ⟨fun _ _ _ => 0,1,0⟩

/-- Changing the prior challenge changes the ORIGINAL native hosted mask contribution. -/
noncomputable def scalarFixtureNative (a : Fp2) : shdP_K :=
  let P := ZkSD2Code.specBP ⟨27,by decide⟩
  let df := ZkSD2Code.specDfs ⟨27,by decide⟩ scalarFixtureHosts ⟨2,by decide⟩
  (df.hosted.map fun hk => hk.2.toK shdP_U * (([Fp2.one,a]).getD hk.1 Fp2.zero).toK shdP_U *
    cubeSum (Link.maskPoly (ConcreteSlots.committedMaskWords shdP_U (nativeMTable ⟨27,by decide⟩ scalarFixtureCoins))
      hk.1 (slotN P hk.1) (slotD P hk.1))).sum

/-- The fixture instantiates native_hosted_total at the current mask constructor. -/
theorem scalar_fixture_native_value (a : Fp2) : scalarFixtureNative a = a.toK shdP_U := by
  have hn : ∀ j : Fin (shdSegNS ⟨27,by decide⟩), slotN (ZkSD2Code.specBP ⟨27,by decide⟩) j.val =
      (shdP_L2Spec ⟨27,by decide⟩).n j + 1 := by
    intro j
    unfold slotN
    rw [ZkSD2Code.specBP_slotShape]
    simp
  have hd : ∀ j : Fin (shdSegNS ⟨27,by decide⟩), slotD (ZkSD2Code.specBP ⟨27,by decide⟩) j.val =
      (shdP_L2Spec ⟨27,by decide⟩).d j := by
    intro j
    unfold slotD
    rw [ZkSD2Code.specBP_slotShape]
  have h := native_hosted_total ⟨27,by decide⟩ scalarFixtureHosts scalarFixtureCoins
    (ZkSD2Code.specBP ⟨27,by decide⟩) hn hd (fun n => [Fp2.one,a].getD n Fp2.zero)
    {cs := [Fp2.one,a]} ⟨2,by decide⟩ (ZkSD2Code.specDfs ⟨27,by decide⟩ scalarFixtureHosts ⟨2,by decide⟩)
    (by rfl) rfl
  change scalarFixtureNative a = _ at h
  rw [h]
  rw [(ZkSD2OutF.out_hosts scalarFixtureHosts ⟨2,by decide⟩).1 rfl]
  simp [scalarFixtureHosts, scalarFixtureCoins, Hiding.cfsTotal]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fp2
  premises a := a = Fp2.one
  honestAccepts a := scalarFixtureNative a = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨Fp2.one,rfl,?_⟩
  change scalarFixtureNative Fp2.one = 1
  rw [scalar_fixture_native_value,Fp2.toK_one]

/-- Removing the prior nonzero challenge is rejected by the same native fixture. -/
theorem nonVacuity_discriminates : scalarFixtureNative Fp2.zero ≠ 1 := by
  rw [scalar_fixture_native_value,Fp2.toK_zero]
  exact zero_ne_one

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotScalar
