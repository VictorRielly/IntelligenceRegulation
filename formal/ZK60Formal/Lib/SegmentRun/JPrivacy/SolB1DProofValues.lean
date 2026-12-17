/-
Complete original slot proofs from the deployed native callbacks and public prefixes.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DNativeReaders

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DProofValues

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Exec.Link ZK60.Sound
open ZK60.HonestShield ZK60.HonestOpen ZK60.HonestClassify ZK60.ProtocolClassify
open ZK60.Circuit (GF)
open ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotsFixedProg)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.J ZK60.J.Run ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBDat (admOf)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStepWords (nativeInputReader nativeOutputReader)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMProof (nativeMTable)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotRounds (segmentRoundWords)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSlotScalar (scalarWordFromProgram scalarPrefixAcc)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (slotDr loopHist loopDf_spec)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segCs segRhos)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incBp incEl incB0 incChU incDfU incAsgL1 incPlaneL1 incPairL1 incFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (pairAt)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.B6b (ChainAt)

/-- Whole-polynomial equality preserves both native arithmetic callbacks
at the given public definition, including every possible scalar challenge. -/
theorem polynomial_callback_fields (P : BlockParams) (a b : Hist → Cm → Block.ZClaim → shdP_K)
    (sel : ℕ → Option Lane) (pa pb : Lane → List Fp) (M : MTable) (qa qb : Fp2)
    (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef)
    (hp : ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (a hist) (sel s) pa qa s df =
      ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (b hist) (sel s) pb qb s df) :
    (ConcreteSlots.slotData shdP_U shdP_hbij P a sel pa M qa).scalar s hist acc df =
      (ConcreteSlots.slotData shdP_U shdP_hbij P b sel pb M qb).scalar s hist acc df ∧
    (ConcreteSlots.slotData shdP_U shdP_hbij P a sel pa M qa).strat s hist acc df =
      (ConcreteSlots.slotData shdP_U shdP_hbij P b sel pb M qb).strat s hist acc df := by
  unfold ConcreteSlots.slotData polySlotData
  dsimp only
  rw [hp]
  exact ⟨rfl,rfl⟩

/-- Field equality reconstructs the SAME original proof record. -/
theorem proof_eq_components (sp : SlotProof) (c : Fp2) (rs : List (List Fp2)) (ts : List Fp2)
    (hc : sp.scalar = c) (hr : sp.rounds = rs) (ht : sp.terms = ts) : sp = ⟨c,rs,ts⟩ := by
  cases sp
  cases hc
  cases hr
  cases ht
  rfl

/-- The three fields of one successful ORIGINAL fixed writer, with its
actual public definition and exact scalar, round and terminal draw offsets. -/
theorem original_proof_components {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef)
    (tr : Tr) (active : Bool) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (sp : SlotProof) (rec : SlotRec) (out : Acc)
    (hd : P.define s hist (slotDr P u base s) = .ok df)
    (h : ((slotProveFixedProg L hL key P D s active hist acc tr).res H u base).1 = some (sp,rec,out)) :
    let c := challengeFp2Of (u (base + P.draws s + 1))
    let rho := ZkSD2Acc.slotRhoFull P u base s
    sp = ⟨D.scalar s hist acc df c,
      ((scProveFixedProg L hL key (slotN P s) true (D.strat s hist acc df c)
        ⟨u (base + P.draws s + 2),0,key⟩).res H u (base + P.draws s + 3)).1,
      D.terms s hist acc df c rho⟩ := by
  intro c rho
  obtain ⟨df',vals,_,_,hd',_,_,_,_,_,_,_,_,_,hc,hr,ht,_⟩ :=
    slotProveFixedProg_res_some L hL key P D s active hist acc tr H u base sp rec out h
  have he : df' = df := Except.ok.inj (hd'.symm.trans hd)
  subst df'
  exact proof_eq_components sp _ _ _ hc hr ht

/-- The common program-side slot proof, using the existing D2 functions
and the ordered original terminal vector. -/
noncomputable def programSlotProof (seg : Fin 28) (nu : ShdHostCoeffs shdP_K) (u : ℕ → Dig)
    (f : (j : Fin (shdSegNS seg)) → (Fin ((shdP_L2Spec seg).n j + 1) → shdP_K) → shdP_K)
    (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (t : Fin (shdSegNS seg)) (terms : List Fp2) : SlotProof :=
  ⟨scalarWordFromProgram seg nu u f c t,
    segmentRoundWords seg t (f t) ((segCs u seg t).toK shdP_U)
      (vecK shdP_U ((shdP_L2Spec seg).n t + 1) (segRhos u seg t)) (c.1.1 t),terms⟩

/-- A pure builder for the complete proof from the EXISTING retained
Level-2 view and retained ordered terminal vector. -/
noncomputable def viewSlotProof (seg : Fin 28) (nu : ShdHostCoeffs shdP_K) (u : ℕ → Dig)
    {q : ℕ} (vv : SegL2View GF shdP_K (shdP_L2Spec seg) q) (t : Fin (shdSegNS seg)) (terms : List Fp2) : SlotProof :=
  ⟨SolB1DSlotScalar.scalarWordOfView seg nu (fun j => (segCs u seg j).toK shdP_U) vv t,
    SolB1DSlotRounds.roundWordsOfView seg t vv,terms⟩

/-- The pure view getter agrees with the complete program-side record.
The challenge equations are intermediate field normal forms to instantiate
at the actual segment data; they are not final assembly premises. -/
theorem program_proof_segment_view {Dt O V : Type} {X : Dt → O → V} {q : ℕ}
    (seg : Fin 28) (nu : ShdHostCoeffs shdP_K) (u : ℕ → Dig)
    (D : ShdSegL2Data GF shdP_K Dt O V X (shdSegKind seg) (shdSegHosts nu seg) shdP_U 7 (shdP_L2Spec seg) q)
    (hc : D.c = fun j => (segCs u seg j).toK shdP_U)
    (hr : D.ρ = fun j => vecK shdP_U ((shdP_L2Spec seg).n j + 1) (segRhos u seg j))
    (y : Dt) (w : O) (c : SegL2Coins GF shdP_K (shdP_L2Spec seg)) (t : Fin (shdSegNS seg)) (terms : List Fp2) :
    viewSlotProof seg nu u (D.view y w c) t terms = programSlotProof seg nu u (D.f y w) c t terms := by
  unfold viewSlotProof programSlotProof SolB1DSlotScalar.scalarWordOfView SolB1DSlotScalar.scalarWordFromProgram
    SolB1DSlotRounds.roundWordsOfView SolB1DSlotRounds.segmentRoundWords ShdSegL2Data.view
  dsimp only
  rw [hc,hr]

/-- An unselected word vector ignores its unused pair. -/
theorem words_none_pair (P : BlockParams) (a : Cm → Block.ZClaim → shdP_K)
    (plane : Lane → List Fp) (qa qb : Fp2) (df : SlotDef) (rho es : List Fp2) :
    ConcreteSlots.privateWords shdP_U shdP_hbij P a none plane qa df rho es =
      ConcreteSlots.privateWords shdP_U shdP_hbij P a none plane qb df rho es := by
  unfold ConcreteSlots.privateWords
  simp only [ConcreteSlots.patchSelected]

/-- At input slots, the raw scheduled pair and incPairL1 give the same
COMPLETE terminal vector; the unused pair is erased on every other slot. -/
theorem input_words_pair {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (w : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (P : BlockParams)
    (a : Cm → Block.ZClaim → shdP_K) (plane : Lane → List Fp) (s : ℕ) (df : SlotDef) (rho es : List Fp2) :
    ConcreteSlots.privateWords shdP_U shdP_hbij P a (jIncSel s) plane (pairAt w .inC (jIncSel s)) df rho es =
      ConcreteSlots.privateWords shdP_U shdP_hbij P a (jIncSel s) plane (incPairL1 w) df rho es := by
  by_cases hs : s = 1
  · rw [hs]
    change ConcreteSlots.privateWords shdP_U shdP_hbij P a (some .output) plane (pairAt w .inC (some .output)) df rho es = _
    rw [← ZkSD2Pln.incPairL1_eq]
    rfl
  · have hn : jIncSel s = none := by unfold jIncSel; rw [ite_eq_right hs]
    rw [hn]
    exact words_none_pair P a plane _ _ df rho es

/-- A successful ORIGINAL loop publishes exactly one proof per step. -/
theorem original_loop_proof_length {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2) (H : QB L → Dig) (u : ℕ → Dig) :
    ∀ n s active cur base sps last,
      ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H u base).1 =
        some (sps,last) → sps.length = n
  | 0,s,active,cur,base,sps,last,h => by
    cases active
    · change none = some (sps,last) at h
      cases h
    · change some ([],cur) = some (sps,last) at h
      cases Option.some.inj h
      rfl
  | n + 1,s,active,cur,base,sps,last,h => by
    obtain ⟨sp,next,tail,_,ht,he⟩ := SolB1DSlotScalar.scalar_loop_cons hL P elog sel D prepared stage
      beta gamma alpha n active s cur H u base sps last h
    have hn := original_loop_proof_length hL P elog sel D prepared stage beta gamma alpha H u
      n (s + 1) true next (base + slotFixedLen P s) tail last ht
    rw [he,List.length_cons,hn]

/-- Recover the whole ordered proof list from its exact original positions. -/
theorem proof_list_of_positions (n : ℕ) (sps : List SlotProof) (f : Fin n → SlotProof)
    (hlen : sps.length = n) (hf : ∀ j : Fin n, sps[j.val]? = some (f j)) : sps = List.ofFn f := by
  apply List.ext_getElem
  · rw [hlen,List.length_ofFn]
  · intro j hj hf'
    have he := hf ⟨j,by omega⟩
    rw [List.getElem?_eq_getElem hj] at he
    rw [List.getElem_ofFn]
    exact Option.some.inj he

section Actual
variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0}
  (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Theta R) (dBase : ShieldSample.Draws)
  {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
  {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
  (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
  (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
  (vd : ℕ) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)
  {L : ℕ} (hL : 2 ^ 20 ≤ L) (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (v : Fin Schedule.jZKShape.pts → Dig)
  (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
  (hPins : JConfigPinsS R cfg)

/-- The existing program-side complete input proof at one public slot. -/
noncomputable def inputProofValue (cRef : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (t : Fin (shdSegNS ⟨0,by decide⟩)) : SlotProof :=
  let u := extend v
  let w := jL1CoinsEquiv hJ hB cs.1.1
  let P := atLog (incBp cfg vd u) (incEl cfg vd t.val)
  let df := incDfU cfg vd u t.val
  let c := cs.1.2 (⟨0,by decide⟩)
  programSlotProof ⟨0,by decide⟩ (SolB1DHostCode.answerHosts cfg u) u
      (incFL1 hR hW hIn cfg hPins dBase cRef vd u y w) c t
      (ConcreteSlots.privateWords shdP_U shdP_hbij P (incAsgL1 cfg dBase c vd y w u) (jIncSel t.val)
        (incPlaneL1 hR hW hIn vd y w) (incPairL1 w) df
        ((segRhos u ⟨0,by decide⟩ t).take (slotShape P t.val).1)
        ((segRhos u ⟨0,by decide⟩ t).drop (slotShape P t.val).1))

include ha hx0 in
/-- A complete input proof is reconstructed from the SAME original native
fixed writer and actual incoming scalar prefix. All reader/degree/mask/
polynomial/terminal identities are discharged from the same acceptance. -/
theorem input_fixed_proof (cRef : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩))
    (t : Fin (shdSegNS ⟨0,by decide⟩)) (acc : Acc) (tr : Tr) (active : Bool)
    (H : QB L → Dig) (sp : SlotProof) (rc : SlotRec) (ac : Acc) :
    let u := extend v
    let w := jL1CoinsEquiv hJ hB cs.1.1
    let P := atLog (incBp cfg vd u) (incEl cfg vd t.val)
    let b := incB0 + slotsFixedLen (incBp cfg vd u) 0 t.val
    let hist := loopHist (incBp cfg vd u) u Fp2.zero Fp2.zero Fp2.zero [] incB0 0 t.val
    let c := cs.1.2 ⟨0,by decide⟩
    let D := ConcreteSlots.slotData shdP_U shdP_hbij P
      (nativeInputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs) (incChU u))
      jIncSel (incPlaneL1 hR hW hIn vd y w) (nativeMTable ⟨0,by decide⟩ c) (pairAt w .inC (jIncSel t.val))
    acc.cs = (scalarPrefixAcc (incBp cfg vd u) u incB0 t.val).cs →
    ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key P D t.val active hist acc tr).res H u b).1 = some (sp,rc,ac) →
    sp = inputProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase) (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) (hPins:=hPins) cRef t := by
  intro u w P b hist c D hcs hrun
  let df := incDfU cfg vd u t.val
  obtain ⟨_,hdefs⟩ := ZkSD2IncF.inc_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0
    rJ tJ rB tB v ha vd y
  have hd := loopDf_spec (hdefs t.val t.isLt)
  rw [Nat.zero_add] at hd
  have hv := original_proof_components hL B1SliceCore.JTrTag.stage.key P D t.val hist acc df tr active H u b sp rc ac hd hrun
  have hch : challengeFp2Of (u (b + P.draws t.val + 1)) = segCs u ⟨0,by decide⟩ t :=
    SolB1DMaskCode.input_code_cs cfg vd u t
  have hrho : ZkSD2Acc.slotRhoFull P u b t.val = segRhos u ⟨0,by decide⟩ t :=
    (SolB1DMaskCode.slot_rhos_atLog (incBp cfg vd u) (incEl cfg vd t.val) u b t.val).trans
      (SolB1DMaskCode.input_code_rhos cfg vd u t)
  dsimp only at hv
  rw [hch,hrho] at hv
  have hp := SolB1DNativeReaders.actual_input_poly_pairAt hR hW hIn hOut cfg dBase hJ hB vd y cs hL hdom hsh hx0 v ha hPins t hist
  have hfields := polynomial_callback_fields P _ (fun _ => incAsgL1 cfg dBase c vd y w u) jIncSel
    (incPlaneL1 hR hW hIn vd y w) (incPlaneL1 hR hW hIn vd y w) (nativeMTable ⟨0,by decide⟩ c)
    (pairAt w .inC (jIncSel t.val)) (incPairL1 w) t.val hist acc df hp
  have hscalar := congrFun hfields.1 (segCs u ⟨0,by decide⟩ t)
  have hacc := SolB1DSlotScalar.native_scalar_cs_congr P (fun _ => incAsgL1 cfg dBase c vd y w u) jIncSel
    (incPlaneL1 hR hW hIn vd y w) (nativeMTable ⟨0,by decide⟩ c) (incPairL1 w) t.val hist acc
    (scalarPrefixAcc (incBp cfg vd u) u incB0 t.val) df (segCs u ⟨0,by decide⟩ t) hcs
  have hsc := SolB1DSlotScalar.input_prefix_scalar cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha hPins
    y w c cRef t hist
  have hround := SolB1DSlotRounds.input_answer_rounds cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha hPins
    y w c cRef t hist acc ⟨u (b + P.draws t.val + 2),0,B1SliceCore.JTrTag.stage.key⟩ H
  have ht := SolB1DNativeReaders.actual_input_words_reader hR hW hIn hOut cfg dBase hJ hB vd y cs hL hdom hsh hx0 v ha hPins t hist
  have hpair := input_words_pair w P (incAsgL1 cfg dBase c vd y w u) (incPlaneL1 hR hW hIn vd y w) t.val df
    ((segRhos u ⟨0,by decide⟩ t).take (slotShape P t.val).1) ((segRhos u ⟨0,by decide⟩ t).drop (slotShape P t.val).1)
  have hterms := ht.trans hpair
  have hs : D.scalar t.val hist acc df (segCs u ⟨0,by decide⟩ t) = _ := hscalar.trans (hacc.trans hsc)
  have hr := hround
  dsimp only at hr
  rw [← congrFun hfields.2 (segCs u ⟨0,by decide⟩ t)] at hr
  have htm : D.terms t.val hist acc df (segCs u ⟨0,by decide⟩ t) (segRhos u ⟨0,by decide⟩ t) = _ := hterms
  rw [hs,hr,htm] at hv
  exact hv

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outBp outB0 outDfU outHistU outAsgL1 outPlaneL1 outFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg blkB0 blkDfU blkHistU blkPlaneL1 blkW drL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (blkFL1)
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-- The existing program-side complete output proof at one public slot. -/
noncomputable def outputProofValue (cRef : ShdL2Coins GF shdP_K shdP_L2Spec) (t : Fin (shdSegNS ⟨27,by decide⟩)) : SlotProof :=
  let u := extend v
  let w := jL1CoinsEquiv hJ hB cs.1.1
  let P := atLog (outBp cfg vd) ((outBp cfg vd).endpointLogN)
  let df := outDfU cfg vd u t.val
  let c := cs.1.2 (⟨27,by decide⟩)
  programSlotProof (⟨27,by decide⟩) (SolB1DHostCode.answerHosts cfg u) u
      (outFL1 hR hW hIn hOut cfg dBase cRef vd u y w) c t (ConcreteSlots.privateWords shdP_U shdP_hbij P (outAsgL1 hOut dBase cs.1.2 vd y w u) (jOutcSel t.val) (outPlaneL1 hR hW hIn vd y w) (pairAt w .outC (jOutcSel t.val)) df
        ((segRhos u (⟨27,by decide⟩) t).take (slotShape P t.val).1) ((segRhos u (⟨27,by decide⟩) t).drop (slotShape P t.val).1))

include ha hx0 in
/-- All three fields of one ORIGINAL deployed output proof, using the same
public definition, scalar prefix, round writer and ordered terminal words. -/
theorem output_fixed_proof (cRef : ShdL2Coins GF shdP_K shdP_L2Spec)
    (t : Fin (shdSegNS ⟨27,by decide⟩)) (acc : Acc) (tr : Tr) (active : Bool)
    (H : QB L → Dig) (sp : SlotProof) (rc : SlotRec) (ac : Acc) :
    let u := extend v
    let w := jL1CoinsEquiv hJ hB cs.1.1
    let P := atLog (outBp cfg vd) ((outBp cfg vd).endpointLogN)
    let b := outB0 + slotsFixedLen (outBp cfg vd) 0 t.val
    let hist := outHistU cfg vd u t.val
    let c := cs.1.2 (⟨27,by decide⟩)
    let D := ConcreteSlots.slotData shdP_U shdP_hbij P (nativeOutputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs))
      jOutcSel (outPlaneL1 hR hW hIn vd y w) (nativeMTable (⟨27,by decide⟩) c) (pairAt w .outC (jOutcSel t.val))
    acc.cs = (scalarPrefixAcc (outBp cfg vd) u (outB0) t.val).cs →
    ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key P D t.val active hist acc tr).res H u b).1 = some (sp,rc,ac) →
    sp = outputProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) cRef t := by
  intro u w P b hist c D hcs hrun
  let df := outDfU cfg vd u t.val
  obtain ⟨_,hdefs⟩ := ZkSD2OutF.out_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ha vd y
  have hd := loopDf_spec (hdefs t.val t.isLt)
  rw [Nat.zero_add] at hd
  have hv := original_proof_components hL B1SliceCore.JTrTag.stage.key P D t.val hist acc df tr active H u b sp rc ac hd hrun
  have hch : challengeFp2Of (u (b + P.draws t.val + 1)) = segCs u (⟨27,by decide⟩) t := SolB1DHostCode.output_code_cs cfg vd u t
  have hrho : ZkSD2Acc.slotRhoFull P u b t.val = segRhos u (⟨27,by decide⟩) t :=
    (SolB1DMaskCode.slot_rhos_atLog (outBp cfg vd) ((outBp cfg vd).endpointLogN) u b t.val).trans (SolB1DHostCode.output_code_rhos cfg vd u t)
  dsimp only at hv
  rw [hch,hrho] at hv
  have hp := SolB1DNativeReaders.actual_output_poly_reader hR hW hIn hOut cfg dBase hJ hB vd y cs u t.val
  have hfields := polynomial_callback_fields P (nativeOutputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs)) (fun _ => outAsgL1 hOut dBase cs.1.2 vd y w u) jOutcSel
    (outPlaneL1 hR hW hIn vd y w) (outPlaneL1 hR hW hIn vd y w) (nativeMTable (⟨27,by decide⟩) c) (pairAt w .outC (jOutcSel t.val)) (pairAt w .outC (jOutcSel t.val)) t.val hist acc df hp
  have hscalar := congrFun hfields.1 (segCs u (⟨27,by decide⟩) t)
  have hacc := SolB1DSlotScalar.native_scalar_cs_congr P (fun _ => outAsgL1 hOut dBase cs.1.2 vd y w u) jOutcSel (outPlaneL1 hR hW hIn vd y w)
    (nativeMTable (⟨27,by decide⟩) c) (pairAt w .outC (jOutcSel t.val)) t.val hist acc (scalarPrefixAcc (outBp cfg vd) u (outB0) t.val) df (segCs u (⟨27,by decide⟩) t) hcs
  have hsc := SolB1DSlotScalar.output_prefix_scalar cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha y w cs.1.2 cRef t hist
  have hround := SolB1DSlotRounds.output_answer_rounds cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha y w cs.1.2 cRef t hist acc
    ⟨u (b + P.draws t.val + 2),0,B1SliceCore.JTrTag.stage.key⟩ H
  have ht : ConcreteSlots.privateWords shdP_U shdP_hbij P ((nativeOutputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs)) hist)
      (jOutcSel t.val) (outPlaneL1 hR hW hIn vd y w) (pairAt w .outC (jOutcSel t.val)) df
      ((segRhos u (⟨27,by decide⟩) t).take (slotShape P t.val).1) ((segRhos u (⟨27,by decide⟩) t).drop (slotShape P t.val).1) =
      ConcreteSlots.privateWords shdP_U shdP_hbij P (outAsgL1 hOut dBase cs.1.2 vd y w u) (jOutcSel t.val) (outPlaneL1 hR hW hIn vd y w) (pairAt w .outC (jOutcSel t.val)) df
        ((segRhos u (⟨27,by decide⟩) t).take (slotShape P t.val).1) ((segRhos u (⟨27,by decide⟩) t).drop (slotShape P t.val).1) := by
    rw [SolB1DNativeReaders.actual_output_reader]
  have hs : D.scalar t.val hist acc df (segCs u (⟨27,by decide⟩) t) = _ := hscalar.trans (hacc.trans hsc)
  have hr := hround
  dsimp only at hr
  rw [← congrFun hfields.2 (segCs u (⟨27,by decide⟩) t)] at hr
  have htm : D.terms t.val hist acc df (segCs u (⟨27,by decide⟩) t) (segRhos u (⟨27,by decide⟩) t) = _ := ht
  rw [hs,hr,htm] at hv
  exact hv

/-- The existing program-side complete block proof at one public slot. -/
noncomputable def blockProofValue (cRef : ShdL2Coins GF shdP_K shdP_L2Spec) (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) : SlotProof :=
  let u := extend v
  let w := jL1CoinsEquiv hJ hB cs.1.1
  let P := atLog ((incCfg cfg vd).middle k) (((incCfg cfg vd).middle k).endpointLogN)
  let df := blkDfU cfg vd u k t.val
  let c := cs.1.2 (blkSeg k)
  let hist := blkHistU cfg vd u k t.val
  programSlotProof (blkSeg k) (SolB1DHostCode.answerHosts cfg u) u
      (blkFL1 hR hW hIn cfg dBase cRef vd u y w k) c t (ConcreteSlots.privateWords shdP_U shdP_hbij P (BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k) ((drL1 dBase cs.1.2 w).block k) ((drL1 dBase cs.1.2 w).compact k) hist) (Blk.selected k.val t.val) (blkPlaneL1 hR hW hIn vd y w k) (pairAt w (.block k.val) (Blk.selected k.val t.val)) df
        ((segRhos u (blkSeg k) t).take (slotShape P t.val).1) ((segRhos u (blkSeg k) t).drop (slotShape P t.val).1))

include ha hx0 in
/-- All three fields of one ORIGINAL deployed block proof, using the same
public definition, scalar prefix, round writer and ordered terminal words. -/
theorem block_fixed_proof (cRef : ShdL2Coins GF shdP_K shdP_L2Spec)
    (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) (acc : Acc) (tr : Tr) (active : Bool)
    (H : QB L → Dig) (sp : SlotProof) (rc : SlotRec) (ac : Acc) :
    let u := extend v
    let w := jL1CoinsEquiv hJ hB cs.1.1
    let P := atLog ((incCfg cfg vd).middle k) (((incCfg cfg vd).middle k).endpointLogN)
    let b := blkB0 k + slotsFixedLen ((incCfg cfg vd).middle k) 0 t.val
    let hist := blkHistU cfg vd u k t.val
    let c := cs.1.2 (blkSeg k)
    let D := ConcreteSlots.slotData shdP_U shdP_hbij P (readBlock shdP_U ((dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs).middle k))
      (Blk.selected k.val) (blkPlaneL1 hR hW hIn vd y w k) (nativeMTable (blkSeg k) c) (pairAt w (.block k.val) (Blk.selected k.val t.val))
    acc.cs = (scalarPrefixAcc ((incCfg cfg vd).middle k) u (blkB0 k) t.val).cs →
    ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key P D t.val active hist acc tr).res H u b).1 = some (sp,rc,ac) →
    sp = blockProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase) (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) cRef k t := by
  intro u w P b hist c D hcs hrun
  let df := blkDfU cfg vd u k t.val
  obtain ⟨_,hdefs⟩ := ZkSD2BlkH.blk_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ha vd y k
  have hd := loopDf_spec (hdefs t.val (by simpa only [ZkSD2BlkG.segOf_ns] using t.isLt))
  rw [Nat.zero_add] at hd
  have hv := original_proof_components hL B1SliceCore.JTrTag.stage.key P D t.val hist acc df tr active H u b sp rc ac hd hrun
  have hch : challengeFp2Of (u (b + P.draws t.val + 1)) = segCs u (blkSeg k) t := SolB1DMidCode.middle_code_cs cfg vd u k t
  have hrho : ZkSD2Acc.slotRhoFull P u b t.val = segRhos u (blkSeg k) t :=
    (SolB1DMaskCode.slot_rhos_atLog ((incCfg cfg vd).middle k) (((incCfg cfg vd).middle k).endpointLogN) u b t.val).trans (SolB1DMidCode.middle_code_rhos cfg vd u k t)
  dsimp only at hv
  rw [hch,hrho] at hv
  have hp := SolB1DNativeReaders.actual_block_poly_reader hR hW hIn hOut cfg dBase hJ hB vd y cs u k t.val
  have hfields := polynomial_callback_fields P (readBlock shdP_U ((dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs).middle k)) ((fun hist => BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k) ((drL1 dBase cs.1.2 w).block k) ((drL1 dBase cs.1.2 w).compact k) hist)) (Blk.selected k.val)
    (blkPlaneL1 hR hW hIn vd y w k) (blkPlaneL1 hR hW hIn vd y w k) (nativeMTable (blkSeg k) c) (pairAt w (.block k.val) (Blk.selected k.val t.val)) (pairAt w (.block k.val) (Blk.selected k.val t.val)) t.val hist acc df hp
  have hscalar := congrFun hfields.1 (segCs u (blkSeg k) t)
  have hacc := SolB1DSlotScalar.native_scalar_cs_congr P ((fun hist => BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k) ((drL1 dBase cs.1.2 w).block k) ((drL1 dBase cs.1.2 w).compact k) hist)) (Blk.selected k.val) (blkPlaneL1 hR hW hIn vd y w k)
    (nativeMTable (blkSeg k) c) (pairAt w (.block k.val) (Blk.selected k.val t.val)) t.val hist acc (scalarPrefixAcc ((incCfg cfg vd).middle k) u (blkB0 k) t.val) df (segCs u (blkSeg k) t) hcs
  have hsc := SolB1DSlotScalar.block_prefix_scalar cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha y w cs.1.2 cRef k t
  have hround := SolB1DSlotRounds.block_answer_rounds cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha y w cs.1.2 cRef k t acc
    ⟨u (b + P.draws t.val + 2),0,B1SliceCore.JTrTag.stage.key⟩ H
  have ht : ConcreteSlots.privateWords shdP_U shdP_hbij P ((readBlock shdP_U ((dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs).middle k)) hist)
      (Blk.selected k.val t.val) (blkPlaneL1 hR hW hIn vd y w k) (pairAt w (.block k.val) (Blk.selected k.val t.val)) df
      ((segRhos u (blkSeg k) t).take (slotShape P t.val).1) ((segRhos u (blkSeg k) t).drop (slotShape P t.val).1) =
      ConcreteSlots.privateWords shdP_U shdP_hbij P (BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k) ((drL1 dBase cs.1.2 w).block k) ((drL1 dBase cs.1.2 w).compact k) hist) (Blk.selected k.val t.val) (blkPlaneL1 hR hW hIn vd y w k) (pairAt w (.block k.val) (Blk.selected k.val t.val)) df
        ((segRhos u (blkSeg k) t).take (slotShape P t.val).1) ((segRhos u (blkSeg k) t).drop (slotShape P t.val).1) := by
    rw [SolB1DNativeReaders.actual_block_reader]
  have hs : D.scalar t.val hist acc df (segCs u (blkSeg k) t) = _ := hscalar.trans (hacc.trans hsc)
  have hr := hround
  dsimp only at hr
  rw [← congrFun hfields.2 (segCs u (blkSeg k) t)] at hr
  have htm : D.terms t.val hist acc df (segCs u (blkSeg k) t) (segRhos u (blkSeg k) t) = _ := ht
  rw [hs,hr,htm] at hv
  exact hv

include ha hx0 in
/-- Reconstruct the WHOLE original deployed input slot-proof list, preserving
its exact order and each SAME raw proof. The original successful loop and
its real source-ready start invariant remain intermediate execution inputs. -/
theorem input_loop_proofs (cRef : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (head : EndpointSlotHead) (pairs : LivePairs) (census : Census)
    (H : QB L → Dig) (active : Bool) (sps : List SlotProof) (last : SlotCursor) :
    let u := extend v
    let C := incCfg cfg vd
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs
    let P := incBp cfg vd u
    let elog := incEl cfg vd
    pairs.agrees sample.prepared →
    ((ownedSlotsFixedProg L hL P elog (jIncSel) ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot sample (incChU u)) sample.prepared .inC
      (Fp2.zero) (Fp2.zero) (Fp2.zero) (shdSegNS ⟨0,by decide⟩) active 0 (OwnedSchedule.slotStart head pairs census)).res H u (incB0)).1 = some (sps,last) →
    sps = List.ofFn (inputProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase) (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) (hPins:=hPins) cRef) := by
  intro u C sample P elog hstart hloop
  let w := jL1CoinsEquiv hJ hB cs.1.1
  have hprep : sample.prepared = ZkSD2IncF.srcL1 (ZkSD2IncF.incTraj hR hW hIn vd y) w :=
    ZkSD2Pln.dss_prepared_L1 R hR hW hIn hOut cfg dBase hJ hB vd y cs
  have hfamily : ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot sample (incChU u)) = fun j pair => ConcreteSlots.slotData shdP_U shdP_hbij
      (atLog P (elog j)) (nativeInputReader C sample (incChU u)) (jIncSel) (ConcreteSlots.scheduledPlane sample.prepared .inC) (sample.input.m) pair := by
    funext j
    exact SolB1DStepWords.native_input_slot_nf C sample (incChU u) j
  have hm := (SolB1DStepWords.actual_sample_mask_values hR hW hIn hOut cfg dBase vd y cs).1
  rw [hfamily,hprep,hm] at hloop
  rw [hprep] at hstart
  have hlen := original_loop_proof_length hL P elog (jIncSel) _ _ .inC (Fp2.zero) (Fp2.zero) (Fp2.zero) H u
    (shdSegNS ⟨0,by decide⟩) 0 active (OwnedSchedule.slotStart head pairs census) (incB0) sps last hloop
  apply proof_list_of_positions (shdSegNS ⟨0,by decide⟩) sps (inputProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase) (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) (hPins:=hPins) cRef) hlen
  intro t
  obtain ⟨before,after,sp,act,rc,ac,hitem,_,hcs,_,_,hraw⟩ := SolB1DStepWords.native_loop_raw_proofs hL P elog
    (nativeInputReader C sample (incChU u)) (jIncSel) (nativeMTable (⟨0,by decide⟩) (cs.1.2 (⟨0,by decide⟩))) .inC (Fp2.zero) (Fp2.zero) (Fp2.zero)
    (ZkSD2IncF.incTraj hR hW hIn vd y) w head pairs census hstart H u (incB0) (shdSegNS ⟨0,by decide⟩) active sps last hloop t.val t.isLt
  have he := input_fixed_proof hR hW hIn hOut cfg dBase hJ hB vd y cs hL hdom hsh hx0 v ha hPins cRef t before.acc before.tr true H sp rc ac hcs hraw
  exact hitem.trans (congrArg some he)

include ha hx0 in
/-- Reconstruct the WHOLE original deployed output slot-proof list, preserving
its exact order and each SAME raw proof. The original successful loop and
its real source-ready start invariant remain intermediate execution inputs. -/
theorem output_loop_proofs (cRef : ShdL2Coins GF shdP_K shdP_L2Spec) (head : EndpointSlotHead) (pairs : LivePairs) (census : Census)
    (H : QB L → Dig) (active : Bool) (sps : List SlotProof) (last : SlotCursor) :
    let u := extend v
    let C := incCfg cfg vd
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs
    let P := outBp cfg vd
    let elog := fun _ : ℕ => (outBp cfg vd).endpointLogN
    pairs.agrees sample.prepared →
    ((ownedSlotsFixedProg L hL P elog (jOutcSel) ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot sample) sample.prepared .outC
      ((OutcV.bga (ZkSD2OutF.outChU u)).1) ((OutcV.bga (ZkSD2OutF.outChU u)).2.1) ((OutcV.bga (ZkSD2OutF.outChU u)).2.2) (shdSegNS ⟨27,by decide⟩) active 0 (OwnedSchedule.slotStart head pairs census)).res H u (outB0)).1 = some (sps,last) →
    sps = List.ofFn (outputProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) cRef) := by
  intro u C sample P elog hstart hloop
  let w := jL1CoinsEquiv hJ hB cs.1.1
  have hprep : sample.prepared = ZkSD2IncF.srcL1 (ZkSD2IncF.incTraj hR hW hIn vd y) w :=
    ZkSD2Pln.dss_prepared_L1 R hR hW hIn hOut cfg dBase hJ hB vd y cs
  have hfamily : ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot sample) = fun j pair => ConcreteSlots.slotData shdP_U shdP_hbij
      (atLog P (elog j)) (nativeOutputReader C sample) (jOutcSel) (ConcreteSlots.scheduledPlane sample.prepared .outC) (sample.output.m) pair := by
    funext j
    exact SolB1DStepWords.native_output_slot_nf C sample j
  have hm := (SolB1DStepWords.actual_sample_mask_values hR hW hIn hOut cfg dBase vd y cs).2.1
  rw [hfamily,hprep,hm] at hloop
  rw [hprep] at hstart
  have hlen := original_loop_proof_length hL P elog (jOutcSel) _ _ .outC ((OutcV.bga (ZkSD2OutF.outChU u)).1) ((OutcV.bga (ZkSD2OutF.outChU u)).2.1) ((OutcV.bga (ZkSD2OutF.outChU u)).2.2) H u
    (shdSegNS ⟨27,by decide⟩) 0 active (OwnedSchedule.slotStart head pairs census) (outB0) sps last hloop
  apply proof_list_of_positions (shdSegNS ⟨27,by decide⟩) sps (outputProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) cRef) hlen
  intro t
  obtain ⟨before,after,sp,act,rc,ac,hitem,_,hcs,_,_,hraw⟩ := SolB1DStepWords.native_loop_raw_proofs hL P elog
    (nativeOutputReader C sample) (jOutcSel) (nativeMTable (⟨27,by decide⟩) (cs.1.2 (⟨27,by decide⟩))) .outC ((OutcV.bga (ZkSD2OutF.outChU u)).1) ((OutcV.bga (ZkSD2OutF.outChU u)).2.1) ((OutcV.bga (ZkSD2OutF.outChU u)).2.2)
    (ZkSD2IncF.incTraj hR hW hIn vd y) w head pairs census hstart H u (outB0) (shdSegNS ⟨27,by decide⟩) active sps last hloop t.val t.isLt
  have he := output_fixed_proof hR hW hIn hOut cfg dBase hJ hB vd y cs hL hdom hsh hx0 v ha cRef t before.acc before.tr true H sp rc ac hcs hraw
  exact hitem.trans (congrArg some he)

include ha hx0 in
/-- Reconstruct the WHOLE original deployed block slot-proof list, preserving
its exact order and each SAME raw proof. The original successful loop and
its real source-ready start invariant remain intermediate execution inputs. -/
theorem block_loop_proofs (cRef : ShdL2Coins GF shdP_K shdP_L2Spec) (k : Fin blocks) (head : EndpointSlotHead) (pairs : LivePairs) (census : Census)
    (H : QB L → Dig) (active : Bool) (sps : List SlotProof) (last : SlotCursor) :
    let u := extend v
    let C := incCfg cfg vd
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs
    let P := C.middle k
    let elog := fun _ : ℕ => (C.middle k).endpointLogN
    pairs.agrees sample.prepared →
    ((ownedSlotsFixedProg L hL P elog (Blk.selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot sample k) sample.prepared (.block k.val)
      ((ZkSD2BlkG.blkBgaU u k).1) ((ZkSD2BlkG.blkBgaU u k).2.1) ((ZkSD2BlkG.blkBgaU u k).2.2) (shdSegNS (blkSeg k)) active 0 (OwnedSchedule.slotStart head pairs census)).res H u (blkB0 k)).1 = some (sps,last) →
    sps = List.ofFn (blockProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase) (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) cRef k) := by
  intro u C sample P elog hstart hloop
  let w := jL1CoinsEquiv hJ hB cs.1.1
  have hprep : sample.prepared = ZkSD2IncF.srcL1 (ZkSD2IncF.incTraj hR hW hIn vd y) w :=
    ZkSD2Pln.dss_prepared_L1 R hR hW hIn hOut cfg dBase hJ hB vd y cs
  have hfamily : ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot sample k) = fun j pair => ConcreteSlots.slotData shdP_U shdP_hbij
      (atLog P (elog j)) (readBlock shdP_U (sample.middle k)) (Blk.selected k.val) (ConcreteSlots.scheduledPlane sample.prepared (.block k.val)) ((sample.middle k).mask) pair := by
    funext j
    exact SolB1DStepWords.native_block_slot_nf C sample k j
  have hm := (SolB1DStepWords.actual_sample_mask_values hR hW hIn hOut cfg dBase vd y cs).2.2 k
  rw [hfamily,hprep,hm] at hloop
  rw [hprep] at hstart
  have hlen := original_loop_proof_length hL P elog (Blk.selected k.val) _ _ (.block k.val) ((ZkSD2BlkG.blkBgaU u k).1) ((ZkSD2BlkG.blkBgaU u k).2.1) ((ZkSD2BlkG.blkBgaU u k).2.2) H u
    (shdSegNS (blkSeg k)) 0 active (OwnedSchedule.slotStart head pairs census) (blkB0 k) sps last hloop
  apply proof_list_of_positions (shdSegNS (blkSeg k)) sps (blockProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase) (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) cRef k) hlen
  intro t
  obtain ⟨before,after,sp,act,rc,ac,hitem,_,hcs,_,_,hraw⟩ := SolB1DStepWords.native_loop_raw_proofs hL P elog
    (readBlock shdP_U (sample.middle k)) (Blk.selected k.val) (nativeMTable (blkSeg k) (cs.1.2 (blkSeg k))) (.block k.val) ((ZkSD2BlkG.blkBgaU u k).1) ((ZkSD2BlkG.blkBgaU u k).2.1) ((ZkSD2BlkG.blkBgaU u k).2.2)
    (ZkSD2IncF.incTraj hR hW hIn vd y) w head pairs census hstart H u (blkB0 k) (shdSegNS (blkSeg k)) active sps last hloop t.val t.isLt
  have he := block_fixed_proof hR hW hIn hOut cfg dBase hJ hB vd y cs hL hdom hsh hx0 v ha cRef k t before.acc before.tr true H sp rc ac hcs hraw
  exact hitem.trans (congrArg some he)

end Actual

/-- A component proof record driven by the CURRENT native private reader
and ORIGINAL native round writer, retaining repeated terminal words. -/
noncomputable def proofValueFixture (a : shdP_K)
    (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (u : ℕ → Dig) : SlotProof :=
  let x := SolB1DNativeReaders.readerFixturePoly a (fun _ => 0)
  ⟨ofK shdP_U shdP_hbij x,SolB1DSlotRounds.roundNVOut c u,[ofK shdP_U shdP_hbij x,ofK shdP_U shdP_hbij x]⟩

/-- Reconstruct ALL three fields at every mask coin and answer vector,
using the actual native-reader and original-writer component laws. -/
theorem proof_value_fixture_fields (a : shdP_K)
    (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (u : ℕ → Dig) :
    proofValueFixture a c u = ⟨ofK shdP_U shdP_hbij a,SolB1DSlotRounds.roundNVWords c u,
      [ofK shdP_U shdP_hbij a,ofK shdP_U shdP_hbij a]⟩ := by
  apply proof_eq_components
  · change ofK shdP_U shdP_hbij (SolB1DNativeReaders.readerFixturePoly a (fun _ => 0)) = _
    rw [SolB1DNativeReaders.reader_fixture_value]
  · exact SolB1DSlotRounds.round_nv_native c u
  · change [ofK shdP_U shdP_hbij (SolB1DNativeReaders.readerFixturePoly a (fun _ => 0)),
      ofK shdP_U shdP_hbij (SolB1DNativeReaders.readerFixturePoly a (fun _ => 0))] = _
    rw [SolB1DNativeReaders.reader_fixture_value]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := shdP_K
  premises a := a = 1
  honestAccepts a := ∀ c u, proofValueFixture a c u =
    ⟨ofK shdP_U shdP_hbij 1,SolB1DSlotRounds.roundNVWords c u,[ofK shdP_U shdP_hbij 1,ofK shdP_U shdP_hbij 1]⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(1 : shdP_K),rfl,proof_value_fixture_fields 1⟩

/-- Changing the native nonzero reader to zero changes the complete proof. -/
theorem nonVacuity_discriminates (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (u : ℕ → Dig) :
    proofValueFixture 0 c u ≠ proofValueFixture 1 c u := by
  intro h
  rw [proof_value_fixture_fields,proof_value_fixture_fields] at h
  have hf := congrArg (fun p : SlotProof => p.scalar.toK shdP_U) h
  change (ofK shdP_U shdP_hbij 0).toK shdP_U = (ofK shdP_U shdP_hbij 1).toK shdP_U at hf
  rw [toK_ofK,toK_ofK] at hf
  exact zero_ne_one hf

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DProofValues
