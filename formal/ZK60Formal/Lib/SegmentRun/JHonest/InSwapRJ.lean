/-
FINDING 13 (i)-(ii) of the J8 lane record at IN-C: **the rule-`lr` IN-C record against v1's, through single-sided
normal forms and the symbolic swap of `SlotSwapRJ`.**

* `inAssignJ`, `inSlotGen`: the IN-C slot data family of the producer's algorithms as a function of the public data
  and of the block parameter record; `inSlotR_eq` / `inSlotV_eq` (single-sided): the corrected producer's and v1's
  `inSlot` are `inSlotGen` at their own record; `inSlotGen_swap`.
* `incBp_swap`: for two IN-C records with the same public data, geometry and stage `Dim`, one's block parameters are
  the other's with the three opening-check fields swapped (symbolic in both records).
* `inVR_pub`, `inVR_geo`, `inVR_blk`, `inVR_lay` (each side to its normal form, then chained), **`inBpR_swap`**: the
  rule-`lr` record's block parameters are v1's with the swap.
* Field lemmas at the rule-`lr` record (`inQR_define`, `inQR_draws`, `inQR_slotShape`, `inQR_slotDefChecks`): its
  slot-level fields are v1's at the same context.
* `InBodyQ`: the IN-C sample clause body (the IN-C clause of `HonestDetOkGC.HonestSampleDetOkG3`) at a record `Q`,
  public data `pub`, geometry `geo`, layout `lay`, head `hd`; **`inBodyQ_swap`** (symbolic): it does not read the
  opening-check fields; **`inBodyQ_R_iff`**: at the rule-`lr` record it is v1's at the same head.

No defeq check ever meets the two concrete records: each side is moved to a normal form on its own and the swap is
symbolic.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance the rule-`lr` IN-C record's slot shapes are
v1's at every context and slot, while (failure control) its `pcsVerify` field is the rule's, not v1's literal field
(the records differ, the swap is not the identity: the twin record and v1's agree on `define` at slot `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SlotSwapRJ
import ZK60Formal.Lib.SegmentRun.JHonest.TraceStateRJ
import ZK60Formal.Lib.SegmentRun.JHonest.HonestDetOkGC

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InSwapRJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.WriterShape
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart LoopArithmetic proveLoop)
open ZK60.Lib.SegmentRun.JHonest.SlotSwapRJ
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC inInstanceVR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private readTable from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-! ## 1. The IN-C slot data family -/

/-- The IN-C table reader of the producer's algorithms (`NativeWiring.algorithms`, `LeafRuleRun.algorithmsR`). -/
noncomputable def inAssignJ (pub : IncPub) (s : NativeWiring.NativeSample) (ch : List Fp2) :
    Hist → Block.Cm → Block.ZClaim → shdP_K :=
  fun _ c z => match c with
    | .a => readTable shdP_U pub.lt s.input.a z
    | .h => readTable shdP_U pub.lt (s.input.h ch) z
    | .inp => readTable shdP_U pub.epLogN s.token z
    | .out => 0

/-- The IN-C slot data family at the record `Q`. -/
noncomputable def inSlotGen (pub : IncPub) (bl : ℕ) (s : NativeWiring.NativeSample) (ch : List Fp2) (Q : BlockParams) :
    (ix : ℕ) → Fp2 → SlotData (atLog Q (incElog pub bl ix)) :=
  fun ix => ConcreteSlots.slotData shdP_U shdP_hbij (atLog Q (incElog pub bl ix)) (inAssignJ pub s ch) jIncSel
    (ConcreteSlots.scheduledPlane s.prepared .inC) s.input.m

variable (lr : LeafRule)

theorem inSlotR_eq (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (ch : List Fp2) :
    (cfgAlgsRC lr P).inSlot s ch =
      inSlotGen (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN s ch
        ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub ch)) := rfl

theorem inSlotV_eq (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (ch : List Fp2) :
    (cfgAlgs P).inSlot s ch =
      inSlotGen (inInstanceV P).pub (inInstanceV P).geo.bLogN s ch
        ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch)) := rfl

section Sw

variable {Q : BlockParams}
  (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
  (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
  (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

theorem swapV_define : (swapV Q m c p).define = Q.define := rfl

theorem swapV_draws : (swapV Q m c p).draws = Q.draws := rfl

theorem inSlotGen_swap (pub : IncPub) (bl : ℕ) (s : NativeWiring.NativeSample) (ch : List Fp2) :
    inSlotGen pub bl s ch (swapV Q m c p) = swapFam m c p (incElog pub bl) (inSlotGen pub bl s ch Q) := by
  funext ix z
  exact slotData_swap m c p (Q := atLog Q (incElog pub bl ix)) shdP_U shdP_hbij _ _ _ _ z

variable (H : HIn → Dig) (elog : ℕ → ℕ)

theorem jStSlotProve_own_swap (D : (s : ℕ) → Fp2 → SlotData (atLog Q (elog s))) (i : ℕ) (lane : Lane)
    (plane : List Fp) (pair : Fp2) (sel : Option Lane) (hist : Hist) (acc : Acc) (t : Tr) :
    jStSlotProve H (atLog (swapV Q m c p) (elog i))
        (OwnedSlot.ownSlotData (atLog (swapV Q m c p) (elog i)) (swapFam m c p elog D i) lane plane pair)
        sel i hist acc t =
      jStSlotProve H (atLog Q (elog i)) (OwnedSlot.ownSlotData (atLog Q (elog i)) (D i) lane plane pair)
        sel i hist acc t :=
  jStSlotProve_swap m c p H (OwnedSlot.ownSlotData (atLog Q (elog i)) (D i) lane plane pair) sel i hist acc t

theorem jStRoute_atLog_swap (e : ℕ) (sel : Option Lane) (s : ℕ) (hist : Hist) (t : Tr) :
    jStRoute H (atLog (swapV Q m c p) e) sel s hist t = jStRoute H (atLog Q e) sel s hist t := rfl

theorem checkSelected_atLog_swap (e : ℕ) (plane : List Fp) (pair : Fp2) (lane : Lane) (s : ℕ) (hist : Hist)
    (r : OwnedSlot.SlotRun) :
    OwnedSlot.checkSelected (atLog (swapV Q m c p) e) plane pair lane s hist r =
      OwnedSlot.checkSelected (atLog Q e) plane pair lane s hist r := rfl

end Sw

/-! ## 2. The records -/

theorem incBp_swap (V W : IncV) (hpub : V.pub = W.pub) (hgeo : V.geo = W.geo) (hblk : V.blk = W.blk)
    (cx : IncCtx) :
    V.bp cx = swapV (W.bp cx) V.maskVerify (IncV.checkOpening V) V.pcsVerify := by
  unfold IncV.bp; unfold IncV.geom; unfold IncV.lay
  rw [hpub, hgeo, hblk]
  rfl

theorem inVR_pub_nf (P : NativeWiring.ShieldInstance) :
    (inInstanceVR lr P).pub = shdP_incPub P.statement P.embeddingDigest P.embeddingFold := rfl

theorem inV_pub_nf (P : NativeWiring.ShieldInstance) :
    (inInstanceV P).pub = shdP_incPub P.statement P.embeddingDigest P.embeddingFold := rfl

theorem inVR_geo_nf (P : NativeWiring.ShieldInstance) : (inInstanceVR lr P).geo = shdP_incGeo P.inRow := rfl

theorem inV_geo_nf (P : NativeWiring.ShieldInstance) : (inInstanceV P).geo = shdP_incGeo P.inRow := rfl

theorem inVR_blk_nf (P : NativeWiring.ShieldInstance) : (inInstanceVR lr P).blk = shdP_stgDim := rfl

theorem inV_blk_nf (P : NativeWiring.ShieldInstance) : (inInstanceV P).blk = shdP_stgDim := rfl

theorem inVR_pub (P : NativeWiring.ShieldInstance) : (inInstanceVR lr P).pub = (inInstanceV P).pub := by
  rw [inVR_pub_nf, inV_pub_nf]

theorem inVR_geo (P : NativeWiring.ShieldInstance) : (inInstanceVR lr P).geo = (inInstanceV P).geo := by
  rw [inVR_geo_nf, inV_geo_nf]

theorem inVR_blk (P : NativeWiring.ShieldInstance) : (inInstanceVR lr P).blk = (inInstanceV P).blk := by
  rw [inVR_blk_nf, inV_blk_nf]

theorem inVR_lay (P : NativeWiring.ShieldInstance) : (inInstanceVR lr P).lay = (inInstanceV P).lay := by
  unfold IncV.lay; rw [inVR_pub, inVR_geo]

theorem inBpR_swap (P : NativeWiring.ShieldInstance) (cx : IncCtx) :
    (inInstanceVR lr P).bp cx =
      swapV ((inInstanceV P).bp cx) (inInstanceVR lr P).maskVerify (IncV.checkOpening (inInstanceVR lr P))
        (inInstanceVR lr P).pcsVerify :=
  incBp_swap _ _ (inVR_pub lr P) (inVR_geo lr P) (inVR_blk lr P) cx

/-! ## 3. Field lemmas at the rule-`lr` record -/

theorem inQR_define (P : NativeWiring.ShieldInstance) (cx : IncCtx) (e : ℕ) :
    (atLog ((inInstanceVR lr P).bp cx) e).define = (atLog ((inInstanceV P).bp cx) e).define := by
  rw [inBpR_swap, atLog_swap_define]

theorem inQR_draws (P : NativeWiring.ShieldInstance) (cx : IncCtx) (e : ℕ) :
    (atLog ((inInstanceVR lr P).bp cx) e).draws = (atLog ((inInstanceV P).bp cx) e).draws := by
  rw [inBpR_swap, atLog_swap_draws]

theorem inQR_slotShape (P : NativeWiring.ShieldInstance) (cx : IncCtx) (e i : ℕ) :
    slotShape (atLog ((inInstanceVR lr P).bp cx) e) i = slotShape (atLog ((inInstanceV P).bp cx) e) i := by
  rw [inBpR_swap, atLog_swap_slotShape]

theorem inQR_slotDefChecks (P : NativeWiring.ShieldInstance) (cx : IncCtx) (e i : ℕ) (acc : Acc) (df : SlotDef) :
    slotDefChecks (atLog ((inInstanceVR lr P).bp cx) e) i acc df =
      slotDefChecks (atLog ((inInstanceV P).bp cx) e) i acc df := by
  rw [inBpR_swap, atLog_swap, slotDefChecks_swap]

/-! ## 4. The IN-C sample clause body -/

/-- **The IN-C sample clause body** (the conclusion of `HonestDetOkGC.HonestSampleDetOkG3.hInDet` after its `let`s) at
the block parameter record `Q`, public data `pub`, geometry `geo`, layout `lay`, the sample `s`, the head `hd`, the
live pairs and census. The slot data is `inSlotGen pub geo.bLogN s hd.draws Q` (the producer's). -/
def InBodyQ (H : HIn → Dig) (pub : IncPub) (geo : IncGeo) (lay : Lay) (s : NativeWiring.NativeSample)
    (hd : EndpointSlotHead) (pairs : LivePairs) (census : Census) (Q : BlockParams) : Prop :=
  (∀ i < 4, 1 ≤ slotD (StageV.atLog Q (incElog pub geo.bLogN i)) i ∧
      slotD (StageV.atLog Q (incElog pub geo.bLogN i)) i < gP) ∧
    LoopArithmetic H Q (incElog pub geo.bLogN) jIncSel (inSlotGen pub geo.bLogN s hd.draws Q)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero shdP_U 4 0 (slotStart hd pairs census) ∧
    (∀ i < 4, ∀ cur, proveSlotCursor H Q (incElog pub geo.bLogN) jIncSel (inSlotGen pub geo.bLogN s hd.draws Q)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero i 0 (slotStart hd pairs census) = some cur →
      (∀ df, (StageV.atLog Q (incElog pub geo.bLogN i)).define i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
          (Tr.challengeFp2Vec H cur.tr ((StageV.atLog Q (incElog pub geo.bLogN i)).draws i)).1 = .ok df →
        jStRoute H (StageV.atLog Q (incElog pub geo.bLogN i)) (jIncSel i) i
          (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.tr = .ok ()) ∧
      (∀ (lane : Lane), jIncSel i = some lane →
        (∃ tk, cur.pairs.take .inC lane = some tk) ∧
        (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
         jStSlotProve H (StageV.atLog Q (incElog pub geo.bLogN i))
           (OwnedSlot.ownSlotData (StageV.atLog Q (incElog pub geo.bLogN i))
             (inSlotGen pub geo.bLogN s hd.draws Q i) lane
             (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
           (some lane) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr = .ok r →
         (∃ sel, OwnedSlot.checkSelected (StageV.atLog Q (incElog pub geo.bLogN i))
           (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
           lane i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) r = .ok sel) ∧
         (∃ cen', pushAll cur.census .inC r.2.2.2.1 = some cen')))) ∧
    (∀ slots cur1,
      proveLoop H Q (incElog pub geo.bLogN) jIncSel (inSlotGen pub geo.bLogN s hd.draws Q)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (slotStart hd pairs census) = .ok (slots, cur1) →
      (let fs := cur1.acc.fs ++ cur1.acc.hostFs
       let hs := cur1.acc.claims.h ++ [lay.logupSumClaim]
       fs.length = lay.nFunctionals ∧
       (∀ j : Fin (fs.map toMF).length,
         ((fs.map toMF).get j).value.toK shdP_U =
           mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 4)
             (mA shdP_U s.input.m 4) j) ∧
       (∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim c)) ∧
       (∀ c ∈ hs, ClaimTrue shdP_U (2 ^ 12) 12 (s.input.h hd.draws).rows (toZClaim c)) ∧
       (∀ c ∈ cur1.acc.claims.inp, ClaimTrue shdP_U (2 ^ 8) 8 s.token.rows (toZClaim c)) ∧
       cur1.acc.claims.a.length ≤ 16384 ∧ hs.length ≤ 16384 ∧
       cur1.acc.claims.out = [] ∧
       (∃ c p0 p1 p2, cur1.acc.claims.inp = [c] ∧ c.parts = [p0, p1, p2] ∧
         StageV.partRows p0 pub.epN = (0, geo.epDataRows) ∧
         StageV.partRows p1 pub.epN = (geo.epDataRows, geo.epDataRows + 1) ∧
         StageV.partRows p2 pub.epN = (geo.epDataRows + 1, geo.epDataRows + 2) ∧
         (c.parts.all fun p => !p.coef.isZero) = true) ∧
       (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims cur1.acc.claims.a (2 ^ 12) lay.aRows lay.aSiteRows none lay.aProx = .ok () ∧
         openingGroupsAt cur1.acc.claims.a lay.logN = .ok gA ∧
         (gA.length = incAGroups ∨ CollFireJ.KeyColl CollSiteJ.repsInA cur1.recs) ∧
         (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
       (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims hs (2 ^ 12) lay.hRows lay.hSiteRows (some lay.hURows) lay.hProx = .ok () ∧
         openingGroupsAt hs lay.logN = .ok gH ∧ (gH.length = incHGroups ∨ CollFireJ.KeyColl CollSiteJ.repsInH cur1.recs) ∧
         (gH.map Prod.snd).sum = hs.length)))

/-- **The IN-C sample clause body does not read the opening-check fields** (symbolic `Q`). -/
theorem inBodyQ_swap {Q : BlockParams}
    (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (H : HIn → Dig) (pub : IncPub) (geo : IncGeo) (lay : Lay) (s : NativeWiring.NativeSample)
    (hd : EndpointSlotHead) (pairs : LivePairs) (census : Census) :
    InBodyQ H pub geo lay s hd pairs census (swapV Q m c p) ↔ InBodyQ H pub geo lay s hd pairs census Q := by
  unfold InBodyQ
  rw [inSlotGen_swap]
  simp only [atLog_swap_slotD, loopArithmetic_swap, proveSlotCursor_swap, proveLoop_swap,
    jStRoute_atLog_swap, jStSlotProve_own_swap, checkSelected_atLog_swap, swapV_define,
    swapV_draws]

/-- **At the rule-`lr` record the IN-C sample clause body is v1's** at the same head (any head). -/
theorem inBodyQ_R_iff (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (hd : EndpointSlotHead)
    (pairs : LivePairs) (census : Census) :
    InBodyQ P.H (inInstanceVR lr P).pub (inInstanceVR lr P).geo (inInstanceVR lr P).lay s hd pairs census
        ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub hd.draws)) ↔
      InBodyQ P.H (inInstanceV P).pub (inInstanceV P).geo (inInstanceV P).lay s hd pairs census
        ((inInstanceV P).bp (incCtx (inInstanceV P).pub hd.draws)) := by
  rw [inBpR_swap, inBodyQ_swap, inVR_pub, inVR_geo, inVR_lay]

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a slot index; premise: it is one of IN-C's four slots; conclusion: at every rule, instance,
context and row width the rule-`lr` record's slot shape at that slot is v1's, and (failure control) the swap is not
the identity: an accepting and a refusing mask check give records whose `maskVerify` differ at every input. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n < 4
  honestAccepts n := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (cx : IncCtx) (e : ℕ),
      slotShape (atLog ((inInstanceVR lr P).bp cx) e) n = slotShape (atLog ((inInstanceV P).bp cx) e) n) ∧
    ∀ (Q : BlockParams) (H : HIn → Dig) (d : Dig) (o : Block.MaskOpening) (t : Tr),
      (swapV Q maskAcc Q.checkOpening Q.pcsVerify).maskVerify H d [] o t ≠
        (swapV Q maskRef Q.checkOpening Q.pcsVerify).maskVerify H d [] o t

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(3 : ℕ), (show (3 : ℕ) < 4 by decide), fun lr P cx e => inQR_slotShape lr P cx e 3, fun Q H d o t => ?_⟩
  change (Except.ok t : Except String Tr) ≠ Except.error "refused"
  intro h; cases h

end ZK60.Lib.SegmentRun.JHonest.InSwapRJ
