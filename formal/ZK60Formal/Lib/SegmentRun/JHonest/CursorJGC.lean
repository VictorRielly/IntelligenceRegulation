/-
Copy of the `R` file against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 9 of the J8 lane record, ruling (a): an opening-group count other than the schedule's is allowed when two designated keys collide (`CollFireJ.KeyColl`); the collision is a charged kind-1 site of `CollFireJ.siteExtractorC`).

Copy of `CursorJG` against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 8 of the J8 lane record, option (a): the IN-C route clause is required only where the slot's `define` accepts; a `define` refusal is the charged kind-4 site). Proofs unchanged except the IN-C route branch (`InCoverBR.in_loopErr_some_coverB2`).

`HonestCursorJG3`: the cursor clauses of `CursorJ.HonestCursorJ`, each stage guarded by its LogUp `α` bad event
(FINDING 7, option (a)): `incAlphaBad (incCtx vi.pub head.draws) = false` (IN-C), `BlkAlphaSiteJ.blkAlphaGoodAt`
(block `k`), `outcAlphaBad head.draws = false` (OUT-C). `detOkG_of` assembles `HonestDetOkGC.HonestSampleDetOkG3`
from the data fields, the public degree bounds and these clauses; `cursorG3_of_G2`: the session-17 clauses give them.

Non-vacuity: `detOkG_of` projects back to the data fact the covers read.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CursorJ
import ZK60Formal.Lib.SegmentRun.JHonest.HonestDetOkGC
import ZK60Formal.Lib.SegmentRun.JHonest.CursorJG
import ZK60Formal.Lib.SegmentRun.JHonest.CursorJGR

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.CursorJGC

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
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace
open ZK60.Lib.SegmentRun.JHonest.CommitTotal
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.ReleaseRefusal
open ZK60.Lib.SegmentRun.JHonest.PackTotal
open ZK60.Lib.SegmentRun.JHonest.FoldTotal
open ZK60.Lib.SegmentRun.JHonest.TowerTotal


open ZK60.Lib.SegmentRun.JHonest.HonestDetOkB
open ZK60.Lib.SegmentRun.JHonest.HonestSampleData
open ZK60.Lib.SegmentRun.JHonest.SlotArithJ
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkGC
open ZK60.Lib.SegmentRun.JHonest.CursorJ (HonestCursorJ)
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (blkAlphaGoodAt)

/-- **The guarded cursor clauses** at `(P, t0, s)`: `CursorJ.HonestCursorJ` with each stage clause required only off
its LogUp `α` bad event. -/
structure HonestCursorJG3 (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop where
  hInDet : ∀ (tr0 : Tr) (pairs : LivePairs) (census : Census) (bind srcRoot : Dig),
    tr0.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .inC →
    pairs.next = census.length → CensusInv census →
    let vi := inInstanceV P
    let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (jBindRootC P.H P.statementDigest bind srcRoot tr0)
    let bp := vi.bp (incCtx vi.pub head.draws)
    let cur0 := OwnedSchedule.slotStart head pairs census
    incAlphaBad (incCtx vi.pub head.draws) = false →
    OwnedSchedule.LoopArithmetic P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero shdP_U 4 0 cur0 ∧
    (∀ i < 4, ∀ cur, proveSlotCursor P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero i 0 cur0 = some cur →
      (∀ df, (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)).define i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
          (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)).draws i)).1 = .ok df →
        jStRoute P.H (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)) (jIncSel i) i
          (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.tr = .ok ()) ∧
      (∀ (lane : Lane), jIncSel i = some lane →
        (∃ tk, cur.pairs.take .inC lane = some tk) ∧
        (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
         jStSlotProve P.H (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i))
           (OwnedSlot.ownSlotData _ ((cfgAlgs P).inSlot s head.draws i) lane
             (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
           (some lane) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr = .ok r →
         (∃ sel, OwnedSlot.checkSelected (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i))
           (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
           lane i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) r = .ok sel) ∧
         (∃ cen', pushAll cur.census .inC r.2.2.2.1 = some cen')))) ∧
    (∀ slots cur1,
      OwnedSchedule.proveLoop P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 = .ok (slots, cur1) →
      (let fs := cur1.acc.fs ++ cur1.acc.hostFs
       let hs := cur1.acc.claims.h ++ [vi.lay.logupSumClaim]
       fs.length = vi.lay.nFunctionals ∧
       (∀ j : Fin (fs.map toMF).length,
         ((fs.map toMF).get j).value.toK shdP_U =
           mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 4)
             (mA shdP_U s.input.m 4) j) ∧
       (∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim c)) ∧
       (∀ c ∈ hs, ClaimTrue shdP_U (2 ^ 12) 12 (s.input.h head.draws).rows (toZClaim c)) ∧
       (∀ c ∈ cur1.acc.claims.inp, ClaimTrue shdP_U (2 ^ 8) 8 s.token.rows (toZClaim c)) ∧
       cur1.acc.claims.a.length ≤ 16384 ∧ hs.length ≤ 16384 ∧
       cur1.acc.claims.out = [] ∧
       (∃ c p0 p1 p2, cur1.acc.claims.inp = [c] ∧ c.parts = [p0, p1, p2] ∧
         StageV.partRows p0 vi.pub.epN = (0, vi.geo.epDataRows) ∧
         StageV.partRows p1 vi.pub.epN = (vi.geo.epDataRows, vi.geo.epDataRows + 1) ∧
         StageV.partRows p2 vi.pub.epN = (vi.geo.epDataRows + 1, vi.geo.epDataRows + 2) ∧
         (c.parts.all fun p => !p.coef.isZero) = true) ∧
       (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims cur1.acc.claims.a (2 ^ 12) vi.lay.aRows vi.lay.aSiteRows none vi.lay.aProx = .ok () ∧
         openingGroupsAt cur1.acc.claims.a vi.lay.logN = .ok gA ∧ (gA.length = incAGroups ∨ CollFireJ.KeyColl CollSiteJ.repsInA cur1.recs) ∧
         (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
       (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims hs (2 ^ 12) vi.lay.hRows vi.lay.hSiteRows (some vi.lay.hURows) vi.lay.hProx = .ok () ∧
         openingGroupsAt hs vi.lay.logN = .ok gH ∧ (gH.length = incHGroups ∨ CollFireJ.KeyColl CollSiteJ.repsInH cur1.recs) ∧
         (gH.map Prod.snd).sum = hs.length)))
  -- Deterministic Block `k` slot/mask/tower/wire witness consistency:
  hBlkDet : ∀ (k : Fin blocks) (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs (.block k) →
    pairs.next = census.length → CensusInv census →
    let v := (cfgAlgs P).middle k
    let ro := (cfgAlgs P).blockRoots s k
    let skim := InstalledCover28.blockCore ro.a ro.a ro.m
    let trAbs := jStageAbsC P.H P.blockDigest k.val trIn
    let bga := (jBga P.H v skim trAbs).1
    let core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
    let cur0 : OwnedSchedule.SlotCursor :=
      { recs := [], acc := {}, emitted := [], tr := jHdr P.H v core trAbs, pairs := pairs, census := census }
    blkAlphaGoodAt P s k trIn →
    OwnedSchedule.LoopArithmetic P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgs P).blockSlot s k)
      s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 shdP_U 23 0 cur0 ∧
    (∀ i < 23, ∀ cur, proveSlotCursor P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgs P).blockSlot s k)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 i 0 cur0 = some cur →
      jStRoute P.H (StageV.atLog v.P v.P.endpointLogN) (Blk.selected k.val i) i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.tr = .ok () ∧
      (∀ (lane : Lane), Blk.selected k.val i = some lane →
        (∃ tk, cur.pairs.take (.block k.val) lane = some tk) ∧
        (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
         jStSlotProve P.H (StageV.atLog v.P v.P.endpointLogN)
           (OwnedSlot.ownSlotData _ ((cfgAlgs P).blockSlot s k i) lane
             (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
           (some lane) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr = .ok r →
         (∃ sel, OwnedSlot.checkSelected (StageV.atLog v.P v.P.endpointLogN)
           (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
           lane i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) r = .ok sel) ∧
         (∃ cen', pushAll cur.census (.block k.val) r.2.2.2.1 = some cen')))) ∧
    (∀ slots cur1,
      OwnedSchedule.proveLoop P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgs P).blockSlot s k)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 = .ok (slots, cur1) →
      (let fs := cur1.acc.fs ++ cur1.acc.hostFs
       let csA := cur1.acc.claims.a
       let csH := cur1.acc.claims.h ++ [v.P.logupSumClaim]
       fs.length = v.P.nFunctionals ∧
       (∀ j : Fin (fs.map toMF).length,
         ((fs.map toMF).get j).value.toK shdP_U =
           mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 23)
             (mA shdP_U (s.middle k).mask 23) j) ∧
       cur1.acc.claims.inp = [] ∧ cur1.acc.claims.out = [] ∧
       (∃ src va vh, OwnedBlock.openingInput v.srcEval csA csH = .ok (src, va, vh))))
  -- Deterministic OUT-C slot/opening/joint-tower/wire witness consistency:
  hOutDet : ∀ (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .outC →
    pairs.next = census.length → CensusInv census →
    let vo := outInstanceV P
    let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) trIn
    let bga := OutcV.bga head.draws
    let cur0 := OwnedSchedule.slotStart head pairs census
    outcAlphaBad head.draws = false →
    OwnedSchedule.LoopArithmetic P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 shdP_U 8 0 cur0 ∧
    (∀ i < 8, ∀ cur, proveSlotCursor P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 i 0 cur0 = some cur →
      jStRoute P.H (StageV.atLog vo.bp vo.bp.endpointLogN) (jOutcSel i) i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.tr = .ok () ∧
      (∀ (lane : Lane), jOutcSel i = some lane →
        (∃ tk, cur.pairs.take .outC lane = some tk) ∧
        (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
         jStSlotProve P.H (StageV.atLog vo.bp vo.bp.endpointLogN)
           (OwnedSlot.ownSlotData _ ((cfgAlgs P).outSlot s i) lane
             (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
           (some lane) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr = .ok r →
         (∃ sel, OwnedSlot.checkSelected (StageV.atLog vo.bp vo.bp.endpointLogN)
           (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
           lane i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) r = .ok sel) ∧
         (∃ cen', pushAll cur.census .outC r.2.2.2.1 = some cen')))) ∧
    (∀ slots cur1,
      OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, cur1) →
      (let fs := cur1.acc.fs ++ cur1.acc.hostFs
       let hs := cur1.acc.claims.h ++ [vo.lay.logupSumClaim]
       fs.length = vo.lay.nFunctionals ∧
       (∀ j : Fin (fs.map toMF).length,
         ((fs.map toMF).get j).value.toK shdP_U =
           mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 8)
             (mA shdP_U s.output.m 8) j) ∧
       (∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.output.a.rows (toZClaim c)) ∧
       (∀ c ∈ hs, ClaimTrue shdP_U (2 ^ 12) 12 (s.output.h head.draws).rows (toZClaim c)) ∧
       cur1.acc.claims.a.length ≤ 12000 ∧ hs.length ≤ 12000 ∧
       cur1.acc.claims.inp = [] ∧ cur1.acc.claims.out = [] ∧
       (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims cur1.acc.claims.a (2 ^ 12) vo.lay.aRows vo.lay.aSiteRows none vo.lay.aProx = .ok () ∧
         openingGroupsAt cur1.acc.claims.a vo.lay.logN = .ok gA ∧ (gA.length = outcAGroups ∨ CollFireJ.KeyColl CollSiteJ.repsOutA cur1.recs) ∧
         (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
       (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims hs (2 ^ 12) vo.lay.hRows vo.lay.hSiteRows (some vo.lay.hURows) vo.lay.hProx = .ok () ∧
         openingGroupsAt hs vo.lay.logN = .ok gH ∧ (gH.length = outcHGroups ∨ CollFireJ.KeyColl CollSiteJ.repsOutH cur1.recs) ∧
         (gH.map Prod.snd).sum = hs.length)))

/-- **Assembly**: data fields, public degree bounds and the guarded cursor clauses give `HonestSampleDetOkG3`. -/
theorem detOkG3_of (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (hR : ShieldU1Run P.statement) (hD : HonestSampleDataJ P s) (hC : HonestCursorJG3 P t0 s) :
    HonestSampleDetOkG3 P t0 s where
  hCoins := hD.hCoins
  hInA := hD.hInA
  hInH := hD.hInH
  hTok := hD.hTok
  hOutA := hD.hOutA
  hOutH := hD.hOutH
  hInARows := hD.hInARows
  hInHRows := hD.hInHRows
  hTokRows := hD.hTokRows
  hOutARows := hD.hOutARows
  hOutHRows := hD.hOutHRows
  hTokenRoot := hD.hTokenRoot
  hInMHonest := hD.hInMHonest
  hInAHonest := hD.hInAHonest
  hInHHonest := hD.hInHHonest
  hTokHonest := hD.hTokHonest
  hOutMHonest := hD.hOutMHonest
  hOutAHonest := hD.hOutAHonest
  hOutHHonest := hD.hOutHHonest
  hBlkMHonest := hD.hBlkMHonest
  hInDet := fun tr0 pairs census bind srcRoot h1 h2 h3 h4 h5 hg =>
    ⟨inc_slotD_bounds P _ _, hC.hInDet tr0 pairs census bind srcRoot h1 h2 h3 h4 h5 hg⟩
  hBlkDet := fun k trIn pairs census h1 h2 h3 h4 h5 hg =>
    ⟨blk_slotD_bounds P hR k, hC.hBlkDet k trIn pairs census h1 h2 h3 h4 h5 hg⟩
  hOutDet := fun trIn pairs census h1 h2 h3 h4 h5 hg =>
    ⟨outc_slotD_bounds P, hC.hOutDet trIn pairs census h1 h2 h3 h4 h5 hg⟩

/-- The session-17 clauses give the new ones (each group count only weakens). -/
theorem cursorG3_of_G2 (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (h : CursorJGR.HonestCursorJG2 P t0 s) : HonestCursorJG3 P t0 s where
  hInDet := by
    intro tr0 pairs census bind srcRoot h1 h2 h3 h4 h5 vi head bp cur0 hg
    obtain ⟨H1, H2, H3⟩ := h.hInDet tr0 pairs census bind srcRoot h1 h2 h3 h4 h5 hg
    refine ⟨H1, H2, fun slots cur1 hl => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ⟨gA, x1, x2, x3, x4⟩, ⟨gH, y1, y2, y3, y4⟩⟩ := H3 slots cur1 hl
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ⟨gA, x1, x2, Or.inl x3, x4⟩, ⟨gH, y1, y2, Or.inl y3, y4⟩⟩
  hBlkDet := h.hBlkDet
  hOutDet := by
    intro trIn pairs census h1 h2 h3 h4 h5 vo head bga cur0 hg
    obtain ⟨H1, H2, H3⟩ := h.hOutDet trIn pairs census h1 h2 h3 h4 h5 hg
    refine ⟨H1, H2, fun slots cur1 hl => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, ⟨gA, x1, x2, x3, x4⟩, ⟨gH, y1, y2, y3, y4⟩⟩ := H3 slots cur1 hl
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, ⟨gA, x1, x2, Or.inl x3, x4⟩, ⟨gH, y1, y2, Or.inl y3, y4⟩⟩

/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement and the weakened clause's two cases. Fixture: the IN-C slot schedule
`(m, k, d)`, every scheduled slot of degree `≥ 1`; batching draws `[1, 1, 1, 1]` pass `nonzeroE` (so `define` can
accept and the route clause is then required). Failure controls: past the schedule the degree is `0`; a zero batching
draw is refused by `nonzeroE`, and slot 1's draws 12..16 are entries of `incNzList`, which fits the charged IN-C
kind-4 sites (`kPer 4 = 1` value each), so that refusal is counted. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)]
  honestAccepts L := (∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample),
      ShieldU1Run P.statement → HonestSampleDataJ P s → HonestCursorJG3 P t0 s → TableOk s.input.a) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2 ∧
    (∃ w, StageV.nonzeroE [Fp2.one, Fp2.one, Fp2.one, Fp2.one] = .ok w) ∧
    (∃ e, StageV.nonzeroE [Fp2.one, Fp2.zero, Fp2.one, Fp2.one] = .error e) ∧
    (∀ j < 17, 12 ≤ j → (1, j) ∈ incNzList) ∧
    incNzList.length ≤ cursorSiteCounts .inC ⟨4, by decide⟩ ∧ kPer gP (2 ^ 17) (2 ^ 20) 4 = 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨(fun P t0 s hR hD hC => (detOkG3_of P t0 s hR hD hC).hInA), by decide, by decide, ⟨_, rfl⟩, ⟨_, rfl⟩,
    by decide, by decide, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.CursorJGC
