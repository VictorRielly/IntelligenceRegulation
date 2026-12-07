/-
The installed OUT-C writer accepts what the installed OUT-C producer writes, with the joint attachment's bytes
(route (b) for the writer conjunct of the last clause of `InstalledCover28Base.HonestSampleDetOk.hOutDet`).

1. `outRetained_maskFrom`, `outRetained_pcsFrom`: a successful honest opener call is an `OutEncodeHonest.OutRetained`
   group of any OUT-C geometry whose group `i` has the opener's count, row count and depth and a native bound below
   `2^32` (as `HonestGroups` does for the IN-C groups).
2. `OutBoundsOk`: each retained group of the installed OUT-C geometry has a native bound below `2^32` (a public
   geometry fact).
3. `outc_encode_ok`: the OUT-C writer (`OutWire.encodeInstalledJOut`) succeeds on the segment `OwnedEndpoints.outc`
   writes at the installed openers, with attached bytes of the joint wire's length (which every accepting
   `jointVerifyX`, hence every `attachVerified` result, has: `OutEncodeHonest.jointBytes_length`).
   `outc_encode_ok_attached`: the same with the attached bytes the producer's own joint tower returned.

Premises: DATA on the witness tables (`TableOk`, row counts) and PUBLIC instance facts (`DimOf V.pub.lt V.blk`,
`V.lay.logN = V.pub.lt`, `OutBoundsOk V`). None is about any proof object other than the producer's own outputs.

Non-vacuity: the installed opener `pcsFrom` at a table's own root gives an `OutRetained` group at a one-group geometry;
failure fixture: a geometry whose group has no columns has no native bound (`jOutColumnsLimit` refuses).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutEncodeHonest
import ZK60Formal.Lib.SegmentRun.JHonest.OutValidateHonest
import ZK60Formal.Lib.SegmentRun.JHonest.HonestGroups
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OutRetainedHonest

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestOpen (Table MTable mTab)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (JointGeo jointWireLen)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk DimOf)
open ZK60.Lib.SegmentRun.JHonest.HonestTreeBridge (honestTree honestCol)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns packOut)
open ZK60.Lib.SegmentRun.JHonest.OutEncodeHonest (OutRetained)
open private jOutColumnsLimit_val from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

variable (H : HIn → Dig) (tag : MTag)

/-! ## 1. The honest openers' outputs are retained OUT-C groups -/

section Mask

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **A successful `maskFrom` is a retained OUT-C group** of any geometry whose group `i` reads `256` columns of
`2S + 4` words at depth `12`, with a native bound below `2^32`. -/
theorem outRetained_maskFrom (g : StageGeom) (i : ℕ) (d : Columns) (lim : ℕ) (S : ℕ) (M : MTable)
    (root : Dig) (fs : List Block.MaskFunctional) (t : Tr) (m : Block.MaskOpening)
    (hgi : outColumns g i = some d) (hb : OutWire.jOutColumnsLimit d.count d.rows d.depth = .ok lim)
    (hb32 : lim < 2 ^ 32)
    (hcount : d.count = mQ) (hrows : d.rows = 2 * S + 4) (hdepth : d.depth = 12)
    (h : OpeningBackends.maskFrom H tag U hbij S M root fs t = .ok m) :
    OutRetained H tag g i m.columns := by
  obtain ⟨-, rfl⟩ := OpenerLaws.maskFrom_ok H tag U hbij S M root fs t m h
  obtain ⟨idx, hl, hlt, hcols⟩ := HonestGroups.bMask_columns H tag U hbij M S fs t
  refine ⟨d, lim, honestTree H tag (mTab S (cosetPt (rootFp 12)) M) d
      (fun j => ZK60.HonestOpen.mCol_canon S _ M j) (fun j => (ZK60.HonestOpen.mCol_length S _ M j).trans hrows.symm),
    idx, hgi, hb, hb32, by rw [hl, hcount], ?_, ?_⟩
  · intro x hx
    rw [hdepth]
    exact hlt x hx
  · rw [hcols]
    show List.map (honestCol H tag 12 _) idx = List.map (honestCol H tag d.depth _) idx
    rw [hdepth]

end Mask

/-- **A successful `pcsFrom` is a retained OUT-C group** of any geometry whose group `i` reads the commit shape's count
of columns at its depth, with the table's columns canonical and of the group's row count, and a native bound below
`2^32`. -/
theorem outRetained_pcsFrom (g : StageGeom) (i : ℕ) (d : Columns) (lim : ℕ)
    (cs : OpeningBackends.CommitShape) (T : Table) (root : Dig) (zs : List Block.ZClaim) (t : Tr)
    (o : Block.OpeningZk)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hrows : ∀ j, (T.cols j).length = d.rows)
    (hgi : outColumns g i = some d) (hb : OutWire.jOutColumnsLimit d.count d.rows d.depth = .ok lim)
    (hb32 : lim < 2 ^ 32)
    (hcount : d.count = cs.checks) (hdepth : d.depth = cs.depth)
    (h : OpeningBackends.pcsFrom H tag cs T root zs t = .ok o) :
    OutRetained H tag g i o.columns := by
  obtain ⟨hle, -, rfl⟩ := OpenerLaws.pcsFrom_ok H tag cs T root zs t o h
  have hnn := OpenerLaws.shapePrm_nn cs hle
  have hpos := (jOutColumnsLimit_val d.count d.rows d.depth lim hb).1
  have hQ : 0 < (OpenerLaws.shapePrm cs).nQ := by
    show 0 < cs.checks
    omega
  obtain ⟨idx, hl, hlt, hcols⟩ := HonestGroups.bOpen_columns H tag (OpenerLaws.shapePrm cs) cs.depth hnn hQ T zs t
  refine ⟨d, lim, honestTree H tag T d hcan hrows, idx, hgi, hb, hb32, ?_, ?_, ?_⟩
  · rw [hl, hcount]
    rfl
  · intro x hx
    rw [hdepth]
    exact hlt x hx
  · rw [hcols]
    show List.map (honestCol H tag cs.depth T) idx = List.map (honestCol H tag d.depth T) idx
    rw [hdepth]

/-! ## 2. The OUT-C writer at the installed openers -/

/-- Each retained group of the installed OUT-C geometry has a native bound below `2^32` (a public geometry fact). -/
def OutBoundsOk (V : OutcV) : Prop :=
  ∀ (i : ℕ) (d : Columns), outColumns (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk) i = some d →
    ∃ lim, OutWire.jOutColumnsLimit d.count d.rows d.depth = .ok lim ∧ lim < 2 ^ 32

/-- **The installed OUT-C writer accepts what the installed OUT-C producer writes**, with attached bytes of the joint
wire's length. Premises: DATA on the witness tables and PUBLIC instance facts only. -/
theorem outc_encode_ok {Source : Type}
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : OutcV) (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (J : JointGeo) (jointBytes : List UInt8) (binding start endTag : Dig)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hArows : tb.a.rows.length = V.lay.aRows) (hHrows : ∀ ch, (tb.h ch).rows.length = V.lay.hRows)
    (hblk : DimOf V.pub.lt V.blk) (hlogN : V.lay.logN = V.pub.lt) (hBounds : OutBoundsOk V)
    (hJ : jointBytes.length = jointWireLen J)
    (hw : OwnedEndpoints.outc H V
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D entered = .ok (seg, pairs, c, ending)) :
    ∃ bytes, OutWire.encodeInstalledJOut (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk) J
      (packOut H tag (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk)) seg jointBytes binding start endTag =
        .ok bytes := by
  have hval := OutValidateHonest.outc_validate_ok H tag U hbij V tb D entered seg pairs c ending hA hH hArows hHrows
    hblk hlogN hw
  unfold OwnedEndpoints.outc at hw
  dsimp only at hw
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, -, native, -, read, -, opened, ho, hw⟩ := hw
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    obtain ⟨-, hm, -, ha, -, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
    set g := OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk with hg
    have hg0 : outColumns g 0 = some ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ := rfl
    have hg1 : outColumns g 1 = some ⟨V.blk.checks, V.lay.aRows, V.blk.path⟩ := rfl
    have hg2 : outColumns g 2 = some ⟨V.blk.checks, V.lay.hRows, V.blk.path⟩ := rfl
    obtain ⟨l0, hb0, hb0'⟩ := hBounds 0 _ hg0
    obtain ⟨l1, hb1, hb1'⟩ := hBounds 1 _ hg1
    obtain ⟨l2, hb2, hb2'⟩ := hBounds 2 _ hg2
    have gM := outRetained_maskFrom H tag U hbij g 0 _ l0 V.lay.ns tb.m _ _ _ _ hg0 hb0 hb0' rfl rfl rfl hm
    have gA := outRetained_pcsFrom H tag g 1 _ l1 _ tb.a _ _ _ _ hA.1 (fun j => (hA.2 j).trans hArows) hg1 hb1 hb1'
      rfl rfl ha
    have gH := outRetained_pcsFrom H tag g 2 _ l2 _ _ _ _ _ _ (hH _).1 (fun j => ((hH _).2 j).trans (hHrows _))
      hg2 hb2 hb2' rfl rfl hh
    exact OutEncodeHonest.encodeInstalledJOut_total H tag g J _ jointBytes binding start endTag
      (OutWire.jOutStageGeom_ok _ _ _) hval hJ gM gA gH

/-- **The OUT-C writer accepts the producer's segment with the bytes its own joint tower returned**: the joint
prover's bytes have the joint wire's length (its last step is the joint verifier on those bytes). -/
theorem outc_encode_ok_attached {Source : Type}
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : OutcV) (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (tags : ZK60.B6b.TowerExec.Role → MTag) (key : Dig) (nttLog : ℕ) (src : ProverTower.Committed)
    (w : List ZK60.B6b.TowerExec.SiteJ) (coins : ProverTower.TowerCoins) (proof : List UInt8) (after : Tr)
    (binding start endTag : Dig)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hArows : tb.a.rows.length = V.lay.aRows) (hHrows : ∀ ch, (tb.h ch).rows.length = V.lay.hRows)
    (hblk : DimOf V.pub.lt V.blk) (hlogN : V.lay.logN = V.pub.lt) (hBounds : OutBoundsOk V)
    (hP : ProverTower.produceJointTower H tags (InstalledProducer.attachmentCfg key nttLog) src w ending coins =
      some (proof, after))
    (hw : OwnedEndpoints.outc H V
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D entered = .ok (seg, pairs, c, ending)) :
    ∃ bytes, OutWire.encodeInstalledJOut (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk)
      OutWire.shield3bOutJointGeo (packOut H tag (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk)) seg proof binding
        start endTag = .ok bytes := by
  have hv := OutEncodeHonest.produceJointTower_verified H tags (InstalledProducer.attachmentCfg key nttLog) src w ending
    coins proof after hP
  have hlen : proof.length = jointWireLen (InstalledProducer.attachmentCfg key nttLog).geo :=
    OutEncodeHonest.jointBytes_length H tags (InstalledProducer.attachmentCfg key nttLog) ending src.oracle.root w
      proof after hv
  have hgeo : (InstalledProducer.attachmentCfg key nttLog).geo = OutWire.shield3bOutJointGeo := rfl
  rw [hgeo] at hlen
  exact outc_encode_ok H tag U hbij V tb D entered seg pairs c ending OutWire.shield3bOutJointGeo proof binding start
    endTag hA hH hArows hHrows hblk hlogN hBounds hlen hw

/-! ## 3. Non-vacuity and failure fixture -/

private def fxDig (n : UInt8) : Dig := ⟨List.replicate 32 n, by simp⟩
private def fxH (q : HIn) : Dig :=
  fxDig ((q.msg.headD 0) * 11 + q.msg[32]?.getD 0 * 23 + (q.key.map (fun d => d.toList.headD 0)).getD 0)

/-- A two-leaf table with one canonical word per column. -/
private def fxTable : Table := ⟨[[Fp.new 1]], fun j => [Fp.new (UInt64.ofNat (j + 1))], fun j => fxDig (UInt8.ofNat j)⟩

/-- One column at depth `1`, rate `2` (`logN = 0`). -/
private def fxShape : OpeningBackends.CommitShape := ⟨0, 1, 1⟩

/-- An OUT-C geometry whose `A` group (`i = 1`) reads one one-word column at depth `1`. -/
private def fxStage : StageGeom :=
  ⟨[], ⟨[], [], 0, 0, 0, 0, 0, ⟨1, 0, 2, 1⟩, 0, 1, 0, 1, 0⟩, false, [], 0, 0⟩

private theorem fxTable_canon : ∀ j, ∀ x ∈ fxTable.cols j, x.Canon := by
  intro j x hx
  simp only [fxTable, List.mem_singleton] at hx
  rw [hx]
  exact Fp.new_canon _

/-- Failure fixture: a retained group with no columns has no native bound. -/
theorem fx_empty_group_refused : OutWire.jOutColumnsLimit 0 1 1 = .error "unsupported tree geometry" := by decide

/-- Non-vacuity: the honest two-leaf table opened by `pcsFrom` at its own root is a retained OUT-C `A` group. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises root := ZK60.HonestOpen.rootOf fxH .legacy 1 fxTable = root ∧
    outColumns fxStage 1 = some ⟨1, 1, 1⟩ ∧ OutWire.jOutColumnsLimit 1 1 1 = .ok 80
  honestAccepts root := ∃ o, OpeningBackends.pcsFrom fxH .legacy fxShape fxTable root [] (Tr.new fxH []) = .ok o ∧
    OutRetained fxH .legacy fxStage 1 o.columns

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hg : outColumns fxStage 1 = some ⟨1, 1, 1⟩ := rfl
  have hb : OutWire.jOutColumnsLimit 1 1 1 = .ok 80 := by decide
  refine ⟨ZK60.HonestOpen.rootOf fxH .legacy 1 fxTable, ⟨rfl, hg, hb⟩, ?_⟩
  have hok : OpeningBackends.pcsFrom fxH .legacy fxShape fxTable (ZK60.HonestOpen.rootOf fxH .legacy 1 fxTable) []
      (Tr.new fxH []) = .ok (ZK60.HonestOpen.bOpen fxH .legacy (OpenerLaws.shapePrm fxShape) 1 fxTable [] (Tr.new fxH [])).1 := by
    unfold OpeningBackends.pcsFrom
    rw [ite_eq_right (by simp [fxShape])]
    rfl
  exact ⟨_, hok, outRetained_pcsFrom fxH .legacy fxStage 1 ⟨1, 1, 1⟩ 80 fxShape fxTable _ [] _ _
    fxTable_canon (fun _ => rfl) hg hb (by norm_num) rfl rfl hok⟩

end ZK60.Lib.SegmentRun.JHonest.OutRetainedHonest
