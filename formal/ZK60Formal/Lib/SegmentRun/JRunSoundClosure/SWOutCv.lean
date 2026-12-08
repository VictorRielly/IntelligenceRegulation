/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 35: **OUT-C's union and split window covers at the
generic block tower, any stage family with `SWOutRd.HOvO`, generic in the column extractor** (twins of
`WinCvStU.stOutUCover`, `WinCvStL.stOutSCover`, `WinCvStL.stOutSDCover`).

Each twin is its original with `SWOutRd`'s replacements: trace `SBTrace.JTraceG … LC … fH`, operations
`SBTrace.preOpsG Rt mS T 26`, block operations `jBlkOpsG`, `hM : SBTrace.MaskOps J mS` for v1's `hPm`, the stage family
`I` with `hOv : SWOutRd.HOvO I Vo` for `jStageStepsS`, and the extractor `xE` for `tag h64` (`SWOutA.sshΦOG`,
`shd_ΛOG`, `SWOutC.stgFstOG`, `SWOutF.StOutOpenFailG`). Proofs unchanged apart from the names.

* **`stOutUCoverT`**: a refused `jcsOutRel` (verdict bound `b ≤ 1`, premise (d)) gives the union window's event or
  OUT-C's opening failure `StOutOpenFailG`;
* **`stOutSCoverT`**, **`stOutSDCoverT`**: the split (the `sd` window's event, the LogUp window's event, or the opening
  failure; without the LogUp event, the `sd` event or the opening failure).

Premises: the originals', with `hOv` added and `hPm` replaced by `hM`; none carries a conclusion. Non-vacuity
(`nonVacuitySpec`, `nonVacuity`): `SWOutRd`'s (`HOvO` at S's installed stage record; failure control: a refusing step).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutRd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStL
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutCv

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsfF0 jcsf_doom2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_slotStart_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO (jcspd_ioo_value)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog stFullOps_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStU (EvStUJ StUSl StUDf StULk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStU
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL (evStU_split)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (EvStSDJ EvStLkJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (MaskOps JTraceG jBlkOpsG preOpsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutC
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutE
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutRd (HOvO jcsr_outc_doom_runT)
open Code
open scoped ENNReal

section OutC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof Bytes : Type}

/-- **OUT-C'S UNION COVER**: on a trace `T` of J's accepted run reaching OUT-C's head after `hdrO` operations (`hO`), at a
window prover `A` whose stage operations are J's operations through the blocks, OUT-C's frame, head, slots and `rest`
(`hops`), a refused `jcsOutRel` at J's census matrix over the window log gives OUT-C's union window event `EvStUJ` (slots
`stgFstOG …` hosted by `stgHostOut P0`), or OUT-C's opening failure at the window log. -/
theorem stOutUCoverT (U : K) (xE : ColEx L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (Vo : OutcV) (b n0 rA rH S e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (h7 : 7 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlt12 : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = Rp.row.val)
    (hcc : Vo.pub.c = Rp.out.c) (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, Vo.pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (hOv : HOvO I Vo) (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    -- OUT-C's slot geometry within `L`
    (hgeomL : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    -- the window (rekey predicate, the run key's offset and forest rule, header length, start) and its prover
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (hdrO s0 : ℕ) {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) {G : QB L → Dig}
    (hn0 : n0 ≤ hdrO + 8) (hpos8 : Rt.rootPos < hdrO + 8)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (preOpsG Rt mS T ZK60.J.blocks).length + 2 = hdrO)
    (hops : ops (A.run G) = preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hs0 : s0 ≤ hdrO)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G) :
    EvStUJ U Rk key domain hs hL o Wf P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO e (shd_ΛOG U xE O hdrO)
      (stgFstOG U hbij xE P0 (vdWout (fun _ => Vo)) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) s0 A ops G
    ∨ StOutOpenFailG U xE key domain hs hL Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  subst hrA
  have hL81 : 81 ≤ L := le_trans (by norm_num) hL20
  have hsl : 7 ≤ P0.geom.slots.length := h7.le
  have hIOl : VwLoc (hdrO + (7 + 2)) (jCsIOO U jcsEv xJ Rt.rootPos) :=
    vwLoc_jCsIOO U jcsEv xJ Rt.rootPos _ (by omega)
  have hhost := stg_hhOut (fun (_ : Unit) (_ : ℕ) => Vo) P0 (fun _ _ => hP) () 0
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcsr_outc_doom_runT U xE hbij hU key domain hL20
    (Block.absOfC (chainEncB key domain hs L hL)) O P0 Vi p Vo b n0 76 rH e xJ (fun _ => [])
    (jcsfF0 U P0 (fun _ => [])) rfl hP hgt hgeomO hsl hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt Rp hPv hb
    hverd hrowR hcc hlim hdd hwl hwD hg0 hcn htn hceps hOv Rt mS hM hgeom hdecS (wLog A) T hfitB hcanO hshO rest
    hrest hnot
  rw [hO] at hrd hdoom
  have hhfit := hrd.2.1
  have hhlen := hrd.1
  by_cases hOT : JcsOpenOutOkG U xE key domain hs hL Vo hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
    ∧ StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrO OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrO (hdrO + 4 + 2)
        (jCsIOO U jcsEv xJ Rt.rootPos))
      (stgMsvG U xE S (hdrO + 3)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
  swap
  · exact Or.inr hOT
  obtain ⟨hok', htrue⟩ := hOT
  refine Or.inl ⟨hok, ?_, noRekey Rk 0 _ hlab, ?_, ?_⟩
  · rw [hops]
    intro op hop
    simp only [List.mem_append] at hop
    rcases hop with (((h | h) | h) | h) | h
    · exact hhfit op (List.mem_append_left _ h)
    · exact hhfit op (List.mem_append_right _ h)
    · exact StageFS.stageRootOps_len Vo.bp T.outSeg.core 2 L hL81 op h
    · exact stFullOps_fit Vo.bp T.outSeg.core hL81 hgt hshO hgeomL op h
    · exact hrest op h
  · rw [hops]
    simp only [List.length_append] at hhlen ⊢
    omega
  rw [hops] at hok' htrue ⊢
  have hterm := jcspd_outc_termAtG U hbij hU xE key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vo n0
    hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hP hgeomO hN
    (jcspd_ioo_value jcsEv xJ Rt.rootPos U) htrue
  -- the slot branch, or every slot starts alive
  by_cases hslot : StgSlotStartAt U key domain P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstOG U hbij xE P0 (vdWout (fun _ => Vo)) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
  swap
  · refine Or.inl ⟨?_, hterm⟩
    by_contra hne
    exact hslot (jcsf_slotStart_of U key domain P0 _ 2 _ _ _ _ _ G _ _ hne)
  have hDV := jcspd_outc_defAtG U hbij hU xE key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vo n0
    hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hP hgt hgeomO hhost hN
    hN64 hIOl hslot htrue hok'.2.1
  -- the doom: a doomed define draw, or a doomed LogUp run
  rcases jcsf_doom2 U key domain P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (fun _ => []) _ _ sshDgO e _ G _ _ hdoom _ _ ch
    rs hrd with hd | hd
  · exact Or.inr (Or.inl ⟨⟨_, _, ch, rs, hrd, hd⟩, hDV⟩)
  by_cases hal : ∀ hdr core ch rs, StgRd key domain L (fun _ => Vo.bp) 2 hdrO OutcV.bga G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
        hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 2 hdrO (Block.absOfC (chainEncB key domain hs L hL))
        (sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH
          (jCsIOO U jcsEv xJ Rt.rootPos)) sshDgO k).St
        (A.runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 (core.slots.take k))) []
  swap
  · refine Or.inr (Or.inl ⟨?_, hDV⟩)
    by_contra hne
    apply hal
    intro hdr core ch rs hr k hk
    by_contra hn
    exact hne ⟨hdr, core, ch, rs, hr, k, hk, hn⟩
  have hLV := shd_hLO_of_slotsTG U xE O hdrO hdrO (by omega) rH (hdrO + 4 + 2) key domain (fun _ => Vo.bp)
    OutcV.bga (Block.absOfC (chainEncB key domain hs L hL)) G _ _
    (jcsc_outc_slotsG U hbij hU key domain (Block.absOfC (chainEncB key domain hs L hL)) xE O P0 Vo n0 hdrO rH
      (jCsIOO U jcsEv xJ Rt.rootPos) hIOl (by omega) hP hgt hgeomO hsl hGb hOL hllo hldo hltab hlt hlc G _ _ hal)
    (jcsc_outc_sumG U hbij hU key domain hs hL xE O P0 Vo n0 hdrO rH S (jCsIOO U jcsEv xJ Rt.rootPos) hIOl hP hgt
      hgeomO h7 hN hN64 hGb hOL hlt12 hlc hOllo hOldo hOltab hOlt G _ _ hok' hslot htrue)
  exact Or.inr (Or.inr ⟨⟨_, _, ch, rs, hrd, hd⟩, hLV⟩)

/-- **OUT-C'S SPLIT COVER**: under `stOutUCoverT`'s premises (without its start), a refused `jcsOutRel` at J's
census matrix over the window log gives OUT-C's slots + define union window event at `s1`, its LogUp window event at
`s2`, or OUT-C's opening failure at the window log (stage header `hdrO`, `m = 2`). -/
theorem stOutSCoverT (U : K) (xE : ColEx L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (Vo : OutcV) (b n0 rA rH S e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (h7 : 7 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlt12 : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = Rp.row.val)
    (hcc : Vo.pub.c = Rp.out.c) (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, Vo.pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (hOv : HOvO I Vo) (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (hgeomL : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (hdrO s1 s2 : ℕ)
    (h1 : s1 ≤ hdrO + (7 + 2)) (h2 : s2 ≤ hdrO + (7 + 2)) {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) {G : QB L → Dig}
    (hn0 : n0 ≤ hdrO + 8) (hpos8 : Rt.rootPos < hdrO + 8)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (preOpsG Rt mS T ZK60.J.blocks).length + 2 = hdrO)
    (hops : ops (A.run G) = preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G) :
    EvStSDJ U Rk key domain hs hL o Wf P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO
      (stgFstOG U hbij xE P0 (vdWout (fun _ => Vo)) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) s1 A ops G
    ∨ EvStLkJ U Rk key domain hs hL o Wf (fun _ => Vo.bp) 2 hdrO OutcV.bga e (shd_ΛOG U xE O hdrO) s2 A ops G
    ∨ StOutOpenFailG U xE key domain hs hL Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  rcases stOutUCoverT U xE hbij hU key domain hs hL hL20 O P0 Vi p Vo b n0 rA rH S e xJ hrA hP hgt hgeomO h7
    hN hN64 hGb hOL hllo hldo hltab hdB hlift htB hbo hdPad hlt hlt12 hlc hOllo hOldo hOltab hOlt Rp hPv hb hverd hrowR
    hcc hlim hdd hwl hwD hg0 hcn htn hceps hOv Rt mS hM hgeom hdecS hgeomL Rk o Wf hdrO 0 A ops hn0 hpos8 T hfitB
    hcanO hshO rest hrest hO hops hok hlab (Nat.zero_le _) hnot with hev | hx
  · exact (evStU_split U Rk key domain hs hL o Wf P0 _ 2 hdrO OutcV.bga (stgHostOut P0) _ sshDgO e _ _ 0 s1 s2 h1 h2
      A ops G hev).elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr hx)

/-- **THE `sd` WINDOW'S COVER AT OUT-C** (the closure lane's `hacc` for `jwGood (stage, sd) := ¬ (Ref ∧ ¬ EvStLkJ)`): a
refused `jcsOutRel` without the LogUp window's event gives the union window's event or the opening failure. -/
theorem stOutSDCoverT (U : K) (xE : ColEx L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (Vo : OutcV) (b n0 rA rH S e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (h7 : 7 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlt12 : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = Rp.row.val)
    (hcc : Vo.pub.c = Rp.out.c) (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, Vo.pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (hOv : HOvO I Vo) (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (hgeomL : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (hdrO s1 s2 : ℕ)
    (h1 : s1 ≤ hdrO + (7 + 2)) (h2 : s2 ≤ hdrO + (7 + 2)) {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) {G : QB L → Dig}
    (hn0 : n0 ≤ hdrO + 8) (hpos8 : Rt.rootPos < hdrO + 8)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (preOpsG Rt mS T ZK60.J.blocks).length + 2 = hdrO)
    (hops : ops (A.run G) = preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G)
    (hnl : ¬ EvStLkJ U Rk key domain hs hL o Wf (fun _ => Vo.bp) 2 hdrO OutcV.bga e (shd_ΛOG U xE O hdrO) s2 A ops
      G) :
    EvStSDJ U Rk key domain hs hL o Wf P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO
      (stgFstOG U hbij xE P0 (vdWout (fun _ => Vo)) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) s1 A ops G
    ∨ StOutOpenFailG U xE key domain hs hL Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  rcases stOutSCoverT U xE hbij hU key domain hs hL hL20 O P0 Vi p Vo b n0 rA rH S e xJ hrA hP hgt hgeomO h7
    hN hN64 hGb hOL hllo hldo hltab hdB hlift htB hbo hdPad hlt hlt12 hlc hOllo hOldo hOltab hOlt Rp hPv hb hverd hrowR
    hcc hlim hdd hwl hwD hg0 hcn htn hceps hOv Rt mS hM hgeom hdecS hgeomL Rk o Wf hdrO s1 s2 h1 h2 A ops hn0 hpos8 T
    hfitB hcanO hshO rest hrest hO hops hok hlab hnot with h | h | h
  · exact Or.inl h
  · exact absurd h hnl
  · exact Or.inr h

end OutC

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 maskFieldR)

/-- Premises (failure control): a refusing OUT-C step (`none`) is no accepted step. Honest: the two facts these covers
take in place of v1's stage family and mask field hold at S: `HOvO` at S's installed stage record at the deployed
configuration, and `MaskOps` at every block family whose mask field is the rule-`lrV2` field (S's, `SBPar.jPkR_hPm`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := ∀ (t' : Tr) (recs : List (Lane × TermClaim)) (ic : List Block.ZClaim),
    (none : Option (Tr × List (Lane × TermClaim) × List Block.ZClaim)) ≠ some (t', recs, ic)
  honestAccepts s := HOvO (L := 2 ^ 20) (iI (Vi := viDS fxCfgS) (p := pDS fxCfgS) (fxCfgS.pubAt s))
      (fxCfgS.pubAt s).output
    ∧ ∀ (J : ℕ → JParams Unit Unit) (tag : MTag), (∀ k, (J k).P.maskVerify = maskFieldR lrV2 tag 23) →
      MaskOps J (fun _ => 23)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fun _ _ _ h => Option.some_ne_none _ h.symm,
    fun G _ _ _ _ _ h => OutShS.stagePub_outCS (H := liftH G) (V := fxCfgS.pubAt _) h,
    fun J tag hJ => SBTrace.maskOps_of_maskFieldR lrV2 J (fun _ => tag) (fun _ => 23) hJ⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutCv
