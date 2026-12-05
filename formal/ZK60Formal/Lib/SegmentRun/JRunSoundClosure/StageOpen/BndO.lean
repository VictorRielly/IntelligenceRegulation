/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece O5 (OUT-C, work-order step O5): **`JcsOpenBndOut`
DISCHARGED AT THE H-TOWER.**

The stage lane's `ComposeO.jcsc_outc_bound` takes OUT-C's opening facts as the named premise `JcsOpenBndOut … εOutOpen`
(`Stages/OpenEv.lean`) at OUT-C's stage prover `jcProver Adv (jcsRepO … 26)`, operations `fun o : List Op => o`, header
length `|hdr| + 2 + inLen + jBlksLen (jBlkLen J mS cntA cntH) 26 + 2`, at the H-tower (first rung `fH (liftH G)`).
**`jso_bndO`** proves it, as stated there, with

`εOutOpen = jsoEpsOut q = u126 q (2^16 + 2^18)            -- OUT-C's three stage roots' Merkle extraction at the twin`
`                      + u126 q (1·2^0 + 2^17)            -- Kinds2.jsoKB2 (second halves of A and H)`
`                      + u126 q (3·2^20 + 2^17)           -- rtKM (M)`
`                      + u126 q (1·2^16 + 2^17)           -- Kinds2.jsoKA2 (first halves of A and H)`
`                      = u126 q 3,932,161` (`jsoEpsOut_eq`), `u126 q c = (q + 1)·c / 2^126`,

for every `q` at least OUT-C's stage prover's budget `qa + (1 + (|hdr| + ((2 + inLen) + Σ_{j<26} qb j)))` (the twin
`RepO.jsoRepO` asks exactly its queries) with `q + 1 ≤ 2^102`; `q` stays a parameter.

The argument (route (a)-(e), Neon 2026-12-05T05:54:00Z): on each `G` in the event, `accept_trace` gives a trace `T`; the
twin outputs the run's operations through the blocks and OUT-C's part steps (`RepO.jso_repO_run`) on OUT-C's segment; on
the one-part profile (`ProfI.jsoPfI` at `ProfO.jsoPO`, its header squeeze count `sq0` on the traces) the event lies
in the twin's stage extraction event (`XI.jso_xfail14_u126`, 256/256/256 columns, depths 14/14/12) or in a doomed-and-
alive event of `jsoKB2`, `rtKM`, `jsoKA2` at the twin (`ClmO.jso_coverO`), since outside them OUT-C's opening facts hold
on the twin's transcript (`ClmO.jso_clmO`) and so on OUT-C's stage prover's (`TrO.jso_outOk_ext`, same log
`RepO.jso_pvO_log`, operations `RepO.jso_repO_ext`).

Named premises (none carries a conclusion; each is a fact the stage lane holds or reads off J's OUT-C decoder):
`hcanT`, `hshT` (the stage lane's, `RunPvO.jcspo_canon_out`), `hgT` (the decoded `A` / `H` group counts: the `CoreShape`
conjuncts of `RunPvO.jcspo_dec_shape`), `hfitT` (the stage lane's), `hsqT` (the run header's squeeze count on the traces is
`sq0`: on J it follows from the closure lane's block and IN-C counts, `HdrRep`/`HdrSq`), OUT-C's verifier contract
(`pA`, `pH`, `hIA`, `hIH`, `hcnt`, `hPm`, `hkM`, the slot geometry `hgt`, `hgeomO`, `hgeomLO`), the fits `hfIA`, `hfIH`,
`hfM`, and the profile's numerics `hsqs`, `hsq`, `hlen`, `hk` (instantiated inside: `jsoPfI_valid`, `jso_DO_valid`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the bound evaluates below `1` at `q = 2^64` (`jsoEpsOut_lt_one`); a
doomed entrant exists (`Kinds.jso_entD_fix`); at the empty log no column is extracted, so the stage extraction event's
mismatch conjunct holds (`Ext.jso_x_mis_fix`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndIH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.TrO
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV OutcV StageSeg)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcsRepO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_outC_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Ext
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds2
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepO
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.TrO (jso_outOk_ext)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmO
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenBndOut jcsOpenEvOut JcsOpenOutOk)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The bound's value -/

/-- **OUT-C's opening bound**: the twin's stage extraction, then `jsoKB2`, `rtKM`, `jsoKA2`. -/
noncomputable def jsoEpsOut (q : ℕ) : ℝ≥0∞ :=
  u126 q (2 ^ 16 + 2 ^ 18) + (u126 q (1 * 2 ^ (126 - 126) + 2 ^ 17)
    + (u126 q (3 * 2 ^ (126 - 106) + 2 ^ 17) + u126 q (1 * 2 ^ (126 - 110) + 2 ^ 17)))

/-- The bound is one `u126` term: `(q + 1)·3,932,161/2^126`. -/
theorem jsoEpsOut_eq (q : ℕ) : jsoEpsOut q = u126 q 3932161 := by
  unfold jsoEpsOut
  rw [u126_add, u126_add, u126_add]
  norm_num

/-- **The bound is below `1` at `q = 2^64`.** -/
theorem jsoEpsOut_lt_one : jsoEpsOut (2 ^ 64) < 1 := by
  rw [jsoEpsOut_eq]
  exact jso_u126_lt_one 3932161 (by norm_num)

/-! ## 2. The bound -/

section Bnd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **OUT-C'S OPENING EVENT IS RARE AT THE H-TOWER** (`JcsOpenBndOut` of `Stages/OpenEv.lean`, as stated there,
DISCHARGED at OUT-C's stage prover `jcProver Adv (jcsRepO … 26)`, operations `fun o : List Op => o`, the stage lane's
OUT-C header length, the stage code geometry, `rA = pA.rows`, `rH = pH.rows`, mask count `S`): for every query count `q`
at least the stage prover's budget with `q + 1 ≤ 2^102`, `Pr[jcsOpenEvOut] ≤ jsoEpsOut q = u126 q 3,932,161`. -/
theorem jso_bndO (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK : Fintype.card K = gP ^ 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV)
    -- OUT-C's verifier contract and geometry
    (S nA nH gA gH kM : ℕ) (pA : JsoPcsA Vo) (pH : JsoPcsH Vo)
    (hIA : RkPcsAt U tag ogStage pA) (hIH : RkPcsAt U tag ogStage pH)
    (hPm : Vo.maskVerify = maskField tag S) (hkM : Vo.lay.nFunctionals = kM)
    (hcnt : ∀ (H : HIn → Dig) (core : Block.Core) (t : Tr) (ch : List Fp2) (recs : List Block.SlotRec)
      (acc : Block.Acc) (t4 : Tr), StageFS.stageSlots H Vo.bp 2 OutcV.bga core t = .ok (ch, recs, acc, t4) →
        core.slots.length = Vo.bp.geom.slots.length →
          acc.claims.a.length = nA ∧ (acc.claims.h ++ [Vo.lay.logupSumClaim]).length = nH)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hgeomLO : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    (hfIA : 8 * pA.rows ≤ L) (hfIH : 8 * pH.rows ≤ L) (hfM : 8 * (2 * S + 4) ≤ L)
    (hk : 0 < kM ∧ kM ≤ 2 ^ 20 ∧ 2 * S + 2 ≤ 2 ^ 20)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPmB : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (Block.slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Block.Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp
          → sp.rounds.length = (Block.slotShape (J k).P i).1 + (Block.slotShape (J k).P i).2.1)
    (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : Block.SlotDef), (J k).P.define s hist dr = .ok df → Block.cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : Block.SlotDef), (J k).P.define s hist dr = .ok df → Block.cmCount .h df.tabs = cntH k s)
    -- the profile's numeric facts (`jsoPfI_valid`, `jso_DO_valid`)
    (sq0 : ℕ) (hsqs : ∀ n ∈ (jIncPart (jsoPO Vo S nA nH gA gH pA pH)).sqs, 0 < n ∧ n ≤ 2 ^ 61)
    (hsq : sq0 + (jIncPart (jsoPO Vo S nA nH gA gH pA pH)).sq < 2 ^ 64)
    (hlen : Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks
      + (jIncPart (jsoPO Vo S nA nH gA gH pA pH)).len ≤ 2 ^ 21)
    -- the replay of the run (`jcsRepO_run`, `jcsRepO_bounded`, `jso_repO_run`)
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Block.Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Block.Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC)
    (decO0 : List UInt8 → Dig → Dig → Option (StageSeg × JointProof × Dig)) (hdo : ∀ G, (R G).decodeOut = decO0)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    -- facts on the run's traces (the stage lane's `hfitT`, `hcanT`, `hshT`; the decoded group counts; the header's
    -- squeeze count)
    (hfitT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G) j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg (fH (liftH G)) mS (T.blk j hj),
        op.len ≤ L)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), Block.CoreCanon T.outSeg.core)
    (hshT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (hgT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), T.outSeg.core.aOpen.groupVecs.length = gA ∧ T.outSeg.core.hOpen.groupVecs.length = gH)
    (hsqT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), sqN (Rt.preOps mS T ZK60.J.blocks) = sq0)
    -- the query count
    (q : ℕ) (hq : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks, qb j))) ≤ q)
    (hq102 : q + 1 ≤ 2 ^ 102) :
    JcsOpenBndOut U tag h64 key domain hs hL Vo
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2)
      ogStage.lc ogStage.h ogStage.Q ogStage.e pA.rows pH.rows S E R (fun G => jBlockSteps (liftH G) J)
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
      (jcSegs Adv)
      (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
        ZK60.J.blocks)) (fun o : List Op => o) (jsoEpsOut q) := by
  obtain ⟨hl, hhl⟩ : ∃ hl, Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks = hl :=
    ⟨_, rfl⟩
  rw [hhl] at hlen
  unfold JcsOpenBndOut
  rw [hhl]
  set PO := jsoPO Vo S nA nH gA gH pA pH with hPO
  -- the profile and its kinds data
  have hl0 : 0 < hl := by omega
  have hv : (jsoPfI hl sq0 PO).Valid := jsoPfI_valid hl sq0 PO hl0 hsqs hsq hlen
  have hD := jso_DO_valid U tag L h64 key domain hs hL Vo S nA nH gA gH pA pH hIA hIH hl sq0 kM hv hK hk
  -- the twin and its budget
  have hTw := ZK60.OC.Bounded.mono (jcProver_bounded hAdv (fun s => jso_repO_bounded domain key Rt.hdr Rt.inOps
    Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo (jIncPart PO) qb hblkB ZK60.J.blocks s)) hq
  -- the four bounds
  have bX := jso_xfail14_u126 tag L h64 key domain hs hL q hq102 _ Prod.fst
    (jsoCoreI (fun x : StageSeg => x.core)) hTw
  have bB := jso_opB2_u126 key domain hs L hL (jsoPfI hl sq0 PO) (jsoRdI L hl sq0 PO Prod.fst) hL64 hv U hbij _ hD q
    hq102 _ hTw
  have bM := jso_M_u126 key domain hs L hL (jsoPfI hl sq0 PO) (jsoRdI L hl sq0 PO Prod.fst) hL64 hv U hbij _ hD q
    hq102 _ hTw
  have bA := jso_opA2_u126 key domain hs L hL (jsoPfI hl sq0 PO) (jsoRdI L hl sq0 PO Prod.fst) hL64 hv U hbij _ hD q
    hq102 _ hTw
  refine le_trans (prH_mono ?_) ((prH_or_le _ _).trans (add_le_add bX ((prH_or_le _ _).trans (add_le_add bB
    ((prH_or_le _ _).trans (add_le_add bM bA))))))
  intro G hG
  obtain ⟨hacc, hnot⟩ := hG
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  by_cases hX : JsoEvX tag L h64 key domain hs hL 256 256 256 14 14 12
      (jcProver Adv (jsoRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
        (jIncPart PO) ZK60.J.blocks)) Prod.fst (jsoCoreI (fun x : StageSeg => x.core)) G
  · exact Or.inl hX
  refine Or.inr ?_
  -- OUT-C's acceptance on the run's transcript, its data's shape, the twin's operations and segment
  have hacc0 := jcsr_outC_ok T.houtC
  rw [jst_ops Rt mtag mS hPmB hgeom hdecS T ZK60.J.blocks le_rfl] at hacc0
  have hpok := jso_outc_partOk L hL20 Vo S nA nH gA gH pA pH tag hPm hcnt hgt hgeomLO (liftH G) T.outSeg _ _ _ _ hacc0
    (hshT G T) (hgT G T).1 (hgT G T).2
  have hg : RtGood L (jsoPfI hl sq0 PO) (Rt.preOps mS T ZK60.J.blocks, [rtOutcData Vo T.outSeg]) := by
    refine ⟨?_, hsqT G T, fun op hop => jpre_fit Rt mS (by omega) T (hfitT G T) ZK60.J.blocks op
      (List.mem_append_left _ hop), List.Forall₂.cons hpok List.Forall₂.nil⟩
    show (Rt.preOps mS T ZK60.J.blocks).length = hl
    rw [jpre_length Rt mS cntA cntH hdefA hdefH hdecS T ZK60.J.blocks le_rfl, hhl]
  have hrun := jso_repO_run Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk decO0 hdo Vo
    (jIncPart PO) G T
  have hops : Prod.fst ((jcProver Adv (jsoRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC
      decO0 Vo (jIncPart PO) ZK60.J.blocks)).run G)
      = Rt.preOps mS T ZK60.J.blocks ++ stpsOps (rtPartStps (jIncPart PO) (rtOutcData Vo T.outSeg)) ++ [] := by
    rw [jcProver_run, List.append_nil]
    exact congrArg Prod.fst hrun
  have hout : ((jcProver Adv (jsoRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
      (jIncPart PO) ZK60.J.blocks)).run G).2 = some T.outSeg := by
    rw [jcProver_run]
    exact congrArg Prod.snd hrun
  have hc := jsoCoreI_some (fun x : StageSeg => x.core) _ T.outSeg hout
  -- the three extraction facts at the twin's log
  have hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some T.outSeg.core.aRoot.toList →
      RhXOk tag L h64 key domain hs hL (rkAt ogStage pA.rows (hl + 2))
        ((jcProver Adv (jsoRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
          (jIncPart PO) ZK60.J.blocks)).runLog G).2 G hd T.outSeg.core.aOpen T.outSeg.core.aRoot := by
    intro hd habs
    have h := jso_xok_A tag L h64 key domain hs hL 256 256 256 14 14 _ Prod.fst (jsoCoreI (fun x : StageSeg => x.core))
      G 12 hX (rkAt ogStage pA.rows (hl + 2)) rfl (by norm_num [rkAt, ogStage]) hfIA hd (by rw [hc]; exact habs)
    rw [hc] at h
    exact h
  have hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + 2))) = some T.outSeg.core.hRoot.toList →
      RhXOk tag L h64 key domain hs hL (rkAt ogStage pH.rows (hl + (2 + (4 + 2))))
        ((jcProver Adv (jsoRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
          (jIncPart PO) ZK60.J.blocks)).runLog G).2 G hd T.outSeg.core.hOpen T.outSeg.core.hRoot := by
    intro hd habs
    have h := jso_xok_H tag L h64 key domain hs hL 256 256 256 14 14 _ Prod.fst (jsoCoreI (fun x : StageSeg => x.core))
      G 12 hX (rkAt ogStage pH.rows (hl + (2 + (4 + 2)))) rfl (by norm_num [rkAt, ogStage]) hfIH hd
      (by rw [hc]; exact habs)
    rw [hc] at h
    exact h
  have hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOk (liftH G) tag (rootFp 9) (rootFp 12) T.outSeg.core.maskRoot PO.S fs (toMO T.outSeg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some T.outSeg.core.maskRoot.toList →
      RhXMOk tag L h64 key domain hs hL PO.S (hl + (2 + 3))
        ((jcProver Adv (jsoRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
          (jIncPart PO) ZK60.J.blocks)).runLog G).2 G hd tM T.outSeg.core.maskOpen := by
    intro hd tM tA fs hok habs
    have h := jso_xmok tag L h64 key domain hs hL 256 256 256 14 14 _ Prod.fst (jsoCoreI (fun x : StageSeg => x.core))
      G hX le_rfl PO.S (hl + (2 + 3)) hd tM tA fs (by rw [hc]; exact hok) (by rw [hc]; exact habs) hfM
    rw [hc] at h
    exact h
  -- the cover, then the good case against the event
  rcases jso_coverO U hU hbij tag h64 hL64 key domain hs hL Vo PO nA nH pA pH kM hl sq0 hv hD Prod.fst G _
      (Rt.preOps mS T ZK60.J.blocks) T.outSeg [] hops hg _ _ _ hacc0 (hshT G T) (hcanT G T) _ rfl rfl rfl rfl hcnt
      hgeomO hPm hkM hIA hIH hxA hxH hxM
    with h | h | h | ⟨hnM, hnA⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso
    apply hnot
    have hok := jso_clmO U hU hbij tag h64 hL64 key domain hs hL Vo PO nA nH pA pH kM hl sq0 hv hD Prod.fst G _
      (Rt.preOps mS T ZK60.J.blocks) T.outSeg [] hops hg _ _ _ hacc0 (hshT G T) (hcanT G T) _ rfl rfl rfl rfl hcnt
      hgeomO hPm hkM hIA hIH (jso_pO_pre Vo S nA nH gA gH pA pH) hgt hxA hxH hxM hnM hnA
    have hext : Prod.fst ((jcProver Adv (jsoRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC
        decO0 Vo (jIncPart PO) ZK60.J.blocks)).run G)
        = (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
          ZK60.J.blocks)).run G ++ jsoOpenO (jIncPart PO) T.outSeg := by
      rw [jcProver_run, jcProver_run]
      exact jso_repO_ext Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk decO0 hdo Vo
        (jIncPart PO) G T
    rw [hext, jso_pvO_log] at hok
    have hx : ∀ op ∈ jsoOpenO (jIncPart PO) T.outSeg, op.len ≤ L := fun op hop =>
      hpok.2.2.2.2.2 op (by rw [rtPartStps_ops]; exact List.mem_append_right _ hop)
    exact jso_outOk_ext U tag h64 key domain hs hL Vo (hl + 2) _ _ _ _ _ _ _ G _ _ _ hx hok

end Bnd

/-! ## 3. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): the bound evaluates below `1` at `q = 2^64`; a doomed entrant exists
(`Kinds.jso_entD_fix`, the one-round false-state sub-protocol `jsoSubF` on the empty chain, every parse); and at the empty
log no column is extracted, so the stage extraction event's mismatch conjunct holds (`Ext.jso_x_mis_fix`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := jsoEpsOut (2 ^ 64) < 1
  honestAccepts _ := (∀ W : UInt64 → ℕ, EntD W jsoSubF [])
    ∧ ∀ (d j : ℕ) (r : Dig) (col : ColV 64), (merkleEncV MTag.legacy 64 le_rfl).extractCol [] d j r ≠ some col

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jsoEpsOut_lt_one, jso_entD_fix, fun d j r col => jso_x_mis_fix MTag.legacy 64 le_rfl d j r col⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO
