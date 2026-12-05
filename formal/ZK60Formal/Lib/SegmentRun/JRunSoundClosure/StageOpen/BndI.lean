/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece 7 (work-order step 6): **IN-C's opening event is
rare: the stages lane's named premise `JcsOpenBndIn` DISCHARGED.**

At IN-C's stage prover `A0 := jcProver Adv (jcRep … 0)` (block `0`'s prover, operations `fun o : JOut => o.1.1`,
header length `|hdr| + 4`), for every query count `q` at least the stage prover's and the replay twin's budget
`qa + (1 + (|hdr| + (2 + inLen)))` with `q + 1 ≤ 2^102`:

`Pr[jcsOpenEvIn] ≤ jsoEpsIn q`,
`jsoEpsIn q = u126 q (2^16 + 2^18)          -- IN-C's three stage roots' Merkle extraction at the twin (XI)`
`          + u126 q (2^16 + 2^18)          -- the input endpoint's Merkle extraction at the twin (XI)`
`          + u126 q (1·2^0 + 2^17)         -- opB (opening second halves, Kinds.jso_opB_u126)`
`          + u126 q (3·2^20 + 2^17)        -- M (Kinds.jso_M_u126)`
`          + u126 q (1·2^16 + 2^17)`       -- opA (opening first halves, Kinds.jso_opA_u126)
with `u126 q c = (q + 1)·c / 2^126` (the query count stays a parameter, ruling 05:16:00Z finding 1 (a)).

* `jso_hdr_abs1`: the classifier header's operation `1` absorbs `expected-IO` (the input root inside `abExpMsg`);
* `jsoEpsIn`, `jsoEpsIn_eq` (one `u126` term), `jsoEpsIn_lt_one` (`< 1` at `q = 2^64`);
* **`jso_bndI`**: the bound. On each oracle in the event, J's run gives a trace `T`; IN-C's acceptance there
  (`jStageStepsS_inC`, `jInHead_ops`), its data's profile shape (`JRunInst.jInc_ops`), the stage prover's operations
  (`jcRep_run`, `jcsr_preOps0`) and the twin's output `some T.inSeg` (`RepI.jso_repI_run`) instantiate the cover
  (`AlvI.jso_coverI`) and the good case (`ClmI.jso_clmI`); the event lies in the union of the twin's two extraction
  events and the three kinds' doomed-and-alive events at the stage prover.

Named premises beyond the instance facts (none carries a conclusion): `hep : epRoot = s.inRoot` (the stage steps'
endpoint root is the statement's input root), `hRr : I.pX.rows = 6`, `hm : incHeadDraws Vi.pub = 15`, `hcanT` (IN-C's
decoded core canonical: the stages lane's same premise, `RunRd.jcsr_canon_in`), **`hcanXT`** (IN-C's endpoint opening
canonical: still OPEN, no source found; the stage lane's canonicity lemma covers the core only), the fits `hfIA`,
`hfIH`, `hfX`, `hfM`, and the profile's numeric facts `hsqs`, `hsq`, `hlen`, `hk`, `hK` (instantiating `jsoPfI_valid`
and `jso_DI_valid`; no structure hypothesis is assumed).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the bound evaluates below `1` at `q = 2^64` (`jsoEpsIn_lt_one`), and the
bad event's two kinds of member are inhabited at concrete data: a doomed entrant (`Kinds.jso_entD_fix`: a one-round
sub-protocol at window `0` with a false state, entered doomed on the empty chain) and an extraction mismatch
(`XI.jso_xe_mis_fix`: at the empty log no column is extracted, so the endpoint event's mismatch conjunct holds for every
column).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV OutcV StageGeom IncCtx incHeadDraws StageSeg incCtx)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Ext
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AlvI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenBndIn jcsOpenEvIn JcsOpenInOk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_preOps0 jcsr_bind_fit)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The header's endpoint absorb, and the bound's value -/

/-- **The classifier header's operation `1` absorbs `expected-IO`** (the input root inside `abExpMsg`), whatever
follows. -/
theorem jso_hdr_abs1 {Hdr : Type} (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (H : HIn → Dig) (t0 : Tr)
    (suffix : List Op) :
    Block.absAt (opTrace H t0 (clsHdrOf hw s ++ suffix)) 1 = some (abExpMsg (hw s.hdr).inDig s.inRoot) := rfl

/-- **IN-C's opening bound** at the query count `q`: the twin's two extraction terms, then `opB`, `M`, `opA`. -/
noncomputable def jsoEpsIn (q : ℕ) : ℝ≥0∞ :=
  u126 q (2 ^ 16 + 2 ^ 18) + (u126 q (2 ^ 16 + 2 ^ 18) + (u126 q (1 * 2 ^ (126 - 126) + 2 ^ 17)
    + (u126 q (3 * 2 ^ (126 - 106) + 2 ^ 17) + u126 q (1 * 2 ^ (126 - 110) + 2 ^ 17))))

/-- The bound is one `u126` term: `(q + 1)·4,259,841/2^126`. -/
theorem jsoEpsIn_eq (q : ℕ) : jsoEpsIn q = u126 q 4259841 := by
  unfold jsoEpsIn
  rw [u126_add, u126_add, u126_add, u126_add]
  norm_num

/-- **The bound is below `1` at `q = 2^64`.** -/
theorem jsoEpsIn_lt_one : jsoEpsIn (2 ^ 64) < 1 := by
  rw [jsoEpsIn_eq]
  exact jso_u126_lt_one 4259841 (by norm_num)

/-! ## 2. The bound -/

section Bnd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

/-- **IN-C'S OPENING EVENT IS RARE** (`JcsOpenBndIn` of `Stages/OpenEv.lean`, as stated there, DISCHARGED at IN-C's
stage prover `jcProver Adv (jcRep … 0)`, operations `fun o : JOut => o.1.1`, header length `|hdr| + 4`, the stage code
geometry, `rA = I.pA.rows`, `rH = I.pH.rows`, `S = p.S`): for every query count `q` at least the stage prover's and the
twin's budget, `Pr[jcsOpenEvIn] ≤ jsoEpsIn q` (two `u126` extraction terms + `opB` + `M` + `opA`). -/
theorem jso_bndI (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK : Fintype.card K = gP ^ 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (kM : ℕ)
    (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s) (hep : epRoot = s.inRoot)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15) (hRr : I.pX.rows = 6)
    (hIA : RkPcsAt U tag ogStage I.pA) (hIH : RkPcsAt U tag ogStage I.pH) (hIX : RkPcsAt U tag ogEp I.pX)
    (htag : I.tag = tag) (hkM : Vi.lay.nFunctionals = kM)
    (hfIA : 8 * I.pA.rows ≤ L) (hfIH : 8 * I.pH.rows ≤ L) (hfX : 8 * I.pX.rows ≤ L) (hfM : 8 * (2 * p.S + 4) ≤ L)
    -- the profile's numeric facts (`jsoPfI_valid`, `jso_DI_valid`)
    (hsqs : ∀ n ∈ (jIncPart p).sqs, 0 < n ∧ n ≤ 2 ^ 61) (hsq : sqN (clsHdrOf hw s) + (jIncPart p).sq < 2 ^ 64)
    (hlen : (clsHdrOf hw s).length + 2 + (jIncPart p).len ≤ 2 ^ 21)
    (hk : 0 < kM ∧ kM ≤ 2 ^ 20 ∧ 2 * p.S + 2 ≤ 2 ^ 20)
    -- the replay of the run (`jcRep_run`, `jcRep_bounded`, `jso_repI_run`)
    (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Block.Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Block.Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRep R J tags cfg first mS bdig0 blkOC) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    -- the decoder's canonicity (the stages lane's `hcanT`; `hcanXT` open)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l
      (jcSegs Adv) G), Block.CoreCanon T.inSeg.1.core)
    (hcanXT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l
      (jcSegs Adv) G), ∀ z ∈ T.inSeg.1.closes, Block.HidingCanon z)
    -- the query count
    (q : ℕ) (hq : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ q) (hq102 : q + 1 ≤ 2 ^ 102) :
    JcsOpenBndIn U tag h64 key domain hs hL s Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e
      I.pA.rows I.pH.rows p.S E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg first) JT l (jcSegs Adv)
      (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0))
      (fun o : JOut => o.1.1) (jsoEpsIn q) := by
  -- the profile and its kinds data
  have hl0 : 0 < Rt.hdr.length + 2 := by omega
  have hv : (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p).Valid :=
    jsoPfI_valid (Rt.hdr.length + 2) (sqN Rt.hdr) p hl0 hsqs (by rw [hhdr]; exact hsq) (by rw [hhdr]; exact hlen)
  have hD := jso_DI_valid U tag L h64 key domain hs hL Vi Gs (Rt.hdr.length + 2) (sqN Rt.hdr) p (incHeadDraws Vi.pub) kM
    I hIA hIH hIX hv hK hk
  -- the two provers and their budgets
  have hq0 : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range 0, qb j))) ≤ q := by
    rw [Finset.sum_range_zero, Nat.add_zero]
    exact hq
  have hA0 := ZK60.OC.Bounded.mono (jcProver_bounded hAdv (fun s => jcRep_bounded domain key Rt.hdr Rt.inOps Rt.inLen
    stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 qb hblkB 0 s)) hq0
  have hTw := ZK60.OC.Bounded.mono (jcProver_bounded hAdv (fun s => jso_repI_bounded domain key Rt.hdr Rt.inOps
    Rt.inLen stmtD0 st0 pos0 decIn0 s)) hq
  -- the five bounds
  have bX := jso_xfail14_u126 tag L h64 key domain hs hL q hq102 _ Prod.fst
    (jsoCoreI (fun x : JInSeg Vi p => x.1.core)) hTw
  have bXE := jso_xfailE_u126 tag L h64 key domain hs hL abRdIn epRoot
    (jsoEpI (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0)) q hq102 _ hTw
  have bB := jso_opB_u126 key domain hs L hL (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p)
    (jsoRdI L (Rt.hdr.length + 2) (sqN Rt.hdr) p (fun o : JOut => o.1.1)) hL64 hv U hbij _ hD q hq102 _ hA0
  have bM := jso_M_u126 key domain hs L hL (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p)
    (jsoRdI L (Rt.hdr.length + 2) (sqN Rt.hdr) p (fun o : JOut => o.1.1)) hL64 hv U hbij _ hD q hq102 _ hA0
  have bA := jso_opA_u126 key domain hs L hL (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p)
    (jsoRdI L (Rt.hdr.length + 2) (sqN Rt.hdr) p (fun o : JOut => o.1.1)) hL64 hv U hbij _ hD q hq102 _ hA0
  refine le_trans (prH_mono ?_) ((prH_or_le _ _).trans (add_le_add bX ((prH_or_le _ _).trans (add_le_add bXE
    ((prH_or_le _ _).trans (add_le_add bB ((prH_or_le _ _).trans (add_le_add bM bA))))))))
  intro G hG
  obtain ⟨hacc, -, hnot⟩ := hG
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  by_cases hX : JsoEvX tag L h64 key domain hs hL 256 256 256 14 14 12
      (jcProver Adv (jsoRepI domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0)) Prod.fst
      (jsoCoreI (fun x : JInSeg Vi p => x.1.core)) G
  · exact Or.inl hX
  refine Or.inr ?_
  by_cases hXE : JsoEvXE tag L h64 key domain hs hL abRdIn epRoot
      (jsoEpI (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0))
      (jcProver Adv (jsoRepI domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0)) G
  · exact Or.inl hXE
  refine Or.inr ?_
  -- IN-C's acceptance on the run, its data's shape, the stage prover's operations, the twin's output
  obtain ⟨hvI, -⟩ := jStageStepsS_inC T.hinC
  have hacc0 : jIncVerify (liftH G) Vi epRoot T.inSeg.1
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T)) = .ok ((T.inRecs, T.pending), T.tr1) := by
    rw [← jInHead_ops Rt T]
    exact hvI
  obtain ⟨-, hpok⟩ := jInc_ops (liftH G) Vi L hL20 p Gs I cx0 epRoot T.inSeg.1 _ _ _ _ T.inSeg.2 hacc0
  have hg : RtGood L (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p) (Rt.bindPre T, [jIncData Vi cx0 T.inSeg.1]) := by
    refine ⟨?_, ?_, ?_, List.Forall₂.cons hpok List.Forall₂.nil⟩
    · simp [JRt.bindPre, jBindOps, jsoPfI]
    · show sqN (Rt.hdr ++ jBindOps _ _) = sqN Rt.hdr
      rw [sqN_append]
      rfl
    · intro op hop
      simp only [JRt.bindPre, List.mem_append] at hop
      rcases hop with h | h
      · exact Rt.hhdrFit op h
      · exact jcsr_bind_fit _ _ hL20 op h
  have hops0 : ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
      0)).run G).1.1 = Rt.preOps mS T 0 ++ jStageOps 0 (Rt.bdig G 0) := by
    rw [jcProver_run]
    exact congrArg (fun o => o.1.1) (jcRep_run Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC
      hblk o0 G T 0 (by decide))
  have hops : (fun o : JOut => o.1.1) ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0
      decIn0 decF blkOC o0 0)).run G)
      = Rt.bindPre T ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 T.inSeg.1)) ++ jStageOps 0 (Rt.bdig G 0) := by
    show ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
      0)).run G).1.1 = _
    rw [hops0, jcsr_preOps0, hin]
  have hout : ((jcProver Adv (jsoRepI domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0)).run G).2
      = some T.inSeg := by
    rw [jcProver_run]
    exact congrArg Prod.snd (jso_repI_run Rt stmtD0 st0 pos0 hst hpos decIn0 hdi G T)
  -- the windows
  have hpre0 := I.hpre () cx0
  obtain ⟨-, -, -, -, hpX, -, -, -⟩ := jso_posI (Rt.hdr.length + 2) (sqN Rt.hdr) p (incHeadDraws Vi.pub) (by omega)
  -- the four extraction facts at the stage prover's log
  have hxA := fun (hd : List (TItem × Dig)) (habs : Block.absAt hd (Rt.hdr.length + 2 + 2)
      = some T.inSeg.1.core.aRoot.toList) =>
    jso_xokI_A tag h64 key domain hs hL Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 Adv bdig0 decF blkOC o0 G
      (fun x : JInSeg Vi p => x.1.core) hX T.inSeg hout (rkAt ogStage I.pA.rows (Rt.hdr.length + 2 + 2)) rfl
      (by norm_num [rkAt, ogStage]) hfIA hd habs
  have hxH := fun (hd : List (TItem × Dig)) (habs : Block.absAt hd (Rt.hdr.length + 2 + (2 + (4 + incHeadDraws Vi.pub)))
      = some T.inSeg.1.core.hRoot.toList) =>
    jso_xokI_H tag h64 key domain hs hL Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 Adv bdig0 decF blkOC o0 G
      (fun x : JInSeg Vi p => x.1.core) hX T.inSeg hout
      (rkAt ogStage I.pH.rows (Rt.hdr.length + 2 + (2 + (4 + incHeadDraws Vi.pub)))) rfl
      (by norm_num [rkAt, ogStage]) hfIH hd habs
  have hxM := fun (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional)
      (hok : MaskOk (liftH G) tag (rootFp 9) (rootFp 12) T.inSeg.1.core.maskRoot p.S fs
        (toMO T.inSeg.1.core.maskOpen) tM tA)
      (habs : Block.absAt hd (Rt.hdr.length + 2 + (2 + 3)) = some T.inSeg.1.core.maskRoot.toList) =>
    jso_xmokI tag h64 key domain hs hL Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 Adv bdig0 decF blkOC o0 G
      (fun x : JInSeg Vi p => x.1.core) hX T.inSeg hout p.S (Rt.hdr.length + 2 + (2 + 3)) hd tM tA fs hok habs hfM
  have habsX : (Block.absAt ((rtTr key domain L (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p)
      (jsoRdI L (Rt.hdr.length + 2) (sqN Rt.hdr) p (fun o : JOut => o.1.1)) G
      ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).run
        G)).take ((jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p).off 0
          + ((jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p).part 0).oX)) 1).bind abRdIn = some epRoot := by
    rw [ssh_absAt_take _ _ 1 hpX, jso_rtTr_I L (Rt.hdr.length + 2) (sqN Rt.hdr) p key domain (fun o : JOut => o.1.1) G
      ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).run G)
      (Rt.bindPre T) _ _ hops hg, JRt.bindPre, hhdr, List.append_assoc, jso_hdr_abs1, Option.bind_some,
      abRdIn_expMsg, hep]
  have hxX := jso_xokEI tag h64 key domain hs hL Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 Adv bdig0 decF blkOC o0
    G abRdIn epRoot (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0) hXE T.inSeg hout
    (rkAt ogEp I.pX.rows 1) (by norm_num [rkAt, ogEp]) (by norm_num [rkAt, ogEp]) hfX _ habsX
  -- the cover, then the good case against the event
  rcases jso_coverI U hU hbij tag h64 hL64 key domain hs hL Vi Gs p I kM cx0 epRoot (Rt.hdr.length + 2) (sqN Rt.hdr)
      hv hD (fun o : JOut => o.1.1) G _ (Rt.bindPre T) T.inSeg.1 (jStageOps 0 (Rt.bdig G 0)) hops hg T.inRecs
      T.pending T.tr1 hacc0 T.inSeg.2 (hcanT G T) _ hIA hIH hIX (hcanXT G T) htag hkM hxA hxH hxX hxM
    with h | h | h | ⟨hnM, hnA⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso
    apply hnot
    rw [show Rt.hdr.length + 4 = Rt.hdr.length + 2 + 2 by omega]
    exact jso_clmI U hU hbij tag h64 hL64 key domain hs hL Vi Gs p I kM cx0 epRoot (Rt.hdr.length + 2) (sqN Rt.hdr) hv
      hD (fun o : JOut => o.1.1) G _ (Rt.bindPre T) T.inSeg.1 (jStageOps 0 (Rt.bdig G 0)) hops hg T.inRecs T.pending
      T.tr1 hacc0 T.inSeg.2 (hcanT G T) _ hm hRr hIA hIH hIX (hcanXT G T) htag hkM hxA hxH hxX hxM hnM hnA

end Bnd

/-! ## 3. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): the bound evaluates below `1` at `q = 2^64`; a doomed entrant exists
(`Kinds.jso_entD_fix`, the one-round false-state sub-protocol `jsoSubF` on the empty chain, every parse); and at the empty
log no column is extracted, so the endpoint event's mismatch conjunct holds (`XI.jso_xe_mis_fix`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := jsoEpsIn (2 ^ 64) < 1
  honestAccepts _ := (∀ W : UInt64 → ℕ, EntD W jsoSubF [])
    ∧ ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ 64)
      (d j : ℕ) (r : Dig) (col : ColV 64),
      (merkleEncV MTag.legacy 64 le_rfl).extractCol (cutAt (absMOf 64 none domain hs hL abRdIn) r []) d j r ≠ some col

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jsoEpsIn_lt_one, jso_entD_fix, fun domain hs hL d j r col =>
    jso_xe_mis_fix MTag.legacy 64 le_rfl none domain hs hL abRdIn d j r col⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI
