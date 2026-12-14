/-
Profile J (`w16b6j-dev-v1`), the extraction term's far case, piece (a) closed: **`Pr[the run accepts ∧ ¬ CloseIn]` at
IN-C's stage prover**, the J7 covers' `CloseIn` term (`StgClJ.CloseInJ`'s body: `epxOps … abRdIn 11 6` at the
statement, radius `768`, the code `range (encLin C.pts C.form)` of `C := shdP_cin`).

* **`jfxFarEv`**: `RunAcc` and NOT `CloseIn` at the prover's log (the far case of the extraction term);
* `jfxEpsFar q = u126 q (2^16 + 2^18) + (u126 q (2^16 + 2^17) + u126 q (1 + 2^17))`, **`jfxEpsFar_eq`**:
  `= u126 q 655,361`, i.e. `(q + 1)·2,621,444·2^-128`;
* **`jfx_far_bndIH`**: at IN-C's stage prover `jcProver Adv (jcRep … 0)` (operations `fun o : JOut => o.1.1`), the
  H-tower setting of `StageOpen.BndIH.jso_bndIH`, for every `q ≥ qa + (1 + (|hdr| + (2 + inLen)))`, `q + 1 ≤ 2^102`:
  `Pr[jfxFarEv] ≤ jfxEpsFar q`. On each oracle in the event, J's run gives a trace; IN-C's acceptance, the profile shape,
  the stage prover's operations and the twin's output are instantiated as in `jso_bndIH`; outside the twin's endpoint
  event `FarXCJ.JfxEvXC` both extractions hold (`jfx_xokMI`, `jfx_xokCI`), and `FarCovJ.jfx_far_cover` puts the event
  in `jfxKA` or `jfxKB`.

Named premises: those of `jso_bndIH` that the far case reads (`hhdr`, `hep`, `hin`, `hRr`, `hIX`, `hfX`, the profile
numerics `hsqs`, `hsq`, `hlen`, the replay facts, `hcanT`, `hcanXT` (both discharged by the J7 lane: `RunRd.jcsr_canon_in`,
`CanX.jso_canonX_in`)), plus `hK` and `hnC : I.nIn + 6 ≤ 2^61` (the endpoint test's batching width). None carries a
conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the bound evaluates below `1` at `q = 2^64`, and the event's member kind
is inhabited: the not-close conjunct holds of a concrete matrix (no matrix over one column is close inside the empty
column set at radius `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarXCJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarCovJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndIH
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarBndJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV OutcV StageGeom IncCtx incHeadDraws StageSeg incCtx)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH jcRep_runH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI (jso_posI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jso_hdr_abs1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_preOps0 jcsr_bind_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarXCJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarCovJ
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The event and the bound's value -/

section Ev

variable {L : ℕ} {Sg : ZK60.J.Sig}

/-- **THE FAR CASE**: the run accepts and the input endpoint's openings on the prover's log are NOT close (the J7
covers' `CloseIn` term, read at the statement). -/
def jfxFarEv (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {Hdr : Type} (s : ClsStmt Hdr)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (G : QB L → Dig) : Prop :=
  RunAcc E R B I BT JT l segs G
    ∧ ¬ (let C := shdP_cin Hdr tag
         let eo := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (A.runLog G).2 s
         CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX eo) (exU eo))

end Ev

/-- **The far case's bound**: the twin's endpoint extraction (both extractions), then the column test's two kinds. -/
noncomputable def jfxEpsFar (q : ℕ) : ℝ≥0∞ :=
  u126 q (2 ^ 16 + 2 ^ 18) + (u126 q (2 ^ 16 + 2 ^ 17) + u126 q (1 + 2 ^ 17))

/-- One `u126` term: `(q + 1)·655,361/2^126 = (q + 1)·2,621,444·2^-128`. -/
theorem jfxEpsFar_eq (q : ℕ) : jfxEpsFar q = u126 q 655361 := by
  unfold jfxEpsFar
  rw [u126_add, u126_add]
  norm_num

/-- **The bound is below `1` at `q = 2^64`.** -/
theorem jfxEpsFar_lt_one : jfxEpsFar (2 ^ 64) < 1 := by
  rw [jfxEpsFar_eq]
  exact ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one 655361 (by norm_num)

/-! ## 2. The bound at IN-C's stage prover (H-tower setting) -/

section Bnd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

/-- **THE FAR CASE IS RARE AT IN-C'S STAGE PROVER** (H-tower setting of `jso_bndIH`): for every query count `q` at
least the stage prover's and the twin's budget, `Pr[jfxFarEv] ≤ jfxEpsFar q = u126 q 655,361`. -/
theorem jfx_far_bndIH (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK : Fintype.card K = gP ^ 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p)
    (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s) (hep : epRoot = s.inRoot)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hRr : I.pX.rows = 6) (hIX : RkPcsAt U tag ogEp I.pX) (hfX : 8 * I.pX.rows ≤ L) (hnC : I.nIn + 6 ≤ 2 ^ 61)
    -- the profile's numeric facts (`jsoPfI_valid`)
    (hsqs : ∀ n ∈ (jIncPart p).sqs, 0 < n ∧ n ≤ 2 ^ 61) (hsq : sqN (clsHdrOf hw s) + (jIncPart p).sq < 2 ^ 64)
    (hlen : (clsHdrOf hw s).length + 2 + (jIncPart p).len ≤ 2 ^ 21)
    -- the replay of the run (`jcRep_runH`, `jcRep_bounded`, `jso_repI_run`)
    (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Block.Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Block.Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    -- the decoder's canonicity (discharged by the J7 lane: `jcsr_canon_in`, `CanX.jso_canonX_in`)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), Block.CoreCanon T.inSeg.1.core)
    (hcanXT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), ∀ z ∈ T.inSeg.1.closes, Block.HidingCanon z)
    -- the query count
    (q : ℕ) (hq : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ q) (hq102 : q + 1 ≤ 2 ^ 102) :
    prH (jfxFarEv tag h64 key domain hs hL s E R (fun G => jBlockSteps (liftH G) J)
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
      (jcSegs Adv)
      (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)))
      ≤ jfxEpsFar q := by
  subst hep
  -- the profile
  have hl0 : 0 < Rt.hdr.length + 2 := by omega
  have hv : (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p).Valid :=
    jsoPfI_valid (Rt.hdr.length + 2) (sqN Rt.hdr) p hl0 hsqs (by rw [hhdr]; exact hsq) (by rw [hhdr]; exact hlen)
  -- the stage prover's budget
  have hq0 : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range 0, qb j))) ≤ q := by
    rw [Finset.sum_range_zero, Nat.add_zero]
    exact hq
  have hA0 := ZK60.OC.Bounded.mono (jcProver_bounded hAdv (fun s => jcRep_bounded domain key Rt.hdr Rt.inOps Rt.inLen
    stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 qb hblkB 0 s)) hq0
  -- the three bounds
  have bXE := jfx_xfailI_u126 tag h64 key domain hs hL Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 Adv abRdIn
    s.inRoot (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0) qa hAdv q hq hq102
  have bA := jfxKA_u126 U hbij tag L h64 hL64 key domain hs hL (Rt.hdr.length + 2) (sqN Rt.hdr) p hv
    (fun o : JOut => o.1.1) I.nIn hK hnC q hq102 _ hA0
  have bB := jfxKB_u126 U hbij tag L h64 hL64 key domain hs hL (Rt.hdr.length + 2) (sqN Rt.hdr) p hv
    (fun o : JOut => o.1.1) I.nIn q hq102 _ hA0
  refine le_trans (prH_mono ?_) ((prH_or_le _ _).trans (add_le_add bXE ((prH_or_le _ _).trans (add_le_add bA bB))))
  intro G hG
  obtain ⟨hacc, hnc⟩ := hG
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  by_cases hXE : JfxEvXC tag L h64 key domain hs hL abRdIn s.inRoot
      (jsoEpI (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0))
      (jcProver Adv (jsoRepI domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0)) G
  · exact Or.inl hXE
  refine Or.inr ?_
  -- IN-C's acceptance on the run, its data's shape, the stage prover's operations, the twin's output
  obtain ⟨hvI, -⟩ := jStageStepsS_inC T.hinC
  have hacc0 : jIncVerify (liftH G) Vi s.inRoot T.inSeg.1
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T)) = .ok ((T.inRecs, T.pending), T.tr1) := by
    rw [← jInHead_ops Rt T]
    exact hvI
  obtain ⟨-, hpok⟩ := jInc_ops (liftH G) Vi L hL20 p Gs I cx0 s.inRoot T.inSeg.1 _ _ _ _ T.inSeg.2 hacc0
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
    exact congrArg (fun o => o.1.1) (jcRep_runH Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC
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
  -- the endpoint root at header position `1`
  have hpre0 := I.hpre () cx0
  obtain ⟨-, -, -, -, hpX, -, -, -⟩ := jso_posI (Rt.hdr.length + 2) (sqN Rt.hdr) p (incHeadDraws Vi.pub) (by omega)
  have habsX : (Block.absAt ((rtTr key domain L (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p)
      (jsoRdI L (Rt.hdr.length + 2) (sqN Rt.hdr) p (fun o : JOut => o.1.1)) G
      ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).run
        G)).take ((jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p).off 0
          + ((jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p).part 0).oX)) 1).bind abRdIn = some s.inRoot := by
    rw [ssh_absAt_take _ _ 1 hpX, jso_rtTr_I L (Rt.hdr.length + 2) (sqN Rt.hdr) p key domain (fun o : JOut => o.1.1) G
      ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).run G)
      (Rt.bindPre T) _ _ hops hg, JRt.bindPre, hhdr, List.append_assoc, jso_hdr_abs1, Option.bind_some,
      abRdIn_expMsg]
  -- both extractions of the endpoint opening on the stage prover's log
  have hxM := jfx_xokMI tag h64 key domain hs hL Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 Adv bdig0 decF blkOC
    o0 G abRdIn s.inRoot (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0) hXE T.inSeg hout
    (rkAt ogEp I.pX.rows 1) (by norm_num [rkAt, ogEp]) (by norm_num [rkAt, ogEp]) hfX _ habsX
  have hxC := jfx_xokCI tag h64 key domain hs hL Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 Adv bdig0 decF blkOC
    o0 G abRdIn s.inRoot (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0) hXE T.inSeg hout
    (rkAt ogEp I.pX.rows 1) (by norm_num [rkAt, ogEp]) (by norm_num [rkAt, ogEp]) hfX _ habsX
  exact jfx_far_cover U hU hbij tag L h64 hL64 key domain hs hL Vi Gs p I hIX hRr cx0 s (Rt.hdr.length + 2)
    (sqN Rt.hdr) hv (fun o : JOut => o.1.1) _ G (Rt.bindPre T) T.inSeg.1 (jStageOps 0 (Rt.bdig G 0)) hops hg T.inRecs
    T.pending T.tr1 hacc0 T.inSeg.2 (hcanT G T) (hcanXT G T) habsX hxM hxC hnc

end Bnd

/-! ## 3. Non-vacuity -/

/-- The bound evaluates below `1` at `q = 2^64`; the event's not-close conjunct holds of a concrete matrix (over one
column, no matrix is close inside the empty column set at radius `0`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 1 → Fin 1 → ℚ
  premises f := ¬ CloseIn (⊤ : Submodule ℚ (Fin 1 → ℚ)) 0 (∅ : Finset (Fin 1)) f
  honestAccepts _ := jfxEpsFar (2 ^ 64) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun _ _ => 0, ?_, jfxEpsFar_lt_one⟩
  rintro ⟨S, hS, hcard, -⟩
  have h0 : S = ∅ := Finset.subset_empty.mp hS
  rw [h0] at hcard
  simp at hcard

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarBndJ
