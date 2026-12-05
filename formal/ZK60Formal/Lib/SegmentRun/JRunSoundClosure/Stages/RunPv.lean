/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S4b step 3 (profile J, `w16b6j-dev-v1`): **IN-C's stage prover on
J's four-cut chain.** J's endpoint premise `hIn` reads J's matrix and the input endpoint's token words at the COMMON
log `jcLg4` (the adversary's log, then the replay up to and including `bind_root`, `FourCut/Pfx.lean`); the stage
Fiat–Shamir bounds (`RunFS`, `RunFSJ`, `RunDoom`) are about a prover's OWN log. Here the two are joined for IN-C, whose
prover is block `0`'s, `jcProver Adv (jcRep … 0)` (the adversary, then the replay of the run up to block `0`).

* `jcsp_absExp_len`, `jcsp_hdr_mem`: replaying the classifier's header asks its `expected-IO` absorb (op `1`, the input
  root inside `abExpMsg`), under the incoming transcript's key;
* `jcsp_pre_inRoot`: the common replay `jcPreR` at the header `clsHdrOf hw s` asks a query that reads (under `abRdIn`)
  as the statement's input root `s.inRoot`;
* **`jcsp_cut_in`**, `jcsp_epxAt`, `jcsp_epxOps`: the cut at the input root, hence the checked endpoint extractor, is the
  same on `jcLg4 G` and on every extension `jcLg4 G ++ Rx` (`cutAt_append`);
* **`jcsp_cut_root`**, **`jcsp_jcXr`**: on every trace the cut at J's root, hence J's matrix `jcXr`, is the same on
  `jcLg4 G` and on every extension (`jcPreR_mem`, `cutAt_append`), i.e. `jcXr` at the extension is `jcX4`;
* `jcsPvLog`, `jcsp_log`: a prover's log family; every block's prover log is `jcLg4 G ++ Rx` (`jcProver_log`,
  `jcRep_log_pre`). `jcsPvLog` is a named constant on purpose: passing the prover's log to the stage lemmas as a
  `fun G => …` puts a beta-redex inside the inline token-word reading, and the kernel's check of the resulting term then
  exceeds 32 GiB (found and avoided here);
* **`jcsp_close_ext`**, **`jcsp_rel_ext`**: `CloseIn` of the input commitment's openings and a refused `jcsInRel`
  (matrix `jcX4`, token words decoded at `jcLg4`) transfer to every extension of the common log;
* `jcsp_stage_fit`, `jcsp_fit0`: block `0`'s prover's operations fit `L ≥ 2^20` and number `|hdr| + (2 + inLen) + 2`;
* **`jcsp_inc_doom_pv`**: on every trace, a refused `jcsInRel` at `jcX4` (token words at `jcLg4`), under `CloseIn` at
  `jcLg4`, gives IN-C's reading at block `0`'s prover's transcript AND IN-C's doom over that prover's log
  (`RunEp.jcsr_inc_doom_run_cl` at `Lg := jcsPvLog …`, `rest := jStageOps 0 …`);
* **`jcsp_inc_bound`**: Pr[J's run accepts ∧ `CloseIn` at `jcLg4` ∧ `jcsInRel` refused at the four-cut chain ∧ block
  `0`'s prover meets IN-C's per-outcome facts `StgDefAtV` (at `sshΦIC … (jCsIOI … endpointClaim)`) and `StgLkAtV` (at
  `jcsi_ΛI`) over its own log] ≤ IN-C's define-draw bound + IN-C's LogUp bound (`RunFSJ`) at the prover's query budget
  `qa + (1 + (|hdr| + (2 + inLen)))` and operation count `|hdr| + (2 + inLen) + 2`, with `hIOl`, `hIO0`, `hIO1` and the
  LogUp locality DISCHARGED (`vwLoc_jCsIOI`, `endpointClaim_loc`, `jcsi_ioDeg`). What separates this from `hIn` is the
  per-outcome facts (open: they need IN-C's `A`/`H`/`M` opening soundness on J, W16R2's `ssh_AHAtI`/`ssh_run_M`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the cut at a root that the prefix absorbs ignores any extension
(`jcsp_cut_fix`: over a concrete two-entry prefix whose second query reads as the root, the cut is the first entry for
every extension); the header's input-root message read back by `abRdIn` is the input root (`jcsp_inRoot_read`); the doom
`jcsp_inc_doom_pv` concludes, at the slot polynomial `jcsfF0` `jcsp_inc_bound` uses, is inhabited at a concrete IN-C
instance (`RunDoom.jcsf_doom_fix`: over `GF`, S3b's fixture, its LogUp disjunct), and the LogUp bound's leading term at
IN-C's parameters and `q = 2^64` evaluates below `1` (`RunFS.jcsf_term_lt_one`, `[K : GF] = 2`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim jcsr_inc_doom_run_cl)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC (jcsi_ioDeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_preOps0 jcsr_bind_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSJ (jcsf_inc_defs_bound jcsf_inc_lk_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsfF0 jcsf_doom2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim_spec endpointClaim_loc)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH jcRep_runH)
open Code
open scoped ENNReal

/-! ## 1. The common log asks the header's input-root absorb -/

section Hdr

variable {L : ℕ}

/-- The header's `expected-IO` absorb has `143` bytes of hash input. -/
theorem jcsp_absExp_len (st : Dig) (w : ClsHdrW) (r : Dig) :
    (absorbMsg st abLabExp (abExpMsg w.inDig r)).length = 143 := by
  simp [absorbMsg, abExpMsg_length, abLabExp, length_le64]

/-- **Replaying the classifier's header asks its `expected-IO` absorb** (within `L ≥ 143` bytes), under the incoming
transcript's key. -/
theorem jcsp_hdr_mem (G : QB L → Dig) (t : Tr) (w : ClsHdrW) (r : Dig) (v : ℕ) (h143 : 143 ≤ L) :
    ∃ e ∈ ((jOpsOC t (clsHdrOps w r v)).runLog G).2,
      e.1.1 = t.key ∧ ∃ st, e.1.2.1 = absorbMsg st abLabExp (abExpMsg w.inDig r) := by
  have hl : ∀ st : Dig, (absorbMsg st abLabExp (abExpMsg w.inDig r)).length ≤ L := fun st => by
    rw [jcsp_absExp_len]; exact h143
  have h2 : ∀ (t1 : Tr) (rest : List Op), t1.key = t.key →
      ∃ e ∈ ((jOpsOC t1 (.absorb abLabExp (abExpMsg w.inDig r) :: rest)).runLog G).2,
        e.1.1 = t.key ∧ ∃ st, e.1.2.1 = absorbMsg st abLabExp (abExpMsg w.inDig r) := by
    intro t1 rest hk
    let q : QB L := (t1.key, ⟨absorbMsg t1.state abLabExp (abExpMsg w.inDig r), hl t1.state⟩)
    refine ⟨(q, G q), ?_, hk, t1.state, rfl⟩
    simp only [jOpsOC, hl, ↓reduceDIte, OC.runLog, List.mem_cons]
    exact Or.inl rfl
  have hsplit : clsHdrOps w r v = [Op.absorb abLabShape w.shape] ++ (Op.absorb abLabExp (abExpMsg w.inDig r) ::
      [Op.absorb abLabPub w.pubSt.toList, Op.absorb abLabPar w.params, Op.absorb abLabCal w.calib.toList,
        Op.absorb abLabSch w.sched.toList, Op.absorb abLabVer [UInt8.ofNat v], Op.absorb abLabChk w.chunk]) := rfl
  rw [hsplit, jOpsOC_append4, OC.runLog_bind]
  obtain ⟨e, he, h⟩ := h2 ((jOpsOC (L := L) t [Op.absorb abLabShape w.shape]).run G) _
    (by rw [jOpsOC_run, runOps_key4])
  exact ⟨e, List.mem_append_right _ he, h⟩

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **The common replay asks the input root** at the classifier's header: a query that reads (under `abRdIn`) as the
statement's input root. -/
theorem jcsp_pre_inRoot (h143 : 143 ≤ L) {Hdr Bytes InSeg : Type} (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (segs : List Bytes) (G : QB L → Dig) :
    ∃ e ∈ ((jcPreR domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 segs).runLog G).2,
      absMOf L key domain hs hL abRdIn e.1 = some s.inRoot := by
  obtain ⟨e, he, hk, st, hy⟩ := jcsp_hdr_mem G ((jcNewOC (L := L) domain key).run G) (hw s.hdr) s.inRoot s.verdict
    h143
  refine ⟨e, ?_, ?_⟩
  · unfold jcPreR
    simp only [OC.runLog_bind]
    exact List.mem_append_right _ (List.mem_append_left _ he)
  · have hk' : e.1.1 = key := by rw [hk, jcNewOC_run]; rfl
    unfold absMOf
    rw [absOfC_absorbMsg4 key domain hs hL e.1 st abLabExp _ hk' hy
      ⟨by simp [abLabExp], by rw [abExpMsg_length]; norm_num⟩
      (by rw [abExpMsg_length]; simp only [abLabExp, List.length_cons, List.length_nil]; omega)]
    exact abRdIn_expMsg _ _

/-- **THE CUT AT THE INPUT ROOT IS THE COMMON LOG'S**: on every extension of `jcLg4 G` the cut at the statement's input
root (under `abRdIn`) is the one of `jcLg4 G`. -/
theorem jcsp_cut_in (h143 : 143 ≤ L) {Hdr InSeg : Type} (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) (Rx : List (QB L × Dig)) :
    cutAt (absMOf L key domain hs hL abRdIn) s.inRoot
        (jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx)
      = cutAt (absMOf L key domain hs hL abRdIn) s.inRoot
        (jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G) := by
  apply cutAt_append
  obtain ⟨e, he, h⟩ := jcsp_pre_inRoot key domain hs hL h143 hw s stmtD0 st0 pos0 decIn0 (Adv.run G) G
  refine ⟨e, ?_, h⟩
  show e ∈ ((Adv.bind (jcPreR domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0)).runLog G).2
  rw [OC.runLog_bind]
  exact List.mem_append_right _ he

variable (tag : MTag) (h64 : 64 ≤ L)

/-- The checked endpoint extractor at the input root is the same on the common log and on every extension. -/
theorem jcsp_epxAt (h143 : 143 ≤ L) {Hdr InSeg : Type} (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) (Rx : List (QB L × Dig)) (d rows : ℕ) :
    epxAt tag L h64 key domain hs hL abRdIn d rows s.inRoot
        (jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx)
      = epxAt tag L h64 key domain hs hL abRdIn d rows s.inRoot
        (jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G) := by
  funext j
  unfold epxAt
  rw [jcsp_cut_in key domain hs hL h143 hw s stmtD0 st0 pos0 decIn0 Adv G Rx]

/-- The top theorem's `ops` (the extractor at the input root) are the same on the common log and every extension. -/
theorem jcsp_epxOps (h143 : 143 ≤ L) {Hdr InSeg : Type} (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) (Rx : List (QB L × Dig)) (d rows N : ℕ) :
    epxOps tag L h64 key domain hs hL abRdIn d rows (N := N)
        (jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx) s
      = epxOps tag L h64 key domain hs hL abRdIn d rows (N := N)
        (jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G) s := by
  funext j
  unfold epxOps
  rw [jcsp_epxAt key domain hs hL tag h64 h143 hw s stmtD0 st0 pos0 decIn0 Adv G Rx]

end Hdr

/-! ## 2. J's root on a trace: the matrix on every extension of the common log -/

section Root

variable {L : ℕ} {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}

/-- **THE CUT AT J'S ROOT IS THE COMMON LOG'S**: on every trace, the cut at J's root of every extension of `jcLg4 G`
is the one of `jcLg4 G` (the common log asks `bind_root`'s root absorb, `jcPreR_mem`). -/
theorem jcsp_cut_root (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (h99 : 99 ≤ L)
    (Rt : JRt key domain L E R I) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0) (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig)
    (T : JTrace E R I JT J tags cfg first l (jcSegs Adv) G) (Rx : List (QB L × Dig)) :
    cutO (absOfC (chainEncB key domain hs L hL)) (some T.root.toList)
        (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G ++ Rx)
      = cutO (absOfC (chainEncB key domain hs L hL)) (some T.root.toList)
        (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) := by
  show cutAt _ _ _ = cutAt _ _ _
  apply cutAt_append
  have hLg : jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G
      = (Adv.runLog G).2 ++ ((jcPreR domain key Rt.hdr stmtD0 st0 pos0 decIn0 (Adv.run G)).runLog G).2 :=
    OC.runLog_bind G Adv _
  have hdin := T.hdecIn
  rw [hdi G, hst G, hpos G, Rt.hstart G T.tr0 T.htr0] at hdin
  obtain ⟨e, he, hab⟩ := jcPreR_mem key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 (Adv.run G) G T.raw0 _ h99
    T.hraw0 hdin
  exact ⟨e, by rw [hLg]; exact List.mem_append_right _ he, hab⟩

/-- **J'S MATRIX ON EVERY EXTENSION OF THE COMMON LOG IS `jcX4`**: on every trace, for every log family `Lp` whose log
at `G` extends `jcLg4 G`, `jcXr` at `Lp` is the four-cut matrix at `G`. -/
theorem jcsp_jcXr {K : Type} (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (h99 : 99 ≤ L)
    (Rt : JRt key domain L E R I) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0) (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig)
    (T : JTrace E R I JT J tags cfg first l (jcSegs Adv) G) (Lp : (QB L → Dig) → List (QB L × Dig))
    (Rx : List (QB L × Dig)) (hLp : Lp G = jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G ++ Rx) :
    jcXr xJ (absOfC (chainEncB key domain hs L hL)) Lp E R (jcSegs Adv) G
      = jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R G := by
  show jcXr xJ (absOfC (chainEncB key domain hs L hL)) Lp E R (jcSegs Adv) G
    = jcXr xJ (absOfC (chainEncB key domain hs L hL)) (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) E R
      (jcSegs Adv) G
  rw [jcXr_hXJ xJ _ Lp E R I JT J tags cfg first l (jcSegs Adv) G T,
    jcXr_hXJ xJ _ _ E R I JT J tags cfg first l (jcSegs Adv) G T, hLp,
    jcsp_cut_root hs hL h99 Rt stmtD0 st0 pos0 hst hpos decIn0 hdi Adv G T Rx]

/-- **A prover's log family** (`Lg` of the stage lemmas at a prover; a named constant, so that the stage lemmas'
`Lg G` is never a beta-redex inside the token-word reading). -/
def jcsPvLog {β : Type} (A : OC (QB L) Dig β) : (QB L → Dig) → List (QB L × Dig) := fun G => (A.runLog G).2

/-- **Every block's prover log extends the common log.** -/
theorem jcsp_log (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig)
    (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (k : ℕ)
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) :
    ∃ Rx, ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k)).runLog G).2
      = jcLg4 domain key hdr stmtD0 st0 pos0 decIn0 Adv G ++ Rx := by
  rw [jcProver_log]
  obtain ⟨Rr, hR⟩ := jcRep_log_pre domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k
    (Adv.run G) G
  refine ⟨Rr, ?_⟩
  rw [hR, ← List.append_assoc]
  show _ = ((Adv.bind (jcPreR domain key hdr stmtD0 st0 pos0 decIn0)).runLog G).2 ++ Rr
  rw [OC.runLog_bind]

/-- **Block `0`'s prover's operations fit `L` and have a fixed count**: the header, `bind_root`'s two absorbs, IN-C's
`Rt.inLen` operations, block `0`'s two `pb-run-*` absorbs. -/
theorem jcsp_fit0 (hL20 : 2 ^ 20 ≤ L) (Rt : JRt key domain L E R I) (mS : ℕ → ℕ)
    {segs : (QB L → Dig) → List (List UInt8)}
    {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) :
    (∀ op ∈ Rt.preOps mS T 0 ++ jStageOps 0 (Rt.bdig G 0), op.len ≤ L)
      ∧ (Rt.preOps mS T 0 ++ jStageOps 0 (Rt.bdig G 0)).length = Rt.hdr.length + (2 + Rt.inLen) + 2 := by
  obtain ⟨-, hlen, hfitI⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  rw [jcsr_preOps0]
  refine ⟨?_, ?_⟩
  · intro op hop
    simp only [JRt.bindPre, List.mem_append] at hop
    rcases hop with ((h | h) | h) | h
    · exact Rt.hhdrFit op h
    · exact jcsr_bind_fit _ _ hL20 op h
    · exact hfitI op h
    · simp only [jStageOps, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact jop_fit hL20 (by simp [ZK60.ProtocolClassify.labRunStage]) (jle64_len _)
      · exact jop_fit hL20 (by simp [ZK60.ProtocolClassify.labRunBlock]) (jdig_len _)
  · simp only [JRt.bindPre, List.length_append, hlen, jBindOps, jStageOps, List.length_cons, List.length_nil]
    omega

end Root

/-! ## 3. IN-C's doom on block `0`'s prover -/

section Pv

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

local notation "CinJp" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- `pb-run-*`'s two absorbs fit `L ≥ 2^20`. -/
theorem jcsp_stage_fit (hL20 : 2 ^ 20 ≤ L) (k : ℕ) (d : Dig) : ∀ op ∈ jStageOps k d, op.len ≤ L := by
  intro op hop
  simp only [jStageOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl
  · exact jop_fit hL20 (by simp [ZK60.ProtocolClassify.labRunStage]) (jle64_len _)
  · exact jop_fit hL20 (by simp [ZK60.ProtocolClassify.labRunBlock]) (jdig_len d)

/-- **`CloseIn` at the common log holds at every extension** (the extractor at the input root is the common log's). -/
theorem jcsp_close_ext (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (tag : MTag) (h64 : 64 ≤ L) (h143 : 143 ≤ L) {InSeg : Type}
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hdr : List Op) (hhdr : hdr = clsHdrOf hw s) (stmtD0 : Dig → Dig)
    (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) (Rx : List (QB L × Dig))
    (hcl : let C := shdP_cin Hdr tag
           let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
             (jcLg4 domain key hdr stmtD0 st0 pos0 decIn0 Adv G) s
           CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops)) :
    let C := shdP_cin Hdr tag
    let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
      (jcLg4 domain key hdr stmtD0 st0 pos0 decIn0 Adv G ++ Rx) s
    CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops) := by
  subst hhdr
  intro C ops
  have e : ops = epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
      (jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G) s :=
    jcsp_epxOps key domain hs hL tag h64 h143 hw s stmtD0 st0 pos0 decIn0 Adv G Rx 11 6 (2 ^ 11)
  rw [e]
  exact hcl

/-- **A REFUSED `jcsInRel` AT THE FOUR-CUT CHAIN IS REFUSED ON EVERY EXTENSION OF THE COMMON LOG**: on every trace, if
the stage relation fails for J's matrix `jcX4` and the token words decoded at `jcLg4 G`, it fails for `jcXr` and the
token words read at any log family `Lp` with `Lp G = jcLg4 G ++ Rx`. -/
theorem jcsp_rel_ext {InSeg OutSeg : Type} (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (tag : MTag) (h64 : 64 ≤ L)
    (h99 : 99 ≤ L) (h143 : 143 ≤ L)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (Rt : JRt key domain L E R I) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0) (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig)
    (T : JTrace E R I JT J tags cfg first l (jcSegs Adv) G) (Lp : (QB L → Dig) → List (QB L × Dig))
    (Rx : List (QB L × Dig)) (hLp : Lp G = jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G ++ Rx)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (π : K → GF) (pix : shieldS0.Pos → ℕ)
    (hnot : ¬ jcsInRel Rp π pix
      (fun G t => ((CinJp tag).decodeIn
        (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
          (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) j.val) 768).1
        ((CinJp tag).place (shdP_epPos t).1) (shdP_epPos t).2)
      (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) :
    ¬ jcsInRel Rp π pix
      (fun G t => ((CinJp tag).decodeIn
        (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot (Lp G) j.val) 768).1
        ((CinJp tag).place (shdP_epPos t).1) (shdP_epPos t).2)
      (jcXr xJ (absOfC (chainEncB key domain hs L hL)) Lp E R (jcSegs Adv)) G := by
  have e1 : epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot (Lp G)
      = epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
        (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) := by
    rw [hLp, hhdr]
    exact jcsp_epxAt key domain hs hL tag h64 h143 hw s stmtD0 st0 pos0 decIn0 Adv G Rx 11 6
  have e2 := jcsp_jcXr xJ hs hL h99 Rt stmtD0 st0 pos0 hst hpos decIn0 hdi Adv G T Lp Rx hLp
  intro h
  apply hnot
  unfold jcsInRel at h ⊢
  rw [← e2]
  simpa only [e1] using h

/-- **IN-C'S DOOM ON BLOCK `0`'S PROVER, FROM THE FOUR-CUT RELATION** (S4b step 3, IN-C). On every trace of J's run
(segments `jcSegs Adv`), if the stage relation fails at the four-cut chain (J's matrix `jcX4`, the input token words
decoded at the common log `jcLg4 G`) and the input commitment's openings on `jcLg4 G` are close (`CloseIn`, ruling (c)),
then block `0`'s prover `jcProver Adv (jcRep … 0)` shows IN-C's reading on its own transcript and IN-C is doomed over
its
own log: `RunEp.jcsr_inc_doom_run_cl` at `Lg :=` the prover's log (`jcsp_log`: it extends `jcLg4 G`; the relation and
`CloseIn` transfer, `jcsp_rel_ext`, `jcsp_close_ext`) and `rest := jStageOps 0 …` (`jcRep_run`: the prover's operations
are the run's up to block `0`, then block `0`'s `pb-run-*` absorbs). -/
theorem jcsp_inc_doom_pv (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH : ℕ) (hrA : rA = 41)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = Rp.inp.ns) (hVV : Rp.inp.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin Rp.inp.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = Rp.inp.V) (hV : Rp.inp.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos Rp.inp t = 1))
    (hbosP : Vi.pub.bos = Rp.inp.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = Rp.inp.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = Rp.inp.kap t)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hostOf : ℕ → List (ℕ × ℕ)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (eI : ℕ)
    -- the replay of the run (`jcRep_run`)
    (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l (jcSegs Adv) G)
    (hcan : Block.CoreCanon T.inSeg.1.core)
    -- ruling (c), at the common log
    (hcl : let C := shdP_cin Hdr tag
           let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
             (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) s
           CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
      (fun G t => ((CinJp tag).decodeIn
        (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
          (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) j.val) 768).1
        ((CinJp tag).place (shdP_epPos t).1) (shdP_epPos t).2)
      (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) :
    (∃ ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
            0)).run G).1.1)
        (Rt.bindPre T ++ jIncFrameOps Vi) T.inSeg.1.core ch rs)
      ∧ StgDoomAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostOf (Exec.Block.absOfC (chainEncB key domain hs L hL)) F
        (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
          (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
        sshDgI eI (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) G
        (jcsPvLog (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
          o0 0)) G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
            0)).run G).1.1) := by
  have h99 : 99 ≤ L := le_trans (by norm_num) hL20
  have h143 : 143 ≤ L := le_trans (by norm_num) hL20
  obtain ⟨Rx, hRx⟩ := jcsp_log (key := key) (domain := domain) Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0
    decIn0 decF blkOC o0 0 Adv G
  replace hRx : jcsPvLog (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF
      blkOC o0 0)) G = jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G ++ Rx := hRx
  have hops : ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
      0)).run G).1.1 = Rt.preOps mS T 0 ++ jStageOps 0 (Rt.bdig G 0) := by
    rw [jcProver_run]
    have h := jcRep_runH Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 G T 0
      (by decide)
    exact congrArg (fun o => o.1.1) h
  have hcl' := jcsp_close_ext key domain hs hL tag h64 h143 hw s Rt.hdr hhdr stmtD0 st0 pos0 decIn0 Adv G Rx hcl
  have hnot' := jcsp_rel_ext key domain hs hL tag h64 h99 h143 xJ Rt hw s hhdr stmtD0 st0 pos0 hst hpos decIn0 hdi Adv
    G T (jcsPvLog (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF
      blkOC o0 0))) Rx hRx Rp (Exec.Block.Join.W16.piB K) jcsPix0 hnot
  rw [hops]
  refine jcsr_inc_doom_run_cl key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0 epRoot Vo Epad hE n0 rA rH
    hrA xJ Rt hw s hhdr hin hm hP hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV
    htok hcq hbosP hTP hkP hep hpow hlw8 hostOf F eI
    (jcsPvLog (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF
      blkOC o0 0))) mS T hcan (jStageOps 0 (Rt.bdig G 0)) (jcsp_stage_fit hL20 0 _) ?_ hnot'
  rw [hRx]
  exact hcl'

/-- **IN-C'S KNOWLEDGE TERM AT THE FOUR-CUT CHAIN, UP TO THE PER-OUTCOME FACTS** (S4b step 3, IN-C). On J's run with
segments `jcSegs Adv`, the probability that the run accepts, the input commitment's openings on the common log are close
(`CloseIn`, ruling (c)), the stage relation fails at the four-cut chain (J's matrix `jcX4`, the token words decoded at
`jcLg4`), and block `0`'s prover `A0 := jcProver Adv (jcRep … 0)` meets IN-C's per-outcome facts over its own log
(`StgDefAtV` at IN-C's define polynomial `sshΦIC … (jCsIOI … endpointClaim)`, `StgLkAtV` at `jcsi_ΛI`), is at most
IN-C's define-draw bound plus IN-C's LogUp bound (`RunFSJ`) at `A0`'s query budget
`q = qa + (1 + (|hdr| + (2 + inLen)))` and operation count `ℓ = |hdr| + (2 + inLen) + 2`:
`(q·emax + sqND …)/|K|·(1 + p/2^128)² + (q·2^19 + 15·2^19)/|K|·(1 + p/2^128)²`
`+ 2·(collBound (q+ℓ+1) + collBound (q+ℓ+2))`.
The doom is `jcsp_inc_doom_pv` at the slot polynomial `jcsfF0` (no slot term, `RunDoom`). Named premises beyond the
instance facts: `hcanT` (IN-C's decoded core is canonical; `RunRd.jcsr_canon_in` at J's decoder), `hn0`. -/
theorem jcsp_inc_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH : ℕ) (hrA : rA = 41)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hPin : ∀ cx, StgSame P0 (Vi.bp cx))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = Rp.inp.ns) (hVV : Rp.inp.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin Rp.inp.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = Rp.inp.V) (hV : Rp.inp.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos Rp.inp t = 1))
    (hbosP : Vi.pub.bos = Rp.inp.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = Rp.inp.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = Rp.inp.kap t)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hn0 : n0 ≤ Rt.hdr.length + 4 + 20) (emax : ℕ) (he : ∀ k ∈ stgDrawing P0, sshDgI k ≤ emax)
    -- the replay of the run (`jcRep_run`, `jcRep_bounded`)
    (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), Block.CoreCanon T.inSeg.1.core) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J)
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
        (jcSegs Adv) G
      ∧ (let C := shdP_cin Hdr tag
         let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
           (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) s
         CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
      ∧ ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
        (fun G t => ((CinJp tag).decodeIn
          (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
            (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) j.val) 768).1
          ((CinJp tag).place (shdP_epPos t).1) (shdP_epPos t).2)
        (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
      ∧ StgDefAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
          (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL))
          (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
            (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) G
          ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
            o0 0)).runLog G).2
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
              o0 0)).run G).1.1)
      ∧ StgLkAtV U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
          (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL))
          (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) G
          ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
            o0 0)).runLog G).2
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
              o0 0)).run G).1.1))
      ≤ ((((qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range 0, qb j)))) * emax
            + sqND (stgDefsV P0 15 (Rt.hdr.length + 4) (Block.absOfC (chainEncB key domain hs L hL))
              (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
                (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) sshDgI) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range 0, qb j)))
            + (Rt.hdr.length + (2 + Rt.inLen) + 2) + 1) Dig
        + collBound (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range 0, qb j)))
            + (Rt.hdr.length + (2 + Rt.inLen) + 2) + 1 + 1) Dig)
      + ((((qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range 0, qb j)))) * shdP_eI
            + 15 * shdP_eI : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range 0, qb j)))
            + (Rt.hdr.length + (2 + Rt.inLen) + 2) + 1) Dig
        + collBound (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range 0, qb j)))
            + (Rt.hdr.length + (2 + Rt.inLen) + 2) + 1 + 1) Dig) := by
  have hA := jcProver_bounded hAdv (fun s => jcRep_bounded domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0
    decIn0 decF blkOC o0 qb hblkB 0 s)
  have hIOl : VwLoc (Rt.hdr.length + 4 + 20) (jCsIOI U jcsEv xJ Rt.rootPos
      (endpointClaim tag L h64 key domain hs hL U)) :=
    vwLoc_jCsIOI U jcsEv xJ Rt.rootPos _ (by show Rt.hdr.length + 1 < _; omega) _
      (endpointClaim_loc tag L h64 key domain hs hL U (by omega))
  have hIO0 : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub)
      (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)) :=
    jcsi_ioDeg U hbij hU xJ Rt.rootPos Vi.pub.epLogN _ 6 8 256 _ (endpointClaim_spec tag L h64 key domain hs hL U)
      (IncPrivIO0 Vi.pub) (fun p hp _ => le_trans (min_le_left _ _) (le_of_eq (hp.2.trans hlw8)))
  have hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub)
      (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)) :=
    jcsi_ioDeg U hbij hU xJ Rt.rootPos Vi.geo.bLogN _ 6 8 256 _ (endpointClaim_spec tag L h64 key domain hs hL U)
      (IncPrivIO1 Vi.pub) (fun p hp hcm => absurd (hp.1.symm.trans hcm) (by decide))
  have h1 := jcsf_inc_defs_bound U hU hK2 hbij key domain hs hL hL64 tag h64 P0 Vi n0 (Rt.hdr.length + 4) ogStage.lc
    ogStage.h ogStage.Q ogStage.e rA rH _ hIOl hn0 hPin hlt hIO0 hIO1 emax he hgt hgeom
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (fun o : JOut => o.1.1) (Rt.hdr.length + (2 + Rt.inLen) + 2) _
    (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
      o0 0)) hA
  have h2 := jcsf_inc_lk_bound U hU hK2 key domain hs hL hL64 tag h64 Rp.inp Vi.pub Epad xJ Rt.rootPos
    (Rt.hdr.length + 4) (by show Rt.hdr.length + 1 < _; omega) hV (fun ch => Vi.bp (incCtx Vi.pub ch))
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (fun o : JOut => o.1.1) (Rt.hdr.length + (2 + Rt.inLen) + 2) _
    (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
      o0 0)) hA
  refine le_trans (MeasureTheory.measure_mono ?_) ((MeasureTheory.measure_union_le _ _).trans (add_le_add h1 h2))
  intro G hG
  rw [Set.mem_ofPred_eq] at hG
  obtain ⟨hacc, hcl, hnot, hDV, hLV⟩ := hG
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  have hops : ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
      o0 0)).run G).1.1
      = Rt.preOps mS T 0 ++ jStageOps 0 (Rt.bdig G 0) := by
    rw [jcProver_run]
    exact congrArg (fun o => o.1.1) (jcRep_runH Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC
      hblk o0 G T 0 (by decide))
  obtain ⟨hfit, hlen⟩ := jcsp_fit0 hL20 Rt mS T
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcsp_inc_doom_pv key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0
    epRoot Vo Epad hE n0 rA rH hrA xJ Rt hw s hhdr hin hm (fun ch => hPin _) hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB
    hbIn hGb
    hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 (fun _ => []) (jcsfF0 U P0 (fun _ => []))
    shdP_eI mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv T (hcanT G T) hcl hnot
  have hfit' : ∀ op ∈ ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF
      blkOC o0 0)).run G).1.1, op.len ≤ L := by
    rw [hops]; exact hfit
  have hlen' : ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
      o0 0)).run G).1.1.length
      ≤ Rt.hdr.length + (2 + Rt.inLen) + 2 := by
    rw [hops, hlen]
  rcases jcsf_doom2 U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (fun _ => []) _ _ sshDgI shdP_eI _ G _ _ hdoom _ _ ch rs hrd with hd | hd
  · left
    exact ⟨hfit', hlen', _, _, ch, rs, hrd, hd, hDV⟩
  · right
    exact ⟨hfit', hlen', _, _, ch, rs, hrd, hd, hLV⟩

end Pv

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsiFixI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_term_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsf_doom_fix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (ncrOne)

/-- The header's `expected-IO` message read back by `abRdIn` is the input root (at concrete digests). -/
theorem jcsp_inRoot_read : abRdIn (abExpMsg zeroDig ncrOne) = some ncrOne := abRdIn_expMsg _ _

/-- **A cut at a root the prefix absorbs ignores every extension** (`jcsp_cut_in`'s and `jcsp_cut_root`'s step at a
concrete log): queries `0`, `1` (query `1` reads as the root `1`), then any `Rx`: the cut is the first entry. -/
theorem jcsp_cut_fix (Rx : List (ℕ × ℕ)) :
    cutAt (fun n : ℕ => (some n : Option ℕ)) 1 ([(0, 0), (1, 0)] ++ Rx) = [(0, 0)] := by
  rw [cutAt_append _ _ _ _ ⟨(1, 0), by simp, rfl⟩]
  rfl

/-- The component's non-vacuity (gate convention): the cut fixture (premise) at the empty extension; the input-root
read; the doom `jcsp_inc_doom_pv` concludes is inhabited at a concrete IN-C instance (S3b's fixture, `RunDoom`'s
`jcsf_doom_fix`, its LogUp disjunct), and the LogUp bound's leading term at IN-C's parameters evaluates below `1`
(`jcsf_term_lt_one`), so `jcsp_inc_bound`'s bad event is not refuted by its doom conjunct and its bound is not
trivially `≥ 1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ)
  premises Rx := cutAt (fun n : ℕ => (some n : Option ℕ)) 1 ([(0, 0), (1, 0)] ++ Rx) = [(0, 0)]
  honestAccepts _ := abRdIn (abExpMsg zeroDig ncrOne) = some ncrOne
    ∧ StgDoomAtV (0 : GF) none [] ZK60.J.Blk.oneSlotP (fun _ => ZK60.J.Blk.oneSlotP) 15 0
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (fun _ => []) (fun _ => none)
      (jcsfF0 (0 : GF) ZK60.J.Blk.oneSlotP (fun _ => [])) (fun _ _ _ _ => 0) (fun _ => 0) (2 ^ 19)
      (jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0)
      (fun _ : QB 64 => zeroDig) ([] : List (QB 64 × Dig)) []
    ∧ ∀ (K : Type) [Field K] [Fintype K] [Algebra GF K], Module.finrank GF K = 2 →
      (((2 ^ 64 * 2 ^ 19 + 15 * 2 ^ 19 : ℕ) : ℕ) : ℝ≥0∞) / Fintype.card K < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], jcsp_cut_fix [], jcsp_inRoot_read, jcsf_doom_fix _ _ _ _ _ _ _ _ _,
    fun K _ _ _ hK2 => jcsf_term_lt_one (K := K) hK2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv
