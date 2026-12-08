/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C, condition 1 of the coordinator's ruling on
FINDING 28 at S, items (a) and (b): **on every accepted run of S, the operations of OUT-C's stage prover through the 26
blocks have a FIXED count and squeeze count, fit, and every block is within its caps.**

On a trace `T` of S's families (`TrS`: `SBTrace.JTraceG` at S's entry, run record, stage steps and joint tower at the
statement `s`, the block parameters `jpS cfg sJ`, the later chain `laterChainR lrV2`, the first rung `fHS cfg sJ`):

* `sqBlks`, **`blockRun_sqG`** (an accepted block stage's operations have `HdrSq.jcBlkSq` squeezes: the frame's,
  `M`'s and the tower's on the program's claim counts), **`jpre_sqG`** (the run's operations before block `k` have
  `sqN hdr + inSq + sqBlks … k` squeezes; the twin of `SBTrace.jpre_lengthG`);
* at S: `hlS` (`8 + 2 + |IN-C| + jBlksLen nBS 26`) and `hqS` (`IN-C's squeezes + sqBlks … 26`), the profile header
  counts of OUT-C's twin; `W0S T` (the run's operations through the 26 blocks); **`w0S_len`**, **`w0S_sq`**,
  `w0S_fit`, **`w0S_pad`** (`OutTwS.Pad (hlS) (hqS) Lq (W0S T)`, exactly: no padding is added);
* **`loopS_trace`**: S's OUT-C stage prover's block loop (`RepOC.jcLoopOC` with `decFrameOCA lrV2OC`, `posOC` and
  `OutTwS.blkS`) runs through the trace's transcripts and appends the trace's block operations;
* **`capAtS`**: `OutAgS.CapAt` at every block of that loop (the frame's operations and the tower's within `nBS`, at the
  realized source value), from S's cap `SBPar.sRS_hnB` and the source part's replay `SBRep.jcSrcRepsG`;
* `blkS_eq`: `OutTwS.blkS` is `BlkRep.jcBlkOC` at S's source part `jcSrcOCs` and terminal part `GBlkS.termS`.

Named premises: `hhf` (S's header words fit `Lq`: a public fact of the pinned header, `FarDepSJ.hhf_of_pinS`), `hL20`.
None carries a conclusion. No probability bound; the constant is untouched (`FixNXS.fixNX_le`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the block squeeze sum at `26` blocks of `1091` squeezes is `28366`;
failure control: it is not `28365`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutAgS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepTwIT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InCnt
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Exec.Link (sqN sqN_append fullOps_sq full_shape)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh jBlockTowerG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (JTraceG jBlkOpsG preOpsG preOpsG_succ jcBlkOps_splitG
  blockRun_slotsG blockRun_scG jpre_lengthG jpre_fitG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcBlkSq jcSq_pre jcSq_tower jcSq_stage)

/-- The squeezes of blocks `0, …, k − 1` at per-block counts `c`. -/
def sqBlks (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sqBlks c k + c k

/-! ## 1. An accepted block stage's squeezes -/

section Blk

variable (H : HIn → Dig) {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **An accepted block stage's operations have `jcBlkSq` squeezes** (twin of `SBTrace.blockRun_ops_lengthG`). -/
theorem blockRun_sqG (J : ℕ → JParams SrcC FP) (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTowerG H lc tags cfg first) segs binding k tr c tr' c')
    (hsl : Bk.fr.1.slots.length = (J k).P.geom.slots.length)
    (hrd : ∀ i sp, Bk.fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1) :
    sqN (jBlkOpsG H J lc tags cfg first mS Bk) = jcBlkSq J mS cntA cntH k := by
  obtain ⟨-, rs, accW, hW, ha, hh⟩ := blockRun_slotsG H J _ R segs binding k tr c tr' c' Bk
  obtain ⟨hva, hvh⟩ := blockRun_scG H J _ R segs binding k tr c tr' c' Bk
  have hca := slotsLoop_claims H (J k).P _ _ _ .a (cntA k) (hdefA k) Bk.fr.1.slots [] 0 {} Bk.tH rs accW Bk.tS hW
  have hch := slotsLoop_claims H (J k).P _ _ _ .h (cntH k) (hdefH k) Bk.fr.1.slots [] 0 {} Bk.tH rs accW Bk.tS hW
  simp only [Claims4.get] at hca hch
  have hsh := full_shape (J k).P 0 Bk.fr.1.slots (J k).P.geom.slots hsl (fun i sp s hsp hs => by
    rw [hrd i sp hsp]
    unfold slotShape
    rw [List.getD_eq_getElem?_getD, hs]
    rfl)
  rw [jcBlkOps_splitG H J lc tags cfg first mS Bk, sqN_append, jcSq_pre, jcSq_tower, hva, hvh, List.length_map,
    List.length_append, List.length_map, List.length_singleton, ha, hh, hca, hch, hsh.2, hsl, jcBlkSq]
  simp

end Blk

/-! ## 2. The run's squeezes before block `k` -/

section Sched

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ} {segs : (QB L → Dig) → List Bytes}

/-- **THE RUN'S SQUEEZES BEFORE BLOCK `k`** on a trace of the generic tower (twin of `SBTrace.jpre_lengthG`): the
header's, IN-C's `inSq`, and each earlier block's `jcBlkSq` (the `pb-run-*` and `bind_root` absorbs add none). -/
theorem jpre_sqG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) (inSq : ℕ)
    (hin : sqN (Rt.inOps T.inSeg) = inSq) :
    ∀ k, k ≤ ZK60.J.blocks →
      sqN (preOpsG Rt mS T k) = sqN Rt.hdr + inSq + sqBlks (jcBlkSq J mS cntA cntH) k
  | 0, _ => by
    have hb0 : sqN (jBindOps (Rt.stmtD G ((R G).state T.tr0)) T.root) = 0 := rfl
    simp only [preOpsG, List.range_zero, List.flatMap_nil, List.append_nil, sqN_append, hin, hb0, sqBlks]
    omega
  | k + 1, hk => by
    have hk' : k < ZK60.J.blocks := hk
    have ih := jpre_sqG Rt mS cntA cntH hdefA hdefH hdecS T inSq hin k (Nat.le_of_lt hk')
    obtain ⟨hsl, hrd⟩ := hdecS G k _ _ _ _ _ (T.blk k hk').hdec
    have hb := blockRun_sqG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS cntA cntH hdefA hdefH (R G)
      (segs G) _ k _ _ _ _ (T.blk k hk') hsl hrd
    rw [preOpsG_succ Rt mS T k hk', sqN_append, ih, sqN_append, jcSq_stage, hb, sqBlks]
    omega

end Sched

/-! ## 3. At S: the counts, the fit, the loop and the caps on S's traces -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA decFrameOCA_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS rtSJ fHS blkRepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar (jpS_hdefA jpS_hdefH sRS_hdecS sRS_hnB sRS_hfitB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sIS sJTS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS iRL_pos iRL_state)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRep (jcBlksOpsG jcLoop_tracePG jcSrcRepsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC jcLoopOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (Pad blkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutAgS (CapAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GBlkS (termS scAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (prj_jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (okS okS_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (stagePub_inC)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

/-- **OUT-C's profile header count at S**: the header's `8`, `bind_root`'s `2`, IN-C's part, the 26 blocks'. -/
noncomputable def hlS (sJ : ClsStmt Hdr) : ℕ := 8 + 2 + (jIncPart (pDS cfg)).len + jBlksLen (nBS cfg sJ) 26

/-- **OUT-C's profile header squeeze count at S**: IN-C's part's, then the 26 blocks' (the header and the absorbs add
none). -/
noncomputable def hqS (sJ : ClsStmt Hdr) : ℕ :=
  (jIncPart (pDS cfg)).sq + sqBlks (jcBlkSq (jpS cfg sJ) (fun _ => 23) jCntA jCntH) 26

/-- **A trace of S's run** at the statement `s` with the block parameters of `sJ` (the families `SBHBr.replaysS`
reads). -/
abbrev TrS (sJ s : ClsStmt Hdr) (l : ℕ) (segs : (QB Lq → Dig) → List (List UInt8)) (G : QB Lq → Dig) :=
  JTraceG (sES (Vi := viDS cfg) (prt := pDS cfg) cfg s) (sRS cfg (icsDS hL20 cfg) s)
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg s) (fun G => sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg s G)
    (jpS cfg sJ) (laterChainR lrV2) (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (fHS cfg sJ) l segs G

/-- **The run's operations through the 26 blocks** on a trace of S. -/
noncomputable def W0S {sJ s : ClsStmt Hdr} {l : ℕ} {segs : (QB Lq → Dig) → List (List UInt8)} {G : QB Lq → Dig}
    (T : TrS Lq hL20 cfg sJ s l segs G) : List Op :=
  preOpsG (rtSJ Lq hL20 cfg hhf s) (fun _ => 23) T 26

variable {sJ s : ClsStmt Hdr} {l : ℕ} {segs : (QB Lq → Dig) → List (List UInt8)} {G : QB Lq → Dig}

/-- **THE COUNT**: `hlS` operations. -/
theorem w0S_len (T : TrS Lq hL20 cfg sJ s l segs G) : (W0S Lq hL20 cfg hhf T).length = hlS cfg sJ := by
  unfold W0S
  rw [jpre_lengthG (rtSJ Lq hL20 cfg hhf s) (fun _ => 23) jCntA jCntH (jpS_hdefA cfg sJ) (jpS_hdefH cfg sJ)
    (fun G' k raw b p fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) sJ s G' k raw b p fr fin h) T 26 le_rfl,
    show (rtSJ Lq hL20 cfg hhf s).hdr.length = 8 from jHdr_length cfg.hw s]
  rfl

/-- IN-C's part is of its shape on S's traces (`RepTwI.okS_of_acc` at the trace's IN-C step). -/
theorem okS_trace (T : TrS Lq hL20 cfg sJ s l segs G) :
    RtPartOk Lq (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 T.inSeg.1) :=
  okS_of_acc Lq cfg s hL20 (liftH G) T.inSeg _ _ _ _ (stagePub_inC (V := cfg.pubAt s) T.hinC)

/-- **THE SQUEEZE COUNT**: `hqS` squeezes. -/
theorem w0S_sq (T : TrS Lq hL20 cfg sJ s l segs G) : sqN (W0S Lq hL20 cfg hhf T) = hqS cfg sJ := by
  have hok := okS_trace Lq hL20 cfg T
  have hin : sqN ((rtSJ Lq hL20 cfg hhf s).inOps T.inSeg) = (jIncPart (pDS cfg)).sq := by
    show sqN (Link.stpsOps (rtPartStps (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 T.inSeg.1))) = _
    rw [InCnt.jcPartSq, hok.2.1]
    rfl
  unfold W0S
  rw [jpre_sqG (rtSJ Lq hL20 cfg hhf s) (fun _ => 23) jCntA jCntH (jpS_hdefA cfg sJ) (jpS_hdefH cfg sJ)
    (fun G' k raw b p fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) sJ s G' k raw b p fr fin h) T _ hin 26 le_rfl,
    show sqN (rtSJ Lq hL20 cfg hhf s).hdr = 0 from clsHdrOps_sqN _ _ _, Nat.zero_add]
  rfl

/-- Every operation fits `Lq`. -/
theorem w0S_fit (T : TrS Lq hL20 cfg sJ s l segs G) : ∀ op ∈ W0S Lq hL20 cfg hhf T, op.len ≤ Lq := fun op hop =>
  jpre_fitG (rtSJ Lq hL20 cfg hhf s) (fun _ => 23) (le_trans (by norm_num) hL20) T
    (fun j hj => sRS_hfitB cfg (icsDS hL20 cfg) hL20 sJ s G _ _ _ _ (fun _ => 23) (T.blk j hj)) 26 op
    (List.mem_append_left _ hop)

/-- **THE RUN'S OPERATIONS THROUGH THE 26 BLOCKS ARE PADDABLE TO `(hlS, hqS)`, EXACTLY.** -/
theorem w0S_pad (T : TrS Lq hL20 cfg sJ s l segs G) : Pad (hlS cfg sJ) (hqS cfg sJ) Lq (W0S Lq hL20 cfg hhf T) := by
  refine ⟨?_, le_of_eq (w0S_sq Lq hL20 cfg hhf T), w0S_fit Lq hL20 cfg hhf T⟩
  rw [w0S_len Lq hL20 cfg hhf T, w0S_sq Lq hL20 cfg hhf T, Nat.sub_self, Nat.add_zero]

/-- **S'S OUT-C BLOCK LOOP ON A TRACE**: through the trace's transcripts, appending the trace's block operations. -/
theorem loopS_trace (d0 : BlockSrc × List Fp2 × List Fp2) (T : TrS Lq hL20 cfg sJ s l segs G) (ops0 : List Op)
    (n : ℕ) (hn : n ≤ ZK60.J.blocks) :
    (jcLoopOC (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC (Tr.state T.tr0) (blkS Lq cfg sJ s d0) (segs G)
      ((T.st 0).1, ops0) n).run G = ((T.st n).1, ops0 ++ jcBlksOpsG (rtSJ Lq hL20 cfg hhf s) (fun _ => 23) T n) := by
  rw [jcLoopOC_run]
  exact jcLoop_tracePG (rtSJ Lq hL20 cfg hhf s) (fun _ => 23) (cfg.pubAt s).blockDigest rfl
    (fun t => (posOC t).run G) Tr.state (iRL_state (cfg.pubAt s) (icsDS hL20 cfg s) G)
    (funext fun t => iRL_pos (cfg.pubAt s) (icsDS hL20 cfg s) G t) _
    (funext fun j => funext fun r => funext fun b => funext fun q =>
      (decFrameOCA_run lrV2OC G (cfg.pubAt s) j r b q).symm)
    _ (blkRepS Lq hL20 cfg sJ d0 s) T ops0 n hn

/-- **`blkS` is `jcBlkOC`** at S's source part `jcSrcOCs` and terminal part `termS`. -/
theorem blkS_eq (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) :
    blkS Lq cfg sJ s d0 = jcBlkOC (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
      (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s) :=
  funext fun j => funext fun fr => funext fun t =>
    prj_jcBlkOCT (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ) _ _ (termS Lq cfg sJ s)
      (fun _ _ _ _ => rfl) j fr t

/-- **THE CAPS AT EVERY BLOCK OF S'S LOOP ON A TRACE** (`OutAgS.CapAt` at the trace's transcripts, any operations). -/
theorem capAtS (d0 : BlockSrc × List Fp2 × List Fp2) (T : TrS Lq hL20 cfg sJ s l segs G) (ops : List Op) (j : ℕ)
    (hj : j < ZK60.J.blocks) :
    CapAt G (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ) (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0)
      (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC (Tr.state T.tr0) (segs G) j ((T.st j).1, ops) := by
  intro raw d hraw hd
  have hr : raw = (T.blk j hj).raw := Option.some.inj (hraw.symm.trans (T.blk j hj).hraw)
  subst hr
  have h2 : (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s) j (T.blk j hj).raw (Tr.state T.tr0)
      ((posOC (T.st j).1).run G)).run G = some ((T.blk j hj).fr, (T.blk j hj).fin) := by
    rw [decFrameOCA_run, ← iRL_pos (cfg.pubAt s) (icsDS hL20 cfg s) G]
    exact (T.blk j hj).hdec
  have hdd : d = ((T.blk j hj).fr, (T.blk j hj).fin) := Option.some.inj (hd.symm.trans h2)
  subst hdd
  have hlen := sRS_hnB cfg (icsDS hL20 cfg) sJ s (laterChainR lrV2) _ _ (fHS cfg sJ) G (segs G) _ j hj _ _ _ _
    (T.blk j hj)
  rw [jcBlkOps_splitG, List.length_append, jTowerOps_length] at hlen
  have hab : runOps (liftH G) (T.st j).1 (jStageOps j ((cfg.pubAt s).blockDigest j))
      = (sRS cfg (icsDS hL20 cfg) s G).absorbStage j (T.st j).1 :=
    (jStageAbsC_ops (liftH G) (cfg.pubAt s).blockDigest j (T.st j).1).symm
  have hsc : scAt G (cfg.pubAt s).blockDigest (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) j (T.blk j hj).fr (T.st j).1
      = (T.blk j hj).sc := by
    unfold scAt
    rw [jcOpsN_run G 2 _ _ (by simp [jStageOps]), hab]
    exact jcSrcRepsG (sRS cfg (icsDS hL20 cfg) s) (jpS cfg sJ) (laterChainR lrV2) _ _ (fHS cfg sJ) (fun _ => 23)
      (nBS cfg sJ) (sRS_hnB cfg (icsDS hL20 cfg) sJ s _ _ _ _) d0 G (segs G) _ j hj _ _ _ _ (T.blk j hj)
  refine ⟨?_, ?_⟩
  · show (jcPreOps (jpS cfg sJ) (fun _ => 23) j (T.blk j hj).fr).length ≤ jBlkLen (jpS cfg sJ) (fun _ => 23) jCntA jCntH j
    omega
  · rw [hsc]
    show 6 + ((T.blk j hj).sc.2.1.length + (T.blk j hj).sc.2.2.length) ≤ jBlkLen (jpS cfg sJ) (fun _ => 23) jCntA jCntH j
    omega

end AtS

/-! ## Non-vacuity -/

section NonVac

theorem fx_sq26 : sqBlks (fun _ => 1091) 26 = 28366 := by decide

theorem fx_sq26_ne : sqBlks (fun _ => 1091) 26 ≠ 28365 := by decide

/-- The component's non-vacuity (gate convention): `26` blocks of `1091` squeezes sum to `28366` (`sqBlks`, the block
part of `hqS`); failure control: not `28365`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ → ℕ
  premises c := c = fun _ => 1091
  honestAccepts c := sqBlks c 26 = 28366 ∧ sqBlks c 26 ≠ 28365

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 1091, rfl, fx_sq26, fx_sq26_ne⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS
