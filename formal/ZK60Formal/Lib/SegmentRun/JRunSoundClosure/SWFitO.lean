/-
Profile J v2 (D109), the S bundle's window system, OUT-C's stage cover: **`hcOutSd_SE`'s window inputs `hfit`, `hnr`,
`hN` and `hopsO` at a GUARDED run-chain reader** (`SWOutSE.hcOutSd_SE` takes `hfit` / `hnr` / `hN` at EVERY oracle,
while the pass's operations are only known to fit and to parse on traces; the cover reads them on accepted runs only).

* **`opsGd`** (generic): the operations when they fit `L` and their parse's item count is at most `N` (`FitO`), else
  `[]`. **`opsGd_fit`**, **`opsGd_cnt`** (every operation list), **`opsGd_of`** (on `FitO`, the operations themselves),
  **`opsGd_pfx`** (always a prefix: the run-root windows' heads stay below the run chain, J7's `RDHr.hpfx_SE`),
  **`nr_all`** (at the rekey predicate `fun _ => false` no item is rekey-shaped), **`cntO_le`** (an operation list that
  parses well-stepped has at most as many items as operations: `RDHr.liftF_pfx_items`, `items_len_eq`).
* At S, **`opsGS`** `:= opsGd … (ropsS ·)` at `Wf := wRunJ cIn (replicate gO 1 ++ tl)`. **`fitO_trace`**: on every trace
  the run chain's operations at `ApSE` fit `Lq` (`OutCntS.w0S_fit`, `OutShS.hOutS`) and their item count is at most
  `hlS cfg sJ0 + (jIncPart (pOS cfg)).len` (the split of `SWOpsOS.hopsO_SdSE`, `CBOut.out_parse_eq`, `cntO_le`,
  `OutCntS.w0S_len`, `rtPartStps_length`).
* **`hfit_GS`**, **`hnr_GS`**, **`hN_GS`** (every oracle, no premise), **`hopsO_GS`** (`hcOutSd_SE`'s `hopsO` at
  `ops := opsGS`, `f := id`, decoder `decOutS`; inputs those of `SWOpsOS.hopsO_SdSE` plus the public
  `cIn + 28366 + gO < 2^64`, `hlS cfg sJ0 + (jIncPart (pOS cfg)).len ≤ N`, `off cfg.key = 0`).

Named premises: public counts only. None carries a conclusion. No probability bound; the constant does not move (the
guard only empties the windows' heads off the traces).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the unit rule and `L = 64` the guarded reader keeps the one-squeeze list
at `N = 1` (it fits, and `cntO_le` bounds its items by one); failure control: it empties a list whose absorb exceeds `64`
bytes.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOpsOS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDHr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWFitO


open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (stpsOps sqN sqN_append)
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS vOCS nBS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (preOpsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (blkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS pOS hOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (TrS W0S hlS hqS loopS_trace w0S_len w0S_sq okS_trace sqBlks
  fx_sq26)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (hlS_const)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcBlkSq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (BSh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (BShJ BsJ flatMap_sq_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut (zhOut zhOut_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (ApSS RtSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS ApSE apSE_run ropsS_outE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSdS (TrOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (liftF stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (parseR parseR_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (wRunJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut (out_parse_eq)
open ZK60.B6b.TowerExec (rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDHr (liftF_pfx_items items_len_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsOS (hopsO_SdSE ropsSE_trace)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (w0S_fit)
open ZK60.Lib.SegmentRun.JHonest

/-! ## 1. The guarded reader (generic) -/

section Gen

variable (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (kS : Option Dig) (hk : Ks kS)

/-- **The run chain's item count** of an operation list: the items of its lifted step heads under `parseR`. -/
noncomputable def cntO (ops : List Op) : ℕ :=
  ((liftF (fun _ => false) Ks L kS hk (Link.stpHeads 0 (parseR (fun c => Wf (c + 0)) ops))).flatMap
    (stepsF (fun _ => false) Ks L off Wf hW hW64).items).length

/-- **The guard**: every operation fits `L` and the item count is at most `N`. -/
def FitO (N : ℕ) (ops : List Op) : Prop :=
  (∀ op ∈ ops, op.len ≤ L) ∧ cntO Ks L off Wf hW hW64 kS hk ops ≤ N

open Classical in
/-- **The guarded reader**: the operations under `FitO`, else `[]`. -/
noncomputable def opsGd (N : ℕ) (ops : List Op) : List Op :=
  if FitO Ks L off Wf hW hW64 kS hk N ops then ops else []

theorem parseR_nil : parseR (fun c => Wf (c + 0)) [] = [] :=
  parseR_eq _ [] [] rfl trivial

theorem cntO_nil : cntO Ks L off Wf hW hW64 kS hk [] = 0 := by
  unfold cntO
  rw [parseR_nil]
  rfl

theorem opsGd_fit (N : ℕ) (ops : List Op) : ∀ op ∈ opsGd Ks L off Wf hW hW64 kS hk N ops, op.len ≤ L := by
  classical
  unfold opsGd
  split_ifs with h
  · exact h.1
  · intro op hop
    exact absurd hop List.not_mem_nil

theorem opsGd_cnt (N : ℕ) (ops : List Op) :
    cntO Ks L off Wf hW hW64 kS hk (opsGd Ks L off Wf hW hW64 kS hk N ops) ≤ N := by
  classical
  unfold opsGd
  split_ifs with h
  · exact h.2
  · rw [cntO_nil]
    exact Nat.zero_le _

theorem opsGd_of (N : ℕ) (ops : List Op) (h : FitO Ks L off Wf hW hW64 kS hk N ops) :
    opsGd Ks L off Wf hW hW64 kS hk N ops = ops := by
  classical
  unfold opsGd
  exact if_pos h

/-- **The guarded reader is a prefix of the operations** (the windows' heads stay below the run chain). -/
theorem opsGd_pfx (N : ℕ) (ops : List Op) : opsGd Ks L off Wf hW hW64 kS hk N ops <+: ops := by
  classical
  unfold opsGd
  split_ifs
  · exact List.prefix_refl _
  · exact List.nil_prefix

/-- **At the rekey predicate `fun _ => false` no item is rekey-shaped.** -/
theorem nr_all (ops : List Op) : ∀ t ∈ opItems 0 ops, ¬ rekeyShaped (fun _ => false) t := by
  intro t _ h
  cases t <;> simp [rekeyShaped] at h

/-- **A well-stepped operation list has at most as many items as operations.** -/
theorem cntO_le (hoff : off kS = 0) (ops : List Op) (Z : List Link.Stp) (hZ : Link.stpsOps Z = ops)
    (hok : Link.StpOK (fun c => Wf (c + 0)) 0 Z) : cntO Ks L off Wf hW hW64 kS hk ops ≤ ops.length := by
  unfold cntO
  rw [parseR_eq _ ops Z hZ hok]
  have hok' : Link.StpOK (fun c => Wf (c + off kS)) 0 Z := by
    rw [hoff]
    exact hok
  obtain ⟨Z1, Z2, hZ12, he⟩ := liftF_pfx_items (fun _ => false) Ks L off Wf hW hW64 kS hk 0 Z hok' _
    (List.prefix_refl _)
  rw [items_len_eq (fun _ => false) Ks L off Wf hW hW64 he, ← hZ, hZ12, Link.stpsOps_append, List.length_append]
  exact Nat.le_add_right _ _

end Gen

/-! ## 2. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
variable (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64) (cIn gO : ℕ) (tl : List ℕ)
  (hW : ∀ k, 0 < wRunJ cIn (List.replicate gO 1 ++ tl) k)
  (hW64 : ∀ k, wRunJ cIn (List.replicate gO 1 ++ tl) k ≤ 2 ^ 64) (hk : Ks cfg.key)

/-- **S's guarded OUT-C reader**: the run chain's operations `ropsS` under the guard at J's run rule. -/
noncomputable def opsGS (N : ℕ) (out : OutS) : List Op :=
  opsGd Ks Lq off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64 cfg.key hk N (ropsS out)

/-- **`hcOutSd_SE`'s `hfit` at `opsGS`** (every output). -/
theorem hfit_GS (N : ℕ) : ∀ out : OutS, ∀ op ∈ opsGS Lq R cfg Ks off cIn gO tl hW hW64 hk N out, op.len ≤ Lq :=
  fun out => opsGd_fit Ks Lq off _ hW hW64 cfg.key hk N (ropsS out)

/-- **`hcOutSd_SE`'s `hnr` at `opsGS`** (every output). -/
theorem hnr_GS (N : ℕ) : ∀ out : OutS, ∀ t ∈ opItems 0 (opsGS Lq R cfg Ks off cIn gO tl hW hW64 hk N out),
    ¬ rekeyShaped (fun _ => false) t :=
  fun out => nr_all _

/-- **`hcOutSd_SE`'s `hN` at `opsGS`** (every output). -/
theorem hN_GS (N : ℕ) : ∀ out : OutS,
    ((liftF (fun _ => false) Ks Lq cfg.key hk (Link.stpHeads 0
      (parseR (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0))
        (opsGS Lq R cfg Ks off cIn gO tl hW hW64 hk N out)))).flatMap
        (stepsF (fun _ => false) Ks Lq off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64).items).length ≤ N :=
  fun out => opsGd_cnt Ks Lq off _ hW hW64 cfg.key hk N (ropsS out)

/-- **`opsGS` is a prefix of the run chain's operations** (for J7's `RDHr.hpfx_SE` `hS`). -/
theorem opsGS_pfx (N : ℕ) (out : OutS) : opsGS Lq R cfg Ks off cIn gO tl hW hW64 hk N out <+: ropsS out :=
  opsGd_pfx Ks Lq off _ hW hW64 cfg.key hk N (ropsS out)

variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

theorem run_bind_id (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig))) (nE : ℕ) (G : QB Lq → Dig) :
    ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (id a))).run G
      = (ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).run G := by
  rw [OC.run_bind]
  rfl

include hhf in
/-- **ON EVERY TRACE THE RUN CHAIN'S OPERATIONS AT `ApSE` PASS THE GUARD** at `N ≥ hlS cfg sJ0 + |OUT-C's part|`: they
fit `Lq` and parse well-stepped at J's run rule, so their item count is at most their number. -/
theorem fitO_trace (nE : ℕ) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (hoff : off cfg.key = 0)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (N : ℕ) (hN0 : hlS cfg sJ0 + (jIncPart (pOS cfg)).len ≤ N) (G : QB Lq → Dig) (T : TrOS Lq hL20 R cfg s0 A G) :
    FitO Ks Lq off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64 cfg.key hk N
      (ropsS ((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).run G)) := by
  have hr := ropsSE_trace Lq hL20 R cfg hhf sJ0 d0 o0 s0 A nE G T
  rw [run_bind_id] at hr
  have hok : RtPartOk Lq (jIncPart (pOS cfg)) (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg) :=
    hOutS Lq hL20 cfg (sJ := sOfA Lq s0 A G) T
  refine ⟨?_, ?_⟩
  · rw [hr]
    intro op hop
    rcases List.mem_append.mp hop with h | h
    · exact w0S_fit Lq hL20 cfg hhf T op h
    · exact hok.2.2.2.2.2 op h
  · obtain ⟨P0ops, bs, rest, -, hpre, hP0, hbl, hbs, -, -, -, hops, hsq⟩ :=
      hopsO_SdSE Lq hL20 R cfg hhf sJ0 d0 o0 s0 A nE hd0 cIn gO (hlS cfg sJ0 + 2) (hlS cfg sJ0)
        (hlS cfg sJ0) (hlS cfg sJ0 + 6890) hcIn hgO rfl rfl (by omega) G T
    obtain ⟨hZ, hokZ, -⟩ := out_parse_eq cIn gO P0ops bs _ tl hP0 hbl hbs hsq h64c
    refine le_trans (cntO_le Ks Lq off _ hW hW64 cfg.key hk hoff _ _ (hZ.trans ?_) hokZ) ?_
    · rw [← run_bind_id Lq R cfg sJ0 d0 o0 s0 A (decOutS Lq cfg) nE G, hops, hpre]
      simp only [List.append_assoc]
    · rw [hr, List.length_append, w0S_len Lq hL20 cfg hhf T, hlS_const cfg (sOfA Lq s0 A G) sJ0,
        rtPartStps_length _ _ hok.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1]
      exact hN0

include hhf in
/-- **`hcOutSd_SE`'S `hopsO` AT THE GUARDED READER `opsGS`** (`f := id`, OUT-C's decoder `decOutS`): the window
constants of `SWOpsOS.hopsO_SdSE`, the public `cIn + 28366 + gO < 2^64`, `off cfg.key = 0`, and
`hlS cfg sJ0 + |OUT-C's part| ≤ N`. -/
theorem hopsO_GS (nE : ℕ) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (hoff : off cfg.key = 0)
    (hdrO sB sH sI : ℕ)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (hdrOe : hdrO = hlS cfg sJ0 + 2) (hsB : sB = hlS cfg sJ0) (hsH : sH + 6890 = hlS cfg sJ0 + (sI - sB))
    (N : ℕ) (hN0 : hlS cfg sJ0 + (jIncPart (pOS cfg)).len ≤ N)
    (G : QB Lq → Dig) (T : TrOS Lq hL20 R cfg s0 A G) :
    ∃ (P0ops : List Op) (bs : List BSh) (rest : List Op), (∀ op ∈ rest, op.len ≤ Lq)
      ∧ preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks
        = P0ops ++ bs.flatMap (BSh.ops 23)
      ∧ Link.sqN P0ops = cIn ∧ bs.length = 26 ∧ BsJ bs
      ∧ (preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks).length + 2 = hdrO
      ∧ sB = (P0ops ++ bs.flatMap (BSh.ops 23)).length ∧ sH = (zhOut P0ops bs).length + (sI - sB)
      ∧ opsGS Lq R cfg Ks off cIn gO tl hW hW64 hk N
          (OC.run G ((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).bind fun a => OC.ret (id a)))
        = preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks
          ++ rtOutcFrame (voS cfg (sOfA Lq s0 A G).verdict).stageIndex
            (voS cfg (sOfA Lq s0 A G).verdict).pub.wDigest
          ++ StageFS.stageRootOps (voS cfg (sOfA Lq s0 A G).verdict).bp T.outSeg.core 2
          ++ Block.fullOps (voS cfg (sOfA Lq s0 A G).verdict).bp 0 T.outSeg.core.slots ++ rest
      ∧ Link.sqN (rtOutcFrame (voS cfg (sOfA Lq s0 A G).verdict).stageIndex
            (voS cfg (sOfA Lq s0 A G).verdict).pub.wDigest
          ++ StageFS.stageRootOps (voS cfg (sOfA Lq s0 A G).verdict).bp T.outSeg.core 2
          ++ Block.fullOps (voS cfg (sOfA Lq s0 A G).verdict).bp 0 T.outSeg.core.slots ++ rest) ≤ gO := by
  obtain ⟨P0ops, bs, rest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    hopsO_SdSE Lq hL20 R cfg hhf sJ0 d0 o0 s0 A nE hd0 cIn gO hdrO sB sH sI hcIn hgO hdrOe hsB hsH G T
  have hg : opsGS Lq R cfg Ks off cIn gO tl hW hW64 hk N
      (OC.run G ((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).bind fun a => OC.ret (id a)))
      = ropsS (OC.run G ((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).bind fun a => OC.ret (id a))) := by
    unfold opsGS
    rw [run_bind_id Lq R cfg sJ0 d0 o0 s0 A (decOutS Lq cfg) nE G]
    exact opsGd_of Ks Lq off _ hW hW64 cfg.key hk N _
      (fitO_trace Lq hL20 R cfg hhf Ks off cIn gO tl hW hW64 hk sJ0 d0 o0 s0 A nE hd0 hoff hcIn hgO h64c N hN0 G T)
  exact ⟨P0ops, bs, rest, h1, h2, h3, h4, h5, h6, h7, h8, hg.trans h9, h10⟩

end AtS

/-! ## 3. Non-vacuity -/

section NonVac

theorem fxWo_pos : ∀ _k : UInt64, 0 < (fun _ : UInt64 => (1 : ℕ)) _k := fun _ => Nat.one_pos

theorem fxWo_le : ∀ _k : UInt64, (fun _ : UInt64 => (1 : ℕ)) _k ≤ 2 ^ 64 := fun _ => by norm_num

/-- Honest: at the unit rule and `L = 64` the guarded reader keeps the one-squeeze list at `N = 1` (it fits and parses
into one item, `cntO_le`). Failure control: it empties a list whose absorb exceeds `64` bytes. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises N := opsGd (fun x : Option Dig => x = none) 64 (fun _ => 0) (fun _ => 1) fxWo_pos fxWo_le none rfl N
    [Op.squeeze] = [Op.squeeze]
  honestAccepts N := opsGd (fun x : Option Dig => x = none) 64 (fun _ => 0) (fun _ => 1) fxWo_pos fxWo_le none rfl N
    [Op.absorb [] (List.replicate 100 0)] = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  classical
  refine ⟨(1 : ℕ), ?_, ?_⟩
  · show opsGd (fun x : Option Dig => x = none) 64 (fun _ => 0) (fun _ => 1) fxWo_pos fxWo_le none rfl 1
      [Op.squeeze] = [Op.squeeze]
    refine opsGd_of _ _ _ _ _ _ _ _ _ _ ⟨?_, ?_⟩
    · intro op hop
      rw [List.mem_singleton] at hop
      subst hop
      simp [Op.len]
    · exact cntO_le (fun x : Option Dig => x = none) 64 (fun _ => 0) (fun _ => 1) fxWo_pos fxWo_le none rfl rfl
        [Op.squeeze] [Link.Stp.sq 1] rfl ⟨rfl, Nat.one_pos, trivial⟩
  · show opsGd (fun x : Option Dig => x = none) 64 (fun _ => 0) (fun _ => 1) fxWo_pos fxWo_le none rfl 1
      [Op.absorb [] (List.replicate 100 0)] = []
    unfold opsGd
    rw [if_neg]
    intro h
    have h1 := h.1 _ (List.mem_singleton_self _)
    simp [Op.len] at h1

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWFitO
