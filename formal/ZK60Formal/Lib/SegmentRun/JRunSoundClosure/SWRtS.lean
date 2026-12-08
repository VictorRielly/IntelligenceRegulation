/-
Profile J v2 (D109), mismatch M2 at S (the coordinator's 15:29:50Z ruling), part 2: **the two absorption facts of
`SWIoP.cbIO_coverG4P` at S's block `k`, on every accepted run** (per-block twins of `SWInSE.vOCS_rootMem`).

For a block prover `A` whose value is block `k`'s `JOut` of S's recording pass `SBHBr.vOCS` (`hA`) and whose log is the
pass's at the prover's output (`hlogA`):

* **`hRt_S`**: its core's three roots (`aRoot`, `maskRoot`, `hRoot`) are absorbed in its log (`SWRtA.vSingOCT_jo` at
  S's pass: the collected `JOut` is a decoded frame's, since on an accepted run it replays the run (`SBHBr.replaysS`)
  and the default has no operations (`h0 : o0.1.1 = []`); then `SWRtA.jcBlkOCT_rtAbs` at the cap
  `nBS cfg sJ k = 16 + …`);
* **`hJr_S`**: J's root bytes at header entry `9` are absorbed in its log (the replay reads `T.root` there,
  `SBIO.opAbs_preOpsG`; `vOCS_rootMem` absorbs it).

Named inputs, none a conclusion: `hA`, `hlogA` (value equations of the block prover, `SBLs.b4SSw_run` / `b4SSw_log` at
`SBIc.bSS`), `h0` (the default `JOut` carries no operations; the bundle's `hcIO_SS4` already assumes it), `hhf`. No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): S's header has `8` operations, so J's root sits at entry `9`, and the
cap formula `16 + n` meets the `16` root operations; failure control: entry `8` is not `9`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRtA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIe
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWInSE
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWRtS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ vOCS replaysS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (jr4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA decFrameOCA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (blkOCJT jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ (Sub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP (RtAbs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRtA (JoK vSingOCT_jo jcBlkOCT_key jcBlkOCT_rtAbs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInSE (vOCS_rootMem)
open ZK60.Circuit (GF)

/-- **`RtAbs` is monotone in the log.** -/
theorem rtAbs_mono {Q D : Type} (absOf : Q → Option (List UInt8)) (Lg Lg' : List (Q × D)) (rt : RootsO)
    (hs : ∀ e ∈ Lg, e ∈ Lg') (h : RtAbs absOf Lg rt) : RtAbs absOf Lg' rt := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨e, he, h1⟩ := h.1 x hx; exact ⟨e, hs e he, h1⟩
  · obtain ⟨e, he, h1⟩ := h.2.1 x hx; exact ⟨e, hs e he, h1⟩
  · obtain ⟨e, he, h1⟩ := h.2.2 x hx; exact ⟨e, hs e he, h1⟩

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)

/-- S's cap holds the `16` root operations. -/
theorem nBS_16 (k : ℕ) : 16 ≤ nBS cfg sJ k := by
  unfold nBS jBlkLen
  omega

/-- **Every collected `JOut` of S's pass is the default or a decoded frame's** whose block computation, from a
transcript under the run key, has its log in the pass's. -/
theorem vOCS_jo (G : QB Lq → Dig) (b : ClsStmt Hdr × JFrames) (k : ℕ) (hk : k < blocks) :
    JoK G (blkOCJT (auLeaf (lrV2OC (L := Lq)).oc) (jpS cfg sJ) (cfg.pubAt b.1).blockDigest (nBS cfg sJ) d0
        (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1)))
      o0 cfg.key (vOCS Lq cfg sJ decOut d0 o0 b) k (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)) :=
  vSingOCT_jo G (decFrameOCA lrV2OC (cfg.pubAt b.1)) ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC.posOC
    (blkOCJT (auLeaf (lrV2OC (L := Lq)).oc) (jpS cfg sJ) (cfg.pubAt b.1).blockDigest (nBS cfg sJ) d0
      (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1)))
    (cfg.pubAt b.1).blockDigest o0 b.2 cfg.key
    (fun j fr t => jcBlkOCT_key G (jpS cfg sJ) (fun _ => 23) (cfg.pubAt b.1).blockDigest (nBS cfg sJ)
      (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) _ j fr t)
    cfg.domain (clsHdrOf cfg.hw b.1) _ _ (cfg.pubAt b.1).stmtDigest Tr.state (decOS Lq cfg b.1) blocks (decOut b.1) k hk

include hhf in
/-- **`hRt` AT S'S BLOCK `k`**: on every accepted run the block prover's core roots are absorbed in its log. -/
theorem hRt_S (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = []) (k : ℕ) (hk : k < blocks) (A : OC (QB Lq) Dig JOut)
    (G : QB Lq → Dig) (hA : A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G))
    (hlogA : (A.runLog G).2 = ((P.bind (vOCS Lq cfg sJ decOut d0 o0)).runLog G).2)
    (hacc : RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G) :
    RtAbs (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (A.runLog G).2 (rootsOf (A.run G).2) := by
  unfold aF at hacc
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  have hrep := replaysS Lq hL20 cfg hhf sJ decOut d0 o0 P G T k hk A hA
  rcases vOCS_jo Lq cfg sJ decOut d0 o0 G (P.run G) k hk with he | ⟨fr, t, h1, h2, h3⟩
  · exfalso
    have e1 : (A.run G).1.1 = [] := by rw [hA, he]; exact h0
    rw [hrep] at e1
    simp [jStageOps] at e1
  · rw [hlogA, hA, h1, OC.runLog_bind]
    refine rtAbs_mono _ _ _ _ (fun e he => List.mem_append_right _ (h3 e he)) ?_
    exact jcBlkOCT_rtAbs G cfg.key cfg.domain hs hL hL20 hL64 (jpS cfg sJ) (fun _ => 23) _ (nBS cfg sJ) _ _ k
      (nBS_16 cfg sJ k) fr t h2

include hhf in
/-- **`hJr` AT S'S BLOCK `k`**: on every accepted run J's root bytes at header entry `9` are absorbed in the block
prover's log. -/
theorem hJr_S (k : ℕ) (hk : k < blocks) (A : OC (QB Lq) Dig JOut)
    (G : QB Lq → Dig) (hA : A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G))
    (hlogA : (A.runLog G).2 = ((P.bind (vOCS Lq cfg sJ decOut d0 o0)).runLog G).2)
    (hacc : RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G) :
    ∀ x, jr4 9 A G = some x → ∃ e ∈ (A.runLog G).2, absOfC (chainEncB cfg.key cfg.domain hs Lq hL) e.1 = some x := by
  intro x hx
  obtain ⟨e, he, habs⟩ := vOCS_rootMem Lq hL20 R cfg hhf hs hL sJ decOut d0 o0 P G hacc
  have hacc' := hacc
  unfold aF at hacc'
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc'
  have hrep := replaysS Lq hL20 cfg hhf sJ decOut d0 o0 P G T k hk A hA
  have hlen : (rtSJ Lq hL20 cfg hhf (P.run G).1).hdr.length = 8 := jHdr_length cfg.hw (P.run G).1
  have hjr : jr4 9 A G = some T.root.toList := by
    unfold jr4
    rw [hrep, show (9 : ℕ) = (rtSJ Lq hL20 cfg hhf (P.run G).1).hdr.length + 1 by rw [hlen]]
    exact SBIO.opAbs_preOpsG _ _ _ _ _
  rw [hjr] at hx
  cases hx
  have hr := jcRoot_trace T zeroDig
  refine ⟨e, by rw [hlogA]; exact he, ?_⟩
  rw [habs, hr]
  unfold aF
  rfl

end AtS

/-! ## Non-vacuity -/

/-- Premises: S's header length `8` puts J's root at entry `8 + 1 = 9`, and a cap `16 + n` meets the `16` root
operations. Failure control: entry `8` is not `9`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises f := f.1 = 8 ∧ 16 ≤ 16 + f.2
  honestAccepts f := f.1 + 1 = 9 ∧ (8 : ℕ) ≠ 9

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((8 : ℕ), (5 : ℕ)), ⟨rfl, by norm_num⟩, by dsimp only [nonVacuitySpec]; decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWRtS
