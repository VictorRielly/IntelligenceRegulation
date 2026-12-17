/-
Profile J v2 (D109), the J7 bundle at S, items 1 and 3 at S (session 4): **S's run schedule per statement, S's
recording pass, the bridge `hBr` and `hcsIO` at S's families read at the prover's statement**.

* **`rtSJ`**: S's run schedule at a statement (`FarDepSJ.jRtIVL` at rule `lrV2`, S's IN-C contract `icsDS`, `rcCx0`);
  `rtSJ_hdrLen`: its header length does not depend on the statement (`hdrLenS`, header `8` operations);
* **`vOCS`**: S's recording pass at the prover's output `(s, frames)`: `VSingT.vOCJsTG` at the rule-`lrV2`
  authenticator `auLeaf lrV2OC.oc`, the header `clsHdrOf hw s`, S's IN-C decoder `decOS`, frame decoder `decFrameOCA`,
  recording first rung `firstOCTA` (all at `cfg.pubAt s`), the parameters `jpS cfg sJ`, cap `nBS`; the OUT-C decoder
  `decOut` is a parameter (read only after the blocks);
* `fHS`: the bundle's first rung (`SBBr.firstS lrV2 · (cfg.pubAt sJ)`, statement-free);
* **`replaysS`**: every block prover whose value is block `k`'s `JOut` of `vOCS` replays S's run at `rtSJ (σ G)`;
* **`hBrS`**: the bundle field `hBr` (`SBBr.JcBrHG (laterChainR lrV2) …`) at S's families read at the prover's
  statement (`fun G => sES cfg (P.run G).1 G`, …: `FinASJ.aF … P` unfolded), for block
  instances with S's parameters (`hjp`), header lengths `hdrLenS` (`hhl`) and provers reading `vOCS` (`hrun`);
* **`hcsIOS`**: the bundle field `hcsIO` (`FinJ4.JcCsIO4`) at S's families, at the matrix `CBIO.jcXW xJ … W …` read
  from the run prover's log `W`, for block instances with `W`'s log (`hlogA`), fourth-cut position `9` (`hjpos`) and
  claim semantics `withIO4 … (xc4J xJ)` (`hcs`), provers reading `vOCS` (`hrun`).

No premise carries a conclusion: `hhf` (header fit, from the pinned header words by `FarDepSJ.hhf_of_pinS`), `hjp`,
`hhl`, `hrun`, `hlogA`, `hjpos`, `hcs` are value equations of the block instances (`rfl` / `SBInst.b4S_*` for
`SBInst.b4S`). No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBPar`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBBrS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBAuS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh jBlockTowerG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA decFrameOCA decFrameOCA_run laterChainA_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBBr (firstS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS jRtIVL pubAt_inputS iRL_pos iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4 xc4J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base JcCsIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW)
open ZK60.Circuit (GF)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

/-- **S's run schedule at a statement** (`jRtIVL` at rule `lrV2`, the IN-C contract `icsDS`, `rcCx0`). -/
noncomputable def rtSJ (s : ClsStmt Hdr) :
    JRt cfg.key cfg.domain Lq (sES (Vi := viDS cfg) (prt := pDS cfg) cfg s) (sRS cfg (icsDS hL20 cfg) s)
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg s) :=
  jRtIVL lrV2 cfg.key cfg.domain cfg.hw s (hhf s) hL20 (cfg.pubAt s) (viDS cfg) (pubAt_inputS cfg s)
    (icsDS hL20 cfg s) rcCx0 cfg.baseEntry

/-- S's per-block cap (block `k`'s operation count). -/
noncomputable def nBS (sJ : ClsStmt Hdr) : ℕ → ℕ := jBlkLen (jpS cfg sJ) (fun _ => 23) jCntA jCntH

/-- **S's header lengths** (statement-free: the header has `8` operations). -/
noncomputable def hdrLenS (sJ : ClsStmt Hdr) (k : ℕ) : ℕ :=
  8 + 2 + (jIncPart (pDS cfg)).len + jBlksLen (nBS cfg sJ) k + 2

theorem rtSJ_hdrLen (sJ s : ClsStmt Hdr) (k : ℕ) :
    (rtSJ Lq hL20 cfg hhf s).hdrLen (jBlkLen (jpS cfg sJ) (fun _ => 23) jCntA jCntH) k = hdrLenS cfg sJ k := by
  unfold JRt.hdrLen
  rw [show (rtSJ Lq hL20 cfg hhf s).hdr.length = 8 from jHdr_length cfg.hw s]
  rfl

/-- **The bundle's first rung** (statement-free). -/
noncomputable def fHS (sJ : ClsStmt Hdr) : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP :=
  fun H => firstS lrV2 H (cfg.pubAt sJ)

/-- The type of S's recording pass's output. -/
abbrev OutS : Type := ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
  × List (List Op)

/-- **S's recording pass at the prover's output** `(s, frames)` (`vOCJsTG` at `cfg.pubAt s`, the parameters
`jpS cfg sJ`, the cap `nBS`; the OUT-C decoder `decOut` is a parameter). -/
noncomputable def vOCS (sJ : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (b : ClsStmt Hdr × JFrames) : OC (QB Lq) Dig OutS :=
  vOCJsTG (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (viDS cfg) (pDS cfg) rcCx0
    (cfg.pubAt b.1) (decOS Lq cfg b.1) (decFrameOCA lrV2OC (cfg.pubAt b.1)) (decOut b.1) (jpS cfg sJ) (nBS cfg sJ) d0
    (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1)) o0
    b.2

variable (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))

/-- **S's pass's block computation replays every accepted block stage at statement `s`** (`SBRep.jcBlkRepG_T` at the
rule-`lrV2` authenticator, `hLC` by `laterChainA_run`, `hd`/`hnB` by `SBPar`). -/
theorem blkRepS (s : ClsStmt Hdr) :
    SBRep.JcBlkRepG (sRS cfg (icsDS hL20 cfg) s) (jpS cfg sJ) (laterChainR lrV2) (cfg.pubAt sJ).tags
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt s)).fH (fun _ => 23)
      (cfg.pubAt s).blockDigest
      (fun j fr t => ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim.prj
        (ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm.blkOCJT (auLeaf (lrV2OC (L := Lq)).oc) (jpS cfg sJ)
          (cfg.pubAt s).blockDigest (nBS cfg sJ) d0 (cfg.pubAt sJ).tags
          (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt s)) j fr t)) :=
  SBRep.jcBlkRepG_T (sRS cfg (icsDS hL20 cfg) s) (jpS cfg sJ) (auLeaf (lrV2OC (L := Lq)).oc) (laterChainR lrV2)
    (fun G tags nttLog Gm w2Root b2 p => laterChainA_run lrV2OC G tags nttLog Gm w2Root b2 p)
    (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s))
    (jpS_hM cfg sJ) (cfg.pubAt s).blockDigest (fun _ => rfl)
    (fun G _ _ _ _ _ _ _ Bk => sRS_hd cfg (icsDS hL20 cfg) sJ s G _ Bk) (nBS cfg sJ)
    (sRS_hnB cfg (icsDS hL20 cfg) sJ s (laterChainR lrV2) _ _ _) d0

/-- **Every block prover reading S's pass replays S's run** at `rtSJ (σ G)`, on every trace at `G` of S's families. -/
theorem replaysS (G : QB Lq → Dig)
    (T : JTraceG (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1) (sRS cfg (icsDS hL20 cfg) (P.run G).1)
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
      (fun G => sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
      (jpS cfg sJ) (laterChainR lrV2) (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
      (fHS cfg sJ) blocks (aSg P) G)
    (k : ℕ) (hk : k < blocks) (A : OC (QB Lq) Dig JOut)
    (hA : A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G)) :
    ReplaysG (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1) (R := sRS cfg (icsDS hL20 cfg) (P.run G).1)
      (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1) (rtSJ Lq hL20 cfg hhf (P.run G).1) (fun _ => 23) A G T
      k hk :=
  SBRep.replaysG_of_pass (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (R := sRS cfg (icsDS hL20 cfg) (P.run G).1) (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (rtSJ Lq hL20 cfg hhf (P.run G).1) G (auLeaf (lrV2OC (L := Lq)).oc) rcCx0 (cfg.pubAt (P.run G).1)
    (decOS Lq cfg (P.run G).1) (decFrameOCA lrV2OC (cfg.pubAt (P.run G).1)) (decOut (P.run G).1) (nBS cfg sJ) d0
    (firstOCTA lrV2OC (cfg.pubAt (P.run G).1)) o0 rfl rfl rfl rfl rfl
    (funext fun t => iRL_pos (cfg.pubAt (P.run G).1) (icsDS hL20 cfg (P.run G).1) G t)
    (funext fun r => funext fun b => funext fun x =>
      iRL_decodeIn lrV2OC (cfg.pubAt (P.run G).1) (icsDS hL20 cfg (P.run G).1) G r b x)
    (funext fun j => funext fun r => funext fun b => funext fun q =>
      (decFrameOCA_run lrV2OC G (cfg.pubAt (P.run G).1) j r b q).symm)
    (blkRepS Lq hL20 cfg sJ d0 (P.run G).1) T k hk A hA

variable {K : Type} [Field K] [Algebra GF K]
  {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf]
  {S : ℕ → ZK60.Block.BlockShape} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K Lq BlockSrc FirstRungP (S k) (Lay k))

include hhf in
/-- **THE BUNDLE'S `hBr` AT S**: at S's families read at the prover's statement, the later chains `laterChainR lrV2`
and the first rung `fHS`, for block instances with S's parameters, header lengths `hdrLenS` and provers reading the
pass `vOCS`. -/
theorem hBrS (hjp : ∀ k, (jb4Base b4 k).jp = jpS cfg sJ k) (hhl : ∀ k, (jb4Base b4 k).hdrLen = hdrLenS cfg sJ k)
    (hrun : ∀ k G, (jb4Base b4 k).A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G)) :
    SBBr.JcBrHG (laterChainR lrV2) cfg.key cfg.domain (fun G => sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
      (fun G => sRS cfg (icsDS hL20 cfg) (P.run G).1 G) (fun G => sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
      (fun G => sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G) (fun G => sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
      (fun G => sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G) blocks (aSg P) (jb4Base b4) (fHS cfg sJ) :=
  SBBrS.jBr_of_replaysGS (fun G => (P.run G).1) (laterChainR lrV2) cfg.key cfg.domain
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg)) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
    (fun G => sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G) (jpS cfg sJ) (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (fHS cfg sJ) (fun k => jpS_hJt cfg sJ k) blocks (aSg P)
    (jb4Base b4) hjp (rtSJ Lq hL20 cfg hhf) (fun _ => 23) jCntA jCntH (jpS_hM cfg sJ) (jpS_hgeom cfg sJ)
    (jpS_hdefA cfg sJ) (jpS_hdefH cfg sJ)
    (fun s G k raw b p fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) sJ s G k raw b p fr fin h) (by omega)
    (fun G T j hj => sRS_hfitB cfg (icsDS hL20 cfg) hL20 sJ (P.run G).1 G _ _ _ _ _ (T.blk j hj))
    (fun G k => (hhl k).trans (rtSJ_hdrLen Lq hL20 cfg hhf sJ (P.run G).1 k).symm)
    (fun G T k hk => replaysS Lq hL20 cfg hhf sJ decOut d0 o0 P G T k hk _ (hrun k G))

include hhf in
/-- **THE BUNDLE'S `hcsIO` AT S**: at S's families, the matrix `jcXW xJ … W …` read from the run prover `W`'s log, for
block instances with `W`'s log, fourth-cut position `9`, claim semantics `withIO4 … (xc4J xJ)` and provers reading the
pass `vOCS`. -/
theorem hcsIOS (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    {α : Type} (W : OC (QB Lq) Dig α)
    (hlogA : ∀ k G, ((b4 k).A.runLog G).2 = (W.runLog G).2) (hjpos : ∀ k, (b4 k).jpos = 9)
    (csAH4 : ℕ → Cuts3 Lq → List (QB Lq × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (b4 k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ))
    (hrun : ∀ k G, (b4 k).A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G)) :
    JcCsIO4 U cfg.key cfg.domain hs hL (fun G => sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
      (fun G => sRS cfg (icsDS hL20 cfg) (P.run G).1 G) (fun G => sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
      (fun G => sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G) (fun G => sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
      (fun G => sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G) blocks (aSg P) ev
      (jcXW xJ (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) W (fun G => sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
        (fun G => sRS cfg (icsDS hL20 cfg) (P.run G).1 G) (aSg P)) b4 :=
  SBIO.cbHcsIOWGS (fun G => (P.run G).1) (laterChainR lrV2) cfg.key cfg.domain
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg)) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
    (fun G => sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G) (jpS cfg sJ) (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (fHS cfg sJ) blocks (aSg P) U ev xJ hs hL
    (rtSJ Lq hL20 cfg hhf) (fun _ => 23) W b4 hlogA
    (fun G T k hk => SBIO.hopsA_of_replays (rtSJ Lq hL20 cfg hhf (P.run G).1) (fun _ => 23) (b4 k).A T k hk
      (replaysS Lq hL20 cfg hhf sJ decOut d0 o0 P G T k hk (b4 k).A (hrun k G)))
    (fun G k => (hjpos k).trans (by rw [show (rtSJ Lq hL20 cfg hhf (P.run G).1).hdr.length = 8 from
      jHdr_length cfg.hw (P.run G).1]))
    csAH4 hcs

end AtS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBPar.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBPar.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr
