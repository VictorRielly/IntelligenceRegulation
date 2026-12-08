/-
Profile J v2 (D109), the J7 bundle at S, the IO agreement, part 3: **on every accepted run, J's matrix read at block
`k`'s fourth cut IS the matrix read from the window prover's log** (`hXs` of the IO cover).

* **`xJ_cut4GS`**: the matrix step of `SBIO.cbHcsIOWGS` on its own: at the generic tower, statement-indexed, for block
  instances whose provers have `W`'s log (`hlogA`), replay the run before their block (`hopsA`) and sit at fourth-cut
  position `|hdr| + 1` (`hjpos`), `xJ (cut4 …) (jr4 …) = CBIO.jcXW xJ … W … G` on every accepted run;
* **`xJ_cut4S`**: the same at S's families read at the prover's statement, the pass `SBHBr.vOCS` (twin of
  `SBHBr.hcsIOS`'s instantiation).

No premise carries a conclusion (`hlogA`, `hjpos`, `hrun` are value equations of the block instances; the replays come
from the recording pass). No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBPar`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHBr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBIe

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh jBlockTowerG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ vOCS replaysS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4 cut4 jr4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW)
open ZK60.Circuit (GF)

/-! ## 1. The generic tower -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's matrix at block `k`'s fourth cut is the window prover's read matrix on every accepted run** (the matrix step
of `SBIO.cbHcsIOWGS`). -/
theorem xJ_cut4GS {SrcC' FP' InSeg OutSeg Blk WideClaims JointProof : Type} {St : Type} (σ : (QB L → Dig) → St)
    (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8)
    (Es : St → (QB L → Dig) → Entry (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (Rs : St → (QB L → Dig) → RunSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (Is : St → (QB L → Dig) → StageSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC' × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC' FP') (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC' → FirstBlock FP')
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Rt : ∀ s, JRt key domain L (Es s) (Rs s) (Is s)) (mS : ℕ → ℕ) {α : Type} (W : OC (QB L) Dig α)
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hlogA : ∀ k G, ((bi k).A.runLog G).2 = (W.runLog G).2)
    (hopsA : ∀ G (T : JTraceG (Es (σ G)) (Rs (σ G)) (Is (σ G)) JT J LC tags cfg fH l segs G), ∀ k < ZK60.J.blocks,
      ∃ rest : List Op, ((bi k).A.run G).1.1
        = preOpsG (E := Es (σ G)) (R := Rs (σ G)) (I := Is (σ G)) (Rt (σ G)) mS T k ++ rest)
    (hjpos : ∀ G k, (bi k).jpos = (Rt (σ G)).hdr.length + 1) :
    ∀ G, RunAcc (fun G => Es (σ G) G) (fun G => Rs (σ G) G) (fun G => jBlockSteps (liftH G) J)
        (fun G => Is (σ G) G) (fun G => jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) JT l segs G →
      ∀ k < ZK60.J.blocks, xJ (cut4 key domain hs hL (bi k).jpos (bi k).A G) (jr4 (bi k).jpos (bi k).A G)
        = jcXW xJ (absOfC (chainEncB key domain hs L hL)) W (fun G => Es (σ G) G) (fun G => Rs (σ G) G) segs G := by
  intro G hacc k hk
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hops⟩ := hopsA G T k hk
  rw [hjpos G k]
  have hjr : jr4 ((Rt (σ G)).hdr.length + 1) (bi k).A G = some T.root.toList := by
    unfold jr4
    rw [hops]
    exact SBIO.opAbs_preOpsG (E := Es (σ G)) (R := Rs (σ G)) (I := Is (σ G)) (Rt (σ G)) mS T k rest
  have hroot : T.root = jcRoot (Es (σ G) G) (Rs (σ G) G) (segs G) zeroDig := jcRoot_trace T zeroDig
  unfold cut4
  rw [hjr, hlogA k G, hroot]
  rfl

end Gen

/-! ## 2. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
variable {K : Type} [Field K] [Algebra GF K]
  {Ct Cw Cg Cj Cd Cf : Type}
  {S : ℕ → ZK60.Block.BlockShape} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K Lq BlockSrc FirstRungP (S k) (Lay k))

include hhf in
/-- **J's matrix at block `k`'s fourth cut on every accepted run at S** (S's families read at the prover's statement,
the pass `vOCS`, fourth-cut position `9`): it is the read matrix `jcXW xJ … W …`. -/
theorem xJ_cut4S (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    {α : Type} (W : OC (QB Lq) Dig α)
    (hlogA : ∀ k G, ((b4 k).A.runLog G).2 = (W.runLog G).2) (hjpos : ∀ k, (b4 k).jpos = 9)
    (hrun : ∀ k G, (b4 k).A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G)) :
    ∀ G, RunAcc (fun G => sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
        (fun G => sRS cfg (icsDS hL20 cfg) (P.run G).1 G) (fun G => sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
        (fun G => sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
        (fun G => sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
        (fun G => sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G) blocks (aSg P) G →
      ∀ k < blocks, xJ (cut4 cfg.key cfg.domain hs hL (b4 k).jpos (b4 k).A G) (jr4 (b4 k).jpos (b4 k).A G)
        = jcXW xJ (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) W
          (fun G => sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
          (fun G => sRS cfg (icsDS hL20 cfg) (P.run G).1 G) (aSg P) G :=
  xJ_cut4GS (fun G => (P.run G).1) (laterChainR lrV2) cfg.key cfg.domain
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg)) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
    (fun G => sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G) (jpS cfg sJ) (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (SBHBr.fHS cfg sJ) blocks (aSg P) xJ hs hL
    (rtSJ Lq hL20 cfg hhf) (fun _ => 23) W b4 hlogA
    (fun G T k hk => SBIO.hopsA_of_replays (rtSJ Lq hL20 cfg hhf (P.run G).1) (fun _ => 23) (b4 k).A T k hk
      (replaysS Lq hL20 cfg hhf sJ decOut d0 o0 P G T k hk (b4 k).A (hrun k G)))
    (fun G k => (hjpos k).trans (by rw [show (rtSJ Lq hL20 cfg hhf (P.run G).1).hdr.length = 8 from
      jHdr_length cfg.hw (P.run G).1]))

end AtS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBPar.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBPar.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBIe
