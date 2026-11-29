/-
D63 Item (7), Wave 5 (`HonestShieldU1ZKProgInst.lean`):
closes the final W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `W16R2_SHIELD_T128_H24`,
`RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV`, `w16r2Prm = ⟨14, 2, 280, 280⟩`, depth `15`, `Q = 280`,
`shdU1_runDomain`, `embFoldL Rp.inp`) zero-knowledge witness (`shdU1_zkProgWitness : ShdU1ZKProgWitness`)
and the complete unconditional concrete-hook `ProductionReadyL` theorem
(`shdU1_honest_productionReadyL_complete`) on `shdU1_honestRunP_zk` / `shdU1_runFixedProg` over
`ShdU1Coins` — with ZERO open `W_zk` or hook premises!

Combines:
- `HonestShieldU1ZKCountInst.lean` (`shdU1_zkCountWitness`, `shdU1_zkCountWitness_prog_eq`,
  `shdU1_zkCountWitness_visSpec_G`, `shdU1_zkCountWitness_visSpec_G_empty`, `not_shdU1RunRefused_active`),
- `HonestShieldU1ZKProgView.lean` (`shdU1_zkProgWitness_of_count`, `shdU1_D1`, `shdU1_D2`, `shdU1_Rc`,
  `shdU1_hout`), and
- `HonestShieldU1Hooks.lean` (`shdU1_honest_productionReadyL_hooks_zk`).

Only standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/
import ZK60Formal.HonestShieldU1ZKCountInst
import ZK60Formal.HonestShieldU1ZKProgView
import ZK60Formal.ExecRunSplit

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.TokenRun
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun ZK60.HonestShield
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifyArithP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Exec.Block (Segment)

section MasterWitnessAndProductionReadyLU1

private theorem fullRunActiveU1Of_of_shdU1RunActiveOf {α β γ : Type}
    {inc : Option (α × Carry) × MerkleLevels 15 × Tr}
    {blk : Bool → Carry → MerkleLevels 15 → Tr → Option (β × Carry) × MerkleLevels 15 × Tr × Dig}
    {out : Bool → Carry → MerkleLevels 15 → Dig → Tr → Option γ × Tr}
    (h : shdU1RunActiveOf inc blk out) : fullRunActiveU1Of inc blk out :=
  h

/-- **MASTER `ShdU1ZKProgWitness` FOR W16R2 SHIELDSTRAL `export_u1` (`shdU1_honestRunP_zk`)**:
extends `shdU1_zkCountWitness` with `π := id`, `hπ := shdU1Coins_hpi`, the concrete 84-PCS Level-1
view decomposition (`shdU1_D1`, with `Q = 280` on `B_0..26`, `Blk A`, `Blk H` and `Q = 256` on `TE`,
`IN-C A/H`, `OUT-C A/H`), the 28-segment Level-2 conditional decomposition (`shdU1_D2`), and exact
byte-level receipt reconstruction (`shdU1_Rc`, `shdU1_hout`). -/
noncomputable def shdU1_zkProgWitness {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (hsep : KeySep tag key)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheckV : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (hdig : ∀ r v (k : Fin 26), digest (honestStmt hdr r v) k.val = blkDig k) :
    ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain (hw hdr).shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp) check0 paths digest bndCheckV)
      (shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut
        (checkField shdU1_blkOpenGeom) embDigest bInRow wDigest bOutRow check0 digest
        shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
      (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag shdU1EpBase).base :=
  shdU1_zkProgWitness_of_count Lq hL20 tag key shdU1_runDomain (hw hdr).shape Rp hR hV131072
    hweights hinPub houtPub hw hdr hfit refused ioIn ioOut embDigest bInRow wDigest bOutRow blkDig
    _ _ _ _ _ _
    (shdU1_zkCountWitness Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
      hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
      wDigest bOutRow blkDig hdig)
    (fun hne =>
      shdU1_zkCountWitness_prog_eq Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
        hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
        wDigest bOutRow blkDig hdig hne)
    (fun hne x c v hng => by
      have hG := shdU1_zkCountWitness_visSpec_G Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
        hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
        wDigest bOutRow blkDig hdig hne
      rw [hG] at hng
      exact fullRunActiveU1Of_of_shdU1RunActiveOf
        (not_shdU1RunRefused_active (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub
          ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c v hng))
    (fun hne v => by
      have hG := shdU1_zkCountWitness_visSpec_G_empty Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
        hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
        wDigest bOutRow blkDig hdig hne v
      exact hG ▸ trivial)

/-- **COMPLETE UNCONDITIONAL CONCRETE-HOOK `ProductionReadyL` THEOREM FOR THE INSTALLED W16R2
SHIELDSTRAL-1.0-3B T128 (`export_u1`) PROFILE (`shdU1_honest_productionReadyL_complete`)**:
assembles `shdU1_honest_productionReadyL_hooks_zk` with `shdU1_zkProgWitness` over `ShdU1Coins`
and concrete verifier hooks (`shdPreA`, `shdPreB`, `shdCheck0`, `shdDigest`, `shdU1_segPaths`,
`shdP_bndCheckPure`, `checkField shdU1_blkOpenGeom`, `ShieldU1RunReg`), closing ALL completeness,
soundness, binding, refusal-cover, concrete-hook, and zero-knowledge obligations at
`(εcTarget, εsTarget, εsTarget, εzkTarget)` with ZERO open `W_zk` or hook premises! -/
theorem shdU1_honest_productionReadyL_complete
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ) (hfloor : policy.minWholeRunBits ≤ wholeRunBits)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
        (clsStart shdU1_runDomain key shdHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
          (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
          (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
          (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
        (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
          (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0 regBlkDig) shdDigest
          shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
        (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  shdU1_honest_productionReadyL_hooks_zk tag Lq hL20 hL64 key policy reg regBlkDig w hwFit
    wholeRunBits hfloor Rp hReg refused hweights hinPub houtPub
    shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf
    (shdU1_zkProgWitness Lq hL20 tag key hsep Rp hReg.1 hReg.2 hweights hinPub houtPub
      shdHdrW (shdPreA policy reg) (shdPreB regBlkDig) (shdCheck0 regBlkDig) shdU1_segPaths
      shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl)
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) hwFit refused 34 32
      reg.embDigest 32 reg.wDigest 34 regBlkDig
      (fun r v k => (shdDigest_honest reg regBlkDig w hwFit wholeRunBits r v k.val k.isLt).trans
        (by unfold shdBlkDigFn; exact dite_eq_left k.isLt)))

/-- **COMPLETE UNCONDITIONAL CONCRETE-HOOK `ProductionReadyL` ON THE SPLIT-EVAL RUN VERIFIER
(`shdU1_honest_productionReadyL_complete_split`)**: lifts `shdU1_honest_productionReadyL_complete`
directly onto `ExecRunSplit.classifyProtocolUExecPSplit` (whose block cores call `blockVerifySplit`
and whose stages run `stSlotsLoopSplit`/`stageSlotsSplit`, matching the Rust verifier's default split
path) via `classifyProtocolUExecPSplit_eq`, with ZERO open `W_zk` or hook premises! -/
theorem shdU1_honest_productionReadyL_complete_split
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ) (hfloor : policy.minWholeRunBits ≤ wholeRunBits)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecPSplit Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
        (clsStart shdU1_runDomain key shdHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProfSplit (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
          (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
          (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
          (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
        (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
          (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0 regBlkDig) shdDigest
          shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
        (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget := by
  rw [classifyProtocolUExecPSplit_eq Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
    (clsStart shdU1_runDomain key shdHdrW)
    (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
    (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
    (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
    (d12aBlockProfSplit (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
    (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
    (d12aBlockProfSplit_segAgree (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))]
  exact shdU1_honest_productionReadyL_complete tag Lq hL20 hL64 key hsep policy reg regBlkDig w
    hwFit wholeRunBits hfloor Rp hReg refused hweights hinPub houtPub

end MasterWitnessAndProductionReadyLU1

end ZK60.HonestShieldU1
