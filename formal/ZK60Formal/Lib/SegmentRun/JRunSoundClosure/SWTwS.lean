/-
Profile J v2 (D109), the coordinator's item 2b, part 3: **AT S, THE 26 TOWER RECORDS' `hpar` AND `hfit` AT EVERY
ADVERSARIAL ORACLE**, at the tower rule (`WinSWf.WfS` read at `K_open`'s offset), the twin of `RDTw.vOCS_towLen`.

* **`rsS`**: S's tower run shape, the first rung's `1, (1)^7, 69, 551` (`ε`, the `7` fold rounds, the `idxN 275 275 =
  69` position squeezes, the `1 + 2·275 = 551` BAT draws), then `rsLat laterV2` (W2, W3, BASE); **`rsS_tw`**:
  `rsS = WinSWf.twS 7 69 551 (rsLat laterV2)`, the tower segment of the run rule;
* **`vOCS_towShape`**: at every input and oracle, every tower record of the recording pass `vOCS` is a prefix of `rsS`
  (a refused rung or guard stops between two runs);
* **`hparT_S`**: block `k`'s tower record parses exactly under `WfS cIn gO 7 69 551 (rsLat laterV2)` read at
  `K_open`'s offset, from tower counter `0`; **`hfitT_S`**: every item of it fits `Lq` at the rekey predicate
  `fun _ => false` under the key `some kO`;
* **`hparT_SE2`**, **`hfitT_SE2`**: the same for the record the listing `RDSe2.hTSE2` reads (`vOCSE2`'s output, whose
  tower records are `vOCS`'s: `vOCSE2_run`, `vOCSE_run`, `outE_rec`).

Named premises (none carries a conclusion): `hL20 : 2^20 ≤ Lq`, `hL64 : Lq < 2^64`, and the public counter bound
`h64 : cIn + 28366 + gO + 2866 < 2^64` (`2,866 = RDTw.nTS` bounds a tower record's length; `RDPa`'s `h64` is the
same bound without `2,866`). No probability bound; the constant does not move. **NO FINDING**: no rung records an
operation that does not fit, and every refused rung's record is a whole-run prefix of the shape, at every oracle.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the first rung's position run `idxN 275 275 = 69` is positive (a whole
run); failure control: `idxN 275 275 ≠ 275` (the positions are four per squeeze, so a run of `275` would not parse).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTwB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSWf
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSe2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBAuS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwS

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Exec.StageV (StageSeg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS twS WfS_tow)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDTw (nTS nTS_eq vOCS_towLen allLe_getD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 vOCSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE_run outE_rec)

/-! ## 1. S's tower run shape -/

theorem idxN_S : idxN 275 275 = 69 := by decide

/-- **S's tower run shape**: the first rung's, then the later chain's. -/
def rsS : List ℕ := (1 :: (List.replicate 7 1 ++ (69 :: [551]))) ++ rsLat laterV2

theorem rsS_tw : rsS = twS 7 69 551 (rsLat laterV2) := rfl

theorem latOK_S : LatOK laterV2 := by
  unfold LatOK
  decide

theorem first_S (kO : Dig) (n : ℕ) :
    1 :: (List.replicate (blockFirstGeometry kO n).k 1 ++ (idxN (blockFirstGeometry kO n).a.checks
      (blockFirstGeometry kO n).a.checks :: [1 + 2 * (blockFirstGeometry kO n).a.checks]))
      = 1 :: (List.replicate 7 1 ++ (69 :: [551])) := by
  have e : blockFirstGeometry kO n = ⟨shpAV2, shpHV2, laterV2.w2⟩ := rfl
  have hk : (blockFirstGeometry kO n).k = 7 := by
    rw [e]
    decide
  have hc : (blockFirstGeometry kO n).a.checks = 275 := rfl
  rw [hk, hc, idxN_S]

/-! ## 2. At S -/

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

include hL20 in
/-- **AT S, EVERY TOWER RECORD OF THE RECORDING PASS IS A PREFIX OF THE RUN SHAPE `rsS`**, at every input and
oracle (any OUT-C decoder), every operation within `Lq` bytes. -/
theorem vOCS_towShape (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    AllP Lq rsS ((vOCS Lq cfg sJ decOut d0 o0 b).run G).2 := by
  have hL : 65536 ≤ Lq := le_trans (by norm_num) hL20
  have h : AllP Lq ((1 :: (List.replicate (blockFirstGeometry (cfg.pubAt b.1).blockKey (cfg.pubAt b.1).nttLog).k 1
      ++ (idxN (blockFirstGeometry (cfg.pubAt b.1).blockKey (cfg.pubAt b.1).nttLog).a.checks
        (blockFirstGeometry (cfg.pubAt b.1).blockKey (cfg.pubAt b.1).nttLog).a.checks
        :: [1 + 2 * (blockFirstGeometry (cfg.pubAt b.1).blockKey (cfg.pubAt b.1).nttLog).a.checks])))
      ++ rsLat (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later)
      ((vOCS Lq cfg sJ decOut d0 o0 b).run G).2 :=
    vOCJsTG_pr Lq hL G (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key _ _ _ _ (cfg.pubAt b.1) _ _
      (decOut b.1) _ _ d0 _ (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) latOK_S
      (firstOCTA lrV2OC (cfg.pubAt b.1)) o0 b.2 _ (fun _ _ _ _ _ _ => okR_first Lq hL _ _ _ _ _ _ _ _ _ _ _)
  rw [first_S] at h
  exact h

variable (cIn gO : ℕ) (kO : Dig)

include hL20 in
/-- **`hpar` AT S FOR BLOCK `k`'S TOWER RECORD, EVERY INPUT AND ORACLE**: it parses exactly under the tower rule
`WfS cIn gO 7 69 551 (rsLat laterV2)` read at `K_open`'s offset, from tower counter `0`. -/
theorem hparT_S (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k : ℕ) (h64 : cIn + 28366 + gO + 2866 < 2 ^ 64) :
    ∃ Z : List Link.Stp, Link.stpsOps Z = (((vOCS Lq cfg sJ decOut d0 o0 b).run G).2.getD k [])
      ∧ Link.StpOK (fun c => WfS cIn gO 7 69 551 (rsLat laterV2) (c + offS kO cIn gO (some kO))) 0 Z := by
  have hlen := allLe_getD (vOCS_towLen Lq cfg sJ decOut d0 o0 b G) k
  rw [nTS_eq] at hlen
  refine stpOK_of_pfxR Lq _ (twS 7 69 551 (rsLat laterV2)) _
    (rsS_tw ▸ allP_getD Lq (vOCS_towShape Lq hL20 cfg sJ decOut d0 o0 b G) k) (fun i hi => ?_)
  exact WfS_tow (cIn := cIn) (gO := gO) (kr := 7) (m2 := 69) (wB := 551) (lat := rsLat laterV2) (kO := kO) i
    (by omega)

include hL20 in
/-- **`hfit` AT S FOR BLOCK `k`'S TOWER RECORD, EVERY INPUT AND ORACLE**: every item fits `Lq` under `some kO` at
the rekey predicate `fun _ => false`. -/
theorem hfitT_S (hL64 : Lq < 2 ^ 64) (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k : ℕ) :
    ∀ t ∈ opItems 0 (((vOCS Lq cfg sJ decOut d0 o0 b).run G).2.getD k []),
      NIt.Fits (fun _ => false) Lq (.std (some kO) t) := by
  obtain ⟨r, -, hsh⟩ := allP_getD Lq (vOCS_towShape Lq hL20 cfg sJ decOut d0 o0 b G) k
  exact ZK60.Lib.SegmentRun.JTower.fits_opItems (fun _ => false) Lq hL64 (some kO) 0 _ hsh.1
    (fun _ _ _ h => Bool.false_ne_true h.1)

variable (nE nT : ℕ) (dT dA dP : List UInt8)

theorem recSE2 (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G).2 = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).2 := by
  rw [vOCSE2_run, vOCSE_run, outE_rec]

include hL20 in
/-- **`hpar` FOR THE RECORD THE TOWER LISTING `hTSE2` READS** (`vOCSE2`'s output at `Adv`, every oracle). -/
theorem hparT_SE2 (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (G : QB Lq → Dig) (k : ℕ)
    (h64 : cIn + 28366 + gO + 2866 < 2 ^ 64) :
    ∃ Z : List Link.Stp,
      Link.stpsOps Z = (((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).run G).2.getD k [])
      ∧ Link.StpOK (fun c => WfS cIn gO 7 69 551 (rsLat laterV2) (c + offS kO cIn gO (some kO))) 0 Z := by
  rw [recSE2]
  exact hparT_S Lq hL20 cfg sJ decOut d0 o0 cIn gO kO _ G k h64

include hL20 in
/-- **`hfit` FOR THE RECORD THE TOWER LISTING `hTSE2` READS.** -/
theorem hfitT_SE2 (hL64 : Lq < 2 ^ 64) (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (G : QB Lq → Dig) (k : ℕ) :
    ∀ t ∈ opItems 0 (((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).run G).2.getD k []),
      NIt.Fits (fun _ => false) Lq (.std (some kO) t) := by
  rw [recSE2]
  exact hfitT_S Lq hL20 cfg sJ decOut d0 o0 kO hL64 _ G k

/-! ## Non-vacuity -/

/-- Premise: the position run `idxN 275 275` is positive. Failure control: it is not `275` (four positions per
squeeze). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := 0 < idxN n n
  honestAccepts n := idxN n n ≠ n

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(275 : ℕ), by dsimp only [nonVacuitySpec]; rw [idxN_S]; norm_num,
    by dsimp only [nonVacuitySpec]; rw [idxN_S]; norm_num⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwS
