/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlR.BlkFactsSR`), the chain field, part 2 (at S): **the
block `.later` window's chain (`SolLatHeadsS.laterHeads` at the final pass `vOCSE2`) is the keyed trace of block `k`'s
record from the tower root, cut after its tower prefix** (`LaterChainFactsG.hτC` / `hτR`'s shape at S), on every
trace of S's accepted run.

* `len_le_ops`: a whole-step list has at most as many steps as operations (every squeeze run is positive);
* **`pfx_of_parse`**: a whole-step prefix `Zp` of the record's operations, followed by three absorbs, is a prefix of
  the record's own parse (`CBChs.stpOK_pfx`);
* **`chainL_S`**: at S's forest (any injective start map with the tower root at `(some kO, startMsg towerDom)`), S's
  steps `SolPosListS.stepsS` and the final pass, when block `k`'s record is the operations of `Zp ++ (lPre .. ++ X)`
  with `Zp` whole steps under S's rule (`581` steps, `1199` operations: the tower chain's counts, `BatHgG.nHeads_tow`,
  `ops_tow`), the chain over `laterHeads k` read through `toTFK` is the trace of `Zp` from the tower start, then the
  trace of the rest from the transcript `Zp` reaches. The gate (`BatGtS.gate_SE2`), the record's parse and fits
  (`SWTwS.hparT_SE2`, `hfitT_SE2`) and its length bound (`RDTw.vOCS_towLen`, `2866`) are discharged on the trace.

Remaining premises: `hhf` (the pinned header words fit; `FarDepSJ.hhf_of_pinS` at S), the record decomposition `hrec`
and `Zp`'s whole steps and counts (run facts of the accepted block: the terminal twin's record split
`SBTsB.termT_splitP` and the tower chain's `WinSWf.hok_S`). None carries a conclusion. No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBLhB`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLhB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolLatHeadsS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTwS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPosS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGtS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLhS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockSrc NIt NItB Trans Batch)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT towerDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS WfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS)

/-! ## 1. Parse facts (generic) -/

section Gen

/-- **A whole-step list has at most as many steps as operations.** -/
theorem len_le_ops (W : UInt64 → ℕ) : ∀ (c : UInt64) (Z : List Link.Stp), Link.StpOK W c Z →
    Z.length ≤ (Link.stpsOps Z).length
  | _, [], _ => Nat.zero_le _
  | c, .ab l x :: Z, h => by
    have ih := len_le_ops W c Z h
    rw [Link.stpsOps_cons, List.length_append, List.length_cons]
    simp only [Link.Stp.ops, List.length_singleton]
    omega
  | c, .sq n :: Z, h => by
    obtain ⟨-, hn, h'⟩ := h
    have ih := len_le_ops W _ Z h'
    rw [Link.stpsOps_cons, List.length_append, List.length_cons]
    simp only [Link.Stp.ops, List.length_replicate]
    omega

/-- **A whole-step prefix followed by three absorbs is a prefix of the record's parse.** -/
theorem pfx_of_parse (W : UInt64 → ℕ) (Z Zp : List Link.Stp) (a3 : List Link.Stp) (rest : List Op)
    (hok : Link.StpOK W 0 Z) (hokp : Link.StpOK W 0 Zp) (ha : Link.StpOK W (0 + UInt64.ofNat (Link.stpsSq Zp)) a3)
    (he : Link.stpsOps Z = Link.stpsOps Zp ++ (Link.stpsOps a3 ++ rest)) :
    ∃ Z1, Z = (Zp ++ a3) ++ Z1 := by
  have h := CBChs.stpOK_pfx W 0 (Zp ++ a3) Z (Link.StpOK.append W 0 Zp a3 hokp ha) hok
    (by rw [he, Link.stpsOps_append, ← List.append_assoc]; exact List.prefix_append _ _)
  obtain ⟨Z1, hZ1⟩ := h
  exact ⟨Z1, hZ1.symm⟩

end Gen

/-! ## 2. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R0 : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R0)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

include hhf in
/-- **THE BLOCK `.later` WINDOW'S CHAIN AT S IS THE TRACE OF BLOCK `k`'S RECORD, CUT AFTER ITS TOWER PREFIX** (module
header), on every trace of S's accepted run. -/
theorem chainL_S (hL64 : Lq < 2 ^ 64) (G : QB Lq → Dig) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
    (T : BatGtS.TrGS Lq hL20 cfg sJ P G) (k : Fin blocks) (nE nT : ℕ) (dT dA dP : List UInt8)
    (st : JRootT → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hLT : (startMsg towerDom).length ≤ Lq)
    (hc : st .tower = (some cfg.P₀.blockKey, ⟨startMsg towerDom, hLT⟩))
    (Zp : List Link.Stp) (hZp : Zp.length = 581) (hZo : (Link.stpsOps Zp).length = 1199)
    (hokp : Link.StpOK (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
      (c + offS cfg.P₀.blockKey (cInS cfg) (gOS cfg) (some cfg.P₀.blockKey))) 0 Zp)
    (Tl : Trans) (rt : Dig) (b : Batch) (X : List Link.Stp)
    (hrec : ((vOCSE2 cfg Lq sJ decOut d0 o0 nE cfg.P₀.blockKey nT dT dA dP (P.run G)).run G).2.getD k.1 []
      = Link.stpsOps (Zp ++ (lPre Tl rt b ++ X))) :
    (((forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq st hinj hst).toEnc .tower).chainFrom G []
        ((SolLatHeadsS.laterHeads Lq cfg sJ o0 k
          ((vOCSE2 cfg Lq sJ decOut d0 o0 nE cfg.P₀.blockKey nT dT dA dP (P.run G)).run G)).flatMap
          (SolPosListS.stepsS Lq cfg).items)).map
        (toTE (toTFK (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))))
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey)) (Link.stpsOps Zp)).map
          (keyE (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)))
        ++ (opTrace (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey))
            (Link.stpsOps Zp)) (Link.stpsOps (lPre Tl rt b ++ X))).map
          (keyE (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) := by
  -- the record's parse, fits and length
  obtain ⟨Z, hZ, hokZ⟩ := SWTwS.hparT_SE2 (Lq := Lq) (hL20 := hL20) (cfg := cfg) (sJ := sJ) (decOut := decOut)
    (d0 := d0) (o0 := o0) (cIn := cInS cfg) (gO := gOS cfg) (kO := cfg.P₀.blockKey) (nE := nE) (nT := nT)
    (dT := dT) (dA := dA) (dP := dP) P G k.1 (SWPosS.h64TS cfg)
  have hfitR := SWTwS.hfitT_SE2 (Lq := Lq) (hL20 := hL20) (cfg := cfg) (sJ := sJ) (decOut := decOut)
    (d0 := d0) (o0 := o0) (kO := cfg.P₀.blockKey) (nE := nE) (nT := nT)
    (dT := dT) (dA := dA) (dP := dP) hL64 P G k.1
  have hlen := RDTw.allLe_getD (RDTw.vOCS_towLen Lq cfg sJ decOut d0 o0 (P.run G) G) k.1
  rw [RDTw.nTS_eq, ← SWTwS.recSE2 (Lq := Lq) (cfg := cfg) (sJ := sJ) (decOut := decOut) (d0 := d0) (o0 := o0)
    (kO := cfg.P₀.blockKey) (nE := nE) (nT := nT) (dT := dT) (dA := dA) (dP := dP)] at hlen
  -- the record's parse starts with the tower prefix and three absorbs
  have he : Link.stpsOps Z = Link.stpsOps Zp ++ (Link.stpsOps ((lPre Tl rt b).take 3)
      ++ Link.stpsOps ((lPre Tl rt b).drop 3 ++ X)) := by
    rw [hZ, hrec, ← Link.stpsOps_append ((lPre Tl rt b).take 3), ← List.append_assoc ((lPre Tl rt b).take 3),
      List.take_append_drop, Link.stpsOps_append]
  obtain ⟨Z1, hZ1⟩ := pfx_of_parse _ Z Zp ((lPre Tl rt b).take 3) _ hokZ hokp trivial he
  have hgate := BatGtS.gate_SE2 (Lq := Lq) (hL20 := hL20) (cfg := cfg) (hhf := hhf) (sJ := sJ) (decOut := decOut)
    (d0 := d0) (o0 := o0) hL64 nE cfg.P₀.blockKey nT dT dA dP G P T k.1 k.2 (fun _ => false) (fun _ => rfl) cfg.key
  rw [hZ1] at hZ hokZ
  have hrec' : ((vOCSE2 cfg Lq sJ decOut d0 o0 nE cfg.P₀.blockKey nT dT dA dP (P.run G)).run G).2.getD k.1 []
      = Link.stpsOps ((Zp ++ (lPre Tl rt b).take 3) ++ Z1) := hZ.symm
  rw [← hZ] at hlen
  rw [hrec'] at hfitR
  have hs3 : (lPre Tl rt b).take 3 = [_, _, _] := rfl
  have hsp : Link.stpsOps ((Zp ++ (lPre Tl rt b).take 3) ++ Z1)
      = Link.stpsOps Zp ++ Link.stpsOps (lPre Tl rt b ++ X) := by
    rw [hZ, hrec, Link.stpsOps_append]
  unfold SolLatHeadsS.laterHeads SolPosListS.stepsS
  exact SBLhB.chain_rung (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.P₀.blockKey (Or.inr rfl)
    SolLatHeadsS.sHd (SolLatHeadsS.a2 - 1) SolLatHeadsS.itemCap SolLatHeadsS.headCap cfg.key (jpS cfg sJ)
    (nBS cfg sJ) (BatHdS.loGS cfg sJ) (BatHdS.hiGS cfg sJ) o0 k.1 _ st hinj hst towerDom
    (by have h := hst .tower; rw [hc] at h; exact h) hLT .tower hc G _ _ hgate hrec' hokZ hfitR
    (by rw [List.length_append, hZp, hs3]; rfl)
    (by rw [Link.stpsOps_append, List.length_append, hZo, hs3]; rfl)
    (le_trans (len_le_ops _ 0 _ hokZ) (le_of_le_of_eq hlen rfl)) (le_of_le_of_eq hlen rfl) _ _ hsp

end AtS

/-! ## Non-vacuity -/

/-- `SBLhB`'s (a two-step list splits as one step and one step; failure control at the wrong count). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBLhB.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBLhB.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLhS
