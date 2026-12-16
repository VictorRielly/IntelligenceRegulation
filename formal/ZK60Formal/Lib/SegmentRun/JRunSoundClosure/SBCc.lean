/-
Profile J v2 (D109), lane J7b, the later-facts provider (`SBXm.LaterFactsESG`), part 4: **the census window chain's
reading, cut at the rungs** (`LaterChainFactsG.hτC` and `hτR` at the census).

* **`tauC`**: on an accepting recording census replay at S's census rule (offset `0`), the census window chain over
  the heads `SBWs.hdCS`, read through `toTFK`, is the keyed trace of the child's header absorbs and the first rung
  (from the joint opening), then W2's rung trace from `b2.tr`, W3's from `b3.tr` and BASE's from `b4.tr`: the
  `pre ++ (K2 ++ (K3 ++ KB))` cut of `LaterChainFactsG`, given the transcript chain `child`, `b2.tr`, `b3.tr`,
  `b4.tr` (`SBBp.bridgeC`'s).

Premises: the run's own equations (the recording replay's output, the record's operations and transcripts, the
accepting record) and public facts (`2^20 ≤ L < 2^64`, the joint child's absorbs fit). None carries a conclusion.
No probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBTc`'s (the trace of an empty operation list is empty and of a
one-absorb list has one entry; failure control: the two lengths differ).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBBp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBGd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBWs
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCc

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (jVerT JRec PreOut2 RbC2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRec (fjStpsC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHdC (cenOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (Zc nsCen WfC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC stC stC_inj forestC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBWs (hdCS hWCS hW64CS)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointChildOps jointChildOps_length R_J jointOpening_start_noLink)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps rsL lt3Stps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)

section Tau

variable {L : ℕ} (G : QB L → Dig) (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)

/-- **THE CENSUS WINDOW CHAIN'S READING, CUT AT THE RUNGS**: on an accepting recording census replay the chain over
the census heads (S's rule, offset `0`) read through `toTFK` is the keyed trace of the child's header absorbs and
the first rung from the joint opening, then W2's rung from `b2.tr`, W3's from `b3.tr` and BASE's from `b4.tr`. -/
theorem tauC (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ) {σ : Type}
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (b : σ × List (List UInt8))
    (x : Tr × Dig × List SiteJ × LaterP) (z : Tr × Tr × List Fp2) (key : Dig) (hk : x.1.key = some key)
    (tl : LaterTail) (t' : Tr)
    (hRb : (RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G
      = (b, some (x, some z), (jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run G))
    (hacc : ((jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run G).1 = some t')
    (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (b2 b3 b4 : Batch)
    (pt2 pt3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2))
    (hops : cenOps kJ shield3bOutJointGeo ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)
      = Link.stpsOps (Zc kJ key shield3bOutJointGeo x.2.1 z.1 ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2 gens3))
    (hch : z.2.1 = runOps (liftH G) (Tr.newKeyed (liftH G) (ascii jointOpening) (some kJ))
      (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1))
    (hb2 : b2.tr = runOps (liftH G) z.2.1 (Link.stpsOps (fjStpsC ms rs w2 tgt pt gens)))
    (hb3 : b3.tr = runOps (liftH G) b2.tr (Link.stpsOps (lStps ⟨shield3bOutJointGeo.later.w2,
      shield3bOutJointGeo.later.w3⟩ w2 b2 tl.second (idxCnt shield3bOutJointGeo.later.w2.checks
        shield3bOutJointGeo.later.w2.checks) pt2 gens2 (1 + 2 * shield3bOutJointGeo.later.w2.checks))))
    (hb4 : b4.tr = runOps (liftH G) b3.tr (Link.stpsOps (lStps ⟨shield3bOutJointGeo.later.w3,
      shield3bOutJointGeo.later.w4⟩ tl.second.nextRoot b3 tl.third (idxCnt shield3bOutJointGeo.later.w3.checks
        shield3bOutJointGeo.later.w3.checks) pt3 gens3 (1 + 2 * shield3bOutJointGeo.later.w3.checks)))) :
    (((forestC kJ hLJ).toEnc ()).chainFrom G []
        ((hdCS L kJ ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)).flatMap
          (stepsF R_J (KsC kJ) L (fun _ => 0) (WfC (nsCen shield3bOutJointGeo.later)) hWCS hW64CS).items)).map
        (toTE (toTFK R_J (KsC kJ) L (fun _ => 0)))
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) (ascii jointOpening) (some kJ))
            (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1 ++ Link.stpsOps (fjStpsC ms rs w2 tgt pt gens))).map
            (keyE (some kJ) (fun _ => 0))
        ++ ((opTrace (liftH G) b2.tr (Link.stpsOps (lStps ⟨shield3bOutJointGeo.later.w2,
              shield3bOutJointGeo.later.w3⟩ w2 b2 tl.second (idxCnt shield3bOutJointGeo.later.w2.checks
                shield3bOutJointGeo.later.w2.checks) pt2 gens2 (1 + 2 * shield3bOutJointGeo.later.w2.checks)))).map
              (keyE (some kJ) (fun _ => 0))
          ++ ((opTrace (liftH G) b3.tr (Link.stpsOps (lStps ⟨shield3bOutJointGeo.later.w3,
                shield3bOutJointGeo.later.w4⟩ tl.second.nextRoot b3 tl.third
                (idxCnt shield3bOutJointGeo.later.w3.checks shield3bOutJointGeo.later.w3.checks) pt3 gens3
                (1 + 2 * shield3bOutJointGeo.later.w3.checks)))).map (keyE (some kJ) (fun _ => 0))
            ++ (opTrace (liftH G) b4.tr (Link.stpsOps (bStps shield3bOutJointGeo.later.w4 tl.third.nextRoot b4 tl.base
                (idxCnt shield3bOutJointGeo.later.w4.checks shield3bOutJointGeo.later.w4.checks)))).map
                (keyE (some kJ) (fun _ => 0)))) := by
  have hL16 : 65536 ≤ L := le_trans (by norm_num) hL20
  have hH : hdCS L kJ ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)
      = BatSZ.hdBHS R_J (KsC kJ) L (WfC (nsCen shield3bOutJointGeo.later)) (fun _ => 0) (some kJ) rfl
        (cenOps kJ shield3bOutJointGeo) ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G) := by
    rw [hRb]
    exact SBGd.hdCen_acc G kJ hWCS hW64CS (fun _ => 0) hL20 hL64 rfl au tags C nL b x z key hk tl t' hacc
  rw [hH, SBTc.forest_trace R_J (KsC kJ) L (fun _ => 0) (stC kJ hLJ) (stC_inj kJ hLJ)
    (fun _ => jointOpening_start_noLink) (some kJ) (ascii jointOpening) jointOpening_start_noLink hLJ () rfl G _ _
    (SBPe.hdC_items kJ (fun _ => 0) hWCS hW64CS hL16 hL64 rfl hfitC au tags C nL P2 b G), hops]
  have e1 : runOps (liftH G) (Tr.newKeyed (liftH G) (ascii jointOpening) (some kJ))
      (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1 ++ Link.stpsOps (fjStpsC ms rs w2 tgt pt gens)) = b2.tr := by
    rw [runOps_append, ← hch, hb2]
  simp only [Zc, Link.stpsOps_append, Link.stpsOps_opsStps]
  rw [← List.append_assoc, Block.opTrace_append (liftH G) _ (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1
      ++ Link.stpsOps (fjStpsC ms rs w2 tgt pt gens)), e1, Block.opTrace_append (liftH G) b2.tr, ← hb3,
    Block.opTrace_append (liftH G) b3.tr, ← hb4, List.map_append, List.map_append, List.map_append]

end Tau

/-! ## 2. Whole steps and offsets of the cut -/

section Cut

variable {L : ℕ} (G : QB L → Dig) (kJ key : Dig) (root : Dig) (trial : Tr) (ms : Fp2) (rs : List (Fp2 × Fp2))
  (w2 : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (b2 b3 b4 : Batch) (tl : LaterTail) (pt2 pt3 : Fp2)
  (gens2 gens3 : List (ℕ × Fp2 × Fp2))

/-- The census rule at offset `0` is the census rule. -/
theorem wfC0 (ns : List ℕ) : (fun c : UInt64 => WfC ns (c + (fun _ : Option Dig => (0 : UInt64)) (some kJ)))
    = WfC ns := funext fun c => by
  show WfC ns (c + UInt64.ofNat 0) = WfC ns c
  rw [Link.u64_add_ofNat_zero]

/-- **THE CUT'S WHOLE STEPS AND OFFSETS** (`LaterChainFactsG`'s `hpre`, `hok2`, `hok3`, `hokB`, `ha2`, `hb2`, `ha3`,
`hb3`, `haB`, `haP` at the census): at the shape's lengths, the keyed trace of the child's header absorbs and the
first rung from the joint opening is whole under the census rule; each later rung's steps (and BASE's) are whole
from its batch transcript's counter; the offsets are `SBZo`'s constants. -/
theorem cutC (h1 : rs.length = sJ.rowVars) (h2 : gens.length = sJ.checks)
    (h3 : tl.second.fold.rounds.length = shield3bOutJointGeo.later.w2.rowVars)
    (g2 : gens2.length = shield3bOutJointGeo.later.w2.checks)
    (h4 : tl.third.fold.rounds.length = shield3bOutJointGeo.later.w3.rowVars)
    (g3 : gens3.length = shield3bOutJointGeo.later.w3.checks)
    (hb2 : b2.tr = runOps (liftH G) (Tr.newKeyed (liftH G) (ascii jointOpening) (some kJ))
      (jointChildOps kJ key shield3bOutJointGeo root trial ++ Link.stpsOps (fjStpsC ms rs w2 tgt pt gens)))
    (hb3 : b3.tr = runOps (liftH G) b2.tr (Link.stpsOps (lStps ⟨shield3bOutJointGeo.later.w2,
      shield3bOutJointGeo.later.w3⟩ w2 b2 tl.second (idxCnt shield3bOutJointGeo.later.w2.checks
        shield3bOutJointGeo.later.w2.checks) pt2 gens2 (1 + 2 * shield3bOutJointGeo.later.w2.checks))))
    (hb4 : b4.tr = runOps (liftH G) b3.tr (Link.stpsOps (lStps ⟨shield3bOutJointGeo.later.w3,
      shield3bOutJointGeo.later.w4⟩ tl.second.nextRoot b3 tl.third (idxCnt shield3bOutJointGeo.later.w3.checks
        shield3bOutJointGeo.later.w3.checks) pt3 gens3 (1 + 2 * shield3bOutJointGeo.later.w3.checks)))) :
    tRem (WfC (nsCen shield3bOutJointGeo.later))
        ((opTrace (liftH G) (Tr.newKeyed (liftH G) (ascii jointOpening) (some kJ))
          (jointChildOps kJ key shield3bOutJointGeo root trial ++ Link.stpsOps (fjStpsC ms rs w2 tgt pt gens))).map
          (keyE (some kJ) (fun _ => 0))) = some 0
    ∧ Link.StpOK (fun c => WfC (nsCen shield3bOutJointGeo.later) (c + (fun _ : Option Dig => (0 : UInt64)) (some kJ)))
        b2.tr.counter (lStps ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ w2 b2 tl.second
          (idxCnt shield3bOutJointGeo.later.w2.checks shield3bOutJointGeo.later.w2.checks) pt2 gens2
          (1 + 2 * shield3bOutJointGeo.later.w2.checks))
    ∧ Link.StpOK (fun c => WfC (nsCen shield3bOutJointGeo.later) (c + (fun _ : Option Dig => (0 : UInt64)) (some kJ)))
        b3.tr.counter (lStps ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ tl.second.nextRoot b3
          tl.third (idxCnt shield3bOutJointGeo.later.w3.checks shield3bOutJointGeo.later.w3.checks) pt3 gens3
          (1 + 2 * shield3bOutJointGeo.later.w3.checks))
    ∧ Link.StpOK (fun c => WfC (nsCen shield3bOutJointGeo.later) (c + (fun _ : Option Dig => (0 : UInt64)) (some kJ)))
        b4.tr.counter (bStps shield3bOutJointGeo.later.w4 tl.third.nextRoot b4 tl.base
          (idxCnt shield3bOutJointGeo.later.w4.checks shield3bOutJointGeo.later.w4.checks))
    ∧ (jointChildOps kJ key shield3bOutJointGeo root trial ++ Link.stpsOps (fjStpsC ms rs w2 tgt pt gens)).length + 4
        = SBZo.a2C
    ∧ (Link.stpsOps (lStps ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ w2 b2 tl.second
        (idxCnt shield3bOutJointGeo.later.w2.checks shield3bOutJointGeo.later.w2.checks) pt2 gens2
        (1 + 2 * shield3bOutJointGeo.later.w2.checks))).length = SBZo.lN shield3bOutJointGeo.later.w2
    ∧ (Link.stpsOps (lStps ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ tl.second.nextRoot b3 tl.third
        (idxCnt shield3bOutJointGeo.later.w3.checks shield3bOutJointGeo.later.w3.checks) pt3 gens3
        (1 + 2 * shield3bOutJointGeo.later.w3.checks))).length = SBZo.lN shield3bOutJointGeo.later.w3
    ∧ (Link.stpsOps (rdStps (rsL tl.second (idxCnt shield3bOutJointGeo.later.w2.checks
        shield3bOutJointGeo.later.w2.checks)))).length + (lt3Stps pt2 gens2).length
        = 2 + 2 * shield3bOutJointGeo.later.w2.rowVars
          + (1 + idxCnt shield3bOutJointGeo.later.w2.checks shield3bOutJointGeo.later.w2.checks)
          + (1 + 2 * shield3bOutJointGeo.later.w2.checks)
    ∧ (Link.stpsOps (rdStps (rsL tl.third (idxCnt shield3bOutJointGeo.later.w3.checks
        shield3bOutJointGeo.later.w3.checks)))).length + (lt3Stps pt3 gens3).length
        = 2 + 2 * shield3bOutJointGeo.later.w3.rowVars
          + (1 + idxCnt shield3bOutJointGeo.later.w3.checks shield3bOutJointGeo.later.w3.checks)
          + (1 + 2 * shield3bOutJointGeo.later.w3.checks) := by
  have hok := SBZc.stpOK_Zc kJ key shield3bOutJointGeo root trial ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2
    gens3 h1 h2 h3 h4 SBZc.geoS SBZc.sumS
  unfold Zc at hok
  rw [← List.append_assoc] at hok
  have hX : jointChildOps kJ key shield3bOutJointGeo root trial ++ Link.stpsOps (fjStpsC ms rs w2 tgt pt gens)
      = Link.stpsOps (Link.opsStps (jointChildOps kJ key shield3bOutJointGeo root trial)
        ++ fjStpsC ms rs w2 tgt pt gens) := by
    rw [Link.stpsOps_append, Link.stpsOps_opsStps]
  have hc2 : b2.tr.counter = 0 + UInt64.ofNat (Link.stpsSq (Link.opsStps (jointChildOps kJ key shield3bOutJointGeo
      root trial) ++ fjStpsC ms rs w2 tgt pt gens)) := by
    rw [hb2, hX, runOps_counter, Link.opsCtr_stpsOps]
    rfl
  have hR1 := stpOK_right _ _ _ _ hok
  rw [← hc2] at hR1
  have hc3 : b3.tr.counter = b2.tr.counter + UInt64.ofNat (Link.stpsSq (lStps ⟨shield3bOutJointGeo.later.w2,
      shield3bOutJointGeo.later.w3⟩ w2 b2 tl.second (idxCnt shield3bOutJointGeo.later.w2.checks
        shield3bOutJointGeo.later.w2.checks) pt2 gens2 (1 + 2 * shield3bOutJointGeo.later.w2.checks))) := by
    rw [hb3, runOps_counter, Link.opsCtr_stpsOps]
  have hR2 := stpOK_right _ _ _ _ hR1
  rw [← hc3] at hR2
  have hc4 : b4.tr.counter = b3.tr.counter + UInt64.ofNat (Link.stpsSq (lStps ⟨shield3bOutJointGeo.later.w3,
      shield3bOutJointGeo.later.w4⟩ tl.second.nextRoot b3 tl.third (idxCnt shield3bOutJointGeo.later.w3.checks
        shield3bOutJointGeo.later.w3.checks) pt3 gens3 (1 + 2 * shield3bOutJointGeo.later.w3.checks))) := by
    rw [hb4, runOps_counter, Link.opsCtr_stpsOps]
  have hR3 := stpOK_right _ _ _ _ hR2
  rw [← hc4] at hR3
  rw [wfC0 kJ]
  refine ⟨?_, stpOK_left _ _ _ _ hR1, stpOK_left _ _ _ _ hR2, hR3, ?_, ?_, ?_, ?_, ?_⟩
  · have hL := stpOK_left _ _ _ _ hok
    rw [← wfC0 kJ] at hL
    have h0 := ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed (liftH G) (WfC (nsCen shield3bOutJointGeo.later)) (some kJ) (fun _ => 0) []
      (Tr.newKeyed (liftH G) (ascii jointOpening) (some kJ)) _ rfl hL
    rw [List.nil_append, ← hX] at h0
    exact h0
  · rw [List.length_append, jointChildOps_length, SBZo.fjOps_len, h1, h2]
    unfold SBZo.a2C SBZo.fjN
    omega
  · rw [SBOf.lStps_cnt, h3, g2]
    unfold SBZo.lN
    omega
  · rw [SBOf.lStps_cnt, h4, g3]
    unfold SBZo.lN
    omega
  · rw [SBOf.rsL_cnt, SBOf.lt3_len, h3, g2]
  · rw [SBOf.rsL_cnt, SBOf.lt3_len, h4, g3]

end Cut

/-! ## Non-vacuity -/

/-- `SBTc`'s (the trace of an empty operation list is empty and of a one-absorb list has one entry; failure control:
the two lengths differ). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBTc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBTc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCc
