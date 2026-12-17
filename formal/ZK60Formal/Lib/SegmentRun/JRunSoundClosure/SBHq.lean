/-
Profile J v2 (D109), lane J7b, the census data `co` at S, item 2: **the census later-facts provider `hFCen`**
(`SBCz2.J7CenOpZ2.hFCen`'s body) outside the recording guard `SBUz2.XcZ2`, for every prover.

* **`hFCenG`**: on every oracle outside `XcZ2`, for every trace of the rule-`lrV2` run whose joint attachment decodes
  to `(fr, tail)` with the joint bind, first rung, both replays and the BASE check accepted and both rungs pinned,
  `Nonempty (LaterFactsESG ..)` at the census window's reader parameters: the first-rung reader `SBHrC.jfJC`, the
  statement reader `SBXn.childXH 8`, the census rule `SBZc.WfC`, the offsets of `SBZo`, the labelled census terms
  `SBLb.tsLCL (A.bind (RbC2 ..)) (forestJ1 kJ hLJ) sJ 1` of the window's own log (ruling (b) on FINDING J7b-hR1),
  and the root readers and later verifier of `SBRq`. Fields: `first` / `chain` from `SBLc.lcfC` (its reader fact `hR`
  from `SBAr.hR_C`, the bind at the site count `54`), `roots` from `SBRq.rootsC` at `SBRq.jdF_of_trace`.

Premises: public facts (the fits, the census child absorbs' fit `hfitC`, the leaf contract `ac`, the authenticator's
keys `hau`, the instance pins `hkJ`, `htg`, `hnL`, the replay's keys `hPreK`, the replay's output on a trace `hP2`,
the window's heads `hWd`), `A.Bounded qa`. None carries a conclusion; at S each is a gated provider (`SBCoT`,
`SBPq.kcS2_hPreM`, `SBPe.auK_leaf`, `SBSz.hfitC_S`, `FinalCSJ2`'s pins, `SBWz.wCenZ`).

No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the joint site count is `54` and `SBRq`'s fixture; failure control: a
count of `53` is not the site count.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRq
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBAr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCz2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBHq

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound
open ZK60.ProtocolClassify ZK60.Exec.StageV
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (forestJ1 R_J Ks_J jointChildOps jointOpening_start_noLink
  projectWide_site_props exists_mem_zipIdx_of_mem)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 replayR verifyBaseR firstJointR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXm (LaterFactsESG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXn (childXH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz2 (XcZ2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 JRec RbC2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC stC stC_inj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (nsCen WfC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBWs (hdCS hWCS hW64CS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHrC (jfJC jfBatLabC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLb (tsLCL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLc (a3FC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRq (VxF rWF r3fF rBfF rMfF)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JHonest.WideExec (projectWide)

/-- The joint site count. -/
theorem sites_54 : ZK60.J.sites = 54 := by decide

section Main

variable {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
  (hn : 0 < sJ.width) (hnQ : sJ.checks ≤ idxCnt sJ.checks sJ.checks * 4) (e B wT : ℕ)
  (datB : List (QB L × Dig) → List (TItem × Dig) →
      ZK60.B6b.BindData K' (Fin (2 ^ sJ.codeLog)) (Fin (sJ.width + sJ.pads)) (Fin wT) sJ.rowVars)
  (uB : List (QB L × Dig) → List (TItem × Dig) → Fin (2 ^ sJ.codeLog) → K')
  (gYP : List (QB L × Dig) → List UInt8 → ℕ → K')
variable {PB : Type} {Vi : IncV} {p : RtPart}

/-- **THE CENSUS LATER-FACTS PROVIDER, OUTSIDE `XcZ2`, FOR EVERY PROVER** (`J7CenOpZ2.hFCen`'s body at the census
window's reader parameters; `Rf G` is the window forest's log, appended after the recording replay's). -/
theorem hFCenG (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (h64 : 64 ≤ L)
    (hL2 : 32 + 8 * s2J.lanes ≤ L) (hL3 : 32 + 8 * s3J.lanes ≤ L) (hLB : 32 + 8 * sBJ.lanes ≤ L)
    (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (hfitC : ∀ (key' root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key' shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    (lo : LeafOC lrV2 L) {oq : OqF L} (ac : AuContract (auLeaf lo.oc) lrV2 oq)
    (key : Option Dig) (domain : List UInt8) {Hdr : Type} (Vs : ClsStmt Hdr → WireVerify.PublicInstance PB)
    (base : Entry (WireVerify.Layout PB)) (hw : Hdr → ClsHdrW)
    (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p)
    (tg : Role → MTag) (nL : ℕ)
    (hkJ : ∀ s, (Vs s).jointKey = kJ) (htg : ∀ s, (Vs s).tags = tg) (hnL : ∀ s, (Vs s).nttLog = nL)
    (hau : SBFa.AuK (KsC kJ) (auLeaf lo.oc) tg)
    (P2 : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option PreOut2))
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa)
    (rt : List (QB L × Dig) → Option Dig)
    (hPreK : ∀ G, ∀ e ∈ ((P2 (A.run G)).runLog G).2, e.1.1 ≠ some kJ)
    (hP2 : ∀ G (T : RunTrace (iEH (entryAt base domain key hw (A.run G).1) G)
          (iRL lrV2 (Vs (A.run G).1) (Ics (A.run G).1) G) (iB (Vs (A.run G).1) G) (iI (Vs (A.run G).1) G)
          (iBTL lrV2 (Vs (A.run G).1) G) (iJTL lrV2 (Vs (A.run G).1) G) blocks ((advF A).run G))
        (fr : LaterP) (tail : LaterTail),
        decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
        (P2 (A.run G)).run G = some (T.tr2, T.root, T.wc, fr, tail))
    (Wd : Wins Unit Unit (ItF R_J (KsC kJ) L) (QB L) Dig ((ClsStmt Hdr × List (List UInt8)) × SBRb.RbOut × JRec))
    (hWd : ∀ G, Wd.heads () ((A.bind (RbC2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo)).run G)
      = hdCS L kJ ((RbC2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo (A.run G)).run G))
    (Rf : (QB L → Dig) → List (QB L × Dig)) :
    ∀ G, ¬ XcZ2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo A qa rt G →
    ∀ (fr : LaterP) (tail : LaterTail) (trial child : Tr) (ws : List Fp2) (b2 b3 bB : Batch) (terminal : Tr)
        (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2))
        (T : RunTrace (iEH (entryAt base domain key hw (A.run G).1) G) (iRL lrV2 (Vs (A.run G).1) (Ics (A.run G).1) G)
          (iB (Vs (A.run G).1) G) (iI (Vs (A.run G).1) G) (iBTL lrV2 (Vs (A.run G).1) G) (iJTL lrV2 (Vs (A.run G).1) G)
          blocks ((advF A).run G)),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      bindJoint (liftH G) (Vs (A.run G).1).jointKey shield3bOutJointGeo ZK60.J.sites T.tr2 T.root T.wc
        = some (trial, child, ws) →
      firstJointR lrV2 (liftH G) (Vs (A.run G).1).tags
        (attachmentCfg (Vs (A.run G).1).jointKey (Vs (A.run G).1).nttLog) T.wc child ws T.root fr = some b2 →
      replayR lrV2 (liftH G) tg nL ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
      replayR lrV2 (liftH G) tg nL ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
      verifyBaseR lrV2 (liftH G) tg sBJ tail.third.nextRoot bB tail.base = some terminal →
      PinR lrV2 (liftH G) tg ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second ptarget2 gens2 →
      PinR lrV2 (liftH G) tg ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third ptarget3 gens3 →
      Nonempty (LaterFactsESG (xF := childXH 8 (WfC (nsCen shield3bOutJointGeo.later)))
        (jfJC U hbij sJ hn hnQ sJ.maskWords e sJ.rowVars B wT (WfC (nsCen shield3bOutJointGeo.later))
          8 9 (some kJ) id datB uB gYP) a3FC (jfBatLabC (some kJ)) nL sJ sJ.maskWords
        (tsLCL (K := K') (Qc := Fin wT)
          (A.bind (RbC2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo)) (forestJ1 kJ hLJ) sJ 1
          (((advF A).runLog G).2
            ++ (((RbC2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo (A.run G)).runLog G).2
              ++ Rf G)))
        s2J s3J sBJ L R_J (KsC kJ) (fun _ => 0) (stC kJ hLJ) (stC_inj kJ hLJ) (fun _ => jointOpening_start_noLink)
        (WfC (nsCen shield3bOutJointGeo.later)) hWCS hW64CS tg h64 hL2 hL3 hLB hLm (some kJ) (some kJ)
        SBZo.a2C (SBZo.b2aC shield3bOutJointGeo.later) (SBZo.a3C shield3bOutJointGeo.later)
        (SBZo.b3aC shield3bOutJointGeo.later) (SBZo.aBC shield3bOutJointGeo.later)
        (SBZo.aPC shield3bOutJointGeo.later) Wd ()
        ((A.bind (RbC2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo)).run G) (advF A)
        (VxF tg L h64 hL2 hL3 hLB hLm) rWF r3fF rBfF rMfF fr.nextRoot b2 tail b3 bB ptarget2 ptarget3 gens2 gens3 G) := by
  intro G hnx fr tail trial child ws b2 b3 bB terminal ptarget2 ptarget3 gens2 gens3 T hJ hb hf h2 h3 hB hp2 hp3
  have hP := hP2 G T fr tail hJ
  have he : projectWide T.c = some T.wc := T.heval
  obtain ⟨hwl, hwp⟩ := projectWide_site_props he
  have hwc : T.wc.length = 54 ∧ ∀ c ∈ T.wc, c.terms.length ≤ 3 :=
    ⟨hwl, fun c hc => by
      obtain ⟨i, hi⟩ := exists_mem_zipIdx_of_mem T.wc 0 c hc
      exact (hwp (c, i) hi).2.2.2.1⟩
  rw [hkJ] at hb
  rw [htg, hkJ, hnL] at hf
  have hb54 : bindJoint (liftH G) kJ shield3bOutJointGeo 54 T.tr2 T.root T.wc = some (trial, child, ws) :=
    sites_54 ▸ hb
  have hlog : ((advF A).runLog G).2
      ++ (((RbC2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo (A.run G)).runLog G).2 ++ Rf G)
      = ((A.bind (RbC2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo)).runLog G).2 ++ Rf G := by
    rw [RootFS.advF_runLog, OC.runLog_bind, List.append_assoc]
  have hR := SBAr.hR_C (by omega) hLJ (forestJ1 kJ hLJ) (fun _ _ => ⟨rfl, rfl⟩) () kJ rfl (auLeaf lo.oc) tg
    (attachmentCfg kJ nL) nL P2 A qa hA rt G hnx (hPreK G) (T.tr2, T.root, T.wc, fr, tail) hP T.c he trial child ws
    hb54 sJ (Rf G) (K := K') (Qc := Fin wT)
  rw [← hlog] at hR
  obtain ⟨fv, ⟨ch⟩⟩ := SBLc.lcfC (U := U) (hbij := hbij) (G := G) (kJ := kJ) (hLJ := hLJ) (hn := hn) (hnQ := hnQ)
    (e := e) (B := B) (wT := wT) (datB := datB) (uB := uB) (gYP := gYP) hL20 hL64 hfitC lo ac tg nL nL P2 (A.run G)
    T.tr2 T.root T.wc fr tail hP hwc trial child ws b2 b3 bB terminal ptarget2 ptarget3 gens2 gens3 hb hf h2 h3 hB hp2
    hp3 hau _ hR Wd _ (hWd G)
  exact ⟨⟨fv, ch, SBRq.rootsC tg h64 hL2 hL3 hLB hLm (advF A) G fr tail
    (SBRq.jdF_of_trace key domain base hw (A.run G).1 (Vs (A.run G).1) (Ics (A.run G).1) G _ T fr tail hJ)⟩⟩

end Main

/-! ## Non-vacuity -/

/-- **The joint site count is `54`** (the bind's count in `hFCenG`) and `SBRq`'s fixture holds; failure control: `53`
is not the site count. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 54
  honestAccepts n := ZK60.J.sites = n ∧ ZK60.J.sites ≠ 53 ∧ SBRq.nonVacuitySpec.honestAccepts ([1, 2, 3], [4, 5])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(54 : ℕ), rfl, sites_54, by rw [sites_54]; decide,
    SBRq.jAtt_of_sfx 3 2 _ [1, 2, 3] [4, 5] (List.suffix_append [9] _) rfl rfl, rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBHq
