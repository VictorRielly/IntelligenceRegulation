/-
Profile J v2 (D109), lane J7b, the census data `co`, item 3 (generic part): **`SBCz2.J7CenOpZ2` assembled at the
census window, for every prover**, from the run's replay facts only.

* **`coG`**: the census data on the recording census replay at the leaf authenticator `auLeaf lo.oc`, the joint
  configuration `attachmentCfg kJ nL`, the census window `SBWz.wCenZ` (first-rung reader `SBHrC.jfJC` at `e := 0`,
  `B := 0`, `wT := 1`, zero bind data, the statement reader `SBXn.childXH 8`, the census rule `SBZc.WfC`, offsets
  `SBZo`, heads `SBWs.hdCS`), the labelled census terms `SBLb.tsLCL (A.bind (RbC2 ..)) (forestJ1 kJ hLJ) sJ 1` (ruling
  (b) on FINDING J7b-hR1), the listed census chain `rep := SBPe.repC` (ruling (a) on FINDING J7b-hd1), one length cap
  `SBHl.lJS`, the charge `BCen := 2·bCenJ s2J s3J (capLJ·uJ)`, the later verifier and readers of `SBRq`, and
  `hFCen := SBHq.hFCenG`.

Premises (all public facts on the run's replay or the deployed geometry, each a gated provider at S, `SBCqS`): the
fits, `|K'| = p²`, the instance pins, the authenticator's keys, the leaf contract, the replay `P2`'s facts (`hPre`,
`hPre_no_trace`, `hPreM`, `hPreW` at `rt`, `hPreK`, `hPreT`, its output on a trace `hP2`, the recording budget
`hRbB`), the length cap's verifier budget `hJ`, `A.Bounded qa`. None carries a conclusion.

No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBHq`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHq
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBWs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBWb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBSz
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCq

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins forestOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (forestJ1 R_J Ks_J jointChildOps jointOpening_start_noLink
  noCollB traceBindAbs traceFirstFromSq)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ hnJ hqJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J hqBJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (xLatS xLatUS xPair0S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredWR (PredWR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXn (childXH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 JRec RbC2 preOf jVerT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC stC stC_inj forestC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (nsCen WfC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZo (a2C b2aC a3C b3aC aBC aPC sHdC nHC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBWs (hdCS hWCS hW64CS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHrC (jfJC jfBatLabC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLb (tsLCL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLc (a3FC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHl (lJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRq (VxF rWF r3fF rBfF rMfF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCz2 (J7CenOpZ2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenWinJ (chsCenJ bCenJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad capLJ bLJ)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open scoped ENNReal

/-- The census rule at the joint geometry. -/
noncomputable abbrev WcJ : UInt64 → ℕ := WfC (nsCen shield3bOutJointGeo.later)

section Main

variable {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} {PB : Type} {Vi : IncV} {p : RtPart}

/-- The census first-rung reader (`e := 0`, `B := 0`, `wT := 1`, zero bind data). -/
noncomputable abbrev JcG (kJ : Dig) :=
  jfJC U hbij sJ hnJ hqJ sJ.maskWords 0 sJ.rowVars 0 1 WcJ 8 9 (some kJ) id
    (fun (_ : List (QB L × Dig)) _ => ⟨fun _ _ _ => 0, fun _ => 0, fun _ _ => 0⟩) (fun _ _ _ => 0) (fun _ _ _ => 0)

/-- The recording census replay at the leaf authenticator and the joint configuration. -/
noncomputable abbrev RbG {Hdr : Type} (lo : LeafOC lrV2 L) (tg : Role → MTag) (kJ : Dig) (nL : ℕ)
    (P2 : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) :=
  RbC2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo

/-- The labelled census terms (ruling (b) on FINDING J7b-hR1). -/
noncomputable abbrev tsG {Hdr : Type} (lo : LeafOC lrV2 L) (tg : Role → MTag) (kJ : Dig) (nL : ℕ)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (P2 : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option PreOut2))
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) :=
  tsLCL (K := K') (Qc := Fin 1) (A.bind (RbG lo tg kJ nL P2)) (forestJ1 kJ hLJ) sJ 1

/-- **The census window** (`SBWz.wCenZ` at the census reader parameters). -/
noncomputable abbrev WdG {Hdr : Type} (h64 : 64 ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (hL3 : 32 + 8 * s3J.lanes ≤ L) (hLB : 32 + 8 * sBJ.lanes ≤ L) (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (lo : LeafOC lrV2 L) (tg : Role → MTag) (kJ : Dig) (nL : ℕ)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (P2 : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option PreOut2))
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) :=
  SBWz.wCenZ U hbij (childXH 8 WcJ) (JcG (L := L) U hbij kJ) a3FC (jfBatLabC (some kJ)) nL sJ sJ.maskWords
    (tsG (K' := K') lo tg kJ nL hLJ P2 A)
    s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J (ljRad s2J) (ljRad s3J) (2 ^ s2J.codeLog) (2 ^ s3J.codeLog) WcJ a2C
    (b2aC shield3bOutJointGeo.later) (a3C shield3bOutJointGeo.later) (b3aC shield3bOutJointGeo.later) (some kJ)
    (ljRad sBJ) hqBJ (2 ^ sBJ.codeLog) (ljRad sBJ) (aBC shield3bOutJointGeo.later) (aPC shield3bOutJointGeo.later)
    (fun _ => true) (fun _ => keyBytes (some kJ) ++ ascii "b6b-base-targets") (fun _ => True) (fun _ => true)
    (fun _ => keyBytes (some kJ) ++ ascii "b6b-base-masked-pads") (advF A)
    (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) (fun _ _ => 0)
    (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) (fun _ => 0)
    (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) (fun _ _ => 0)
    (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) (fun _ => 0)
    (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) (fun _ => 0)
    (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) (fun _ => 0)
    R_J (KsC kJ) (fun _ => 0) () (some kJ) (((capLJ : ℕ) : ℝ≥0∞) * uJ) sHdC
    (hdCS (σ := ClsStmt Hdr × List (List UInt8)) L kJ)

set_option linter.defProp false in
/-- **THE CENSUS DATA ON THE RECORDING CENSUS REPLAY, ASSEMBLED** (generic in the run's replay facts). -/
noncomputable def coG (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (h64 : 64 ≤ L)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (hr : 32 + 8 * ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (hL3 : 32 + 8 * s3J.lanes ≤ L) (hLB : 32 + 8 * sBJ.lanes ≤ L) (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (hcardK : Fintype.card K' = gP ^ 2)
    (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    {Hdr : Type} (Vs : ClsStmt Hdr → WireVerify.PublicInstance PB) (base : Entry (WireVerify.Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p)
    (tg : Role → MTag) (kJ : Dig) (nL : ℕ)
    (hkJ : ∀ s, (Vs s).jointKey = kJ) (htg : ∀ s, (Vs s).tags = tg) (hnL : ∀ s, (Vs s).nttLog = nL)
    (lo : LeafOC lrV2 L) {oq : OqF L} (ac : AuContract (auLeaf lo.oc) lrV2 oq)
    (hau : SBFa.AuK (KsC kJ) (auLeaf lo.oc) tg)
    (bJ : ℕ) (hJ : ∀ sites child ws root fr tl,
      (jVerT (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL shield3bOutJointGeo sites child ws root fr tl).Bounded bJ)
    (hbJ : 8 + bJ ≤ lJS)
    (P2 : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option PreOut2))
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa)
    (qPre : ℕ) (hPre : ∀ o, (P2 o).Bounded qPre) (hqPre : qPre ≤ 2 ^ 25)
    (hNT : ∀ o G t (ht : t < ((preOf P2 o).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((preOf P2 o).runLog G).2.take t) = true →
      ((preOf P2 o).runLog G).2[t].1 ∉ (P ++ ((preOf P2 o).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) kJ hLJ) (P ++ ((preOf P2 o).runLog G).2.take t) ((preOf P2 o).runLog G).2[t].1
        = none ∧
      traceFirstFromSq kJ (forestJ1 (L := L) kJ hLJ) (P ++ ((preOf P2 o).runLog G).2.take t)
        ((preOf P2 o).runLog G).2[t].1 = none)
    (hPreM : ∀ s G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
        (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      (preOf P2 (s, (advF A).run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (rt : List (QB L × Dig) → Option Dig)
    (hPreW : ∀ s G, (A.run G).1 = s →
      ∀ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
        (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      ¬ PredWR qa rt (((advF A).bind (fun fs => preOf P2 (s, fs))).runLog G).2 →
      Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          (((advF A).bind (fun fs => preOf P2 (s, fs))).runLog G).2 fr.nextRoot =
        Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          ((advF A).runLog G).2 fr.nextRoot)
    (hPreK : ∀ b G, ∀ e ∈ ((preOf P2 b).runLog G).2, e.1.1 ≠ some kJ)
    (hPreT : ∀ b G x, (preOf P2 b).run G = some x → x.1.key ≠ some kJ)
    (hP2 : ∀ G (T : RunTrace (iEH (entryAt base domain key hw (A.run G).1) G)
          (iRL lrV2 (Vs (A.run G).1) (Ics (A.run G).1) G) (iB (Vs (A.run G).1) G) (iI (Vs (A.run G).1) G)
          (iBTL lrV2 (Vs (A.run G).1) G) (iJTL lrV2 (Vs (A.run G).1) G) blocks ((advF A).run G))
        (fr : LaterP) (tail : LaterTail),
        decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
        (P2 (A.run G)).run G = some (T.tr2, T.root, T.wc, fr, tail))
    (bV : ℕ) (hRbB : ∀ b, (RbC2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo b).Bounded bV)
    (hbV : bV ≤ 2 ^ 26) :
    J7CenOpZ2 L U hbij h64 hLJ key domain hL hr hL2 hL3 hLB hLm Vs base hw Ics tg kJ nL (auLeaf lo.oc)
      (attachmentCfg kJ nL) P2 A qa where
  qPre := qPre
  hPre := hPre
  hqPre := hqPre
  hPre_no_trace := hNT
  hPreM := hPreM
  rt := rt
  hPreW := hPreW
  hL64 := hL64
  hPreK := hPreK
  hPreT := hPreT
  hfitC := SBSz.hfitC_S (by omega) kJ
  bV := bV
  hRbB := hRbB
  hbV := hbV
  μ := Fin (sJ.width + sJ.pads)
  ν := ℕ
  Qc := Fin 1
  M₁ := List UInt8
  M₂ := List UInt8
  SxF := List (TItem × Dig)
  Q := QB L
  xF := childXH 8 WcJ
  Jc := JcG U hbij kJ
  a₃F := a3FC
  labF := jfBatLabC (some kJ)
  mw := sJ.maskWords
  tsL := tsG (K' := K') lo tg kJ nL hLJ P2 A
  WfCen := WcJ
  a2 := a2C
  b2a := b2aC shield3bOutJointGeo.later
  a3 := a3C shield3bOutJointGeo.later
  b3a := b3aC shield3bOutJointGeo.later
  kk := some kJ
  aB := aBC shield3bOutJointGeo.later
  aP := aPC shield3bOutJointGeo.later
  hasMsgB _ := true
  labB _ := keyBytes (some kJ) ++ ascii "b6b-base-targets"
  relB _ := True
  hmP _ := true
  labP _ := keyBytes (some kJ) ++ ascii "b6b-base-masked-pads"
  dVr _ _ := 0
  dur _ := 0
  dVn _ _ := 0
  dun _ := 0
  dDn _ := 0
  dMn _ := 0
  offCen _ := 0
  hWCen := hWCS
  hW64Cen := hW64CS
  sHd := sHdC
  nH := nHC shield3bOutJointGeo.later
  WdCen := WdG U hbij h64 hL2 hL3 hLB hLm lo tg kJ nL hLJ P2 A
  hdCen := hdCS L kJ
  chsCen := chsCenJ R_J (KsC kJ) () (hdCS L kJ)
  hp := rfl
  heF := HEq.rfl
  hm2 := SBHrC.jfJC_m2 ..
  ht0 := by show 0 < sJ.checks; decide
  ho0 := (SBWs.ofs_S).2.1
  ho1 := (SBWs.ofs_S).2.2.1
  ho2 := (SBWs.ofs_S).2.2.2.1
  ho3 := (SBWs.ofs_S).2.2.2.2.1
  ho4 := (SBWs.ofs_S).2.2.2.2.2
  h9 := (SBWs.ofs_S).1
  hM0 := rfl
  hl0 := rfl
  hmP0 := rfl
  hlP := rfl
  hs0 := by decide
  a₁ := 8
  hts := SBLb.tsFrozenG_censusL _ (forestJ1 kJ hLJ) sJ 1 8 (by norm_num) WcJ R_J (KsC kJ) (stC kJ hLJ)
    (stC_inj kJ hLJ) (fun _ => jointOpening_start_noLink) (fun _ => 0) WcJ hWCS hW64CS
  ha1 := by have := (SBWs.ofs_S).1; omega
  hshCen := SBWs.hshCS L kJ
  hhbCen := SBWs.hhbCS L kJ
  hwinCen := SBWz.wCenZ_is (hc := rfl) ..
  hchsCen o := ⟨hdCS L kJ o, List.mem_singleton_self _, List.prefix_refl _⟩
  ℓCen := lJS
  hℓCen := SBWs.hlCen_S L kJ
  nVCen := nHC shield3bOutJointGeo.later + 1
  hnVCen := SBWs.hnVCen_S L kJ
  BCen := 2 * bCenJ s2J s3J (((capLJ : ℕ) : ℝ≥0∞) * uJ)
  rep G := SBPe.repC kJ (fun _ => 0)
    ((A.bind (RbC2 (auLeaf lo.oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo)).run G)
  hℓr := SBHl.hlr_C kJ (fun _ => 0) hWCS hW64CS (by omega) hL64 rfl (SBSz.hfitC_S (by omega) kJ) (auLeaf lo.oc) tg
    hau (attachmentCfg kJ nL) nL P2 A bJ hJ lJS hbJ
  hposE := SBPe.hposE_C kJ hLJ (fun _ => 0) hWCS hW64CS (by omega) hL64 rfl (SBSz.hfitC_S (by omega) kJ)
    (auLeaf lo.oc) tg hau (attachmentCfg kJ nL) nL P2 A _ lJS
  hrep := SBPe.hrep_C kJ hLJ (fun _ => 0) hWCS hW64CS (by omega) hL64 rfl (SBSz.hfitC_S (by omega) kJ)
    (auLeaf lo.oc) tg hau (attachmentCfg kJ nL) nL P2 A
  hBCen := SBWb.hBCen_C kJ (fun _ => 0) (forestC kJ hLJ) (stepsF R_J (KsC kJ) L (fun _ => 0) WcJ hWCS hW64CS)
    (WdG U hbij h64 hL2 hL3 hLB hLm lo tg kJ nL hLJ P2 A) (bCenJ s2J s3J (((capLJ : ℕ) : ℝ≥0∞) * uJ))
    (fun G l => SBWz.wCenZ_bndL (hcap := LaterCodeJ.hcapJ hcardK) (G := G) (l := l) ..) (hdCS L kJ)
    (fun G => (A.bind (RbG lo tg kJ nL P2)).run G) (fun G => (A.bind (RbG lo tg kJ nL P2)).run G)
  βCen := Unit
  Vx := VxF tg L h64 hL2 hL3 hLB hLm
  rW := rWF
  r3f := r3fF
  rBf := rBfF
  rMf := rMfF
  TV := qa + ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl.nVL s2J s3J sBJ
  hCmV := SBRq.hCmV_F tg h64 hL2 hL3 hLB hLm A qa hA
  hFCen G _ _ hnx fr tail trial child ws b2 b3 bB terminal ptarget2 ptarget3 gens2 gens3 T hJ' hb hf _ h2 h3 hB hp2
      hp3 :=
    SBHq.hFCenG U hbij kJ hLJ hnJ hqJ 0 0 1 (fun _ _ => ⟨fun _ _ _ => 0, fun _ => 0, fun _ _ => 0⟩)
      (fun _ _ _ => 0) (fun _ _ _ => 0) hL20 hL64 h64 hL2 hL3 hLB hLm (SBSz.hfitC_S (by omega) kJ) lo ac key domain
      Vs base hw Ics tg nL hkJ htg hnL hau P2 A qa hA rt
      (fun G e he => hPreK (A.run G) G e (by rw [SBRb2.preOf_log]; exact he)) hP2
      (WdG U hbij h64 hL2 hL3 hLB hLm lo tg kJ nL hLJ P2 A) (fun G => by rw [OC.run_bind]; rfl)
      (fun G => ((forestOC (forestC kJ hLJ) (stepsF R_J (KsC kJ) L (fun _ => 0) WcJ hWCS hW64CS)
        (chsCenJ R_J (KsC kJ) () (hdCS L kJ) ((A.bind (RbG lo tg kJ nL P2)).run G))).runLog G).2) G hnx fr tail trial child ws b2 b3 bB terminal ptarget2 ptarget3 gens2
      gens3 T hJ' hb hf h2 h3 hB hp2 hp3
  hBle := SBWs.hBle_S
  hnV62 := SBWs.hnV62_S
  hTV := SBRq.hTV_F qa

end Main

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBHq.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBHq.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCq
