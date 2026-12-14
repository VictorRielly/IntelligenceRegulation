/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-hd1, part 5: **`J7CenOpZ2`, the census data on the recording
census replay** (`SBCz.J7CenOpZ`'s twin): the window computation is the prover `A`, then `SBRb2.RbC2` (the census
replay, then the joint later verification run and recorded), so the census window's heads can be read off the
replay's own output.

* generic: **`xcZ2_prob_gen`** (the recording guard `SBUz2.XcZ2`'s probability at any budget `bV` of the recording
  replay: `(qa + bV)(3qa + 1)/2^256 + collBound (qa + bV)`), **`hposC2`** (`SBXo.hLaterJ_ASLZn`'s `hpos` at
  `Rb := RbC2 ..`: positions of the census replay part are uncharged by `SBNs.pz_RbC` from `hPreK`, `hPreT`, `hfitC`;
  positions of the verification part `extLog` are uncharged or `RepAt` the listed chains, the field `hposE`);
* **`J7CenOpZ2`**: `SBCz.J7CenOpZ` with the run's replay `P2` (every replay fact at `preOf P2`; at S
  `SBPq.preOf_PreOCS2S` makes these S's replay's facts), the recording replay's budget `bV ≤ 2^26` (at S
  `SBRb2.RbC2_bounded`, `SBRb2.bV2_room`), the listed census chain `rep` with `hℓr`, `hposE`, `hrep` (the replay's
  chain steps are freed by the listing, ruling (a)), the charge `hBCen` of `rep G ++ chsCen ..` (at S two one-chain
  listings, `SBWz.wCenZ_bnd2`, `BCen := 2·bCenJ`, `SBWz.hBle2_J`), the window over the recording output
  (`αCen := (ClsStmt Hdr × List (List UInt8)) × RbOut × JRec`), and `hFCen` asked outside `XcZ2`;
* **`J7CenOpZ2.bound`**: for `1 ≤ qa < 2^100`, the SAME right-hand side as `SBCz.J7CenOpZ.bound` (`CenZS.cenRhs qa`),
  via `prH_guard` on `XcZ2`, the first rung at `preOf P2` (`predWR_census2` lands its prediction event in `XcZ2`),
  `SBXo.hLaterJ_ASLZn` at `Rb := RbC2 ..` with `rep` and `B := BCen`, and `SBUz.cenZ_units` at `qp := bV`.

No premise carries a conclusion: every field is a fact of `P2`, of the recording replay's queries and budget, of the
census window's combinatorics, or a guarded per-run facts provider; `1 ≤ qa` is the accepted adversary-budget premise.
The constant is unchanged (the guard's budget grows to `bV`, inside `cenZ_units`' `qp ≤ 2^26` room).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBUz`'s (the guard's collision event has a member, its bound at two
queries is below `1`; control: the empty log has no collision).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCz
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBUz2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCz2

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aI aSegs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins forestOC fLen vTotF ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (noCollB traceBindAbs traceFirstFromSq forestJ1 R_J Ks_J
  jointChildOps jointOpening_start_noLink)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J hqBJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 replayR verifyBaseR firstJointR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (xLatS xLatUS xPair0S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (W2GoodJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstAS (aRS aBTS aJTS xJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenOpAS (cardK_of_bij hlink_ASa)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.LaterCodeJ (ljCodeJ hcapJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad capLJ bLJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredWR (PredWR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPw (PredWR' predWR'_prob_le_256)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC stC stC_inj forestC pz_RbC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXj (TsFrozenG ljCsFLG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXm (LaterFactsESG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXo (hLaterJ_ASLZn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXn (tsLC childXH childXH_fst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLr (tsRdS ancTs xRFrozen_oRd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz (noColl_prob cenZ_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz2 (XcZ2 predWR_census2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 preOf preOf_bounded JRec RbC2 RbC2_log extLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (chgF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstASG (hFirstJ_ASG prH_guard)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open scoped ENNReal

/-! ## 1. The recording guard's probability and the no-step property on the recording replay -/

section Gen

variable {L : ℕ} {σ : Type}

/-- **THE RECORDING GUARD'S PROBABILITY** at any budget `bV` of the recording replay. -/
theorem xcZ2_prob_gen (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (kJ : Dig) (J : JointGeo)
    (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa) (bV : ℕ)
    (hRb : ∀ b, (RbC2 au tags C nL P2 kJ J b).Bounded bV) (rt : List (QB L × Dig) → Option Dig) :
    prH (XcZ2 au tags C nL P2 kJ J A qa rt)
      ≤ (((qa + bV) * (3 * qa + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 + collBound (qa + bV) Dig := by
  have hB : (A.bind (RbC2 au tags C nL P2 kJ J)).Bounded (qa + bV) := OC.Bounded.bind hA hRb
  refine le_trans (jprH_or _ _) (add_le_add ?_ ?_)
  · exact predWR'_prob_le_256 (A.bind (RbC2 au tags C nL P2 kJ J)) qa bV hB rt
  · exact noColl_prob (A.bind (RbC2 au tags C nL P2 kJ J)) (qa + bV) hB

variable {kJ : Dig} {hLJ : (startMsg (ascii jointOpening)).length ≤ L} {W α : Type} [Fintype W]
  (Wd : Wins W Unit (ItF R_J (KsC kJ) L) (QB L) Dig α) (ℓ : ℕ)

/-- **`SBXo.hLaterJ_ASLZn`'s `hpos` AT THE RECORDING CENSUS REPLAY**: positions of the census replay part are
uncharged (`SBNs.pz_RbC` from `hPreK`, `hPreT`, `hfitC`); positions of the verification part are uncharged or
`RepAt` the listed chains (`hposE`); no counted position. -/
theorem hposC2 (hL64 : L < 2 ^ 64) (n0 : ℕ) (hin : ∀ w its, Wd.inW w its → n0 ≤ its.length) (h8 : 8 ≤ n0)
    (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (J : JointGeo)
    (A : OC (QB L) Dig (σ × List (List UInt8)))
    (hPreK : ∀ b G, ∀ e ∈ ((preOf P2 b).runLog G).2, e.1.1 ≠ some kJ)
    (hPreT : ∀ b G x, (preOf P2 b).run G = some x → x.1.key ≠ some kJ)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key J root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    (S : ZK60.Sound.Steps (ItF R_J (KsC kJ) L)) (rep : (QB L → Dig) → List (Unit × List (ItF R_J (KsC kJ) L)))
    (hposE : ∀ G t e, (extLog au tags C nL P2 kJ J (A.run G) G)[t]? = some e →
      chgF (forestC kJ hLJ) Wd ℓ ((A.runLog G).2 ++ (((RbC (preOf P2) kJ J (A.run G)).runLog G).2
          ++ (extLog au tags C nL P2 kJ J (A.run G) G).take t)) e.1 = 0
        ∨ RepAt (forestC kJ hLJ) S G (rep G) ((A.runLog G).2 ++ (((RbC (preOf P2) kJ J (A.run G)).runLog G).2
          ++ (extLog au tags C nL P2 kJ J (A.run G) G).take t)) e.1) :
    ∀ G t e, ((RbC2 au tags C nL P2 kJ J (A.run G)).runLog G).2[t]? = some e → chgF (forestC kJ hLJ) Wd ℓ
        ((A.runLog G).2 ++ ((RbC2 au tags C nL P2 kJ J (A.run G)).runLog G).2.take t) e.1 = 0
      ∨ t ∈ (fun _ => (∅ : Finset ℕ)) G ∨ RepAt (forestC kJ hLJ) S G (rep G)
        ((A.runLog G).2 ++ ((RbC2 au tags C nL P2 kJ J (A.run G)).runLog G).2.take t) e.1 := by
  intro G t e he
  rw [RbC2_log] at he ⊢
  by_cases ht : t < ((RbC (preOf P2) kJ J (A.run G)).runLog G).2.length
  · rw [List.getElem?_append_left ht] at he
    rw [List.take_append_of_le_length ht.le]
    exact Or.inl (((pz_RbC (hLJ := hLJ) Wd ℓ G hL64 n0 hin h8 (preOf P2) J (A.run G) (hPreK _ G) (hPreT _ G)
      hfitC) (A.runLog G).2 (OC.runLog_answer G A) trivial).1 t e he)
  · replace ht := Nat.le_of_not_lt ht
    rw [List.getElem?_append_right ht] at he
    rw [List.take_append, List.take_of_length_le ht]
    rcases hposE G _ e he with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

end Gen

/-! ## 2. The census data on the recording census replay -/

section Op

variable {PB : Type} {Vi : IncV} {p : RtPart}

open Classical in
/-- **THE CENSUS DATA ON THE RECORDING CENSUS REPLAY** (`SBCz.J7CenOpZ`'s twin, ruling (a) on FINDING J7b-hd1): the
run's replay `P2` returns the later tail, every replay fact is stated at `preOf P2`, the window computation is `A` then
`RbC2 au tg C nL P2 kJ shield3bOutJointGeo` (budget `bV ≤ 2^26`), the census chain is listed (`rep`), the replay's
chain steps are freed by the listing (`hposE`, `hrep`), the charge of both listings is `BCen`, and `hFCen` is asked
outside the recording guard `XcZ2`. -/
structure J7CenOpZ2 {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K']
    (L : ℕ) (U : K') (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (h64 : 64 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (hr : 32 + 8 * ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (hL3 : 32 + 8 * s3J.lanes ≤ L) (hLB : 32 + 8 * sBJ.lanes ≤ L) (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    {Hdr : Type} (Vs : ClsStmt Hdr → WireVerify.PublicInstance PB) (base : Entry (WireVerify.Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p)
    (tg : Role → MTag) (kJ : Dig) (nL : ℕ)
    (au : AuOC L) (C : JointCfg)
    (P2 : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option PreOut2))
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) : Type 1 where
  -- the run's replay (first rung, `hFirstJ_ASG`)
  qPre : ℕ
  hPre : ∀ o, (P2 o).Bounded qPre
  hqPre : qPre ≤ 2 ^ 25
  hPre_no_trace : ∀ o G t (ht : t < ((preOf P2 o).runLog G).2.length) (P : List (QB L × Dig)),
    noCollB (P ++ ((preOf P2 o).runLog G).2.take t) = true →
    ((preOf P2 o).runLog G).2[t].1 ∉ (P ++ ((preOf P2 o).runLog G).2.take t).map Prod.fst →
    traceBindAbs (forestJ1 (L := L) kJ hLJ) (P ++ ((preOf P2 o).runLog G).2.take t) ((preOf P2 o).runLog G).2[t].1
      = none ∧
    traceFirstFromSq kJ (forestJ1 (L := L) kJ hLJ) (P ++ ((preOf P2 o).runLog G).2.take t)
      ((preOf P2 o).runLog G).2[t].1 = none
  hPreM : ∀ s G
    (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
      (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
    (fr : LaterP) (tail : LaterTail),
    decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
    (preOf P2 (s, (advF A).run G)).run G = some (T.tr2, T.root, T.wc, fr)
  rt : List (QB L × Dig) → Option Dig
  hPreW : ∀ s G, (A.run G).1 = s →
    ∀ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
      (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
    (fr : LaterP) (tail : LaterTail),
    decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
    ¬ PredWR qa rt (((advF A).bind (fun fs => preOf P2 (s, fs))).runLog G).2 →
    Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
        (((advF A).bind (fun fs => preOf P2 (s, fs))).runLog G).2 fr.nextRoot =
      Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
        ((advF A).runLog G).2 fr.nextRoot
  -- the census replay's key facts (`hposC2`, through `SBNs.pz_RbC`)
  hL64 : L < 2 ^ 64
  hPreK : ∀ b G, ∀ e ∈ ((preOf P2 b).runLog G).2, e.1.1 ≠ some kJ
  hPreT : ∀ b G x, (preOf P2 b).run G = some x → x.1.key ≠ some kJ
  hfitC : ∀ (key' root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key' shield3bOutJointGeo root t,
    ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L
  -- the recording census replay's budget (at S `SBRb2.RbC2_bounded`, `SBRb2.bV2_room`)
  bV : ℕ
  hRbB : ∀ b, (RbC2 au tg C nL P2 kJ shield3bOutJointGeo b).Bounded bV
  hbV : bV ≤ 2 ^ 26
  -- the later window at the census forest
  μ : Type
  ν : Type
  Qc : Type
  M₁ : Type
  M₂ : Type
  SxF : Type
  Q : Type
  [fμ : Fintype μ]
  [fQc : Fintype Qc]
  xF : List (TItem × Dig) → Option (SxF × (Qc → K'))
  Jc : JFirst K' μ ν Qc M₁ M₂ SxF Q
  a₃F : ℕ
  labF : List UInt8
  mw : ℕ
  tsL : List (QB L × Dig) → SxF × (Qc → K') → List WTerm
  WfCen : UInt64 → ℕ
  a2 : ℕ
  b2a : ℕ
  a3 : ℕ
  b3a : ℕ
  kk : Option Dig
  aB : ℕ
  aP : ℕ
  hasMsgB : ℕ → Bool
  labB : ℕ → List UInt8
  relB : List (TItem × Dig) → Prop
  hmP : ℕ → Bool
  labP : ℕ → List UInt8
  dVr : (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K'
  dur : Fin (2 ^ s2J.codeLog) → K'
  dVn : (Fin s3J.rowVars → Bool) → Fin (2 ^ s3J.codeLog) → K'
  dun : Fin (2 ^ s3J.codeLog) → K'
  dDn : Fin (2 ^ sBJ.codeLog) → K'
  dMn : Fin (2 ^ sBJ.codeLog) → K'
  offCen : Option Dig → UInt64
  hWCen : ∀ k, 0 < WfCen k
  hW64Cen : ∀ k, WfCen k ≤ 2 ^ 64
  sHd : ℕ
  nH : ℕ
  WdCen : Wins Unit Unit (ItF R_J (KsC kJ) L) (QB L) Dig ((ClsStmt Hdr × List (List UInt8)) × SBRb.RbOut × JRec)
  hdCen : (ClsStmt Hdr × List (List UInt8)) × SBRb.RbOut × JRec → List (ItF R_J (KsC kJ) L)
  chsCen : (ClsStmt Hdr × List (List UInt8)) × SBRb.RbOut × JRec → List (Unit × List (ItF R_J (KsC kJ) L))
  hp : Jc.p = gP
  heF : HEq Jc.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij)
  hm2 : Jc.m2 = idxCnt Jc.t Jc.t
  ht0 : 0 < Jc.t
  ho0 : a2 ≤ b2a
  ho1 : b2a ≤ a3
  ho2 : a3 ≤ b3a
  ho3 : b3a ≤ aB
  ho4 : aB ≤ aP
  h9 : 9 ≤ a2
  hM0 : hasMsgB 0 = true
  hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets"
  hmP0 : hmP 0 = true
  hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads"
  hs0 : 0 < sHd
  a₁ : ℕ
  hts : TsFrozenG (xF := xF) tsL WfCen R_J (KsC kJ) offCen (stC kJ hLJ) (stC_inj kJ hLJ)
    (fun _ => jointOpening_start_noLink) hWCen hW64Cen a₁
  ha1 : a₁ ≤ a2 - 1
  hshCen : HdShape hdCen (stepsF R_J (KsC kJ) L offCen WfCen hWCen hW64Cen) sHd (a2 - 1)
  hhbCen : ∀ a, ((hdCen a).flatMap (stepsF R_J (KsC kJ) L offCen WfCen hWCen hW64Cen).items).length ≤ nH
  hwinCen : IsLWinK2 R_J (KsC kJ) (stC kJ hLJ) (some kJ) (ascii jointOpening) hLJ offCen WfCen
    (fun P' => ljCsFLG (xF := xF) U hbij Jc a₃F labF nL ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsL
      s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J (ljRad s2J) (ljRad s3J) (2 ^ s2J.codeLog) (2 ^ s3J.codeLog) WfCen
      a2 b2a a3 b3a kk (ljRad sBJ) hqBJ (2 ^ sBJ.codeLog) (ljRad sBJ) aB aP hasMsgB labB relB hmP labP (advF A)
      (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
      (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
      (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
      (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
      (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
      (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn P')
    ((ljCsFLG (xF := xF) U hbij Jc a₃F labF nL ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsL
      s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J (ljRad s2J) (ljRad s3J) (2 ^ s2J.codeLog) (2 ^ s3J.codeLog) WfCen
      a2 b2a a3 b3a kk (ljRad sBJ) hqBJ (2 ^ sBJ.codeLog) (ljRad sBJ) aB aP hasMsgB labB relB hmP labP (advF A)
      (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
      (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
      (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
      (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
      (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
      (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn []).map CSub.sk)
    (((capLJ : ℕ) : ℝ≥0∞) * uJ) sHd (a2 - 1) WdCen hdCen ()
  hchsCen : ∀ o, ∃ h0, (WdCen.root (), h0) ∈ chsCen o ∧ WdCen.heads () o <+: h0
  ℓCen : ℕ
  hℓCen : ∀ o, ∀ q ∈ chsCen o,
    (q.2.flatMap (stepsF R_J (KsC kJ) L offCen WfCen hWCen hW64Cen).items).length ≤ ℓCen
  nVCen : ℕ
  hnVCen : ∀ o, fLen (stepsF R_J (KsC kJ) L offCen WfCen hWCen hW64Cen) (chsCen o) ≤ nVCen
  BCen : ℝ≥0∞
  -- the listed census chain (ruling (a) on J7b-hd1: the replay's chain steps are freed by the listing)
  rep : (QB L → Dig) → List (Unit × List (ItF R_J (KsC kJ) L))
  hℓr : ∀ G, ∀ q ∈ rep G, (q.2.flatMap (stepsF R_J (KsC kJ) L offCen WfCen hWCen hW64Cen).items).length ≤ ℓCen
  hposE : ∀ G t e, (extLog au tg C nL P2 kJ shield3bOutJointGeo (A.run G) G)[t]? = some e →
    chgF (forestC kJ hLJ) WdCen ℓCen ((A.runLog G).2 ++ (((RbC (preOf P2) kJ shield3bOutJointGeo (A.run G)).runLog G).2
        ++ (extLog au tg C nL P2 kJ shield3bOutJointGeo (A.run G) G).take t)) e.1 = 0
      ∨ RepAt (forestC kJ hLJ) (stepsF R_J (KsC kJ) L offCen WfCen hWCen hW64Cen) G (rep G)
        ((A.runLog G).2 ++ (((RbC (preOf P2) kJ shield3bOutJointGeo (A.run G)).runLog G).2
          ++ (extLog au tg C nL P2 kJ shield3bOutJointGeo (A.run G) G).take t)) e.1
  hrep : ∀ G, ∀ q ∈ rep G, ∀ z ∈ OC.queries G (((forestC kJ hLJ).toEnc q.1).chainOC
      (q.2.flatMap (stepsF R_J (KsC kJ) L offCen WfCen hWCen hW64Cen).items)),
    z ∈ ((A.runLog G).2 ++ ((RbC2 au tg C nL P2 kJ shield3bOutJointGeo (A.run G)).runLog G).2).map Prod.fst
  hBCen : ∀ G, vTotF (forestC kJ hLJ) (stepsF R_J (KsC kJ) L offCen WfCen hWCen hW64Cen) WdCen G []
    (rep G ++ chsCen ((A.bind (RbC2 au tg C nL P2 kJ shield3bOutJointGeo)).run G)) ≤ BCen
  -- side event and the guarded per-run facts provider
  βCen : Type
  Vx : List (List UInt8) → OC (QB L) Dig βCen
  rW : List (List UInt8) → Dig
  r3f : List (List UInt8) → Dig
  rBf : List (List UInt8) → Dig
  rMf : List (List UInt8) → Dig
  TV : ℕ
  hCmV : ((advF A).bind Vx).Bounded TV
  hFCen : ∀ G, RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
      (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G →
    ¬ W2GoodJS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1) (advF A) (ljRad s2J) G →
    ¬ XcZ2 au tg C nL P2 kJ shield3bOutJointGeo A qa rt G →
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
      T.trF = absorbTerminal (liftH G) trial terminal →
      replayR lrV2 (liftH G) tg nL ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
      replayR lrV2 (liftH G) tg nL ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
      verifyBaseR lrV2 (liftH G) tg sBJ tail.third.nextRoot bB tail.base = some terminal →
      PinR lrV2 (liftH G) tg ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second ptarget2 gens2 →
      PinR lrV2 (liftH G) tg ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third ptarget3 gens3 →
      Nonempty (LaterFactsESG (xF := xF) Jc a₃F labF nL ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw
        (tsL (((advF A).runLog G).2 ++ (((RbC2 au tg C nL P2 kJ shield3bOutJointGeo (A.run G)).runLog G).2
          ++ ((forestOC (forestC kJ hLJ) (stepsF R_J (KsC kJ) L offCen WfCen hWCen hW64Cen)
            (chsCen ((A.bind (RbC2 au tg C nL P2 kJ shield3bOutJointGeo)).run G))).runLog G).2)))
        s2J s3J sBJ L R_J (KsC kJ) offCen (stC kJ hLJ) (stC_inj kJ hLJ) (fun _ => jointOpening_start_noLink)
        WfCen hWCen hW64Cen tg h64 hL2 hL3 hLB hLm (some kJ) kk a2 b2a a3 b3a aB aP WdCen ()
        ((A.bind (RbC2 au tg C nL P2 kJ shield3bOutJointGeo)).run G) (advF A) Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB
        ptarget2 ptarget3 gens2 gens3 G)
  hBle : BCen ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ
  hnV62 : nVCen ≤ 2 ^ 62
  hTV : TV ≤ qa + 2 ^ 63

attribute [instance] J7CenOpZ2.fμ J7CenOpZ2.fQc

open Classical in
/-- **THE CENSUS BOUND ON THE RECORDING CENSUS REPLAY, ONE GUARD PAID ONCE**: for `1 ≤ qa < 2^100`, `Pr[RunAcc ∧ ¬
CensusOK] ≤ (qa·fjQ·u + fjC·u) + (qa·capLJ·u + (bLJ + 18)·u + qa·u)`, EXACTLY `SBCz.J7CenOpZ.bound`'s right-hand side
(`CenZS.cenRhs qa`), the matrix read at `A.bind (preOf P2)`, with the public facts `hU`, `hL384`, `htg`, `hkJ`, `hnL`,
`hntt`, `hEvA` as there. -/
theorem J7CenOpZ2.bound {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K']
    {L : ℕ} {U : K'} {hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)}
    {h64 : 64 ≤ L} {hLJ : (startMsg (ascii jointOpening)).length ≤ L}
    {key : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
    {hr : 32 + 8 * ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ.lanes ≤ L} {hL2 : 32 + 8 * s2J.lanes ≤ L}
    {hL3 : 32 + 8 * s3J.lanes ≤ L} {hLB : 32 + 8 * sBJ.lanes ≤ L} {hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L}
    {Hdr : Type} {Vs : ClsStmt Hdr → WireVerify.PublicInstance PB} {base : Entry (WireVerify.Layout PB)}
    {hw : Hdr → ClsHdrW} {Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p}
    {tg : Role → MTag} {kJ : Dig} {nL : ℕ}
    {au : AuOC L} {C : JointCfg}
    {P2 : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option PreOut2)}
    {A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))} {qa : ℕ}
    (c : J7CenOpZ2 L U hbij h64 hLJ key domain hL hr hL2 hL3 hLB hLm Vs base hw Ics tg kJ nL au C P2 A qa)
    (hA : A.Bounded qa) (hqa : qa < 2 ^ 100) (h1 : 1 ≤ qa)
    (hU : U ^ 2 = algebraMap GF K' 7) (hL384 : 384 ≤ L)
    (htg : ∀ s, (Vs s).tags = tg) (hkJ : ∀ s, (Vs s).jointKey = kJ) (hnL : ∀ s, (Vs s).nttLog = nL)
    (hntt : 18 ≤ nL)
    (hEvA : ∀ s G c wc, (iRL lrV2 (Vs s) (Ics s) G).evalClaims c = some wc → jEvalClaims c = some wc) :
    prH (fun G : QB L → Dig =>
      RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
        (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G
      ∧ ¬ CensusOK (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
        (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) U jcsEv (xJS U tg h64 hr (A.bind (preOf P2))) G)
      ≤ ((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + ((qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ) := by
  have hcardK : Fintype.card K' = gP ^ 2 := cardK_of_bij U hbij
  obtain ⟨⟨henc2, hd2, h22, hmca2⟩, ⟨henc3, hd3, h23, hmca3⟩, ⟨hAJ, hcaB, hencB, hdB, h2B⟩⟩ := ljCodeJ (K := K')
  have hin : ∀ (w : Unit) (its : List (ItF R_J (KsC kJ) L)), c.WdCen.inW w its → c.a2 - 1 ≤ its.length := by
    intro w its h
    cases w
    rw [c.hwinCen.inW_eq] at h
    exact h
  have h8 : 8 ≤ c.a2 - 1 := by have := c.h9; omega
  have ha2 : 2 ≤ c.a2 := by have := c.h9; omega
  have hpos := hposC2 (hLJ := hLJ) c.WdCen c.ℓCen c.hL64 (c.a2 - 1) hin h8 au tg C nL P2 shield3bOutJointGeo A
    c.hPreK c.hPreT c.hfitC (stepsF R_J (KsC kJ) L c.offCen c.WfCen c.hWCen c.hW64Cen) c.rep c.hposE
  -- the guard and its term
  let Xc : (QB L → Dig) → Prop := XcZ2 au tg C nL P2 kJ shield3bOutJointGeo A qa c.rt
  have hXc := xcZ2_prob_gen au tg C nL P2 kJ shield3bOutJointGeo A qa hA c.bV c.hRbB c.rt
  -- the first rung, guarded
  have hF1 := hFirstJ_ASG hcardK U hU hbij hL384 hr hL2 hLJ key domain Vs base hw Ics tg kJ nL htg hkJ
    hnL A qa hA hqa (preOf P2) c.rt c.qPre (preOf_bounded P2 c.qPre c.hPre) c.hqPre c.hPre_no_trace c.hPreM c.hPreW (ljRad s2J)
  -- the later rungs outside the guard
  have hL1 := hLaterJ_ASLZn (U := U) (hU := hU) (hbij := hbij) (xF := c.xF) (J0 := c.Jc) (a₃F := c.a₃F)
    (labF := c.labF) (mw := c.mw) (tsL := c.tsL) (e2J := ljRad s2J) (e3J := ljRad s3J) (B2J := 2 ^ s2J.codeLog)
    (B3J := 2 ^ s3J.codeLog) (Wf := c.WfCen) (a2 := c.a2) (b2a := c.b2a) (a3 := c.a3) (b3a := c.b3a) (kk := c.kk)
    (eBJ := ljRad sBJ) (AJ := 2 ^ sBJ.codeLog) (eAJ := ljRad sBJ) (aB := c.aB) (aP := c.aP)
    (hasMsgB := c.hasMsgB) (labB := c.labB) (relB := c.relB) (hmP := c.hmP) (labP := c.labP) (h64 := h64)
    (dVr := c.dVr) (dur := c.dur) (dVn := c.dVn) (dun := c.dun) (dDn := c.dDn) (dMn := c.dMn)
    (R := R_J) (Ks := KsC kJ) (off := c.offCen) (st := stC kJ hLJ) (hinj := stC_inj kJ hLJ)
    (hst := fun _ => jointOpening_start_noLink) (hW := c.hWCen) (hW64 := c.hW64Cen)
    (key := key) (domain := domain) (dW := ascii jointOpening) (hLW := hLJ) (kB := some kJ)
    (εmax := ((capLJ : ℕ) : ℝ≥0∞) * uJ) (sHd := c.sHd) (nH := c.nH) (Vs := Vs) (base := base) (hw := hw)
    (Ics := Ics) (tg := tg) (nL := nL) (htg := htg) (hnL := hnL) (A := A) (Ar := A)
    (Rb := RbC2 au tg C nL P2 kJ shield3bOutJointGeo) (chs := c.chsCen) (fk := Prod.snd) (hAdvA := rfl) (Wd := c.WdCen)
    (hd := c.hdCen) (hntt := hntt) (hp := c.hp) (heF := c.heF) (hm2 := c.hm2) (ht0 := c.ht0) (ho0 := c.ho0)
    (ho1 := c.ho1) (ho2 := c.ho2) (ho3 := c.ho3) (ho4 := c.ho4) (hcap := hcapJ hcardK) (ha2 := ha2)
    (hM0 := c.hM0) (a₁ := c.a₁) (hts := c.hts) (ha1 := c.ha1) (hl0 := c.hl0) (hmP0 := c.hmP0) (hlP := c.hlP)
    (hs0 := c.hs0) (hsh := c.hshCen) (hhb := c.hhbCen) (henc2 := henc2) (hd2 := hd2) (h22 := h22)
    (hmca2 := hmca2) (henc3 := henc3) (hd3 := hd3) (h23 := h23) (hmca3 := hmca3) (hAJ := hAJ) (hcaB := hcaB)
    (hencB := hencB) (hdB := hdB) (h2B := h2B) (heBA := rfl) (hL2 := hL2) (hL3 := hL3) (hLB := hLB) (hLm := hLm)
    (hwin := c.hwinCen) (hchs := c.hchsCen) (ℓ := c.ℓCen) (hℓ := c.hℓCen) (nV := c.nVCen) (hnV := c.hnVCen)
    (qa := qa) (bV := c.bV) (hAr := hA) (hRb := c.hRbB)
    (rep := c.rep) (hℓr := c.hℓr) (X := fun _ => ∅) (nX := 0)
    (hX := fun _ => by simp) (hpos := hpos) (hrep := c.hrep) (B := c.BCen)
    (hB := c.hBCen) (Vx := c.Vx) (rW := c.rW) (r3f := c.r3f)
    (rBf := c.rBf) (rMf := c.rMf) (TV := c.TV) (hCmV := c.hCmV) (Xo := Xc) (hF := c.hFCen)
  -- the census opening term on the event outside the guard
  have hJ := jopen_bound
    (fun G => RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
      (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G ∧ ¬ Xc G)
    (fun G => CensusOK (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
      (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) U jcsEv (xJS U tg h64 hr (A.bind (preOf P2))) G)
    (fun G => ∀ T : RunTrace (aE (fun s => entryAt base domain key hw s) A G) (aRS Vs Ics A G)
      (AdaptRelJ.aB Vs A G) (aI Vs A G) (aBTS Vs A G) (aJTS Vs A G) blocks (aSegs A G),
      WideTrue U jcsEv (xJS U tg h64 hr (A.bind (preOf P2)) G) T.wc)
    (fun G => W2GoodJS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1) (advF A)
      (ljRad s2J) G)
    _ _
    (fun G _ hwT => hlink_ASa U hU h64 hr key domain Vs base hw Ics hEvA tg A (A.bind (preOf P2)) G hwT)
    ((jprH_mono (fun G ⟨⟨hacc, hnx⟩, hw2, hbad⟩ => ⟨⟨hacc, hw2, hbad⟩, fun hp =>
      hnx (Or.inl (predWR_census2 au tg C nL P2 kJ shield3bOutJointGeo A G qa c.rt hp))⟩)).trans hF1)
    ((jprH_mono (fun G ⟨⟨hacc, hnx⟩, hnw⟩ => ⟨hacc, hnw, hnx⟩)).trans hL1)
  refine le_trans (prH_guard _ Xc _ (le_trans (jprH_mono ?_) hJ)) ?_
  · intro G h
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  refine (add_le_add le_rfl hXc).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  exact cenZ_units qa c.bV c.nVCen c.TV h1 hqa c.hbV c.hnV62 c.hTV
    (((capLJ : ℕ) : ℝ≥0∞) * uJ) c.BCen le_rfl c.hBle

end Op

/-! ## Non-vacuity -/

/-- `SBUz`'s non-vacuity (the guard's collision event has a member and its bound at two queries is below `1`;
control: the empty log has no collision). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCz2
