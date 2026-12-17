/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen3 (the coordinator's ruling): **S's joint later rungs with
the first rung's claim terms read from the prover log** (`SBCp.hLaterJ_ASP`'s twin at `SBLj.ljCsFL`).

* `wdFix`, `isLWinK2_fix`, **`wdFix_St`**: a two-start window whose schedule reads the log, with its state read at a
  schedule `cs'` instead (every other field kept): still a two-start window at `cs'`, and its state at a log `P` is
  the window's when `cs' P = cs P` (the cover `CenLatXSJ.ljCoverXS` is stated at a schedule with fixed claim terms;
  it is applied at the terms of the run's log and the state transferred back);
* **`hLaterJ_ASL`**: `hLaterJ_ASP` with the window on `ljCsFL .. tsL` (claim terms `tsL P` at the log `P`), its
  `WinOK` from `SBLj.winOK_ljL` (premises `hts : SBLj.TsFrozen .. a₁`, `ha1 : a₁ ≤ a2 − 1`), and the facts provider
  `hF` returning `LaterFactsES` at `J0` and the terms of the run's log (the census' or a block's prover log followed by
  the forest's). Same bound, same proof.

No premise carries a conclusion. No new probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CenLatJSJ`'s (as `SBCp`'s).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLj
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCl

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR laterColsR replayR verifyBaseR
  laterChainR firstJointR jointVerifyXR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS XEvS xLatS xLatUS xPair0S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS XwLS xwLS_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatSJ (lj_decR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatXSJ (ljCoverXS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLj (ljCsFL TsFrozen winOK_ljL ljCsF_rbrL)

/-! ## 1. A window's state read at another schedule -/

section Fix

open ZK60 ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd (gSt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (csSt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
variable {ι : Type} {st : ι → QB L} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
  {off : Option Dig → UInt64} {Wf : UInt64 → ℕ}
variable {W α : Type} {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk} {εmax : ENNReal} {sHd sEnt : ℕ}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}

/-- **The window with its state read at the schedule `cs'`** (every other field kept). -/
def wdFix (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (kB : Option Dig) (sEnt : ℕ) (Wf : UInt64 → ℕ)
    (off : Option Dig → UInt64) (cs' : List (QB L × Dig) → List (CSub Dig)) : Wins W ι (ItF R Ks L) (QB L) Dig α :=
  { Wd with St := fun _ => gSt (RlF R Ks L kB) sEnt Wf (fun P => handL Wf (cs' P)) (toTFK R Ks L off) }

/-- The fixed window is a two-start window at `cs'`. -/
theorem isLWinK2_fix (hw : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt Wd hd w)
    (cs' : List (QB L × Dig) → List (CSub Dig)) :
    IsLWinK2 R Ks st kB domain hL off Wf cs' sk εmax sHd sEnt (wdFix Wd kB sEnt Wf off cs') hd w :=
  ⟨hw.root_eq, hw.inW_eq, rfl, hw.s_eq, hw.heads_eq, hw.e_eq⟩

/-- **The fixed window's state at a log where the two schedules agree is the window's.** -/
theorem wdFix_St (hw : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt Wd hd w)
    (cs' : List (QB L × Dig) → List (CSub Dig)) (P : List (QB L × Dig)) (h : cs' P = cs P)
    (τ : List (ItF R Ks L × Dig)) :
    (wdFix Wd kB sEnt Wf off cs').St w P τ ↔ Wd.St w P τ := by
  rw [hw.St_eq]
  show gSt (RlF R Ks L kB) sEnt Wf (fun P => handL Wf (cs' P)) (toTFK R Ks L off) P τ
    ↔ gSt (RlF R Ks L kB) sEnt Wf (fun P => handL Wf (cs P)) (toTFK R Ks L off) P τ
  simp only [gSt, csSt, h]

end Fix

/-! ## 2. The bound -/

section BoundS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Exec.Link (merkleEncV)
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF forestOC fLen vTotF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (run_chain_sound_F eF_le_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF cutRdD oRd absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide (XwL xwL_bound)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterDecJ (lj_dec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovX (ljCoverX)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovW (lj_log)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (ljCsF_rbr)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFactsE)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape evWin)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ
open ZK60.Lib.SegmentRun.JTowerSound

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J0 : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (mw : ℕ)
  (tsL : List (QB L × Dig) → SxF × (Qc → K) → List WTerm)
variable (e2J e3J B2J B3J : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eBJ : ℕ) (AJ eAJ aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable (h64 : 64 ≤ L)
  (dVr : (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K)
  (dur : Fin (2 ^ s2J.codeLog) → K)
  (dVn : (Fin s3J.rowVars → Bool) → Fin (2 ^ s3J.codeLog) → K)
  (dun : Fin (2 ^ s3J.codeLog) → K)
  (dDn : Fin (2 ^ sBJ.codeLog) → K)
  (dMn : Fin (2 ^ sBJ.codeLog) → K)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aI aSegs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF advF_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstAS (aRS aBTS aJTS)

include hU h64 in
/-- **THE JOINT-TOWER LATER-RUNGS BOUND, CLAIM TERMS READ FROM THE LOG** (`SBCp.hLaterJ_ASP` with the window on
`SBLj.ljCsFL .. tsL`; `hF` returns the facts at `J0` and the claim terms `tsL` of the run's log): the probability that
the installed receipt verifier accepts at `entryAt` while `W2GoodJ` fails is bounded by the 1-window
`WinRun.run_chain_sound_F` bound on `ljCsFL` (via `SBLj.winOK_ljL` + `SBLj.ljCsF_rbrL`) plus `prH Xo` and the
four-root `xwLS_bound`. -/
theorem hLaterJ_ASL {α β : Type} (key : Option Dig) (domain : List UInt8)
    (dW : List UInt8) (hLW : (startMsg dW).length ≤ L) (kB : Option Dig) (εmax : ENNReal) (sHd nH : ℕ)
    (Vs : ClsStmt Hdr → PublicInstance PB) (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW)
    (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (tg : Role → MTag) (nL : ℕ) (htg : ∀ s, (Vs s).tags = tg) (hnL : ∀ s, (Vs s).nttLog = nL)
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8)))
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L)))
    (fk : α → List (List UInt8)) (hAdvA : advF A = Ar.bind (fun o => OC.ret (fk o)))
    (Wd : Wins Unit ι (ItF R Ks L) (QB L) Dig α) (hd : α → List (ItF R Ks L))
    (hntt : 18 ≤ nL)
    (hp : J0.p = gP) (heF : HEq J0.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J0.m2 = idxCnt J0.t J0.t) (ht0 : 0 < J0.t)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K s2J s3J sBJ B2J B3J e2J e3J AJ eAJ ≤ εmax)
    (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true)
    (a₁ : ℕ) (hts : TsFrozen J0 tsL Wf R Ks off st hinj hst hW hW64 a₁) (ha1 : a₁ ≤ a2 - 1) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets")
    (hmP0 : hmP 0 = true) (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hs0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1))
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ nH)
    -- code parameters for `ljCsF_rbr`
    {d2J : ℕ} (henc2 : Function.Injective (ljEncB (K := K) s2J hn2J))
    (hd2 : MinDist (LinearMap.range (ljEncB (K := K) s2J hn2J)) d2J)
    (h22 : 2 * e2J < d2J)
    (hmca2 : MCA (LinearMap.range (ljEncB (K := K) s2J hn2J)) e2J B2J)
    {d3J : ℕ} (henc3 : Function.Injective (ljEncB (K := K) s3J hn3J))
    (hd3 : MinDist (LinearMap.range (ljEncB (K := K) s3J hn3J)) d3J)
    (h23 : 2 * e3J < d3J)
    (hmca3 : MCA (LinearMap.range (ljEncB (K := K) s3J hn3J)) e3J B3J)
    {dBJ : ℕ} (hAJ : 1 ≤ AJ)
    (hcaB : CAOn Unit (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) eBJ AJ)
    (hencB : Function.Injective (ljEncB (K := K) sBJ hnBJ))
    (hdB : MinDist (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) dBJ)
    (h2B : 2 * eBJ < dBJ) (heBA : eBJ = eAJ)
    -- window definition & query bounds
    (hL2 : 32 + 8 * s2J.lanes ≤ L) (hL3 : 32 + 8 * s3J.lanes ≤ L) (hLB : 32 + 8 * sBJ.lanes ≤ L)
    (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (hwin : IsLWinK2 R Ks st kB dW hLW off Wf
      (fun P' => ljCsFL U hbij J0 a₃F labF nL sJ mw tsL s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP (advF A)
        (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
        (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
        (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
        (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
        (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
        (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn P')
      ((ljCsFL U hbij J0 a₃F labF nL sJ mw tsL s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP (advF A)
        (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
        (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
        (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
        (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
        (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
        (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn []).map CSub.sk)
      εmax sHd (a2 - 1) Wd hd ())
    (hchs : ∀ o, ∃ h0, (Wd.root (), h0) ∈ chs o ∧ Wd.heads () o <+: h0)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen (stepsF R Ks L off Wf hW hW64) (chs o) ≤ nV)
    (B : ENNReal)
    (hB : ∀ G o, vTotF (forestJ R Ks L st hinj hst)
      (stepsF R Ks L off Wf hW hW64) Wd G [] (chs o) ≤ B)
    (qa : ℕ) (hAr : Ar.Bounded qa)
    -- side event, extractors, and per-oracle facts provider
    (Vx : List (List UInt8) → OC (QB L) Dig β) (rW r3f rBf rMf : List (List UInt8) → Dig)
    (TV : ℕ) (hCmV : ((advF A).bind Vx).Bounded TV)
    (Xo : (QB L → Dig) → Prop) (εXo : ENNReal) (hXoB : prH Xo ≤ εXo)
    (hF : ∀ G, RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
        (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G → ¬ W2GoodJS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1
        (Ics (A.run G).1) (advF A) e2J G → ¬ Xo G →
      ∀ (fr : LaterP) (tail : LaterTail) (trial child : Tr) (ws : List Fp2) (b2 b3 bB : Batch) (terminal : Tr)
        (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2))
        (T : RunTrace (iEH (entryAt base domain key hw (A.run G).1) G) (iRL lrV2 (Vs (A.run G).1) (Ics (A.run G).1) G)
          (iB (Vs (A.run G).1) G) (iI (Vs (A.run G).1) G) (iBTL lrV2 (Vs (A.run G).1) G) (iJTL lrV2 (Vs (A.run G).1) G)
          blocks ((advF A).run G)),
        decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
        bindJoint (liftH G) (Vs (A.run G).1).jointKey shield3bOutJointGeo sites T.tr2 T.root T.wc
          = some (trial, child, ws) →
        firstJointR lrV2 (liftH G) (Vs (A.run G).1).tags
          (attachmentCfg (Vs (A.run G).1).jointKey (Vs (A.run G).1).nttLog) T.wc child ws T.root fr = some b2 →
        T.trF = absorbTerminal (liftH G) trial terminal →
        replayR lrV2 (liftH G) tg nL ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
        replayR lrV2 (liftH G) tg nL ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
        verifyBaseR lrV2 (liftH G) tg sBJ tail.third.nextRoot bB tail.base = some terminal →
        PinR lrV2 (liftH G) tg ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second ptarget2 gens2 →
        PinR lrV2 (liftH G) tg ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third ptarget3 gens3 →
        Nonempty (LaterFactsES J0 a₃F labF nL sJ mw (tsL (((advF A).runLog G).2
          ++ ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (chs (Ar.run G))).runLog G).2)) s2J s3J sBJ L R Ks off st hinj hst Wf hW hW64 tg h64 hL2 hL3 hLB hLm kB kk
          a2 b2a a3 b3a aB aP Wd () (Ar.run G) (advF A) Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB ptarget2 ptarget3
          gens2 gens3 G)) :
    prH (fun G : QB L → Dig =>
      RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
        (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G ∧ ¬ W2GoodJS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1
        (Ics (A.run G).1) (advF A) e2J G)
      ≤ ((qa : ENNReal) * εmax + B + collBound (qa + nV) Dig + collBound (qa + nV + 1) Dig)
        + (εXo + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ENNReal) / Fintype.card Dig)) := by
  have hok : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax nH () :=
    winOK_ljL U hbij J0 a₃F labF nL sJ mw tsL s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf a2 b2a a3
      b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP (advF A)
      (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
      (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
      (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
      (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
      (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
      (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn
      R Ks off st hinj hst hW hW64
      (ljCsF_rbrL U hbij J0 a₃F labF nL sJ mw tsL s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf a2 b2a
        a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP (advF A) _ dVr _ dur _ dVn _ dun _ dDn _ dMn
        hh2J henc2 hd2 h22 hmca2 hh3J henc3 hd3 h23 hmca3 hhBJ hAJ hcaB hencB hdB h2B heBA)
      ho0 ho1 ho2 ho3 ho4 hcap a₁ hts ha1 ha2 hM0 hs0 hsh nH hhb hwin
  have hfs := run_chain_sound_F (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax
    (eF_le_one Wd εmax (fun _ => hok.e) (fun _ _ _ _ _ _ _ _ _ => rfl))
    (fun _ => hok.round) (fun _ => hok.stab) (fun _ => hok.cov)
    chs (fun _ => hchs) ℓ hℓ nV hnV B hB qa Ar hAr
  have hxw := xwLS_bound tg L h64 s2J s3J sBJ hL2 hL3 hLB hLm (advF A) rW r3f rBf rMf Vx TV hCmV
  have hsub : ∀ G,
      (RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
        (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G ∧ ¬ W2GoodJS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1
        (Ics (A.run G).1) (advF A) e2J G) →
      (∃ w : Unit, ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
          (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w (Ar.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
        ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
          (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
            ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)))
      ∨ (Xo G ∨ XwLS tg L h64 s2J s3J sBJ hL2 hL3 hLB hLm (advF A) rW r3f rBf rMf Vx G) := by
    intro G ⟨hAcc, hng⟩
    by_cases hXo : Xo G
    · exact Or.inr (Or.inl hXo)
    · have hAccF : RunAcc (iEH (entryAt base domain key hw (A.run G).1))
          (iRL lrV2 (Vs (A.run G).1) (Ics (A.run G).1)) (iB (Vs (A.run G).1)) (iI (Vs (A.run G).1))
          (iBTL lrV2 (Vs (A.run G).1)) (iJTL lrV2 (Vs (A.run G).1)) blocks (fun G => (advF A).run G) G := by
        simp only [RunAcc, advF_run]
        exact hAcc
      obtain ⟨fr, tail, trial, child, ws, b2, terminal, hlater, hbad, T, hdec, hbind, hfirst, htrF⟩ :=
        joint_later_of_runTraceS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1)
          (advF A) e2J G hAccF hng
      rw [htg, hnL] at hlater
      rw [htg] at hbad
      obtain ⟨b3, bB, hR2, hR3, hvB, ⟨point2, ptarget2, t22, coeff2, pos2, t32, gens2, hf2, hpos2, hg2⟩,
        ⟨point3, ptarget3, t23, coeff3, pos3, t33, gens3, hf3, hpos3, hg3⟩⟩ :=
        lj_decR lrV2 (liftH G) tg nL ⟨s2J, s3J, sBJ⟩ fr.nextRoot b2 tail terminal hlater
      have hP : ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
          = ((advF A).runLog G).2 ++ ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
            (chs (Ar.run G))).runLog G).2 := by
        rw [hAdvA]; exact lj_log _ _ Ar chs fk G
      obtain ⟨hFE⟩ := hF G hAcc hng hXo fr tail trial child ws b2 b3 bB terminal ptarget2 ptarget3 gens2 gens3 T hdec
        hbind hfirst htrF hR2 hR3 hvB ⟨point2, t22, coeff2, pos2, t32, hf2, hpos2, hg2⟩
        ⟨point3, t23, coeff3, pos3, t33, hf3, hpos3, hg3⟩
      have hwin' := isLWinK2_fix hwin
        (fun P' => ljCsF U hbij J0 a₃F labF nL sJ mw (tsL (((advF A).runLog G).2 ++ ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (chs (Ar.run G))).runLog G).2)) s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J
          B2J B3J Wf a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP (advF A)
          (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
          (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
          (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
          (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
          (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
          (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn P')
      have hSt := fun τ => wdFix_St hwin
        (fun P' => ljCsF U hbij J0 a₃F labF nL sJ mw (tsL (((advF A).runLog G).2 ++ ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (chs (Ar.run G))).runLog G).2)) s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J
          B2J B3J Wf a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP (advF A)
          (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
          (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
          (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
          (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
          (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
          (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn P')
        (((advF A).runLog G).2 ++ ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (chs (Ar.run G))).runLog G).2) rfl τ
      have hcov := ljCoverXS U hU hbij J0 a₃F labF nL sJ mw (tsL (((advF A).runLog G).2 ++ ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (chs (Ar.run G))).runLog G).2)) s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J
        B2J B3J Wf a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP (advF A) tg h64 G
        ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (chs (Ar.run G))).runLog G).2
        dVr dur dVn dun dDn dMn R Ks off st hinj hst hW hW64 hL2 hL3 hLB hLm
        (hgeo2J hntt) hrows2J hmw2J h642J (hgeo3J (by omega)) hrows3J hmw3J h643J hBrJ hp heF hm2 ht0
        hFE.first.T hFE.first.rounds hFE.first.hkr hFE.first.eps hFE.first.t1 hFE.first.heps hFE.first.x0
        hFE.first.point hFE.first.ptarget hFE.first.t2 hFE.first.c' hFE.first.hfr hFE.first.tw hFE.first.pos
        hFE.first.t3 hFE.first.hpos hFE.first.t5 hFE.first.label hFE.first.gens hFE.first.hgf hFE.first.z
        hFE.first.sc hFE.first.tg hFE.first.ps hFE.first.t' hFE.first.hbt hFE.first.w0 hFE.first.hgw hFE.first.hm
        hFE.first.xθ hFE.first.ts hFE.first.hts hFE.first.m0 hFE.first.w2 hFE.first.mb
        ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second b3 rfl rfl hc2J hR2 point2 ptarget2 t22 coeff2 pos2 t32 gens2 hf2 hpos2 hg2
        ⟨s3J, sBJ⟩ tail.second.nextRoot tail.third bB rfl rfl hc3J hR3 point3 ptarget3 t23 coeff3 pos3 t33 gens3 hf3
        hpos3 hg3
        tail.third.nextRoot tail.base terminal hvB hcBJ
        hFE.chain.offK hFE.chain.pre hFE.chain.ZZ hFE.chain.K2 hFE.chain.K3 hFE.chain.KB hFE.chain.τ
        hFE.chain.hK2 hFE.chain.hK3 hFE.chain.hKB hFE.chain.hτR hFE.chain.hpre hFE.chain.hok2 hFE.chain.hok3
        hFE.chain.hokB hFE.chain.ha2 hFE.chain.hb2 hFE.chain.ha3 hFE.chain.hb3 hFE.chain.haB hFE.chain.haP
        hFE.chain.ha2F hFE.chain.hrd hFE.chain.hcx
        hFE.first.hr hFE.first.hwd hFE.first.hwb hbad
        hM0 hl0 hmP0 hlP
        _ rfl _ _ rfl rfl
        hwin' hsh (Ar.run G) hFE.chain.hτC hFE.chain.hgd
        Vx rW r3f rBf rMf hFE.roots.hrW hFE.roots.hr3f hFE.roots.hrBf hFE.roots.hrMf rfl rfl
        hFE.roots.hq2c hFE.roots.hq3c hFE.roots.hqd hFE.roots.hqm
      rcases hcov with hwinEv | hXw
      · exact Or.inl ⟨(), by rw [hP]; exact ⟨fun h => hwinEv.1 ((hSt _).mpr h), (hSt _).mp hwinEv.2⟩⟩
      · exact Or.inr (Or.inr hXw)
  refine le_trans (jprH_mono hsub) ?_
  refine le_trans (jprH_or _ _) ?_
  exact add_le_add hfs (le_trans (jprH_or _ _) (add_le_add hXoB hxw))


end BoundS

/-! ## Non-vacuity -/

/-- `CenLatJSJ`'s non-vacuity (a positive-probability member of the joint later event, the salted fits at `2^20`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCl
