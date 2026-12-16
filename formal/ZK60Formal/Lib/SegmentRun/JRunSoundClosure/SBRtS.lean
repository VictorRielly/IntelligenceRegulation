/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), item 5 (part b, at S): **the reader
fact `hR` at the block**: on block `k`'s accepted run, the labelled two-cut block reader `SBRdB.blockTs` on the block
prover's log, extended by any `Rl` outside the window guards, returns the claim terms of the first rung's
`claimBatch` at the provider's draws, at every header whose position `0` absorbs the record's tower parent.

* **`readB_S`** (at S, config abstract, every `Pr`): from the trace `T`, the acceptance `hw` and its source `hsc`, a
  record of block `k` that starts with the tower parent's absorb (`SBPnB.pinB_rec`'s record), the draws `ws` of the
  provider's bind (`SBWsP.acc_pinBW`), the window guards on `(A.runLog G).2 ++ Rl`, and a header `hdr` whose position
  `0` absorbs that parent: for every `tgt ts`, `claimBatch (PSk k).G.k (PSk k).G.a.width (PSk k).z [(0, sc.a),
  ((PSk k).G.a.rows, sc.h)] ws = some (tgt, ts)` gives `blockTs .. (hdr, θ) = ts` (`SBFvB.lfv_fbR`'s `hR`).

Route: `SBTrF.chainsFS` (the three chains; the record is nonempty), `SBRnB.readS` (`n = 156`, the rung's statement
and accumulator on the run chain, the bind's draws), `ws = r.2.2` (both are the draws after J's block steps and the
bind's four absorbs), the record's head gives the parent `=` the plan's last digest, `LaterHrd.tsOfJ_eq`, then
`SBPrB.blockTs_chains`.

Premises: the trace, the acceptance and its source, the record's head (an output of `pinB_rec`), the provider's
bind draws (an output of `acc_pinBW`), the window guards (the provider's antecedents), the forest's roots and key
pins, and the header's first absorb. None carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBRnB`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTrF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRnB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPrB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRtS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR firstBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP NIt NItB keyBytes drawFields)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 vOCSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE_run)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (eBS sHdBS a₁S opBk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTk (nBtS opBt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcDrawFieldsOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (bindOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTower (JHd bindAb i0J xOfJP clJC SxJ keyE)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJ)
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (bdTh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (towAb1 towAb2)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS)
open ZK60.B6b.TowerExec (claimBatch)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcContextOC)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
variable (b0 : BlockSrc) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr' : ℕ} {μ ι' : Type} [Fintype μ] [DecidableEq μ] [Fintype ι']
  (hR : ShieldU1Run R) (RD : JcRD Lq kr' μ ι') (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- S's block instances with the salted W2 goodness `b4SSw ..`. -/
local notation "BW" => b4SSw Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2

/-- S's first-rung segment parameters at block `k` at the PIN (`m2 = 69`, `wB = 551`). -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551

/-- S's step rule at the PIN. -/
local notation "WS" => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)

include hL20 hhf in
/-- **THE READER FACT AT THE BLOCK, AT S** (module header). -/
theorem readB_S (hU : U ^ 2 = algebraMap GF K 7) (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = []) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (H : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr H) (k : Fin blocks)
    (nE : ℕ) (kT : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k.1).jp with first := fHS cfg sJ (liftH H) } k.1
      (hdrLenS cfg sJ k.1) H ((BW k.1).A.run H) bga rs acc)
    (sc : BlockSrc) (hsc : (BW k.1).jp.srcEval acc.claims.a acc.claims.h (BW k.1).jp.P.logupSumClaim = some sc)
    (kR : Dig) (hkey : cfg.key = some kR)
    {ι : Type} (Ks : Option Dig → Prop) [DecidablePred Ks] (hkB : Ks (some (cfg.pubAt sJ).blockKey))
    (hkR : Ks (some kR)) (st : ι → QB Lq)
    (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none) (cR cA cP : ι)
    (hcR : st cR = (some kR, ⟨startMsg cfg.domain, hL⟩))
    (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ Lq)
    (hcP : st cP = (some (cfg.pubAt sJ).blockKey, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ Lq)
    (hcA : st cA = (some (cfg.pubAt sJ).blockKey, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (cx : Dig) (rest' : List Op)
    (hrec : ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kT nT dT dA dP (Pr.run H)).run H).2.getD k.1 []
      = .absorb (ascii "b6b-native-rung-parent") cx.toList :: rest')
    (ws : List Fp2) (tb : Tr)
    (hdw : drawFields (liftH H) (runOps (liftH H) (runOps (liftH H) (Tr.newKeyed (liftH H) cfg.domain cfg.key)
        (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) ((BW k.1).A.run H))))
        (bindOps ((BW k.1).A.run H).2.aRoot ((BW k.1).A.run H).2.hRoot (acc.claims.a.map Block.ZClaim.value)
          (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero])))
        ((acc.claims.a.map Block.ZClaim.value).length + (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]).length)
        true = some (ws, tb))
    (Rl : List (QB Lq × Dig))
    (hng : ¬ FreshHitQ (guessTgtJ (fun _ => false) Ks st hinj hst) (((BW k.1).A.runLog H).2 ++ Rl))
    (hnc : NoCollL (((BW k.1).A.runLog H).2 ++ Rl))
    (hn : 0 < (PSk k.1).G.a.width)
    (hnQ : (PSk k.1).G.a.checks ≤ ZK60.Lib.SegmentRun.JTower.idxCnt (PSk k.1).G.a.checks (PSk k.1).G.a.checks * 4)
    (mw e kr B a₂ : ℕ) (kk : Option Dig) (labA labH : List UInt8)
    (datB : List (QB Lq × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ (PSk k.1).G.a.codeLog)) (Fin ((PSk k.1).G.a.width + (PSk k.1).G.a.pads))
        (Fin (PSk k.1).wT) kr)
    (uB : List (QB Lq × Dig) → SxJ → Fin (2 ^ (PSk k.1).G.a.codeLog) → K)
    (gYP : List (QB Lq × Dig) → List UInt8 → ℕ → K)
    (hdr : List (TItem × Dig)) (θ : Fin (PSk k.1).wT → K) (lbl : List UInt8) (d : Dig)
    (hh0 : hdr[0]? = some (TItem.absorb lbl cx.toList, d)) :
    ∀ tgt ts, claimBatch (PSk k.1).G.k (PSk k.1).G.a.width (PSk k.1).z
        [(0, sc.a), ((PSk k.1).G.a.rows, sc.h)] ws = some (tgt, ts) →
      SBRdB.blockTs U hbij
        (jfJ U hbij (PSk k.1).G.a hn hnQ mw e kr B (PSk k.1).wT WS (a₁S cfg sJ k.1) a₂ kk
          (xOfJP (PSk k.1).key labA labH (BW k.1).hdrLen ((BW k.1).hdrLen + 10)
            (clJC (L := Lq) (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1).key cfg.domain
              (offS (cfg.pubAt sJ).blockKey (cInS cfg) (gOS cfg)) (BW k.1).hdrLen)) datB uB gYP)
        (forestJ (fun _ => false) Ks Lq st hinj hst)
        (toTFK (fun _ => false) Ks Lq (offS (cfg.pubAt sJ).blockKey (cInS cfg) (gOS cfg))) (BW k.1).A
        (cfg.pubAt sJ).blockKey 40989 (BW k.1).jp.P (PSk k.1).G.k (PSk k.1).G.a.width true
        (((BW k.1).A.runLog H).2 ++ Rl) (hdr, θ) = ts := by
  have hne : ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kT nT dT dA dP (Pr.run H)).run H).2.getD k.1 [] ≠ [] := by
    rw [hrec]
    exact List.cons_ne_nil _ _
  obtain ⟨fr, sc', tM, opsK, ops, tw, r, rest, τp, τa, qsp, qsa, qsr, q1, hops, htw, hsnap, hrc, hr, -, hp, ha,
    hrch, hqp, hqa, hqr, hiP, hiA, hlast, hlp, hla, -, hfr, htM, hfit⟩ :=
    SBTrF.chainsFS Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 Ks (offS (cfg.pubAt sJ).blockKey (cInS cfg) (gOS cfg))
      st hinj hst hL64 h0 nE kT nT dT dA dP Pr H T k hkB kR hkey hkR hL cR cA cP hcR hLP hcP hLA hcA hne
  obtain ⟨-, hcx, hx, h4, h5⟩ := SBRnB.readS Lq hL20 cfg sJ decOut b0 o0 Pr U hbij ev xJ hR RD rE QE XE4 Rm ioIn ioOut
    msX h64 hL2 e2 hL64 h0 hs hL H k nE kT nT dT dA dP bga rs acc hw kR hkey (cfg.pubAt sJ).blockKey
    (BatWX.hkeyS cfg sJ) Ks hkR st hinj hst cR hcR fr sc' tM opsK ops tw _ r q1 hops htw hsnap hr htM hfit hn hnQ mw e
    kr B a₂ kk
    (xOfJP (PSk k.1).key labA labH (BW k.1).hdrLen ((BW k.1).hdrLen + 10)
      (clJC (L := Lq) (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1).key cfg.domain
        (offS (cfg.pubAt sJ).blockKey (cInS cfg) (gOS cfg)) (BW k.1).hdrLen))
    datB uB gYP labA labH (zeroDig, zeroDig, zeroDig) ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩
  -- the provider's draws are the run chain's bind draws
  have hdw' := hdw
  rw [h4] at hdw'
  have hws : ws = r.2.2 := (Prod.mk.inj (Option.some.inj (hdw'.symm.trans h5))).1
  subst hws
  -- the record's parent is the plan's last digest
  have hcx0 : cx = (jcContextOC (L := Lq) (cfg.pubAt sJ).blockKey laterV2 r.2.1).run H := by
    have h := (List.cons.inj (hrec.symm.trans hrc)).1
    exact List.Vector.toList_injective (Op.absorb.inj h).2
  have h0' : hdr[0]? = some (TItem.absorb lbl
      (((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cP).lastD H τp).toList, d) := by
    rw [hlast, ← hcx0]
    exact hh0
  -- the claim terms
  have hsrc : mapShieldClaims acc.claims.a acc.claims.h (BW k.1).jp.P.logupSumClaim = some sc := hsc
  have h156 : (towerClaims (BW k.1).jp.P acc).length = 156 :=
    BatSI.towerClaims_len_shield (laterChainR lrV2) cfg.key cfg.domain
      { (BW k.1).jp with first := fHS cfg sJ (liftH H) } (BatSI.b4SSw_srcEval Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr
        U ev xJ hR rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 RD k.1) k.1 (hdrLenS cfg sJ k.1) H _ bga rs acc hw
  have hnw : (towerClaims (BW k.1).jp.P acc).length ≤ (PSk k.1).wT := by
    rw [h156, (BatSG.jSegS_cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k.1) 69 551).2.2.2]
  intro tgt ts hcb
  have hcb' : claimBatch (PSk k.1).G.k (PSk k.1).G.a.width true [(0, sc.a), (36, sc.h)] r.2.2 = some (tgt, ts) :=
    hcb
  have hts := JTowerSound.LaterHrd.tsOfJ_eq U hU hbij (BW k.1).jp.P acc hsrc hcb' hnw (bdTh U (PSk k.1).wT r.2.2)
    (fun _ => rfl) _ hx
  have hlog := SBLs.b4SSw_log Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
    k.1 H
  exact SBPrB.blockTs_chains (fun _ => false) Ks (offS (cfg.pubAt sJ).blockKey (cInS cfg) (gOS cfg)) st hinj hst U
    hbij _ (BW k.1).A (cfg.pubAt sJ).blockKey 40989 (BW k.1).jp.P (PSk k.1).G.k (PSk k.1).G.a.width true H Rl hng hnc
    cP cA cR hp ha hrch (by rw [hlog]; exact hqp) (by rw [hlog]; exact hqa) (by rw [hlog]; exact hqr) hiP hiA
    (by rw [hlp]; norm_num) (by rw [hla]; norm_num) hfr hdr θ lbl d h0' _ hcx ts hts

end AtS

/-! ## Non-vacuity -/

/-- `SBRnB`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBRnB.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBRnB.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRtS
