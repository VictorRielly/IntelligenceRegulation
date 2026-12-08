/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, the BAT member at S, part 7:
**the forest-native `hbat` at S's objects** (the twin of `BatZF1.hbat_jBFGZ`, hence of `BatFstG.hbat_jBFG`, with the
bind window's heads at a whole-step parse `Z`, ruling J7-24 (a)).

* **`hbat_jBFS`**: the `c_T` BAT member alive at the end of the `.first` window's reading at the run's log, from
  `BatST.batTow_JGS` at the block prover's log extension and the statement bridge on the bind window
  (`FirstCtMsg.hrd_cov`, `FirstCtBat.hru_cov`, both generic in the first rung), with the bind data frozen on the bind
  window's family by `BatRJ.hdat_forestG` at S's extractor `BatRX.cxSR`. Every object is S's (`BatST`'s module
  header): `jPkR lrV2`, `maskFieldR lrV2`, `firstBlockR lrV2`, `W2GoodAS`, `EvFirstAHS` with `firstVJS`, `TowVR lrV2`.

No premise carries a conclusion; no rekey fit; no probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatZB`'s, at block `1` (the header parse `zhJ` parses under the shared
rule and has the header's operations; failure control: the unit-step form does not parse).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatST
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatZF1
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF1

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run
open ZK60.Exec.Link (merkleEncV)
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (Role Shp FirstBlock FirstRungP BlockCfg NIt NItB firstOpeningProfile decodeTower)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL layX)
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ (jfI)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.FirstVJ (firstVJ)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A W2GoodA)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL batCt csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSt (runF_log_proj)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtPl (hqr_chs)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtBat (hru_cov)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf HdShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowV TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwG (batTow_JG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZT (batTow_JGZ)

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 jPkR maskFieldR firstBlockR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV (firstVJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSC (jfIG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR batTow_JGS)

/-! ## `hbat` at one block at S's objects -/

section Bat

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {SrcC : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
  (bi : BlkInst4 K L SrcC FirstRungP S Lay) (pr : JMProf bi.jp) (P : JSegP) (o : JHd)
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L)
  {μ : Type} (ro : Role) (dep kv rw2 nw : ℕ) (hrw : 32 + 8 * nw ≤ L) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
  (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (k : ℕ) (a₂ : ℕ)

/-- J's first rung at the windows `a₁ = i0J pr o`, `a₂` (installed tables, `jPk .. k`). -/
local notation "jJW" => jfIG U hbij (cxSR tags L h64L) P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) a₂
  (some P.kOpen) (xOfJP P.key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr P.key domain off bi.hdrLen)) tag
  ioIn ioOut checkOpening Rp bi.A (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes P.G.a.codeLog
  P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
  (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw)) rA rH Q hle k

local notation "Rn" => runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64)
local notation "Ef" => ChainEncF.toEnc (forestJ R Ks L st hinj hst)
local notation "Sj" => stepsF R Ks L off W hW hW64
local notation "Tk" => toTE (toTFK R Ks L off)

include hU in
/-- **`hbat` FOR `BatDoomG.hcFirst_jBG`, FOREST-NATIVE, AT ANY LATER CHAIN** (the twin of `BatFstJ.hbat_jBF`): the `c_T` BAT member alive at the end of the
`c_T` window's reading at the run's log, from J's acceptance, the bind window's heads, the statement's parent message
and `TowHd` on the `c_T` window's heads; no rekey fit. -/
theorem hbat_jBFS (LC : (HIn → Dig) → LaterCh) {WdT α : Type} (Wd : Wins WdT ι (ItF R Ks L) (QB L) Dig α) (w wB : WdT) (Ar : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (iP iA f aT a₃ : ℕ) (lbl : List UInt8)
    (fk : α → JOut) (hbiA : bi.A = Ar.bind (fun a => OC.ret (fk a)))
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (((Rn) Ar chs).runLog G).2)
    (hnc : NoCollL (((Rn) Ar chs).runLog G).2)
    (hwinB : ∃ hd, (Wd.root wB, hd) ∈ chs (Ar.run G) ∧ Wd.heads wB (Ar.run G) <+: hd)
    (hrootB : st (Wd.root wB) = (P.key, ⟨startMsg domain, hL⟩))
    (rB : List (NItB R L)) (Z : List Link.Stp) (hZ : Link.stpsOps Z = Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo))
    (hFvB : (Wd.heads wB (Ar.run G)).map Subtype.val
      = nHeads R L P.key 0 (Z ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (s : ℕ) (hsa : s ≤ i0J pr o) (hiA : bi.hdrLen < s) (hiH : bi.hdrLen + 10 < s)
    (hlS : s ≤ ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length)
    (hfr : ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length + 1 ≤ f)
    (hpl : ∀ m, ctMsg lbl ((((Ef (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)).take aT) = some m →
      ∃ (cp ca : ι) (τp τa : List (ItF R Ks L × Dig)) (qsp qsa : List (QB L)),
        (Ef cp).Chain G τp qsp
        ∧ (Ef ca).Chain G τa qsa
        ∧ (∀ y ∈ qsp, y ∈ (((Rn) Ar chs).runLog G).2.map Prod.fst)
        ∧ (∀ y ∈ qsa, y ∈ (((Rn) Ar chs).runLog G).2.map Prod.fst)
        ∧ absAtR (τp.map (Tk)) iP = some ((Ef ca).lastD G τa)
        ∧ absAtR (τa.map (Tk)) iA
          = some ((Ef (Wd.root wB)).lastD G ((Ef (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)))
        ∧ digOf? m = some ((Ef cp).lastD G τp)
        ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f)
    (m0 : List UInt8)
    (hm0 : ctMsg lbl ((((Ef (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)).take aT) = some m0)
    -- `BatTwG.batTow_JG`'s premises
    (hsw : P.G.a.width = BlockSources.shieldA.width)
    (fR : SrcC → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hA : bi.A.run G = o.jo)
    (hWa : JAccWG LC P.key domain { bi.jp with first := fR } k bi.hdrLen G o.jo bga rs acc)
    (hP : bi.jp.P = jPkR lrV2 tag ioIn ioOut checkOpening Rp k)
    (hsrc : BlockSources.mapShieldClaims acc.claims.a acc.claims.h bi.jp.P.logupSumClaim = some o.src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ P.G.k)
    (hnw : (towerClaims bi.jp.P acc).length ≤ P.wT)
    (hrows : P.G.a.rows = 36) (hmw : P.G.uWords ≤ P.G.a.width) (hu2 : 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads)
    (h64 : P.G.a.width < 2 ^ 64) (hfit : P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width)
    (hPm : bi.jp.P.maskVerify = maskFieldR lrV2 pr.tag pr.S)
    (hd1 : ∀ i, i < o.jo.2.slots.length → 1 ≤ (slotShape bi.jp.P i).2.2)
    (C : BlockCfg) (nttLog : ℕ) (E : FirstExpandOC L) (scJ : SrcC)
    (hse : bi.jp.srcEval acc.claims.a acc.claims.h bi.jp.P.logupSumClaim = some scJ)
    (hf : fR scJ = firstBlockR lrV2 (liftH G) tags P.G P.kOpen nttLog P.z o.src (E.expandH (liftH G)))
    (htg : bi.jp.tags = tags) (hcf : bi.jp.cfg = C) (hoA : o.jo.2.aRoot = o.aRoot) (hoH : o.jo.2.hRoot = o.hRoot)
    (hva : acc.claims.a.map Block.ZClaim.value = o.va)
    (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hdec : ∀ bytes, o.jo.1.2 = some bytes → ∀ fp tail,
      decodeTower C.later (E.expandH (liftH G) o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
    (hW2 : W2GoodAS tags h64L P.key domain { bi.jp with first := fR } bi.A U ro dep kv rw2 nw hrw enc eW rowOf colOf G)
    (hra : P.G.a.role = .a) (hrh : P.G.h.role = .h) (hLa : 32 + 8 * P.G.a.lanes ≤ L) (hLh : 32 + 8 * P.G.h.lanes ≤ L)
    (hrowsK : P.G.a.rows + P.G.h.rows ≤ 2 ^ P.G.k)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hLT : (startMsg (ascii firstOpeningProfile)).length ≤ L)
    (hrootT : st (Wd.root w) = (some P.kOpen, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
    (hTow : ∀ tgt pt gens, TowVR lrV2 (liftH G) domain pr tags P o pk tgt pt gens →
      TowHd (liftH G) domain pr P o pk R Ks off W (Wd.heads w (Ar.run G)) tgt pt gens)
    (haT : aT = 10) (ha₃ : a₃ = 9 + n2J P o + P.wB)
    (hXAH : ¬ EvFirstAHS tags L h64L (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes hLa hLh bi.A
      (fun o => o.2.aRoot) (fun o => o.2.hRoot)
      (firstVJS tags L h64L C.later E P.G.a.checks P.G.a.lanes P.G.h.lanes hLa hLh P.G.a.codeLog P.G.h.codeLog) G) :
    rdAlive W (batCt (jJW) R Ks off st hinj hst ((Rn) Ar chs) iP iA f lbl aT a₃ (jfBatLab (some P.kOpen))
        (((Rn) Ar chs).runLog G).2)
      (((Ef (Wd.root w)).chainFrom G [] ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)) := by
  -- the run's log is the block prover's log extended by `R0`
  obtain ⟨R0, hR0⟩ := runF_log_proj (forestJ R Ks L st hinj hst) (Sj) Ar chs fk G
  rw [← hbiA] at hR0
  -- the statement bridge on the bind window (`hrd_cov`, `hru_cov`)
  have hfamB : JFamEq (Ef (Wd.root wB)) (toTFK R Ks L off) (Sj) s
      (fun Pl Lr => ((jJW).datB Pl ((jJW).xOf₁ (Lr.take (jJW).a₁)), (jJW).uB Pl ((jJW).xOf₁ (Lr.take (jJW).a₁)))) :=
    BatRJ.hdat_forestG R Ks L st hinj hst off P.key domain hs hL (cxSR tags L h64L) bi.A U
      P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
      (CfJ (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
        (jPk tag ioIn ioOut checkOpening Rp k) P.wT)
      (vfJ U (jPk tag ioIn ioOut checkOpening Rp k) P.wT) aRJ hRJ (Sj) s (i0J pr o) hsa (Wd.root wB)
      (xOfJP P.key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr P.key domain off bi.hdrLen)) labA labH
      (haR_xOfJP P.key labA labH _ _ s _ hiA) (hhR_xOfJP P.key labA labH _ _ s _ hiH)
  obtain ⟨hdB, hmemB, hpreB⟩ := hwinB
  have hqrB := hqr_chs (forestJ R Ks L st hinj hst) (Sj) Ar chs G (Wd.root wB) _ hdB hmemB hpreB
  obtain ⟨hstB, hdatB⟩ := FirstCtMsg.hrd_cov R Ks off st hinj hst (jJW) W hW hW64 Wd w wB Ar chs G iP iA f aT lbl hng
    hnc hqrB (Sj) s hfamB hlS hfr hpl m0 hm0
  have huB := hru_cov R Ks off st hinj hst (jJW) W hW hW64 Wd w wB Ar chs G iP iA f aT lbl hng hqrB (Sj) s hfamB hlS
    hpl m0 hm0
  -- the BAT member on `c_T` at the block prover's log extended by `R0`
  have h := batTow_JGS U hU hbij domain pr R Ks L off st hinj hst W hW hW64 hs hL G P o hn hnQ e B bi.hdrLen tag ioIn
    ioOut checkOpening Rp tags h64L bi.A ro dep kv rw2 nw hrw enc eW rowOf colOf rA rH Q hle k a₂ (Wd.root wB) (Wd.root w)
    (Wd.heads wB (Ar.run G)) (Wd.heads w (Ar.run G)) LC hsw fR bga rs acc hA hWa hP hsrc hrA hrH hkr hnw hrows hmw hu2
    h64 hfit hPm hd1 C nttLog E scJ hse hf htg hcf hoA hoH hva hvh hkO hGg hzB hwT pk hpk hsq hdec hm2 hwB hW2 hra
    hrh hLa hLh hrowsK hrootB rB Z hZ hFvB h1ok h1fit hLT hrootT hTow ((Rn) Ar chs) iP iA f lbl aT a₃ haT ha₃ R0 hXAH m0
    hm0 (by rw [← hR0]; exact hstB) (by rw [← hR0]; exact hdatB) (by rw [← hR0]; exact huB)
  rw [← hR0] at h
  exact h

end Bat

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `BatZB`'s, at block `1` (the header parse `zhJ` parses under the
shared rule and has the header's operations; failure control: the unit-step form does not parse). No probability
bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatZB.nonVacuitySpec.Fixture
  premises x := BatZB.nonVacuitySpec.premises x
  honestAccepts x := BatZB.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatZB.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF1
