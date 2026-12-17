/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108; the coordinator's ruling on FINDING 23, option (a): `Rm := fun _ =>
false` everywhere in the J bundle), the forest-native `hbat` producer, part 4: **the twins of `FirstCtBat.hbat_jB` and
`FinJ4F.hcFirst_of_bat_jB`'s `hbat` with no rekey fit, and `TowHd` at the bundle's gated rung heads**.

* **`hbat_jBF`**: `FirstCtAsm.hcFirst_jB`'s `hbat` at a block (the `c_T` BAT member alive at the end of the `.first`
  window's reading, at the run's log), from `BatTwJ.batTow_J` at the block prover's log extension `R0` of
  `FirstCtSt.runF_log_proj`, the statement bridge by `FirstCtMsg.hrd_cov` and `FirstCtBat.hru_cov` on the bind window
  (as `hbat_jB`); the windows `a₁ = i0J` at the run's header (a window at a constant `a₁` is reached by rewriting with
  `i0J pr o = a₁`), `aT = 10`, `a₃ = 9 + n2J + wB`;
* **`liftF_valN`**, **`gHdG_towHd`**, **`towHd_rungHdG`**: `BatTwJ.TowHd` holds for the bundle's `.first` heads
  `RungGJ.rungHdG … (some K_open) … k out` (the gated, guarded prefix `gHdG` of block `k`'s record heads
  `CBChs.runHd (out.2.getD k [])`) with `r` = the next `mH − |nHeads (towStps …)|` heads of the record, whenever block
  `k`'s gate `GateR` holds, the guard holds, `mH` reaches `towStps`'s heads, and the record starts with
  `stpsOps (towStps … tgt pt gens)` (whole steps, fitting). `hcFirst` at a block is then `FirstCtAsm.hcFirst_jB` with
  `hbat := hbat_jBF …` (after `rw [hPeq]`, as `FinJ4F.hcFirst_of_bat_jB` does).

Compared with `FinJ4F.hcFirst_of_bat_jB`'s `hBatData`, `hbat_jBF` drops the three rekey fits `hfA`/`hfC`/`hfF`, the nest
head count, the nest shift `hdrop`/`hdl`/`hd0`, the anchor/plan/first `prev` equations and the fits of the tower's
std items as NEST heads; the run's header `o` may be chosen per oracle; the tower's items enter once, as `TowHd` on the
`c_T` window's own heads. No premise carries a conclusion. The constant does not move (no bound touched; no new bad
event).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `SegJ`'s fixture the tower chain's step list `towStps` is nonempty (its
first step is the parent absorb), so `TowHd`'s heads `nHeads … (towStps …) ++ r` read a nonempty BAT chain; failure
control: the empty step list is not `towStps` (empty heads cannot meet `TowHd`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwinJTT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungGJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatFstJ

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
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm (XwF GdLen BindHd MsgIn hcFirst_jB bad_jb4At)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf HdShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowV TowHd batTow_J)
open scoped ENNReal

/-! ## 1. `hbat` at one block -/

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
  {μ : Type} (ro : Role) (dep kv rw2 : ℕ) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
  (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (k : ℕ) (a₂ : ℕ)

/-- J's first rung at the windows `a₁ = i0J pr o`, `a₂` (installed tables, `jPk .. k`). -/
local notation "jJW" => jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) a₂
  (some P.kOpen) (xOfJP P.key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr P.key domain off bi.hdrLen)) tag
  ioIn ioOut checkOpening Rp tags h64L bi.A (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.a.codeLog
  P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
  (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64L U ro dep kv rw2)) rA rH Q hle k

local notation "Rn" => runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64)
local notation "Ef" => ChainEncF.toEnc (forestJ R Ks L st hinj hst)
local notation "Sj" => stepsF R Ks L off W hW hW64
local notation "Tk" => toTE (toTFK R Ks L off)

include hU in
/-- **`hbat` FOR `FirstCtAsm.hcFirst_jB`, FOREST-NATIVE** (module header): the `c_T` BAT member alive at the end of the
`c_T` window's reading at the run's log, from J's acceptance, the bind window's heads, the statement's parent message
and `TowHd` on the `c_T` window's heads; no rekey fit. -/
theorem hbat_jBF {WdT α : Type} (Wd : Wins WdT ι (ItF R Ks L) (QB L) Dig α) (w wB : WdT) (Ar : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (iP iA f aT a₃ : ℕ) (lbl : List UInt8)
    (fk : α → JOut) (hbiA : bi.A = Ar.bind (fun a => OC.ret (fk a)))
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (((Rn) Ar chs).runLog G).2)
    (hnc : NoCollL (((Rn) Ar chs).runLog G).2)
    (hwinB : ∃ hd, (Wd.root wB, hd) ∈ chs (Ar.run G) ∧ Wd.heads wB (Ar.run G) <+: hd)
    (hrootB : st (Wd.root wB) = (P.key, ⟨startMsg domain, hL⟩))
    (rB : List (NItB R L))
    (hFvB : (Wd.heads wB (Ar.run G)).map Subtype.val
      = nHeads R L P.key 0 (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) ++ rB)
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
    -- `BatTwJ.batTow_J`'s premises
    (hsw : P.G.a.width = BlockSources.shieldA.width)
    (fR : SrcC → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hA : bi.A.run G = o.jo)
    (hWa : JAccW P.key domain { bi.jp with first := fR } k bi.hdrLen G o.jo bga rs acc)
    (hP : bi.jp.P = jPk tag ioIn ioOut checkOpening Rp k)
    (hsrc : BlockSources.mapShieldClaims acc.claims.a acc.claims.h (jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some o.src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ P.G.k)
    (hnw : (towerClaims (jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ P.wT)
    (hrows : P.G.a.rows = 36) (hmw : P.G.uWords ≤ P.G.a.width) (hu2 : 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads)
    (h64 : P.G.a.width < 2 ^ 64) (hfit : P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width)
    (hPm : bi.jp.P.maskVerify = maskField pr.tag pr.S)
    (hd1 : ∀ i, i < o.jo.2.slots.length → 1 ≤ (slotShape bi.jp.P i).2.2)
    (C : BlockCfg) (nttLog : ℕ) (E : FirstExpandOC L) (scJ : SrcC)
    (hse : bi.jp.srcEval acc.claims.a acc.claims.h bi.jp.P.logupSumClaim = some scJ)
    (hf : fR scJ = ZK60.B6b.TowerExec.firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src (E.expandH (liftH G)))
    (htg : bi.jp.tags = tags) (hcf : bi.jp.cfg = C) (hoA : o.jo.2.aRoot = o.aRoot) (hoH : o.jo.2.hRoot = o.hRoot)
    (hva : acc.claims.a.map Block.ZClaim.value = o.va)
    (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hdec : ∀ bytes, o.jo.1.2 = some bytes → ∀ fp tail,
      decodeTower C.later (E.expandH (liftH G) o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
    (hW2 : W2GoodA tags h64L P.key domain { bi.jp with first := fR } bi.A U ro dep kv rw2 enc eW rowOf colOf G)
    (hra : P.G.a.role = .a) (hrh : P.G.h.role = .h) (hLa : 8 * P.G.a.lanes ≤ L) (hLh : 8 * P.G.h.lanes ≤ L)
    (hrowsK : P.G.a.rows + P.G.h.rows ≤ 2 ^ P.G.k)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hLT : (startMsg (ascii firstOpeningProfile)).length ≤ L)
    (hrootT : st (Wd.root w) = (some P.kOpen, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
    (hTow : ∀ tgt pt gens, TowV (liftH G) domain pr tags P o pk tgt pt gens →
      TowHd (liftH G) domain pr P o pk R Ks off W (Wd.heads w (Ar.run G)) tgt pt gens)
    (haT : aT = 10) (ha₃ : a₃ = 9 + n2J P o + P.wB)
    (hXAH : ¬ EvFirstAH (merkleEncV (tags .a) L h64L) (merkleEncV (tags .h) L h64L)
      (absDigC (chainEncB P.key domain hs L hL)) bi.A (fun o => o.2.aRoot) (fun o => o.2.hRoot)
      (firstVJ tags L h64L C.later E P.G.a.checks P.G.a.codeLog P.G.h.codeLog) G) :
    rdAlive W (batCt (jJW) R Ks off st hinj hst ((Rn) Ar chs) iP iA f lbl aT a₃ (jfBatLab (some P.kOpen))
        (((Rn) Ar chs).runLog G).2)
      (((Ef (Wd.root w)).chainFrom G [] ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)) := by
  -- the run's log is the block prover's log extended by `R0`
  obtain ⟨R0, hR0⟩ := runF_log_proj (forestJ R Ks L st hinj hst) (Sj) Ar chs fk G
  rw [← hbiA] at hR0
  -- the statement bridge on the bind window (`hrd_cov`, `hru_cov`)
  have hfamB : JFamEq (Ef (Wd.root wB)) (toTFK R Ks L off) (Sj) s
      (fun Pl Lr => ((jJW).datB Pl ((jJW).xOf₁ (Lr.take (jJW).a₁)), (jJW).uB Pl ((jJW).xOf₁ (Lr.take (jJW).a₁)))) :=
    ZK60.Lib.SegmentRun.JTowerSound.BindWin.hdat_forest R Ks L st hinj hst off P.key domain hs hL tags h64L bi.A U
      P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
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
  have h := batTow_J U hU hbij domain pr R Ks L off st hinj hst W hW hW64 hs hL G P o hn hnQ e B bi.hdrLen tag ioIn
    ioOut checkOpening Rp tags h64L bi.A ro dep kv rw2 enc eW rowOf colOf rA rH Q hle k a₂ (Wd.root wB) (Wd.root w)
    (Wd.heads wB (Ar.run G)) (Wd.heads w (Ar.run G)) hsw fR bga rs acc hA hWa hP hsrc hrA hrH hkr hnw hrows hmw hu2
    h64 hfit hPm hd1 C nttLog E scJ hse hf htg hcf hoA hoH hva hvh hkO hGg hzB hwT pk hpk hsq hdec hm2 hwB hW2 hra
    hrh hLa hLh hrowsK hrootB rB hFvB h1ok h1fit hLT hrootT hTow ((Rn) Ar chs) iP iA f lbl aT a₃ haT ha₃ R0 hXAH m0
    hm0 (by rw [← hR0]; exact hstB) (by rw [← hR0]; exact hdatB) (by rw [← hR0]; exact huB)
  rw [← hR0] at h
  exact h

end Bat

/-! ## 2. `TowHd` at the gated rung heads -/

section Heads

open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd heads_lp_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungHdJ (rungHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR rungHdG)

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}

/-- **Fitting items lift whole**: the forest lift of items that all fit is their nest lift. -/
theorem liftF_valN (kS : Option Dig) (hk : Ks kS) : ∀ ts : List TItem, (∀ t ∈ ts, (NIt.std kS t).Fits R L) →
    (liftF R Ks L kS hk ts).map Subtype.val = liftN R L kS ts
  | [], _ => rfl
  | t :: ts, h => by
    have hF : (NIt.std kS t).Fits R L := h t List.mem_cons_self
    have ih := liftF_valN kS hk ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    rw [liftF, dite_eq_left_of_eq_true (eq_true hF), liftN, dif_pos hF, List.map_cons, ih]

/-- **A guarded head prefix of a record's lifted step heads carries a fitting whole-step prefix `Z` of the record**:
when `stpsOps Z` is a prefix of the operations, `Z` has whole steps and fits, the guard holds and the head count `m`
reaches `Z`'s heads, the heads are `nHeads kS 0 Z ++ r` with `r` the next `m − |nHeads kS 0 Z|` heads of the record. -/
theorem gHdG_towHd (S : Steps (ItF R Ks L)) (kS : Option Dig) (hk : Ks kS) (W' : UInt64 → ℕ) (ops : List Op)
    (Z : List Link.Stp) (hok : Link.StpOK W' 0 Z) (hp : Link.stpsOps Z <+: ops)
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps Z), NIt.Fits R L (.std kS it)) (sHd sEnt n m : ℕ)
    (hm : (nHeads R L kS 0 Z).length ≤ m)
    (hg : gHdG S sHd sEnt n m (runHd R Ks L kS hk W' ops) = (runHd R Ks L kS hk W' ops).take m) :
    (gHdG S sHd sEnt n m (runHd R Ks L kS hk W' ops)).map Subtype.val
      = nHeads R L kS 0 Z ++ (((runHd R Ks L kS hk W' ops).drop (nHeads R L kS 0 Z).length).take
          (m - (nHeads R L kS 0 Z).length)).map Subtype.val := by
  have hfitH : ∀ t ∈ Link.stpHeads 0 Z, (NIt.std kS t).Fits R L :=
    fun t ht => hfit t (Link.stpHeads_mem W' 0 Z hok t ht)
  have hv := liftF_valN R Ks kS hk (Link.stpHeads 0 Z) hfitH
  have hlen : (liftF R Ks L kS hk (Link.stpHeads 0 Z)).length = (nHeads R L kS 0 Z).length := by
    rw [← List.length_map (f := Subtype.val), hv]
    rfl
  obtain ⟨t, ht⟩ := heads_lp_pfx R Ks L kS hk W' ops Z hok hp
  rw [hg, ← ht, List.take_append, List.take_of_length_le (by rw [hlen]; exact hm), hlen,
    List.drop_left' hlen, List.map_append, hv]
  rfl

variable {SrcC FP Oo : Type}

/-- **`TowHd` AT THE GATED RUNG HEADS** (`RungGJ.rungHdG`, the `.first` window's heads of the bundle): when block `k`'s
gate holds, the guard holds, the head count `mH` reaches `towStps`'s heads, and the tower record of block `k` starts
with the operations of `towStps … tgt pt gens` (whole steps under `K_open`, every item fitting), `TowHd` holds with
`r` the next `mH − |nHeads (towStps …)|` heads of the record. -/
theorem towHd_rungHdG (H : HIn → Dig) (domain : List UInt8) {Jp : ZK60.J.Blk.JParams SrcC FP}
    (pr : ZK60.J.Blk.JMProf Jp) (P : JSegP) (o : JHd) (pk : Dig) (off : Option Dig → UInt64) (W : UInt64 → ℕ)
    (S : Steps (ItF R Ks L)) (hk : Ks (some P.kOpen)) (sHd sEnt nH mH : ℕ) (key : Option Dig)
    (Jb : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (lo hi : ℕ → ℕ) (o0 : JOut) (k : ℕ)
    (out : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (tgt pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2))
    (hgate : GateR (L := L) R key Jb nB lo hi o0 k out)
    (hg : gHdG S sHd sEnt nH mH (runHd R Ks L (some P.kOpen) hk (fun c => W (c + off (some P.kOpen))) (out.2.getD k []))
      = (runHd R Ks L (some P.kOpen) hk (fun c => W (c + off (some P.kOpen))) (out.2.getD k [])).take mH)
    (hrec : Link.stpsOps (towStps P o (BatTwJ.cxJ H domain pr P o pk) tgt pt gens) <+: out.2.getD k [])
    (hok : Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (towStps P o (BatTwJ.cxJ H domain pr P o pk) tgt pt gens))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (towStps P o (BatTwJ.cxJ H domain pr P o pk) tgt pt gens)),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hm : (nHeads R L (some P.kOpen) 0 (towStps P o (BatTwJ.cxJ H domain pr P o pk) tgt pt gens)).length ≤ mH) :
    TowHd H domain pr P o pk R Ks off W
      (rungHdG R Ks S P.kOpen hk (fun c => W (c + off (some P.kOpen))) sHd sEnt nH mH key Jb nB lo hi o0 k out)
      tgt pt gens := by
  have hT : rungHdG R Ks S P.kOpen hk (fun c => W (c + off (some P.kOpen))) sHd sEnt nH mH key Jb nB lo hi o0 k out
      = gHdG S sHd sEnt nH mH
        (runHd R Ks L (some P.kOpen) hk (fun c => W (c + off (some P.kOpen))) (out.2.getD k [])) := by
    unfold rungHdG
    rw [ite_eq_left_of_eq_true _ _ (eq_true hgate)]
    rfl
  rw [hT]
  exact ⟨_, gHdG_towHd R Ks S (some P.kOpen) hk _ _ _ hok hrec hfit sHd sEnt nH mH hm hg, hok, hfit⟩

end Heads

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JTowerSound.SegJ (nvP nvO)

/-- **Witness**: the tower chain's step list at `SegJ`'s fixture is nonempty (its first step is the parent absorb), so
`TowHd`'s heads `nHeads … (towStps …)` read a nonempty BAT chain. -/
theorem fxTowHd_ne : towStps nvP nvO zeroDig Fp2.zero Fp2.zero [] ≠ [] := by
  simp [towStps, ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA.towPre]

/-- **Failure control**: the empty step list is not `towStps` at the fixture (the head equation fails on empty heads). -/
theorem fxTowHd_fail : ([] : List Link.Stp) ≠ towStps nvP nvO zeroDig Fp2.zero Fp2.zero [] :=
  fun h => fxTowHd_ne h.symm

/-- The component's non-vacuity (gate convention): `fxTowHd_ne`; failure control `fxTowHd_fail`. No probability
bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ([] : List Link.Stp) ≠ towStps nvP nvO zeroDig Fp2.zero Fp2.zero []
  honestAccepts _ := towStps nvP nvO zeroDig Fp2.zero Fp2.zero [] ≠ []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxTowHd_fail, fxTowHd_ne⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatFstJ
