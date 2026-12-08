/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 12: **the head-count
prefix `hg` of the `.first` heads, from the run** (the premise `BatTwH.towHd_SX` left open).

`hg` is the guard of `ChsJ.gHdG` at `sHd = sEnt = 1`: the first `mH` record heads start with a one-item head and carry
at most `nH` items. Here, at the window steps `WinSt.stepsF R Ks L off W hW hW64`:

* **`hg_ofPfx`** (generic): when a parse-whole step list `Z` that starts with an absorb is a prefix of the record's
  operations, its items fit, and it has exactly `m` heads, the guard holds at `m` and every `n ≥ |stpsOps Z|`;
* **`nHeads_tow`**: the tower chain's steps `towStps P o cx tgt pt gens` have EXACTLY `mHS P = 16 + 2·G.k + wB` heads
  when the rung has `G.k` fold rounds, one pair per old column and `wB = 1 + 2·|cols|` (refines `WinSWf.hm_S`'s `≤`);
* **`ops_tow`**: they have `15 + 2·G.k + m2 + wB + 2·|gens|` operations (the item count);
* **`towVR_ex`**: an accepting leaf-rule replay at the recorded bind's draws gives a `TowVR` triple, with one pair
  per old column (`firstBlockReplayR_eq_some_iff`'s `pos.length = cols.length`);
* **`hg_termSW`**: `hg` at S's rule `WfS cIn gO G.k m2 wB lat`, offsets `offS`, head count `mHS PS` and item cap
  `nHS PS := 15 + 2·G.k + m2 + wB + (wB − 1)`, from the inputs `BatTwW.towHd_termSW` already takes (the record
  `hrec0`, the decode, the bind, the header equations, the block's tower acceptance): the triple from the acceptance
  (`BatTwW.hacc_S`, `towVR_ex`), its record prefix (`BatRecR.termT_towR`), whole steps (`WinSWf.hok_S`) and fits
  (`WinSWf.hfit_S`).

No premise carries a conclusion: every input is a run fact of the accepted block or a public constant. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the item cap at S's numbers (`G.k = 7`, `m2 = 69`, `wB = 551`) is
`1199`; failure control: with one pair fewer the operation count is `1197`, not `1199`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatFstJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSt
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block (Core)
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps towPre abOnly_towPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS hok_S hfit_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF flatMap_stepsF_val)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd heads_lp_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh towerVerifyG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 firstBlockR firstBlockReplayR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)

/-! ## 1. The guard from an exact step prefix (generic) -/

section Gen

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

/-- **`hg` FROM AN EXACT STEP PREFIX** (module header). -/
theorem hg_ofPfx (kS : Option Dig) (hk : Ks kS) (ops : List Op) (Z : List Link.Stp) (l x : List UInt8)
    (Z' : List Link.Stp) (hZ : Z = .ab l x :: Z')
    (hok : Link.StpOK (fun c => W (c + off kS)) 0 Z) (hp : Link.stpsOps Z <+: ops)
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps Z), NIt.Fits R L (.std kS it)) (n m : ℕ)
    (hm : (nHeads R L kS 0 Z).length = m) (hn : (Link.stpsOps Z).length ≤ n) :
    gHdG (stepsF R Ks L off W hW hW64) 1 1 n m (runHd R Ks L kS hk (fun c => W (c + off kS)) ops)
      = (runHd R Ks L kS hk (fun c => W (c + off kS)) ops).take m := by
  classical
  have hfitH : ∀ t ∈ Link.stpHeads 0 Z, (NIt.std kS t).Fits R L :=
    fun t ht => hfit t (Link.stpHeads_mem _ 0 Z hok t ht)
  have hv := BatFstJ.liftF_valN R Ks kS hk (Link.stpHeads 0 Z) hfitH
  have hlen : (liftF R Ks L kS hk (Link.stpHeads 0 Z)).length = m := by
    rw [← List.length_map (f := Subtype.val), hv]
    exact hm
  obtain ⟨t, ht⟩ := heads_lp_pfx R Ks L kS hk _ ops Z hok hp
  have htake : (runHd R Ks L kS hk (fun c => W (c + off kS)) ops).take m = liftF R Ks L kS hk (Link.stpHeads 0 Z) := by
    rw [← ht, List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]
  have hfirst : (((liftF R Ks L kS hk (Link.stpHeads 0 Z)).take 1).flatMap (stepsF R Ks L off W hW hW64).items).length
      = 1 := by
    subst hZ
    have h0 : (NIt.std kS (.absorb l x)).Fits R L := hfitH _ (by simp [Link.stpHeads])
    rw [Link.stpHeads, liftF, dite_eq_left_of_eq_true (eq_true h0)]
    rfl
  have hall : ((liftF R Ks L kS hk (Link.stpHeads 0 Z)).flatMap (stepsF R Ks L off W hW hW64).items).length
      = (Link.stpsOps Z).length := by
    have e := congrArg List.length (flatMap_stepsF_val R Ks L off W hW hW64 (liftF R Ks L kS hk (Link.stpHeads 0 Z)))
    rw [List.length_map, hv] at e
    rw [e]
    exact len_nHeads R L off W hW hW64 kS 0 Z hok hfit
  unfold gHdG
  rw [htake, ite_eq_left_of_eq_true _ _ (eq_true ⟨hfirst, hall ▸ hn⟩)]

end Gen

/-! ## 2. The tower chain's exact head and operation counts -/

section Counts

/-- **The tower chain has exactly `mHS P` heads** (module header). -/
theorem nHeads_tow (R : List UInt8 → Bool) (L : ℕ) (kO : Dig) (W' : UInt64 → ℕ) (P : JSegP) (o : JHd) (cx : Dig)
    (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (hok : Link.StpOK W' 0 (towStps P o cx tgt pt gens))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (towStps P o cx tgt pt gens)), NIt.Fits R L (.std (some kO) it))
    (hkr : o.rung.fold.rounds.length = P.G.k) (hgl : gens.length = o.rung.cols.length)
    (hwB : P.wB = 1 + 2 * o.rung.cols.length) :
    (nHeads R L (some kO) 0 (towStps P o cx tgt pt gens)).length = mHS P := by
  unfold nHeads
  rw [liftN_length R L (some kO) _ (fun it hit => hfit it (Link.stpHeads_mem W' 0 _ hok it hit)), stpHeads_length]
  have h9 : (towPre P o cx).length = 9 := by
    rw [← len_ops_ab _ (abOnly_towPre P o cx)]
    exact BatTwA.len_towPre P o cx
  unfold towStps mHS
  simp only [List.length_append, h9, s2, List.length_cons, foldStps_length, foldAb, List.length_map, hkr,
    List.length_nil, t3Stps_length, batStps]
  omega

/-- **The tower chain's operation count** (module header). -/
theorem ops_tow (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hkr : o.rung.fold.rounds.length = P.G.k) :
    (Link.stpsOps (towStps P o cx tgt pt gens)).length = 15 + 2 * P.G.k + P.m2 + P.wB + 2 * gens.length := by
  have ht3 : AbOnly (t3Stps pt gens) := fun s hs => abOnly_t3 pt gens s (List.mem_append_left _ hs)
  have hb : (Link.stpsOps (batStps P.wB)).length = 1 + P.wB := by
    simp [batStps, Link.stpsOps, Link.Stp.ops]
    omega
  unfold towStps
  rw [Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_append]
  simp only [List.length_append, BatTwA.len_towPre, BatTwA.len_s2, len_ops_ab _ ht3, t3Stps_length, hb, n2J, hkr]
  omega

end Counts

/-! ## 3. A `TowVR` triple from the acceptance -/

section Ex

variable (lr : LeafRule) {L : ℕ} (Gr : QB L → Dig) (domain : List UInt8) {SrcC FP : Type}
  {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp) (tags : Role → MTag)

/-- **An accepting leaf-rule replay at the recorded bind's draws gives a `TowVR` triple** (module header). -/
theorem towVR_ex (P : JSegP) (o : JHd) (pk : Dig) (nttLog : ℕ) (r : Tr × Dig × List Fp2) (b2 : Batch)
    (hws : drawFields (liftH Gr) (runOps (liftH Gr) (Tr.newKeyed (liftH Gr) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (r.2.2, r.1))
    (hacc : firstBlockReplayR lr (liftH Gr) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk)
      r.2.2 o.aRoot o.hRoot o.rung = some b2) :
    ∃ tgt pt gens, TowVR lr (liftH Gr) domain pr tags P o pk tgt pt gens ∧ gens.length = o.rung.cols.length
      ∧ o.rung.fold.rounds.length = P.G.k := by
  obtain ⟨-, tgt, ts, hcb, hkr, -, -, eps, t1, hst, -, point, ptarget, t2, c', hfr, pos, t3, hpos, hpl, gens, hold,
    -⟩ := (BatRA.firstBlockReplayR_eq_some_iff lr (liftH Gr) tags P.G P.kOpen nttLog P.z o.src
      (cxJ (liftH Gr) domain pr P o pk) r.2.2 o.aRoot o.hRoot o.rung b2).mp hacc
  refine ⟨tgt, ptarget, gens, ⟨r.2.2, r.1, ts, eps, t1, point, t2, c', pos, t3, hws, hcb, hst, hfr, hpos, hold⟩,
    ?_, hkr⟩
  rw [BatST.oldColsR_length lr (liftH Gr) tags _ _ _ _ _ _ _ hold, hpl, min_self]

end Ex

/-! ## 4. `hg` at S -/

section AtS

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0)
  (sJ : ClsStmt Hdr) {Lq : ℕ} (cnt m2 wB : ℕ)

/-- S's first-rung segment parameters at the public instance's block key and NTT log. -/
local notation "PS" => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog cnt m2 wB

/-- S's block configuration. -/
local notation "CS" => ZK60.J.Blk.jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog

/-- **The item cap**: `15 + 2·G.k + m2 + wB + (wB − 1)` (the operation count at `wB = 1 + 2·|gens|`). -/
def nHS (P : JSegP) : ℕ := 15 + 2 * P.G.k + P.m2 + P.wB + (P.wB - 1)

variable (Gr : QB Lq → Dig) (Ks : Option Dig → Prop) [DecidablePred Ks]
  {Jp : ZK60.J.Blk.JParams BlockSrc FirstRungP} (pr : ZK60.J.Blk.JMProf Jp) {Oo : Type}

/-- **`hg` AT S'S RULE, OFFSETS, HEAD COUNT AND ITEM CAP, FROM THE RUN** (module header). -/
theorem hg_termSW (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (cIn gO : ℕ) (lat : List ℕ)
    (hW : ∀ k, 0 < WfS cIn gO (PS).G.k m2 wB lat k) (hW64 : ∀ k, WfS cIn gO (PS).G.k m2 wB lat k ≤ 2 ^ 64)
    (h64 : cIn + 28366 + gO + ((PS).G.k + 1 + m2) < 2 ^ 64) (o : JHd) (pk : Dig)
    (hk : Ks (some (PS).kOpen)) (k : ℕ)
    (out : ((List ZK60.J.Blk.JOut × Oo) × List (List Op) × List Op) × List (List Op))
    (nBT : ℕ → ℕ) (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr)
    (hrec0 : out.2.getD k [] = ((jcTermOCHT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags CS
      (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ)) nBT k fr sc tM).run Gr).2)
    (hcap : sc.2.1.length + sc.2.2.length ≤ nBT k) (d : FirstRungP × LaterTail)
    (hd : (jcDecTowerOC (CS).later ((firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ)).dec sc.1 fr.1.aRoot fr.1.hRoot)
      (fr.2.getD [])).run Gr = some d)
    (hd1 : d.1 = o.rung) (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC (CS).kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 (CS).allowZero).run Gr = some r)
    (haR : fr.1.aRoot = o.aRoot) (hhR : fr.1.hRoot = o.hRoot) (hsrc : sc.1 = o.src) (hva : sc.2.1 = o.va)
    (hvh : sc.2.2 = o.vh)
    (htM : tM = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) cfg.domain (PS).key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : (PS).wT = o.va.length + o.vh.length) (hpk : (PS).key = some pk)
    (hsq : (blkTr cfg.domain pr (liftH Gr) PS o).counter = UInt64.ofNat (PS).cnt)
    (hm2 : (PS).m2 = idxCnt (PS).G.a.checks (PS).G.a.checks) (hwB : (PS).wB = 1 + 2 * o.rung.cols.length)
    (lc : LaterCh) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (bytes : List UInt8) (t' : Tr)
    (hdec : ∀ fp tail, decodeTower (CS).later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hv : towerVerifyG (liftH Gr) lc (cfg.pubAt sJ).tags CS
      (firstBlockR lrV2 (liftH Gr) (cfg.pubAt sJ).tags (PS).G (PS).kOpen (cfg.pubAt sJ).nttLog (PS).z o.src expand)
      tM o.aRoot o.hRoot o.va o.vh bytes = some t') :
    gHdG (stepsF (fun _ => false) Ks Lq (offS (PS).kOpen cIn gO) (WfS cIn gO (PS).G.k m2 wB lat) hW hW64) 1 1
        (nHS PS) (mHS PS)
        (runHd (fun _ => false) Ks Lq (some (PS).kOpen) hk
          (fun c => WfS cIn gO (PS).G.k m2 wB lat (c + offS (PS).kOpen cIn gO (some (PS).kOpen))) (out.2.getD k []))
      = (runHd (fun _ => false) Ks Lq (some (PS).kOpen) hk
          (fun c => WfS cIn gO (PS).G.k m2 wB lat (c + offS (PS).kOpen cIn gO (some (PS).kOpen)))
          (out.2.getD k [])).take (mHS PS) := by
  have hr' : (jcBindBlockOC (CS).kOpen tM o.aRoot o.hRoot o.va o.vh (CS).allowZero).run Gr = some r := by
    rw [← haR, ← hhR, ← hva, ← hvh]
    exact hr
  obtain ⟨b2, hacc⟩ := BatTwW.hacc_S cfg sJ cnt m2 wB Gr pr o pk lc expand bytes t' tM htM hwT hpk hsq hdec hv r hr'
  have hws := BatRecT.bind_ws Gr cfg.domain pr PS o tM htM hwT (PS).zB r hr'
  obtain ⟨tgt, pt, gens, hT, hgl, hkr⟩ := towVR_ex lrV2 Gr cfg.domain pr (cfg.pubAt sJ).tags PS o pk
    (cfg.pubAt sJ).nttLog r b2 hws hacc
  obtain ⟨hkO, hGg, hzB, -⟩ := BatSG.jSegS_cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog cnt m2 wB
  have hp := BatRecR.termT_towR Gr cfg.domain pr (lrV2OC (L := Lq)) (auLeaf (lrV2OC (L := Lq)).oc)
    (cfg.pubAt sJ).tags PS o CS (cfg.pubAt sJ).nttLog (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ))
    (BatTwR.hF_S cfg sJ cnt m2 wB) nBT k fr sc tM hcap d hd hd1 r hr haR hhR hsrc hva hvh htM hkO hGg hzB hwT pk hpk
    hsq hm2 hwB b2 hacc tgt pt gens hT
  rw [← hrec0] at hp
  have hchk : (PS).G.a.checks = 275 := (BatPin.gfS_nums (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).2.2.1
  have hm2p : 0 < m2 := by
    show 0 < (PS).m2
    rw [hm2, hchk]
    exact BatTwW.idxCnt_pos 275 (by norm_num)
  have hwBp : 0 < wB := by
    show 0 < (PS).wB
    rw [hwB]
    omega
  have hok := hok_S cIn gO (PS).G.k m2 wB lat (PS).kOpen PS o (cxJ (liftH Gr) cfg.domain pr PS o pk) tgt pt gens rfl
    rfl rfl hkr hm2p hwBp h64
  have hfit := hfit_S Lq hL20 hL64 (some (PS).kOpen) PS o (cxJ (liftH Gr) cfg.domain pr PS o pk) tgt pt gens
  refine hg_ofPfx (fun _ => false) Ks Lq (offS (PS).kOpen cIn gO) (WfS cIn gO (PS).G.k m2 wB lat) hW hW64
    (some (PS).kOpen) hk (out.2.getD k []) (towStps PS o (cxJ (liftH Gr) cfg.domain pr PS o pk) tgt pt gens)
    (ascii "b6b-native-rung-parent") (cxJ (liftH Gr) cfg.domain pr PS o pk).toList _ rfl hok hp hfit (nHS PS) (mHS PS)
    (nHeads_tow (fun _ => false) Lq (PS).kOpen _ PS o _ tgt pt gens hok hfit hkr hgl hwB) ?_
  rw [ops_tow PS o _ tgt pt gens hkr, hgl]
  unfold nHS
  rw [hwB]
  omega

end AtS

/-! ## Non-vacuity -/

/-- **Witness**: S's item cap at `G.k = 7`, `m2 = 69`, `wB = 551` is `1199`. -/
theorem fx_cap : 15 + 2 * 7 + 69 + 551 + (551 - 1) = 1199 := by norm_num

/-- **Failure control**: with `274` pairs (one fewer than `|cols| = 275`) the operation count is `1197`, not the
cap. -/
theorem fx_short : 15 + 2 * 7 + 69 + 551 + 2 * 274 ≠ 1199 := by norm_num

/-- The component's non-vacuity (gate convention): `fx_cap`; failure control `fx_short`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 275
  honestAccepts n := 15 + 2 * 7 + 69 + 551 + 2 * n = 1199 ∧ 15 + 2 * 7 + 69 + 551 + 2 * (n - 1) ≠ 1199

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(275 : ℕ), rfl, by norm_num, by norm_num⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG
