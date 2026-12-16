/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), item 6a (at S): **the later chain's
facts `LaterChainFactsG` at the block** (the twin of `SBLc.lcfC` at the block's tower record).

* **`lStps_eq`**, **`fstT_eq`**, **`s2_run`**, **`pre_hd`** (generic): a later rung's steps begin with `lPre`; the
  first rung's `ε` transcript `firstStartT (firstT0 ..)` is the tower start after `towPre` and the target and
  mask-sum absorbs; segment 2's run; the keyed trace of `towStps` starts with an absorb of the plan digest;
* **`chainGd_S`** (at S): on `SBLhS.chainL_S`'s premises every entry of the block `.later` chain carries a one-key
  item under the block key (the guard `hgd` at every cut);
* **`lcfB`** (at S, every `Pr`): on the record's tower values (`towStps P o cx tgt pt gens`, its counts, the later
  transcripts `b2.tr`, `b3.tr`, `bB.tr`, the round and pair counts, and block `k`'s record at `vOCSE2`) and a
  `LaterFirstVals` record `fv` at the block reader `SBKr.jfJB` (rule `SBKw.WfL`, `a₁ = 9`, `a₂ = 10`, key
  `some P₀.blockKey`) whose values are the record's (`SBFbS.firstB_S`'s conclusions), at every window `Wd` whose
  root is the tower root and whose heads are `SolLatHeadsS.laterHeads k`: a `LaterChainFactsG` record at
  `xF := SBXn.childXH 9 (SBKw.WfL ..)`, S's forest, steps and offsets `SolLatHeadsS.a2`, `SBKs.b2aB .. aPB`.
  `hτC` from `SBLhS.chainL_S`, `hpre` from `SBStB.tRem_pre`, `hok2/3/B` from `SBStB.stpOK_blk` and `stpOK_cut4`,
  `hrd` from `SBHrB.fL_readAll_JB` (cut as `SBLc.lcfC`), `hcx` from `SBXn.childXH_some`, `hgd` from `chainGd_S`.

Premises: run facts the provider holds (`SBPnK.pinB_recK`'s outputs, `SBOf.pin_lens`, `SBFbS.firstB_S`'s values),
the window's root and heads (`BatHcG.hwL_FG`), and public shape equalities. None carries a conclusion. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBFbS`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFbS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLhS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBStB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHrB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBOf
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBKs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBKr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGL
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLcF

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockSrc NIt NItB Trans Batch LaterTail LaterP firstStartT firstT0 blockT3 keyBytes Shp WTerm)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JTower (JHd JSegP idxCnt AbOnly s2 foldAb t3Stps batStps stpOK_left stpOK_right keyE n2J
  foldStps stpOK_abOnly rdStps fpB hdRd foldDigs)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL rsLB lt3Stps tRem_keyed)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (fL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFirstVals)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXk (LaterChainFactsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXn (childXH childXH_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT towerDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF RlF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS WfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps towPre abOnly_towPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (w2V w3V bV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBKr (jfJB)

/-! ## 1. Generic -/

section Gen

/-- A later rung's steps begin with `lPre`. -/
theorem lStps_eq (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (m2 : ℕ) (pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (wB : ℕ) :
    lStps T root b p m2 pt gens wB = lPre T root b ++ (rdStps (rsL p m2) ++ (lt3Stps pt gens ++ rdStps (rsLB wB))) :=
  rfl

variable (H : HIn → Dig)

/-- **The first rung's `ε` transcript is the tower start after `towPre`, the target and the mask sum.** -/
theorem fstT_eq (P : JSegP) (o : JHd) (cx : Dig) (tgt : Fp2) :
    firstStartT H P.G (firstT0 H P.kOpen P.G cx) o.aRoot o.hRoot tgt o.rung.fold.maskSum
      = ((runOps H (Tr.newKeyed H towerDom (some P.kOpen)) (Link.stpsOps (towPre P o cx))).absorb H
          (ascii "b6b-source-fold-target") (fpB [tgt])).absorb H (ascii "b6b-source-fold-mask-sum")
          (fpB [o.rung.fold.maskSum]) := by
  rw [BridgeH.First.jcFirstStart_ops, BridgeH.First.jcFirstT0_ops, ← runOps_append,
    ← BatRecJ.towPre_ops P o cx tgt, runOps_append]
  rfl

/-- **Segment 2's run**: the target, the mask sum, `ε`'s squeeze, the fold rounds, the W2 root, the positions. -/
theorem s2_run (T : Tr) (P : JSegP) (o : JHd) (x : Fp2) :
    runOps H T (Link.stpsOps (s2 P o x))
      = runOps H ((runOps H ((((T.absorb H (ascii "b6b-source-fold-target") (fpB [x])).absorb H
          (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).2)
          (Link.stpsOps (foldStps (foldAb o)))).absorb H (ascii "b6b-bind-w2-before-old-positions")
          o.rung.w2Root.toList) (List.replicate P.m2 Op.squeeze) := by
  unfold s2
  rw [Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_append, Link.stpsOps_cons,
    Link.stpsOps_cons, Link.stpsOps_nil]
  simp only [Link.Stp.ops, runOps_append, List.replicate_one, List.append_nil]
  rfl

/-- **The keyed trace of `towStps` starts with an absorb of the plan digest.** -/
theorem pre_hd (kk : Option Dig) (off : Option Dig → UInt64) (T0 : Tr) (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (n : ℕ) :
    ∃ lbl d, (((opTrace H T0 (Link.stpsOps (towStps P o cx tgt pt gens))).map (keyE kk off)).take (n + 1))[0]?
      = some (TItem.absorb lbl cx.toList, d) := by
  obtain ⟨rest, hr⟩ := SBFbS.towStps_hd P o cx tgt pt gens
  rw [hr]
  exact ⟨_, _, rfl⟩

/-- `pre_hd` with the tower values read off a count hypothesis. -/
theorem pre_hdZ (kk : Option Dig) (off : Option Dig → UInt64) (T0 : Tr) {P : JSegP} {o : JHd} {cx : Dig} {tgt pt : Fp2}
    {gens : List (ℕ × Fp2 × Fp2)} {n : ℕ} (_hZ : (towStps P o cx tgt pt gens).length = n) (m : ℕ) :
    ∃ lbl d, (((opTrace H T0 (Link.stpsOps (towStps P o cx tgt pt gens))).map (keyE kk off)).take (m + 1))[0]?
      = some (TItem.absorb lbl cx.toList, d) :=
  pre_hd H kk off T0 P o cx tgt pt gens m

/-- Name the tower values of a count hypothesis. -/
theorem tow_vals {P : JSegP} {o : JHd} {cx : Dig} {tgt pt : Fp2} {gens : List (ℕ × Fp2 × Fp2)} {n : ℕ}
    (_hZ : (towStps P o cx tgt pt gens).length = n) : ∃ P' o' cx', P' = P ∧ o' = o ∧ cx' = cx :=
  ⟨P, o, cx, rfl, rfl, rfl⟩

/-- The first rung's fold rounds from its segment-2 count. -/
theorem kr_of_n2J {P : JSegP} {o : JHd} {m kr : ℕ} (h : n2J P o = 3 + 2 * P.G.k + 1 + m) (hm : P.m2 = m)
    (hk : P.G.k = kr) : o.rung.fold.rounds.length = kr := by
  unfold n2J at h
  omega

/-- A list of two-element blocks has twice the length. -/
theorem len_flat2 {α β : Type} (f g : α → β) : ∀ l : List α, (l.flatMap fun x => [f x, g x]).length = 2 * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, len_flat2 f g l, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- **The tower steps' count**: `17`, two per fold round, two per pair. -/
theorem towStps_cnt (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (towStps P o cx tgt pt gens).length = 17 + 2 * o.rung.fold.rounds.length + 2 * gens.length := by
  unfold towStps towPre s2 t3Stps batStps foldStps foldAb ZK60.Lib.SegmentRun.JTower.geoAb
    ZK60.Lib.SegmentRun.JTower.startAb
  simp only [List.length_append, List.length_cons, List.length_nil, len_flat2, List.length_map]
  omega

end Gen

/-! ## 2. `hrd` at the block reader (generic) -/

section Hrd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → List (TItem × Dig))
  (datB : List (QB L × Dig) → List (TItem × Dig) →
      ZK60.B6b.BindData K (Fin (2 ^ s.codeLog)) (Fin (s.width + s.pads)) (Fin wT) kr)
  (uB : List (QB L × Dig) → List (TItem × Dig) → Fin (2 ^ s.codeLog) → K)
  (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)
  (nttLog : ℕ) (tsOf : List (TItem × Dig) × (Fin wT → K) → List WTerm) (s2' : Shp)

/-- **`hrd` AT THE BLOCK READER ON THE TOWER RECORD'S TRACE** (`SBLc.lcfC`'s `hrd` bullet at the block): the first
rung's values `fv` being the record's, the reader reads the trace of `towStps` cut after the first four later
absorbs. -/
theorem hrdB (G : QB L → Dig) (b2 : Batch) (off : Option Dig → UInt64) (P : JSegP) (o : JHd) (cx : Dig)
    (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (T0 : Tr) (hT0 : T0.counter = 0)
    (hok : Link.StpOK (fun c => W (c + off kk)) 0 (towStps P o cx tgt pt gens))
    (hgl : gens.length = s.checks) (hwBs : P.wB = 1 + 2 * s.checks) (hm2s : P.m2 = idxCnt s.checks s.checks)
    (hkrr : o.rung.fold.rounds.length = kr) (a₃F : ℕ) (ha₃F : a₃F = 9 + n2J P o + (1 + 2 * s.checks))
    (fv : LaterFirstVals (jfJB U hbij s hn hnQ mw e kr B wT W 9 10 kk xOf datB uB gYP) nttLog s mw tsOf s2' L b2 G)
    (eT : fv.T = ((runOps (liftH G) T0 (Link.stpsOps (towPre P o cx))).absorb (liftH G)
      (ascii "b6b-source-fold-target") (fpB [tgt])).absorb (liftH G) (ascii "b6b-source-fold-mask-sum")
      (fpB [o.rung.fold.maskSum]))
    (er : fv.rounds = o.rung.fold.rounds)
    (etw : fv.tw = fv.t2.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList)
    (egs : fv.gens = gens) (et5 : fv.t5 = blockT3 (liftH G) fv.t3 pt gens)
    (elb : fv.label = ascii "b6b-w2-bat-weights")
    (em0 : fv.m0 = fpB [o.rung.fold.maskSum]) (ew2 : fv.w2 = o.rung.w2Root.toList)
    (emb : fv.mb = ascii "scalar,ordered-source-and-u")
    (pre Kr : List (TItem × Dig))
    (hpre : pre = (opTrace (liftH G) T0 (Link.stpsOps (towStps P o cx tgt pt gens))).map (keyE kk off)) :
    (fL (jfJB U hbij s hn hnQ mw e kr B wT W 9 10 kk xOf datB uB gYP) a₃F (jfBatLab kk)).readAll
        ((pre ++ Kr).take (pre.length + 4))
      = some (hdRd fv.m0 (fv.T.squeeze (liftH G)).1 fv.rounds (foldDigs (liftH G) fv.rounds fv.t1) fv.w2
          (Link.sqDs (liftH G) fv.tw (jfJB U hbij s hn hnQ mw e kr B wT W 9 10 kk xOf datB uB gYP).m2)
        ++ [(fv.mb, Link.sqDs (liftH G) (fv.t5.absorb (liftH G) fv.label (ascii "scalar,ordered-source-and-u"))
          (1 + 2 * fv.gens.length))]) := by
  -- the three parts of the tower trace
  obtain ⟨T1, hT1⟩ : ∃ t, t = runOps (liftH G) T0 (Link.stpsOps (towPre P o cx)) := ⟨_, rfl⟩
  obtain ⟨t4, ht4⟩ : ∃ t, t = runOps (liftH G) T1 (Link.stpsOps (s2 P o tgt)) := ⟨_, rfl⟩
  have hsp := BatTwA.towT_split (liftH G) kk off P o cx tgt pt gens T0
  have hcut := BatTwA.towCut (liftH G) W kk off P o cx tgt pt gens T0 (by rw [hT0]; exact hok)
  rw [← hT1, ← ht4] at hsp hcut
  obtain ⟨K1, hK1⟩ : ∃ x, x = (opTrace (liftH G) T0 (Link.stpsOps (towPre P o cx))).map (keyE kk off) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ x, x = (opTrace (liftH G) T1 (Link.stpsOps (s2 P o tgt))).map (keyE kk off) := ⟨_, rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ x, x = (opTrace (liftH G) t4 (Link.stpsOps (t3Stps pt gens ++ batStps P.wB))).map
      (keyE kk off) := ⟨_, rfl⟩
  rw [← hK1, ← hS2, ← hTB] at hsp hcut
  obtain ⟨c1, c2, c3, c4⟩ := hcut
  rw [hsp] at hpre
  -- counters and whole steps
  have hT1c : T1.counter = 0 := by
    rw [hT1, runOps_counter, Link.opsCtr_stpsOps, hT0,
      ZK60.Lib.SegmentRun.JTower.stpsSq_ab _ (abOnly_towPre P o cx)]
    rfl
  have hokU : Link.StpOK (fun c => W (c + off kk)) 0
      (towPre P o cx ++ (s2 P o tgt ++ (t3Stps pt gens ++ batStps P.wB))) := hok
  have hR1 := stpOK_right _ _ _ _ hokU
  rw [ZK60.Lib.SegmentRun.JTower.stpsSq_ab _ (abOnly_towPre P o cx)] at hR1
  have e0 : (0 : UInt64) + UInt64.ofNat 0 = 0 := rfl
  rw [e0] at hR1
  have hokS := stpOK_left _ _ _ _ hR1
  have hR2 := stpOK_right _ _ _ _ hR1
  have hc4 : t4.counter = 0 + UInt64.ofNat (Link.stpsSq (s2 P o tgt)) := by
    rw [ht4, runOps_counter, Link.opsCtr_stpsOps, hT1c]
  rw [← hc4, hwBs] at hR2
  -- lengths
  have hK1l : K1.length = 9 := by rw [hK1, List.length_map, Block.opTrace_length, BatTwA.len_towPre]
  have hS2l : S2.length = n2J P o := by rw [hS2, List.length_map, Block.opTrace_length, BatTwA.len_s2]
  have hhe : K1 ++ S2.take 1 ++ S2.drop 1 = K1 ++ S2 := by rw [List.append_assoc, List.take_append_drop]
  -- the reader on the cut
  have hX := SBHrB.fL_readAll_JB (U := U) (hbij := hbij) (s := s) (hn := hn) (hnQ := hnQ) (mw := mw) (e := e)
    (kr := kr) (B := B) (wT := wT) (W := W) (a₁ := 9) (a₂ := 10) (kk := kk) (xOf := xOf) (datB := datB) (uB := uB)
    (gYP := gYP) (H := liftH G) off P o hm2s hkrr (K1 ++ S2.take 1) (S2.drop 1) (TB.take (1 + 2 * s.checks))
    (TB.drop (1 + 2 * s.checks)) (Kr.take 4) c1 (by norm_num) c2
    (by rw [hhe, ← hgl]; exact c3) T1 hT1c tgt
    (by rw [hhe, show 10 - 1 = 9 from rfl, List.drop_left' hK1l, hS2])
    hokS t4 t4.counter rfl pt gens (by rw [List.take_append_drop, hTB, hwBs]) hR2 (by rw [← hgl]; exact c4) hgl
  have hsplit : K1 ++ S2.take 1 ++ S2.drop 1 ++ TB.take (1 + 2 * s.checks) ++ TB.drop (1 + 2 * s.checks) = pre := by
    rw [hpre, hhe, List.append_assoc, List.take_append_drop, List.append_assoc]
  have htake : (pre ++ Kr).take (pre.length + 4)
      = K1 ++ S2.take 1 ++ S2.drop 1 ++ TB.take (1 + 2 * s.checks) ++ TB.drop (1 + 2 * s.checks) ++ Kr.take 4 := by
    rw [List.take_length_add_append, hsplit]
  have hlen3 : (K1 ++ S2.take 1 ++ S2.drop 1 ++ TB.take (1 + 2 * s.checks)).length = a₃F := by
    rw [hhe, List.length_append, List.length_append, hK1l, hS2l, ← hgl, c4, ha₃F, hgl]
  rw [htake, ← hlen3, hX]
  -- the values are the record's
  have et1 : fv.t1 = ((((runOps (liftH G) T0 (Link.stpsOps (towPre P o cx))).absorb (liftH G)
      (ascii "b6b-source-fold-target") (fpB [tgt])).absorb (liftH G) (ascii "b6b-source-fold-mask-sum")
      (fpB [o.rung.fold.maskSum])).squeeze (liftH G)).2 := by
    have h := congrArg Prod.snd fv.heps
    rw [eT] at h
    exact h.symm
  have et2 : fv.t2 = runOps (liftH G) fv.t1 (Link.stpsOps (foldStps (foldAb o))) := by
    have h := ZK60.Lib.SegmentRun.JTower.foldRounds_tr (liftH G) fv.rounds [] fv.x0 fv.t1 [] _ fv.hfr
    rw [er] at h
    exact h
  have ht3 : fv.t3 = t4 := by
    rw [ZK60.Lib.SegmentRun.JTower.challengeIndices_tr (liftH G) fv.tw s.checks _ fv.pos fv.t3 fv.hpos, ht4,
      s2_run, etw, et2, et1, ← hT1, hm2s]
  have et5' : fv.t5 = runOps (liftH G) t4 (Link.stpsOps (t3Stps pt gens)) := by
    rw [et5, ht3, BridgeH.First.jcBlockT3_ops, BatRecJ.t3_ops]
  rw [et5', egs, elb, emb, etw, et2, et1, eT, er, em0, ew2, ← hT1]
  rfl

end Hrd

/-! ## 3. At S -/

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
/-- **THE BLOCK `.later` CHAIN'S HEADER GUARD AT S** (module header): on `chainL_S`'s premises every chain entry
carries a one-key item under the block key, so every cut relates to a one-key chain. -/
theorem chainGd_S (hL64 : Lq < 2 ^ 64) (G : QB Lq → Dig) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
    (T : BatGtS.TrGS Lq hL20 cfg sJ P G) (k : Fin blocks) (nE nT : ℕ) (dT dA dP : List UInt8)
    (st : JRootT → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Zp : List Link.Stp) (hZp : Zp.length = 581) (hZo : (Link.stpsOps Zp).length = 1199)
    (hokp : Link.StpOK (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
      (c + offS cfg.P₀.blockKey (cInS cfg) (gOS cfg) (some cfg.P₀.blockKey))) 0 Zp)
    (Tl : Trans) (rt : Dig) (b : Batch) (X : List Link.Stp)
    (hrec : ((vOCSE2 cfg Lq sJ decOut d0 o0 nE cfg.P₀.blockKey nT dT dA dP (P.run G)).run G).2.getD k.1 []
      = Link.stpsOps (Zp ++ (lPre Tl rt b ++ X))) (c : JRootT) (n : ℕ) :
    ∃ τ1 : List (ItB Lq × Dig), List.Forall₂ (RlE (RlF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
        (some cfg.P₀.blockKey))) τ1
      ((((forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq st hinj hst).toEnc c).chainFrom G []
        ((SolLatHeadsS.laterHeads Lq cfg sJ o0 k
          ((vOCSE2 cfg Lq sJ decOut d0 o0 nE cfg.P₀.blockKey nT dT dA dP (P.run G)).run G)).flatMap
          (SolPosListS.stepsS Lq cfg).items)).take n) := by
  -- the record's parse, fits and length (as `chainL_S`)
  obtain ⟨Z, hZ, hokZ⟩ := SWTwS.hparT_SE2 (Lq := Lq) (hL20 := hL20) (cfg := cfg) (sJ := sJ) (decOut := decOut)
    (d0 := d0) (o0 := o0) (cIn := cInS cfg) (gO := gOS cfg) (kO := cfg.P₀.blockKey) (nE := nE) (nT := nT)
    (dT := dT) (dA := dA) (dP := dP) P G k.1 (SWPosS.h64TS cfg)
  have hfitR := SWTwS.hfitT_SE2 (Lq := Lq) (hL20 := hL20) (cfg := cfg) (sJ := sJ) (decOut := decOut)
    (d0 := d0) (o0 := o0) (kO := cfg.P₀.blockKey) (nE := nE) (nT := nT)
    (dT := dT) (dA := dA) (dP := dP) hL64 P G k.1
  have hlen := RDTw.allLe_getD (RDTw.vOCS_towLen Lq cfg sJ decOut d0 o0 (P.run G) G) k.1
  rw [RDTw.nTS_eq, ← SWTwS.recSE2 (Lq := Lq) (cfg := cfg) (sJ := sJ) (decOut := decOut) (d0 := d0) (o0 := o0)
    (kO := cfg.P₀.blockKey) (nE := nE) (nT := nT) (dT := dT) (dA := dA) (dP := dP)] at hlen
  have he : Link.stpsOps Z = Link.stpsOps Zp ++ (Link.stpsOps ((lPre Tl rt b).take 3)
      ++ Link.stpsOps ((lPre Tl rt b).drop 3 ++ X)) := by
    rw [hZ, hrec, ← Link.stpsOps_append ((lPre Tl rt b).take 3), ← List.append_assoc ((lPre Tl rt b).take 3),
      List.take_append_drop, Link.stpsOps_append]
  obtain ⟨Z1, hZ1⟩ := SBLhS.pfx_of_parse _ Z Zp ((lPre Tl rt b).take 3) _ hokZ hokp trivial he
  have hgate := BatGtS.gate_SE2 (Lq := Lq) (hL20 := hL20) (cfg := cfg) (hhf := hhf) (sJ := sJ) (decOut := decOut)
    (d0 := d0) (o0 := o0) hL64 nE cfg.P₀.blockKey nT dT dA dP G P T k.1 k.2 (fun _ => false) (fun _ => rfl) cfg.key
  rw [hZ1] at hZ hokZ
  have hrec' : ((vOCSE2 cfg Lq sJ decOut d0 o0 nE cfg.P₀.blockKey nT dT dA dP (P.run G)).run G).2.getD k.1 []
      = Link.stpsOps ((Zp ++ (lPre Tl rt b).take 3) ++ Z1) := hZ.symm
  rw [← hZ] at hlen
  rw [hrec'] at hfitR
  have hs3 : (lPre Tl rt b).take 3 = [_, _, _] := rfl
  unfold SolLatHeadsS.laterHeads SolPosListS.stepsS
  rw [SBLhB.rungHdG_exact (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.P₀.blockKey (Or.inr rfl)
    SolLatHeadsS.sHd (SolLatHeadsS.a2 - 1) SolLatHeadsS.itemCap SolLatHeadsS.headCap cfg.key (jpS cfg sJ)
    (nBS cfg sJ) (BatHdS.loGS cfg sJ) (BatHdS.hiGS cfg sJ) o0 k.1 _ _ _ hgate hrec' hokZ hfitR
    (by rw [List.length_append, hZp, hs3]; rfl)
    (by rw [Link.stpsOps_append, List.length_append, hZo, hs3]; rfl)
    (le_trans (SBLhS.len_le_ops _ 0 _ hokZ) (le_of_le_of_eq hlen rfl)) (le_of_le_of_eq hlen rfl)]
  apply BatGL.relE_of (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
  intro e he
  have h1 : e.1 ∈ (liftF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (some cfg.P₀.blockKey) (Or.inr rfl)
      (Link.stpHeads 0 ((Zp ++ (lPre Tl rt b).take 3) ++ Z1))).flatMap
      (stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
        (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
        (SWDry3.hW64_S (cInS cfg) (gOS cfg))).items := by
    have h := List.mem_map_of_mem (f := Prod.fst) (List.mem_of_mem_take he)
    rw [ChainEnc.chainFrom_nil_map_fst] at h
    exact h
  have h2 := List.mem_map_of_mem (f := fun y : ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq => y.1.1) h1
  rw [SBLhB.items_lift (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (some cfg.P₀.blockKey) (Or.inr rfl) _ hokZ hfitR] at h2
  obtain ⟨t, -, ht⟩ := List.mem_map.mp h2
  have hf : NIt.Fits (fun _ => false) Lq (.std (some cfg.P₀.blockKey) t) := ht ▸ e.1.1.2
  exact ⟨⟨t, hf.1, hf.2.1⟩, ht.symm⟩

include hhf in
/-- **THE LATER CHAIN'S FACTS AT THE BLOCK, AT S** (module header). -/
theorem lcfB (hL64 : Lq < 2 ^ 64) (G : QB Lq → Dig) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
    (T : BatGtS.TrGS Lq hL20 cfg sJ Pr G) (k : Fin blocks) (nE nT : ℕ) (dT dA dP : List UInt8)
    (st : JRootT → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hLT : (startMsg towerDom).length ≤ Lq)
    (hc : st .tower = (some cfg.P₀.blockKey, ⟨startMsg towerDom, hLT⟩))
    -- the record's tower values
    (P : JSegP) (hkO : P.kOpen = cfg.P₀.blockKey) (hm2 : P.m2 = 69) (hwB : P.wB = 551)
    (o : JHd) (hkr7 : o.rung.fold.rounds.length = 7) (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hZp : (towStps P o cx tgt pt gens).length = 581)
    (hZo : (Link.stpsOps (towStps P o cx tgt pt gens)).length = 1199)
    -- the later values
    (w2Root : Dig) (b2 : Batch) (tail : LaterTail) (b3 bB : Batch) (pt2 pt3 : Fp2)
    (gens2 gens3 : List (ℕ × Fp2 × Fp2))
    (h3 : tail.second.fold.rounds.length = laterV2.w2.rowVars) (g2 : gens2.length = laterV2.w2.checks)
    (h4 : tail.third.fold.rounds.length = laterV2.w3.rowVars) (g3 : gens3.length = laterV2.w3.checks)
    (hb2 : b2.tr = runOps (liftH G) (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey))
      (Link.stpsOps (towStps P o cx tgt pt gens)))
    (hb3 : b3.tr = runOps (liftH G) b2.tr (Link.stpsOps (lStps ⟨laterV2.w2, laterV2.w3⟩ w2Root b2 tail.second
      (idxCnt laterV2.w2.checks laterV2.w2.checks) pt2 gens2 (1 + 2 * laterV2.w2.checks))))
    (hbB : bB.tr = runOps (liftH G) b3.tr (Link.stpsOps (lStps ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3
      tail.third (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks))))
    (hrec : ((vOCSE2 cfg Lq sJ decOut d0 o0 nE cfg.P₀.blockKey nT dT dA dP (Pr.run G)).run G).2.getD k.1 []
      = Link.stpsOps (towStps P o cx tgt pt gens)
        ++ (Link.stpsOps (lStps ⟨laterV2.w2, laterV2.w3⟩ w2Root b2 tail.second
              (idxCnt laterV2.w2.checks laterV2.w2.checks) pt2 gens2 (1 + 2 * laterV2.w2.checks))
          ++ (Link.stpsOps (lStps ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3 tail.third
              (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks))
            ++ Link.stpsOps (bStps laterV2.w4 tail.third.nextRoot bB tail.base
              (idxCnt laterV2.w4.checks laterV2.w4.checks)))))
    -- the block reader and the first rung's values
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4) (mw e kr B wT : ℕ)
    (xOf : List (TItem × Dig) → List (TItem × Dig))
    (datB : List (QB Lq × Dig) → List (TItem × Dig) →
      ZK60.B6b.BindData K (Fin (2 ^ s.codeLog)) (Fin (s.width + s.pads)) (Fin wT) kr)
    (uB : List (QB Lq × Dig) → List (TItem × Dig) → Fin (2 ^ s.codeLog) → K)
    (gYP : List (QB Lq × Dig) → List UInt8 → ℕ → K)
    (nttLog : ℕ) (tsOf : List (TItem × Dig) × (Fin wT → K) → List WTerm)
    (hgl : gens.length = s.checks) (hwBs : P.wB = 1 + 2 * s.checks) (hm2s : P.m2 = idxCnt s.checks s.checks)
    (hkrr : o.rung.fold.rounds.length = kr) (a₃F : ℕ) (ha₃F : a₃F = 9 + n2J P o + (1 + 2 * s.checks))
    (fv : LaterFirstVals (jfJB U hbij s hn hnQ mw e kr B wT (SBKw.WfL cfg) 9 10 (some cfg.P₀.blockKey) xOf datB
      uB gYP) nttLog s mw tsOf laterV2.w2 Lq b2 G)
    (eT : fv.T = firstStartT (liftH G) P.G (firstT0 (liftH G) P.kOpen P.G cx) o.aRoot o.hRoot tgt
      o.rung.fold.maskSum)
    (er : fv.rounds = o.rung.fold.rounds)
    (etw : fv.tw = fv.t2.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList)
    (egs : fv.gens = gens) (et5 : fv.t5 = blockT3 (liftH G) fv.t3 pt gens)
    (elb : fv.label = ascii "b6b-w2-bat-weights")
    (exθ : fv.xθ = (((opTrace (liftH G) (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey))
        (Link.stpsOps (towStps P o cx tgt pt gens))).map
        (keyE (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)))).take 9, fun _ => 0))
    (em0 : fv.m0 = fpB [o.rung.fold.maskSum]) (ew2 : fv.w2 = o.rung.w2Root.toList)
    (emb : fv.mb = ascii "scalar,ordered-source-and-u")
    -- the window
    {W α : Type} (Wd : Wins W JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig α)
    (w : W) (a : α) (hrt : st (Wd.root w) = (some cfg.P₀.blockKey, ⟨startMsg towerDom, hLT⟩))
    (hhd : Wd.heads w a = SolLatHeadsS.laterHeads Lq cfg sJ o0 k
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE cfg.P₀.blockKey nT dT dA dP (Pr.run G)).run G)) :
    Nonempty (LaterChainFactsG (xF := childXH 9 (SBKw.WfL cfg))
      (jfJB U hbij s hn hnQ mw e kr B wT (SBKw.WfL cfg) 9 10 (some cfg.P₀.blockKey) xOf datB uB gYP)
      a₃F (jfBatLab (some cfg.P₀.blockKey)) nttLog s mw tsOf laterV2.w2 laterV2.w3 laterV2.w4 Lq (fun _ => false)
      (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) st hinj hst (SBKw.WfL cfg)
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (some cfg.P₀.blockKey)
      (some cfg.P₀.blockKey) SolLatHeadsS.a2 SBKs.b2aB SBKs.a3B SBKs.b3aB SBKs.aBB SBKs.aPB Wd w a w2Root b2 tail b3
      bB pt2 pt3 gens2 gens3 G fv) := by
  -- whole steps
  have hblk := SBStB.stpOK_blk (cInS cfg) (gOS cfg) cfg.P₀.blockKey P o cx tgt pt gens w2Root b2 b3 bB tail pt2 pt3
    gens2 gens3 hkr7 hm2 hwB h3 h4 (SWPosS.h64TS cfg)
  obtain ⟨hokZ, hk2, hk3, hkB⟩ := SBStB.stpOK_cut4 _ (liftH G) _ _ _ _
    (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey)) b2.tr b3.tr bB.tr hblk rfl hb2 hb3 hbB
  -- the record in `chainL_S`'s form
  have hX : lPre ⟨laterV2.w2, laterV2.w3⟩ w2Root b2 ++ ((rdStps (rsL tail.second
      (idxCnt laterV2.w2.checks laterV2.w2.checks)) ++ (lt3Stps pt2 gens2
        ++ rdStps (rsLB (1 + 2 * laterV2.w2.checks))))
      ++ (lStps ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3 tail.third
          (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks)
        ++ bStps laterV2.w4 tail.third.nextRoot bB tail.base (idxCnt laterV2.w4.checks laterV2.w4.checks)))
      = lStps ⟨laterV2.w2, laterV2.w3⟩ w2Root b2 tail.second
          (idxCnt laterV2.w2.checks laterV2.w2.checks) pt2 gens2 (1 + 2 * laterV2.w2.checks)
        ++ (lStps ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3 tail.third
            (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks)
          ++ bStps laterV2.w4 tail.third.nextRoot bB tail.base (idxCnt laterV2.w4.checks laterV2.w4.checks)) := by
    rw [lStps_eq ⟨laterV2.w2, laterV2.w3⟩]
    simp only [List.append_assoc]
  have hrecL : ((vOCSE2 cfg Lq sJ decOut d0 o0 nE cfg.P₀.blockKey nT dT dA dP (Pr.run G)).run G).2.getD k.1 []
      = Link.stpsOps (towStps P o cx tgt pt gens ++ (lPre ⟨laterV2.w2, laterV2.w3⟩ w2Root b2 ++
        ((rdStps (rsL tail.second (idxCnt laterV2.w2.checks laterV2.w2.checks)) ++ (lt3Stps pt2 gens2
          ++ rdStps (rsLB (1 + 2 * laterV2.w2.checks))))
        ++ (lStps ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3 tail.third
            (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks)
          ++ bStps laterV2.w4 tail.third.nextRoot bB tail.base (idxCnt laterV2.w4.checks laterV2.w4.checks))))) := by
    rw [hX, hrec, Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_append]
  -- the pieces
  obtain ⟨pre, hpreD⟩ : ∃ p, p = (opTrace (liftH G) (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey))
      (Link.stpsOps (towStps P o cx tgt pt gens))).map
      (keyE (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) := ⟨_, rfl⟩
  obtain ⟨K2, hK2D⟩ : ∃ p, p = (opTrace (liftH G) b2.tr (Link.stpsOps (lStps ⟨laterV2.w2, laterV2.w3⟩ w2Root b2
      tail.second (idxCnt laterV2.w2.checks laterV2.w2.checks) pt2 gens2 (1 + 2 * laterV2.w2.checks)))).map
      (keyE (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) := ⟨_, rfl⟩
  obtain ⟨K3, hK3D⟩ : ∃ p, p = (opTrace (liftH G) b3.tr (Link.stpsOps (lStps ⟨laterV2.w3, laterV2.w4⟩
      tail.second.nextRoot b3 tail.third (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3
      (1 + 2 * laterV2.w3.checks)))).map
      (keyE (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) := ⟨_, rfl⟩
  obtain ⟨KB, hKBD⟩ : ∃ p, p = (opTrace (liftH G) bB.tr (Link.stpsOps (bStps laterV2.w4 tail.third.nextRoot bB
      tail.base (idxCnt laterV2.w4.checks laterV2.w4.checks)))).map
      (keyE (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) := ⟨_, rfl⟩
  have hpl : pre.length = 1199 := by rw [hpreD, List.length_map, Block.opTrace_length, hZo]
  have hK2l : K2.length = SBZo.lN laterV2.w2 := by
    rw [hK2D, List.length_map, Block.opTrace_length, SBOf.lStps_cnt, h3, g2]
    unfold SBZo.lN
    omega
  have hK3l : K3.length = SBZo.lN laterV2.w3 := by
    rw [hK3D, List.length_map, Block.opTrace_length, SBOf.lStps_cnt, h4, g3]
    unfold SBZo.lN
    omega
  have hroot : Wd.root w = .tower := hinj (hrt.trans hc.symm)
  have eT' : fv.T = ((runOps (liftH G) (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey))
      (Link.stpsOps (towPre P o cx))).absorb (liftH G) (ascii "b6b-source-fold-target") (fpB [tgt])).absorb (liftH G)
      (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum]) := by
    rw [eT, fstT_eq, hkO]
  rw [← hpreD] at exθ
  refine ⟨⟨offS cfg.P₀.blockKey (cInS cfg) (gOS cfg), pre, [], K2, K3, KB, pre ++ (K2 ++ (K3 ++ (KB ++ []))), hK2D,
    hK3D, hKBD, rfl, ?_, hk2, hk3, hkB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- hpre
    rw [hpreD]
    exact SBStB.tRem_pre (SBKw.WfL cfg) (liftH G) (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      _ rfl _ hokZ
  · -- ha2
    rw [hpl]
    rfl
  · -- hb2
    rw [hpl, SBOf.rsL_cnt, SBOf.lt3_len, h3, g2]
    unfold SBKs.b2aB SolLatHeadsS.a2
    omega
  · -- ha3
    rw [List.length_append, hpl, hK2l]
    unfold SBKs.a3B SolLatHeadsS.a2
    omega
  · -- hb3
    rw [List.length_append, hpl, hK2l, SBOf.rsL_cnt, SBOf.lt3_len, h4, g3]
    unfold SBKs.b3aB SBKs.a3B SolLatHeadsS.a2
    omega
  · -- haB
    rw [List.length_append, List.length_append, hpl, hK2l, hK3l]
    unfold SBKs.aBB SBKs.a3B SolLatHeadsS.a2 SBZo.lN
    omega
  · -- haP
    rw [List.length_append, List.length_append, hpl, hK2l, hK3l]
    unfold SBKs.aPB SBKs.aBB SBKs.a3B SolLatHeadsS.a2 SBZo.lN
    omega
  · -- ha2F
    show 10 ≤ pre.length + 4
    omega
  · -- hrd
    exact hrdB U hbij s hn hnQ mw e kr B wT (SBKw.WfL cfg) (some cfg.P₀.blockKey) xOf datB uB gYP nttLog tsOf
      laterV2.w2 G b2 (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) P o cx tgt pt gens
      (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey)) rfl hokZ hgl hwBs hm2s hkrr a₃F ha₃F fv eT' er etw
      egs et5 elb em0 ew2 emb pre (K2 ++ (K3 ++ (KB ++ []))) hpreD
  · -- hcx
    show childXH 9 (SBKw.WfL cfg) ((pre ++ (K2 ++ (K3 ++ (KB ++ [])))).take 10) = some fv.xθ
    have h9 : ((pre ++ (K2 ++ (K3 ++ (KB ++ [])))).take 10).take 9 = pre.take 9 := by
      rw [List.take_take, Nat.min_eq_left (by norm_num), List.take_append_of_le_length (by rw [hpl]; norm_num)]
    have hsp := BatTwA.towT_split (liftH G) (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) P o
      cx tgt pt gens (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey))
    have hK1l : ((opTrace (liftH G) (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey))
        (Link.stpsOps (towPre P o cx))).map
        (keyE (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)))).length = 9 := by
      rw [List.length_map, Block.opTrace_length, BatTwA.len_towPre]
    have hp9 : pre.take 9 = (opTrace (liftH G) (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey))
        (Link.stpsOps (towPre P o cx))).map
        (keyE (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) := by
      rw [hpreD, hsp]
      exact List.take_left' hK1l
    have hK1 : tRem (SBKw.WfL cfg) (pre.take 9) = some 0 := by
      have h := tRem_keyed (liftH G) (SBKw.WfL cfg) (some cfg.P₀.blockKey)
        (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) [] (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey))
        (towPre P o cx) rfl (stpOK_abOnly _ _ _ (abOnly_towPre P o cx))
      rw [List.nil_append] at h
      rw [hp9]
      exact h
    rw [childXH_some 9 _ _ (by rw [h9]; exact hK1), h9, exθ]
  · -- hτC
    rw [hroot, hhd]
    refine (SBLhS.chainL_S (Lq := Lq) (hL20 := hL20) (cfg := cfg) (hhf := hhf) (sJ := sJ) (decOut := decOut)
      (d0 := d0) (o0 := o0) hL64 G Pr T k nE nT dT dA dP st hinj hst hLT hc _ hZp hZo hokZ
      ⟨laterV2.w2, laterV2.w3⟩ w2Root b2 _ hrecL).trans ?_
    rw [← hb2, hX, Link.stpsOps_append, Block.opTrace_append, ← hb3, Link.stpsOps_append, Block.opTrace_append,
      ← hbB, List.map_append, List.map_append, hpreD, hK2D, hK3D, hKBD, List.append_nil]
  · -- hgd
    rw [hroot, hhd]
    exact chainGd_S (Lq := Lq) (hL20 := hL20) (cfg := cfg) (hhf := hhf) (sJ := sJ) (decOut := decOut) (d0 := d0)
      (o0 := o0) hL64 G Pr T k nE nT dT dA dP st hinj hst _ hZp hZo hokZ ⟨laterV2.w2, laterV2.w3⟩ w2Root b2 _ hrecL
      .tower _

end AtS

/-! ## Non-vacuity -/

/-- `SBFbS`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBFbS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBFbS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLcF
