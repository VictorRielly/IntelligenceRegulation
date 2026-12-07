/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108; the coordinator's ruling on FINDING 23, option (a)), the
forest-native `hbat` producer, part 2: **the single tower chain on `c_T` and the bind reading, with no rekey fit**.

Under `Rm := fun _ => false` the first rung is read on its own fresh chain `c_T` (start `new_tagged(firstOpeningProfile,
K_open)`, FINDING 21's design), the bind on the block root. This file gives the executable and reading facts the BAT
aliveness needs on those two chains, every one of them free of the nest chain and of the three rekey hand-offs:

* **`win_execF`**: `BatChainJ.win_execX` without `WinC` (the nest chain's segment 3): on an accepting `towerVerify`,
  the bind's draws, the batched target, `ε`, the fold rounds, the positions, the old-column pairs, the BAT's draws and
  generator weights, the fold's round count, `0 < checks`, the canonical mask sum, one position per old column;
* `towPre` (the tower chain's first nine absorbs: the plan digest under `b6b-native-rung-parent`, `firstT0`'s
  geometry, `firstStartT`'s shape and roots), **`towStps`** (then segment 2 at the target, `blockT3`'s absorbs, the
  BAT), `len_towPre`, `abOnly_towPre`, **`pre_seg1`** (their run from the tower start is `seg1Tr`);
* **`towT_split`**: the keyed trace of `towStps` is the three parts' traces from `seg1Tr` and the positions'
  transcript;
* **`towT_forest`**: a forest reading at a root whose start query is a keyed transcript's start, of heads whose
  values are `nHeads k 0 Z ++ r` (`Z` fitting with whole steps), starts with `Z`'s keyed trace (`FirstCtHp.cChain_forest`,
  `NestOps.runSteps_nest`; std items only, so any rekey predicate);
* **`hcx_forest`**, **`hx_forest`**, **`roots_forest`**: on the bind window's forest reading `τB` (block run and bind
  heads at the block root), the child statement is `(xOf (τB.take i0J), bdTh U wT ws)`, the positional reader's
  accumulator is J's acceptance's, its roots are the block output's (the forest twins of `BindRdJ.hcx_J`,
  `BindRdJ.hx_J`, `BatChainW.xJ_roots`).

No premise carries a conclusion; no rekey fit appears. No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `towPre` has nine operations at a concrete geometry and header (the tower
chain's head window is `aT = 10`); failure control: dropping the parent absorb leaves eight.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtBat
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights keyBytes Role claimBatch draws foldRounds BlockSrc canon NIt NItB
  nestEncB firstT0 firstStartT firstOpeningProfile oldCols drawFields blockT3 BlockCfg firstBlock firstBlockReplay
  firstBatchW towerVerify context decodeTower FirstRungP FirstBlock firstBlockReplay_eq_some_iff towerVerify_ok_iff)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (firstBatchW_gw bdTh)
open ZK60.Lib.SegmentRun.JTowerSound.BindRdJ (cRd_sqOnly childX_of chal_bdTh)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtHp (cChain_forest rdJ_forest_take)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtBat (bindPre_forest)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Circuit (GF gP)

/-! ## 1. The executable's values without the nest chain -/

section Exec

variable (H : HIn → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp)

/-- **`win_execX` without the nest chain** (module header): every executable value of the first rung on an accepting
`towerVerify`, at the context of the anchor `anchorPre K_open pk` and the plan `new_tagged("b6b-native-tower-plan")`. -/
theorem win_execF (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps H (Tr.newKeyed H domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr H P o).counter = UInt64.ofNat P.cnt)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hv : towerVerify H tags C (firstBlock H tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
    ∃ (ws : List Fp2) (tb : Tr) (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (t2 : Tr) (point : List Fp2)
      (ptarget : Fp2) (t3 : Tr) (c' : List Fp2) (pos : List ℕ) (t4 : Tr) (gens : List (ℕ × Fp2 × Fp2))
      (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr) (wg : List Fp2),
      drawFields H (runOps H (Tr.newKeyed H domain P.key)
        (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb)
      ∧ claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts)
      ∧ (firstStartT H P.G (firstT0 H P.kOpen P.G
          (ctxTr domain pr H P o (anchorPre H P.kOpen pk) (Tr.newTagged H (ascii "b6b-native-tower-plan") P.kOpen)).state)
          o.aRoot o.hRoot tgt o.rung.fold.maskSum).challengeFp2 H = (eps, t2)
      ∧ foldRounds H o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 []
          = some (point, ptarget, t3, c')
      ∧ (t3.absorb H (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
          H P.G.a.checks P.G.a.domain = some (pos, t4)
      ∧ oldCols H tags P.G o.aRoot o.hRoot point pos o.rung.cols = some gens
      ∧ draws H (blockT3 H t4 ptarget gens) (ascii "b6b-w2-bat-weights") ptarget gens P.z = some (sc, tg, ps, t5)
      ∧ o.rung.fold.rounds.length = P.G.k ∧ 0 < P.G.a.checks ∧ canon o.rung.fold.maskSum = true
      ∧ pos.length = o.rung.cols.length
      ∧ generatorWeights nttLog P.G.a P.G.uWords P.G.w2 ps = some wg := by
  obtain ⟨fp, tail, trial, parent, ws, b2, terminal, hd, hb, hf, -, -⟩ :=
    (towerVerify_ok_iff H tags C _ outer o.aRoot o.hRoot o.va o.vh bytes t').mp hv
  have hfp : fp = o.rung := hdec fp tail hd
  rw [hkO, hzB] at hb
  obtain ⟨-, hws⟩ := bind_blk H domain pr P o outer houter hwT P.kOpen P.zB trial parent ws hb
  have hpar := bind_parent H domain pr P o outer houter hwT pk hpk P.zB trial parent ws hb hsq
  have hf' : firstBlockReplay H tags P.G P.kOpen nttLog P.z o.src
      (context H C.kOpen C.later parent) ws o.aRoot o.hRoot fp = some b2 := hf
  rw [hkO, hGg, hpar, context_ctx H domain pr P o (anchorPre H P.kOpen pk), hfp] at hf'
  obtain ⟨-, tgt, ts, hcb, hkr, ⟨hch, -, -⟩, hm0, eps, t2, heps, -, point, ptarget, t3, c', hfr, pos, t4, hpos, hlen,
    gens, hold, hbat⟩ := (firstBlockReplay_eq_some_iff H tags P.G P.kOpen nttLog P.z o.src _ ws o.aRoot o.hRoot
      o.rung b2).mp hf'
  obtain ⟨sc, tg, ps, t5, wg, hbt, hgw⟩ := firstBatchW_gw H nttLog _ _ _ _ _ eps ptarget point ts gens P.z b2 hbat
  exact ⟨ws, trial, tgt, ts, eps, t2, point, ptarget, t3, c', pos, t4, gens, sc, tg, ps, t5, wg, hws, hcb, heps, hfr,
    hpos, hold, hbt, hkr, hch, hm0, hlen, hgw⟩

end Exec

/-! ## 2. The tower chain's steps -/

section Steps

/-- **The tower chain's first nine absorbs**: the plan digest `cx` under `b6b-native-rung-parent`, then `firstT0`'s
geometry and `firstStartT`'s shape and roots. -/
def towPre (P : JSegP) (o : JHd) (cx : Dig) : List Link.Stp :=
  .ab (ascii "b6b-native-rung-parent") cx.toList :: (geoAb P.G ++ startAb P.G o)

/-- **The tower chain's steps through the BAT**: `towPre`, segment 2 at the target `tgt`, `blockT3`'s absorbs at
`ptarget` and the pairs `gens`, the BAT label absorb and its `wB` draws. -/
def towStps (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : List Link.Stp :=
  towPre P o cx ++ (s2 P o tgt ++ (t3Stps pt gens ++ batStps P.wB))

theorem abOnly_towPre (P : JSegP) (o : JHd) (cx : Dig) : AbOnly (towPre P o cx) := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | h
  · exact ⟨_, _, rfl⟩
  · exact abOnly_geoStart P.G o s h

theorem len_towPre (P : JSegP) (o : JHd) (cx : Dig) : (Link.stpsOps (towPre P o cx)).length = 9 := by
  rw [len_ops_ab _ (abOnly_towPre P o cx)]
  rfl

variable (H : HIn → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp)

/-- **`towPre`'s run from the tower start is `seg1Tr`** (the parent digest the context state). -/
theorem pre_seg1 (P : JSegP) (o : JHd) (cA cC cF : Tr) :
    runOps H cF (Link.stpsOps (towPre P o (ctxTr domain pr H P o cA cC).state)) = seg1Tr domain pr H P o cA cC cF := by
  unfold towPre seg1Tr
  rw [Link.stpsOps_cons, show (Link.Stp.ab (ascii "b6b-native-rung-parent") (ctxTr domain pr H P o cA cC).state.toList).ops
    = [Op.absorb (ascii "b6b-native-rung-parent") (ctxTr domain pr H P o cA cC).state.toList] from rfl,
    List.singleton_append]
  rfl

/-- **The keyed trace of `towStps` in its three parts**: `towPre` from `T0`, segment 2 from `T1 = runOps T0 towPre`,
segment 3 from the positions' transcript `runOps T1 (s2 …)`. -/
theorem towT_split (k : Option Dig) (off : Option Dig → UInt64) (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (T0 : Tr) :
    (opTrace H T0 (Link.stpsOps (towStps P o cx tgt pt gens))).map (keyE k off)
      = (opTrace H T0 (Link.stpsOps (towPre P o cx))).map (keyE k off)
        ++ ((opTrace H (runOps H T0 (Link.stpsOps (towPre P o cx))) (Link.stpsOps (s2 P o tgt))).map (keyE k off)
          ++ (opTrace H (runOps H (runOps H T0 (Link.stpsOps (towPre P o cx))) (Link.stpsOps (s2 P o tgt)))
            (Link.stpsOps (t3Stps pt gens ++ batStps P.wB))).map (keyE k off)) := by
  unfold towStps
  rw [Link.stpsOps_append, Block.opTrace_append, List.map_append, Link.stpsOps_append, Block.opTrace_append,
    List.map_append]

/-- Segment 2 has `n2J` operations. -/
theorem len_s2 (P : JSegP) (o : JHd) (x : Fp2) : (Link.stpsOps (s2 P o x)).length = n2J P o := by
  unfold s2
  rw [Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_append]
  simp only [List.length_append, len_ops_folds, foldAb, List.length_map]
  simp [n2J, Link.stpsOps, Link.Stp.ops]
  omega

/-- **The tower chain's cut facts** on the keyed trace of `towStps` from `T0` (parts `K1`, `K2`, `K3` of `towT_split`):
the head window `|K1 ++ K2.take 1| = 10` whole, the BAT window `K1 ++ K2 ++ K3.take (1 + 2·|gens|)` whole, its
length, and the inserts' length. -/
theorem towCut (W : UInt64 → ℕ) (k : Option Dig) (off : Option Dig → UInt64) (P : JSegP) (o : JHd) (cx : Dig)
    (x pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (T0 : Tr)
    (hok : Link.StpOK (fun c => W (c + off k)) T0.counter (towStps P o cx x pt gens)) :
    ((opTrace H T0 (Link.stpsOps (towPre P o cx))).map (keyE k off)
        ++ ((opTrace H (runOps H T0 (Link.stpsOps (towPre P o cx))) (Link.stpsOps (s2 P o x))).map
          (keyE k off)).take 1).length = 10
    ∧ tRem W ((opTrace H T0 (Link.stpsOps (towPre P o cx))).map (keyE k off)
        ++ ((opTrace H (runOps H T0 (Link.stpsOps (towPre P o cx))) (Link.stpsOps (s2 P o x))).map
          (keyE k off)).take 1) = some 0
    ∧ tRem W ((opTrace H T0 (Link.stpsOps (towPre P o cx))).map (keyE k off)
        ++ (opTrace H (runOps H T0 (Link.stpsOps (towPre P o cx))) (Link.stpsOps (s2 P o x))).map (keyE k off)
        ++ ((opTrace H (runOps H (runOps H T0 (Link.stpsOps (towPre P o cx))) (Link.stpsOps (s2 P o x)))
          (Link.stpsOps (t3Stps pt gens ++ batStps P.wB))).map (keyE k off)).take (1 + 2 * gens.length)) = some 0
    ∧ (((opTrace H (runOps H (runOps H T0 (Link.stpsOps (towPre P o cx))) (Link.stpsOps (s2 P o x)))
          (Link.stpsOps (t3Stps pt gens ++ batStps P.wB))).map (keyE k off)).take (1 + 2 * gens.length)).length
        = 1 + 2 * gens.length := by
  set T1 := runOps H T0 (Link.stpsOps (towPre P o cx)) with hT1
  set t4 := runOps H T1 (Link.stpsOps (s2 P o x)) with ht4
  have hK1 : ((opTrace H T0 (Link.stpsOps (towPre P o cx))).map (keyE k off)).length = 9 := by
    rw [List.length_map, Block.opTrace_length, len_towPre]
  have hs2 : s2 P o x = [.ab (ascii "b6b-source-fold-target") (fpB [x])] ++ (s2 P o x).tail := rfl
  have hK2t : ((opTrace H T1 (Link.stpsOps (s2 P o x))).map (keyE k off)).take 1
      = (opTrace H T1 (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [x])])).map (keyE k off) := by
    conv_lhs => rw [hs2]
    rw [Link.stpsOps_append, Block.opTrace_append, List.map_append,
      List.take_left' (by rw [List.length_map, Block.opTrace_length]; rfl)]
  have hab3 : AbOnly (t3Stps pt gens) := fun s' hs' => abOnly_t3 pt gens s' (List.mem_append_left _ hs')
  have hl3 : (opTrace H t4 (Link.stpsOps (t3Stps pt gens))).length = 1 + 2 * gens.length := by
    rw [Block.opTrace_length, len_ops_ab _ hab3, t3Stps_length]
  have hK3t : ((opTrace H t4 (Link.stpsOps (t3Stps pt gens ++ batStps P.wB))).map (keyE k off)).take (1 + 2 * gens.length)
      = (opTrace H t4 (Link.stpsOps (t3Stps pt gens))).map (keyE k off) := by
    rw [Link.stpsOps_append, Block.opTrace_append, List.map_append,
      List.take_left' (by rw [List.length_map, hl3])]
  have hK1t : tRem W ((opTrace H T0 (Link.stpsOps (towPre P o cx))).map (keyE k off)) = some 0 := by
    have h := ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed H W k off [] T0 (towPre P o cx) rfl
      (stpOK_abOnly _ _ _ (abOnly_towPre P o cx))
    rwa [List.nil_append] at h
  have hok12 : Link.StpOK (fun c => W (c + off k)) T0.counter (towPre P o cx ++ s2 P o x) := by
    have e : towStps P o cx x pt gens = (towPre P o cx ++ s2 P o x) ++ (t3Stps pt gens ++ batStps P.wB) := by
      unfold towStps
      rw [List.append_assoc]
    rw [e] at hok
    exact stpOK_left _ _ _ _ hok
  have hK12t : tRem W ((opTrace H T0 (Link.stpsOps (towPre P o cx))).map (keyE k off)
      ++ (opTrace H T1 (Link.stpsOps (s2 P o x))).map (keyE k off)) = some 0 := by
    have h := ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed H W k off [] T0 (towPre P o cx ++ s2 P o x) rfl hok12
    rwa [List.nil_append, Link.stpsOps_append, Block.opTrace_append, List.map_append] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hK2t, List.length_append, hK1, List.length_map, Block.opTrace_length]
    rfl
  · rw [hK2t]
    exact ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed H W k off _ T1 _ hK1t
      (stpOK_abOnly _ _ _ (fun s' hs' => ⟨_, _, List.mem_singleton.mp hs'⟩))
  · rw [hK3t]
    exact ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed H W k off _ t4 _ hK12t (stpOK_abOnly _ _ _ hab3)
  · rw [hK3t, List.length_map, hl3]

end Steps

/-! ## 3. Forest readings of keyed runs -/

section Forest

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

/-- **A forest reading of a keyed run starts with the run's keyed trace** (module header). -/
theorem towT_forest (dom : List UInt8) (hs : decodeLink (startMsg dom) = none) (hLd : (startMsg dom).length ≤ L)
    (kS : Option Dig) (c : ι) (hc : st c = (kS, ⟨startMsg dom, hLd⟩)) (G : QB L → Dig) (hF : List (ItF R Ks L))
    (Z : List Link.Stp) (r : List (NItB R L)) (hFv : hF.map Subtype.val = nHeads R L kS 0 Z ++ r)
    (hok : Link.StpOK (fun c => W (c + off kS)) 0 Z)
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps Z), NIt.Fits R L (.std kS it)) :
    ∃ Zr : List (TItem × Dig),
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
          (toTE (toTFK R Ks L off))
        = (opTrace (liftH G) (Tr.newKeyed (liftH G) dom kS) (Link.stpsOps Z)).map (keyE kS off) ++ Zr := by
  rw [cChain_forest R Ks L off st hinj hst kS dom hLd W hW hW64 hs c hc G hF, hFv]
  obtain ⟨-, hb2⟩ := runSteps_nest R L off W hW hW64 kS dom hs hLd G Z (Tr.newKeyed (liftH G) dom kS) kS 0 [] rfl rfl
    hok hfit (newKeyed_nest R L kS dom hs hLd G)
  rw [List.length_nil, List.drop_zero] at hb2
  unfold cChain
  rw [List.flatMap_append, ChainEnc.chainFrom_append]
  obtain ⟨e, he, -⟩ := ChainEnc.chainFrom_eq_append (nestEncB R kS dom hs L hLd) G
    (r.flatMap (stepsK R L off W hW hW64).items)
    ((nestEncB R kS dom hs L hLd).chainFrom G [] ((nHeads R L kS 0 Z).flatMap (stepsK R L off W hW hW64).items))
  rw [he, List.map_append, hb2]
  exact ⟨_, rfl⟩

end Forest

/-! ## 4. The bind window's forest reading -/

section Bind

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig)
variable {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp) (P : JSegP) (o : JHd)

include hs in
/-- **The bind window's forest reading is whole steps at `i0J`.** -/
theorem tRem_bind_forest (c : ι) (hc : st c = (P.key, ⟨startMsg domain, hL⟩)) (hF : List (ItF R Ks L))
    (rB : List (NItB R L))
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    tRem W (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
      (toTE (toTFK R Ks L off))).take (i0J pr o)) = some 0 := by
  have hpre := bindPre_forest R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o c hc hF rB hFv h1ok h1fit
  rw [ops_bind_split, Block.opTrace_append, List.map_append] at hpre
  have hA : ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))).map (keyE P.key off)).length = i0J pr o := by
    rw [List.length_map, Block.opTrace_length, len_ops_bind1]
  have eA : ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])
      = (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o) ++ [.sq P.wT] := (List.append_assoc _ _ _).symm
  have h1ok' := h1ok
  rw [eA] at h1ok'
  rw [show ((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
      (toTE (toTFK R Ks L off))).take (i0J pr o)
      = (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
        (toTE (toTFK R Ks L off))).take (i0J pr o + P.wT)).take (i0J pr o) by
      rw [List.take_take, Nat.min_eq_left (by omega)], hpre, List.take_left' hA]
  have h := ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed (liftH G) W P.key off [] (Tr.newKeyed (liftH G) domain P.key)
    (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o) rfl (stpOK_left _ 0 _ _ h1ok')
  rwa [List.nil_append] at h

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (mw e kr B : ℕ)
  (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ) (a₂ : ℕ)

include hs in
/-- **The child statement on the bind window's forest reading** (the forest twin of `BindRdJ.hcx_J`): the bind's
statement read off its first `i0J` entries and the draws' vector `bdTh U wT ws` of the accepting bind draws `ws`. -/
theorem hcx_forest (c : ι) (hc : st c = (P.key, ⟨startMsg domain, hL⟩)) (hF : List (ItF R Ks L))
    (rB : List (NItB R L))
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (datB : List (QB L × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ P.G.a.codeLog)) (Fin (P.G.a.width + P.G.a.pads)) (Fin P.wT) kr)
    (uB : List (QB L × Dig) → SxJ → Fin (2 ^ P.G.a.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)
    (ws : List Fp2) (tb : Tr)
    (hws : drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb)) :
    (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) a₂ kk xOf datB uB gYP).childX
        ((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
          (toTE (toTFK R Ks L off)))
      = some (xOf (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map (toTE (toTFK R Ks L off))).take (i0J pr o)),
          bdTh U P.wT ws) := by
  set τB := (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
    (toTE (toTFK R Ks L off)) with hτB
  set T1 := runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
    (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) with hT1
  set ds := (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map Prod.snd with hds
  have eA : ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])
      = (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o) ++ [.sq P.wT] := (List.append_assoc _ _ _).symm
  have h1ok' := h1ok
  rw [eA] at h1ok'
  obtain ⟨hWw, hw0, -⟩ := stpOK_right _ 0 _ _ h1ok'
  have hc1 : T1.counter = 0 + UInt64.ofNat (Link.stpsSq (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) := by
    rw [hT1, runOps_counter]
    exact Link.opsCtr_stpsOps 0 _
  have hWT : W (T1.counter + off P.key) = P.wT := by
    rw [hc1]
    exact hWw
  have hpre := bindPre_forest R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o c hc hF rB hFv h1ok h1fit
  rw [ops_bind_split, Block.opTrace_append, List.map_append] at hpre
  have hA : ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))).map (keyE P.key off)).length = i0J pr o := by
    rw [List.length_map, Block.opTrace_length, len_ops_bind1]
  have hdrop : τB.drop (i0J pr o)
      = (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map (keyE P.key off) ++ τB.drop (i0J pr o + P.wT) := by
    conv_lhs => rw [← List.take_append_drop (i0J pr o + P.wT) τB, hpre, List.append_assoc, List.drop_left' hA]
  have ht1 := tRem_bind_forest R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o c hc hF rB hFv h1ok h1fit
  have hcrd : cRd (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) a₂ kk xOf datB uB gYP).R₁ W
      (τB.drop (i0J pr o)) = some ([([], ds)], none, []) := by
    rw [hdrop]
    exact cRd_sqOnly (liftH G) _ W P.key off T1 P.wT _ rfl rfl rfl hw0 hWT
  have hcx := childX_of (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) a₂ kk xOf datB uB gYP) τB ds ht1 hcrd
  refine hcx.trans ?_
  have hd := drawFields_trace (liftH G) P.wT T1 P.zB
  rw [hws, Option.map_some] at hd
  have hlen : ds.length = P.wT := by
    rw [hds, List.length_map, Block.opTrace_length, List.length_replicate]
  show some (xOf (τB.take (i0J pr o)),
      chalRows gP (Equiv.ofBijective _ hbij) (Equiv.refl (Fin P.wT)) (vecOf dg0 P.wT (ds.map halves))) = _
  rw [chal_bdTh U hbij P.zB P.wT ds ws hlen hd.symm]

include hs in
/-- **The positional reader's accumulator on the bind window's forest reading is J's acceptance's** (the forest twin of
`BindRdJ.hx_J`). -/
theorem hx_forest (k hdrLen : ℕ) (f : SrcC → FirstBlock FP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (hWa : ZK60.J.Blk.JAccW P.key domain { Jp with first := f } k hdrLen G o.jo bga rs acc)
    (labA' labH' : List UInt8) (c : ι) (hc : st c = (P.key, ⟨startMsg domain, hL⟩)) (hF : List (ItF R Ks L))
    (rB : List (NItB R L))
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    (xOfJP P.key labA' labH' hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)
      (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
        (toTE (toTFK R Ks L off))).take (i0J pr o))).2.2 = acc := by
  have hp := rdJ_forest_take R Ks L off st hinj hst P.key domain hL W hW hW64 pr hs c hc G o.jo
    (bindAb o ++ [.sq P.wT]) rB hF hFv h1ok h1fit (i0J pr o) (by unfold i0J; omega)
  exact clJC_run pr P.key domain off k hdrLen f _ G o.jo bga rs acc hWa hp

include hs in
/-- **The positional reader returns the block output's roots on the bind window's forest reading** (the forest twin of
`BatChainW.xJ_roots`). -/
theorem roots_forest (hdrLen : ℕ) (hlen : o.jo.1.1.length = hdrLen) (c : ι) (hc : st c = (P.key, ⟨startMsg domain, hL⟩))
    (hF : List (ItF R Ks L)) (rB : List (NItB R L))
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) (cl : List (TItem × Dig) → Acc) :
    aRJ (xOfJP P.key labA labH hdrLen (hdrLen + 10) cl
        (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
          (toTE (toTFK R Ks L off))).take (i0J pr o))) = some o.jo.2.aRoot
      ∧ hRJ (xOfJP P.key labA labH hdrLen (hdrLen + 10) cl
        (((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
          (toTE (toTFK R Ks L off))).take (i0J pr o))) = some o.jo.2.hRoot := by
  have hp := rdJ_forest_take R Ks L off st hinj hst P.key domain hL W hW hW64 pr hs c hc G o.jo
    (bindAb o ++ [.sq P.wT]) rB hF hFv h1ok h1fit (i0J pr o) (by unfold i0J; omega)
  have ha := posRoot_A pr P.key domain off G o.jo _ hp
  have hh := posRoot_H pr P.key domain off G o.jo _ hp
  rw [hlen] at ha hh
  exact ⟨ha, hh⟩

end Bind

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JTowerSound.SegJ (nvP nvO)

/-- **Witness**: at `SegJ`'s fixture the tower chain's first nine absorbs are nine operations (the head window is at
`aT = 10`). -/
theorem fxTowPre_ok : (Link.stpsOps (towPre nvP nvO zeroDig)).length = 9 := len_towPre nvP nvO zeroDig

/-- **Failure control**: without the parent absorb the run has eight operations. -/
theorem fxTowPre_fail : (Link.stpsOps (geoAb nvP.G ++ startAb nvP.G nvO)).length ≠ 9 := by
  rw [len_ops_ab _ (abOnly_geoStart nvP.G nvO)]
  decide

/-- The component's non-vacuity (gate convention): `fxTowPre_ok`; failure control `fxTowPre_fail`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (Link.stpsOps (geoAb nvP.G ++ startAb nvP.G nvO)).length ≠ 9
  honestAccepts _ := (Link.stpsOps (towPre nvP nvO zeroDig)).length = 9

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxTowPre_fail, fxTowPre_ok⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA
