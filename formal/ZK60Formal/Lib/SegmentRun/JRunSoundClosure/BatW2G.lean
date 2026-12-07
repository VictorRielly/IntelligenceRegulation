/-
Profile J v2 (D109), lane J7 instance (ruling J7b-2 (a): the block verifier generic in the later chain), the
`evFirstG` restatement of `hcFirst`, part 2: **the W2 hand-off, the first rung's values and the bind's statement reader
at every later chain**.

Every consumer of J's acceptance on the first rung's side reads only the decode, the bind, the first rung's replay and
the slot loop; none reads the later chain's value. Here, at `SBVer.towerVerifyG lc` / `SBVer.JAccWG LC`:

* **`towerStepG_w2`**: an accepting generic tower step computes its W2 hand-off (`W2Good.w2HandOf`, which has no later
  chain), the twin of `W2Good.towerStep_w2` without the later chain's conjunct;
* **`jAccWG_w2`**: `W2GoodB` gives `BatchGood` of every batch the installed first rung's replay computes on the
  transcript after `vSJ` (the twin of `W2HandJ.jAccW_w2` at every `LC`);
* **`jAccC_of_WG`**: every generic acceptance has its core `StmtJ.JAccC` (header length, LogUp challenges, slot loop);
  **`clJC_runC`**: the core reader returns the accumulator of every core whose reading is a prefix of the header
  (`StmtJ.clJC_run` from the core alone);
* **`win_execFG`**: `BatTwA.win_execF` at `towerVerifyG lc` (the executable values of the first rung);
* **`hx_forestG`**: `BatTwA.hx_forest` on a generic acceptance (the positional reader's accumulator on the bind window's
  forest reading).

No premise carries a conclusion; no bound is touched; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatAccG`'s (an accepting generic verifier at `SBVer`'s fixture; failure
control: the refusing later chain `BatAccG.lcNone` accepts nothing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatAccG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatW2G

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights Role claimBatch draws foldRounds BlockSrc canon NIt NItB
  firstT0 firstStartT oldCols drawFields blockT3 BlockCfg firstBlock firstBlockReplay Batch LaterTail bindBlock
  context decodeTower FirstRungP FirstBlock firstBlockReplay_eq_some_iff)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.W2HandJ (t5_vSJ splitLast_concat w2Hand_tv)
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (firstBatchW_gw)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtHp (rdJ_forest_take)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh towerVerifyG towerStepG JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatAccG (towerVerifyG_first)
open ZK60.Circuit (GF)

/-! ## 1. The W2 hand-off at every later chain -/

section W2

variable {SrcC FP : Type}

/-- **An accepted generic tower step computes its hand-off** (`W2Good.towerStep_w2` without the later chain). -/
theorem towerStepG_w2 (H : HIn → Dig) (lc : LaterCh) (J : JParams SrcC FP) (aRoot hRoot : Dig)
    (ac hc : List Block.ZClaim) (bytes : List UInt8) (t t' : Tr)
    (h : towerStepG H lc J aRoot hRoot ac hc bytes t = some t') :
    ∃ b2 w2Root tail, ZK60.Lib.SegmentRun.JTower.w2HandOf H J aRoot hRoot ac hc bytes t = some (b2, w2Root, tail) := by
  unfold towerStepG towerVerifyG at h
  unfold ZK60.Lib.SegmentRun.JTower.w2HandOf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨⟨hs, bal⟩, hsp, u, hg, sc, hsc, ⟨fp, tail⟩, hdec, ⟨trial, parent, ws⟩, hb, b2, hr, -⟩ := h
  exact ⟨b2, (J.first sc).w2Root fp, tail,
    ⟨hs, bal⟩, hsp, u, hg, sc, hsc, ⟨fp, tail⟩, hdec, ⟨trial, parent, ws⟩, hb, b2, hr, rfl⟩

end W2

section Acc

variable {L : ℕ} (LC : (HIn → Dig) → LaterCh) {SrcC : Type} (key : Option Dig) (domain : List UInt8)
  (Jp : JParams SrcC FirstRungP) (f : SrcC → FirstBlock FirstRungP) (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut)
  (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (pr : JMProf Jp)
  (hPm : Jp.P.maskVerify = maskField pr.tag pr.S) (hd1 : ∀ i, i < out.2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
  (tags : Role → MTag) (C : BlockCfg) (Gf : ZK60.B6b.TowerExec.FirstGeo) (kOpen : Dig) (nttLog : ℕ) (z : Bool)
  (src : BlockSrc) (sc : SrcC) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (aR hR : Dig) (va vh : List Fp2)
  (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some sc)
  (hf : f sc = firstBlock (liftH G) tags Gf kOpen nttLog z src expand) (htg : Jp.tags = tags) (hcf : Jp.cfg = C)
  (hrA : out.2.aRoot = aR) (hrH : out.2.hRoot = hR) (hva : acc.claims.a.map Block.ZClaim.value = va)
  (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = vh)

variable {K : Type} [Field K] [Algebra GF K] {μ ι R : Type} [Fintype ι] (A : OC (QB L) Dig JOut) (U : K)
  (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R) (colOf : ℕ → μ)
  (Vw2 : List (QB L × Dig) → Dig → R → ι → K)

include hPm hd1 hse hf htg hcf hrA hrH hva hvh in
/-- **`W2GoodB` gives `BatchGood` of the installed first rung's batch at its rung's W2 root, at every `LC`** (the twin
of `W2HandJ.jAccW_w2`). -/
theorem jAccWG_w2 (hA : A.run G = out) (hWa : JAccWG LC key domain { Jp with first := f } k hdrLen G out bga rs acc)
    (hW2 : W2GoodB key domain { Jp with first := f } A U enc e rowOf colOf Vw2 G)
    (bytes : List UInt8) (hb : out.1.2 = some bytes) (fp : FirstRungP) (tail : LaterTail) (trial : Tr) (parent : Dig)
    (ws : List Fp2) (b2 : Batch)
    (hd : decodeTower C.later (expand aR hR) bytes = some (fp, tail))
    (hbd : bindBlock (liftH G) C.kOpen (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
      (Link.stpsOps (vSJ pr out))) aR hR va vh C.allowZero = some (trial, parent, ws))
    (hr : firstBlockReplay (liftH G) tags Gf kOpen nttLog z src (context (liftH G) C.kOpen C.later parent) ws aR hR fp
      = some b2) :
    BatchGood U enc e rowOf colOf b2 (Vw2 (A.runLog G).2 fp.w2Root) := by
  obtain ⟨-, hbga, t4, t5, bytes', t', hWl, -, hmv, hb', hts⟩ := hWa
  have h5 := t5_vSJ pr key domain G out hPm hd1 bga rs acc t4 t5 hWl hmv
  rw [hb] at hb'
  cases hb'
  obtain ⟨b2', w2Root, tail', hw⟩ := towerStepG_w2 (liftH G) (LC (liftH G)) { Jp with first := f } _ _ _ _ bytes t5 t'
    hts
  have hgood := hW2 rs acc t4 t5 bytes b2' w2Root tail' (by subst hA hbga; exact hWl) (by subst hA; exact hmv)
    (by subst hA; exact hb) (by subst hA; exact hw)
  obtain ⟨sc', hsc', fp', hd', trial', parent', ws', hbd', hr', hw2⟩ :=
    w2Hand_tv (liftH G) { Jp with first := f } _ _ _ _ _ bytes t5 b2' w2Root tail' hw
  have e1 : sc' = sc := Option.some.inj (hsc'.symm.trans hse)
  subst e1
  have hfs : ({ Jp with first := f } : JParams SrcC FirstRungP).first sc' = firstBlock (liftH G) tags Gf kOpen nttLog z
      src expand := hf
  rw [hfs] at hd' hr' hw2
  have hcf' : ({ Jp with first := f } : JParams SrcC FirstRungP).cfg = C := hcf
  rw [hcf', h5, hrA, hrH, hva, hvh] at hbd'
  rw [hcf'] at hd' hr'
  rw [hrA, hrH] at hd' hr'
  have e2 := hd'.symm.trans hd
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  have e3 := hbd'.symm.trans hbd
  simp only [Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl, rfl⟩ := e3
  have e4 : b2' = b2 := Option.some.inj (hr'.symm.trans hr)
  subst e4
  rw [hw2] at hgood
  exact hgood

end Acc

/-! ## 2. The core of a generic acceptance and the core reader -/

section Core

variable {L : ℕ} (LC : (HIn → Dig) → LaterCh) {SrcC FP : Type}

/-- **Every generic acceptance at any first rung has its core at `J`** (the twin of `StmtJ.jAccC_of_W`). -/
theorem jAccC_of_WG (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (f : SrcC → FirstBlock FP)
    (k hdrLen : ℕ) (G : QB L → Dig) (o : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (h : JAccWG LC key domain { J with first := f } k hdrLen G o bga rs acc) :
    JAccC key domain J hdrLen G o bga rs acc := by
  obtain ⟨⟨hl, -⟩, hb, t4, -, -, -, hloop, -⟩ := h
  exact ⟨hl, hb, t4, hloop⟩

variable {J : JParams SrcC FP} (pr : JMProf J)

/-- **The core reader returns the core's accumulator** whenever the core's reading is a prefix of the header
(`StmtJ.clJC_run` from the core alone). -/
theorem clJC_runC (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (hdrLen : ℕ)
    (hdr : List (TItem × Dig)) (G : QB L → Dig) (o : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hW : JAccC key domain J hdrLen G o bga rs acc) (hp : rdJ pr key domain off G o <+: hdr) :
    clJC (L := L) pr key domain off hdrLen hdr = acc := by
  have hx : ConsC pr key domain off hdrLen hdr (G, o, acc) := ⟨⟨bga, rs, hW⟩, hp⟩
  have hex : ∃ x : (QB L → Dig) × JOut × Acc, ConsC pr key domain off hdrLen hdr x := ⟨_, hx⟩
  unfold clJC
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact consC_acc_eq pr key domain off hdrLen hdr _ _ (Classical.choose_spec hex) hx

end Core

/-! ## 3. The first rung's executable values at every later chain -/

section Exec

variable (H : HIn → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp)

/-- **`BatTwA.win_execF` at the generic tower verifier**: every executable value of the first rung on an accepting
`towerVerifyG lc` (the later chain's value is not read). -/
theorem win_execFG (lc : LaterCh) (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps H (Tr.newKeyed H domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr H P o).counter = UInt64.ofNat P.cnt)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hv : towerVerifyG H lc tags C (firstBlock H tags P.G P.kOpen nttLog P.z o.src expand) outer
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
  obtain ⟨fp, tail, trial, parent, ws, b2, hd, hb, hf⟩ :=
    towerVerifyG_first H lc tags C _ outer o.aRoot o.hRoot o.va o.vh bytes t' hv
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

/-! ## 4. The bind window's statement reader on a generic acceptance -/

section Bind

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig) (LC : (HIn → Dig) → LaterCh)
variable {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp) (P : JSegP) (o : JHd)

include hs in
/-- **The positional reader's accumulator on the bind window's forest reading is a generic acceptance's** (the twin of
`BatTwA.hx_forest` at every `LC`). -/
theorem hx_forestG (k hdrLen : ℕ) (f : SrcC → FirstBlock FP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (hWa : JAccWG LC P.key domain { Jp with first := f } k hdrLen G o.jo bga rs acc)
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
  exact clJC_runC pr P.key domain off hdrLen _ G o.jo bga rs acc
    (jAccC_of_WG LC P.key domain Jp f k hdrLen G o.jo bga rs acc hWa) hp

end Bind

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `BatAccG`'s (an accepting generic verifier at `SBVer`'s fixture;
failure control: the refusing later chain accepts nothing). No probability bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatAccG.nonVacuitySpec.Fixture
  premises x := BatAccG.nonVacuitySpec.premises x
  honestAccepts x := BatAccG.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatAccG.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatW2G
