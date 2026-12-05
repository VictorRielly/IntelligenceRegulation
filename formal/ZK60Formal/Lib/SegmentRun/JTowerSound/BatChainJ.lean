/-
D102 step 7, lane J7 tower soundness, the first rung's chain conjuncts, part (2): **`batAlive_J`'s chain premises on
the event's chain**, the adaptive chain of J's head program (`cChain .. (adaptHeads .. (nxtOf .. segsJ) o n [])`, the
chain `first_fs_adapt3`'s event reads), at J's windows `a₁ = i0J`, `a₂ = n1J + 1`, `a₃ = n1J + n2J + wB`:

* `firstBatchW_gw`: an accepting BAT has accepting draws AND accepting generator weights;
* **`win_execX`**: `WinExec.win_exec` with the facts of the accepting first rung it drops (the fold has `G.k` rounds,
  `0 < checks`, the mask sum is canonical, one position per old column, the generator weights accept);
* **`batChain_J`**: on an accepting tower verifier (`win_exec`'s premises) the executable's values exist and, for every
  prover log `Pl` and statement `x`, the BAT round is alive on the event's chain:
  `rdAlive W ((jfI ..).batJ (n1J + n2J + wB) (jfBatLab (some K_open)) Pl) chain`, given the named links of
  `batFin_J` that read `x` (`hx`, `hF`, `hUu`, `hrecv`, `hcx`) at the executable's values (`hTt` is discharged by
  `TgtValJ.hTt_J`). The chain is cut as
  `take (n1J + 1)` (the head's window, `CutWin.tRem_a2J`), segment 2's rest, segment 3's `wB` absorbs and the BAT
  (`CutAcc.tRem_a3_acc`); the trace identities are `SegRead.seg2_state` and `WinC` (`seg3_chain`); `hgp` is discharged
  by `OldPosJ.hgp_of_oldCols`; the draws' link `hθ` holds by definition at `θ := (ws.getD · 0).toK U`; `hkrr`, `hch`,
  `hm0`, `hgl`, `hgw` and `wB = 1 + 2·checks` come from the acceptance.

Premises added beyond `batAlive_J`'s and `win_exec`'s: the head count `hl` (`adaptHeads_J`'s) and `hrows : G.a.rows =
36` (J's source rows, the form `batFin_J`'s `hcb` reads). No premise carries the conclusion.

No probability bound. Witness `nonVacuity`: the cut arithmetic at concrete counts (`n1J = 20`, `n2J = 9`, `wB = 5`:
the four pieces of a 40-entry chain have lengths `21`, `8`, `5`, `6` and rejoin to the chain; a cut at `n1J` instead of
`n1J + 1` gives a different head).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.TgtValJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.CutWin
import ZK60Formal.Lib.SegmentRun.JTowerSound.WinExec

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.BatChainJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights keyBytes Role claimBatch draws foldRounds BlockSrc canon NIt NItB
  nestEncB firstT0 firstStartT firstOpeningProfile oldCols drawFields blockT3 BlockCfg firstBlock firstBlockReplay
  firstBatchW towerVerify context decodeTower FirstRungP firstBlockReplay_eq_some_iff towerVerify_ok_iff)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ
open ZK60.Lib.SegmentRun.JTowerSound.OldPosJ
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Circuit (GF gP)

/-! ## 1. The accepting first rung's dropped facts -/

section Bat

variable (H : HIn → Dig)

/-- **An accepting BAT has accepting draws and accepting generator weights.** -/
theorem firstBatchW_gw (nttLog : ℕ) (src : Shp) (maskWords : ℕ) (nxt : Shp) (t : Tr) (label : List UInt8)
    (eps ptarget : Fp2) (point : List Fp2) (ts : List WTerm) (gens : List (ℕ × Fp2 × Fp2)) (allowZero : Bool)
    (b : ZK60.B6b.TowerExec.Batch)
    (h : firstBatchW H nttLog src maskWords nxt t label eps ptarget point ts gens allowZero = some b) :
    ∃ sc tg ps t5 wg, draws H t label ptarget gens allowZero = some (sc, tg, ps, t5)
      ∧ generatorWeights nttLog src maskWords nxt ps = some wg := by
  unfold firstBatchW at h
  rcases hd : draws H t label ptarget gens allowZero with _ | ⟨sc, tg, ps, t5⟩
  · rw [hd] at h
    simp at h
  · rw [hd] at h
    rcases hg : generatorWeights nttLog src maskWords nxt ps with _ | wg
    · rw [Option.bind_eq_bind, Option.bind_some] at h
      dsimp only at h
      rw [hg] at h
      simp at h
    · exact ⟨sc, tg, ps, t5, wg, rfl, hg⟩

end Bat

section WinX

variable (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp)
variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig)

/-- **`win_exec` with the accepting first rung's dropped facts**: the fold has `G.k` rounds, `0 < checks`, the mask
sum is canonical, one position per old column, and the BAT's generator weights accept. -/
theorem win_execX (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hpA : (anchorPre (liftH G) P.kOpen pk).state = o.prevA)
    (hpC : (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hrA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hrC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hrF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)), NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it))
    (h2ok : ∀ x, Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o x))
    (h2fit : ∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it))
    (h3ok : ∀ pt gens, Link.StpOK (fun c => W (c + off (some P.kOpen)))
      (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps pt gens ++ batStps P.wB))
    (h3fit : ∀ pt gens, ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (Link.stpsOps (t3Stps pt gens ++ batStps P.wB)), NIt.Fits R L (.std (some P.kOpen) it))
    (hv : towerVerify (liftH G) tags C (firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
    ∃ (ws : List Fp2) (tb : Tr) (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (t2 : Tr) (point : List Fp2)
      (ptarget : Fp2) (t3 : Tr) (c' : List Fp2) (pos : List ℕ) (t4 : Tr) (gens : List (ℕ × Fp2 × Fp2))
      (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr) (wg : List Fp2),
      drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
        (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb)
      ∧ claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts)
      ∧ (firstStartT (liftH G) P.G (firstT0 (liftH G) P.kOpen P.G
          (ctxTr domain pr (liftH G) P o (anchorPre (liftH G) P.kOpen pk)
            (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)).state)
          o.aRoot o.hRoot tgt o.rung.fold.maskSum).challengeFp2 (liftH G) = (eps, t2)
      ∧ foldRounds (liftH G) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 []
          = some (point, ptarget, t3, c')
      ∧ (t3.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
          (liftH G) P.G.a.checks P.G.a.domain = some (pos, t4)
      ∧ oldCols (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols = some gens
      ∧ draws (liftH G) (blockT3 (liftH G) t4 ptarget gens) (ascii "b6b-w2-bat-weights") ptarget gens P.z
          = some (sc, tg, ps, t5)
      ∧ WinC domain pr R L off W hW hW64 hs hL G P o tgt t4 ptarget gens t5
      ∧ o.rung.fold.rounds.length = P.G.k ∧ 0 < P.G.a.checks ∧ canon o.rung.fold.maskSum = true
      ∧ pos.length = o.rung.cols.length
      ∧ generatorWeights nttLog P.G.a P.G.uWords P.G.w2 ps = some wg := by
  obtain ⟨fp, tail, trial, parent, ws, b2, terminal, hd, hb, hf, -, -⟩ :=
    (towerVerify_ok_iff (liftH G) tags C _ outer o.aRoot o.hRoot o.va o.vh bytes t').mp hv
  have hfp : fp = o.rung := hdec fp tail hd
  rw [hkO, hzB] at hb
  obtain ⟨-, hws⟩ := bind_blk (liftH G) domain pr P o outer houter hwT P.kOpen P.zB trial parent ws hb
  have hpar := bind_parent (liftH G) domain pr P o outer houter hwT pk hpk P.zB trial parent ws hb hsq
  have hf' : firstBlockReplay (liftH G) tags P.G P.kOpen nttLog P.z o.src
      (context (liftH G) C.kOpen C.later parent) ws o.aRoot o.hRoot fp = some b2 := hf
  rw [hkO, hGg, hpar, context_ctx (liftH G) domain pr P o (anchorPre (liftH G) P.kOpen pk), hfp] at hf'
  obtain ⟨-, tgt, ts, hcb, hkr, ⟨hch, -, -⟩, hm0, eps, t2, heps, -, point, ptarget, t3, c', hfr, pos, t4, hpos, hlen,
    gens, hold, hbat⟩ := (firstBlockReplay_eq_some_iff (liftH G) tags P.G P.kOpen nttLog P.z o.src _ ws o.aRoot o.hRoot
      o.rung b2).mp hf'
  obtain ⟨sc, tg, ps, t5, wg, hbt, hgw⟩ := firstBatchW_gw (liftH G) nttLog _ _ _ _ _ eps ptarget point ts gens P.z b2
    hbat
  have hwB' : P.wB = 1 + 2 * gens.length := by
    rw [oldCols_length (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold, hlen, min_self]
    exact hwB
  refine ⟨ws, trial, tgt, ts, eps, t2, point, ptarget, t3, c', pos, t4, gens, sc, tg, ps, t5, wg, hws, hcb, heps, hfr,
    hpos, hold, hbt, ?_, hkr, hch, hm0, hlen, hgw⟩
  exact seg3_chain domain pr R L off W hW hW64 hs hL G tags P o (anchorPre (liftH G) P.kOpen pk)
    (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen) (anchorPre_key (liftH G) P.kOpen pk) rfl
    (anchorPre_counter (liftH G) P.kOpen pk) rfl hpA hpC hpF h1ok h1fit hrA hrC hrF hcnt hctx hgeo ws trial hws tgt ts
    hcb eps t2 (h2ok tgt) (h2fit tgt) heps (point, ptarget, t3, c') hfr pos t4 hpos hm2 gens hold P.z sc tg ps t5 hwB'
    hbt (h3ok ptarget gens) (h3fit ptarget gens)

end WinX

/-- **The draws' statement vector** `θ` of the bind's draws `ws` (`batFin_J`'s `hθ` holds by definition). -/
noncomputable def bdTh {K : Type} [Field K] [Algebra GF K] (U : K) (wT : ℕ) (ws : List Fp2) : Fin wT → K :=
  fun i => (ws.getD i Fp2.zero).toK U

/-! ## 2. The BAT round alive on the event's chain -/

section Chain

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp)
variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ)
  (xOf : List (TItem × Dig) → SxJ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA dA dH : ℕ) (posT : Fin (2 ^ P.G.a.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (k : ℕ)

/-- J's first-rung instance at J's windows (`a₁ = i0J`, `a₂ = n1J + 1`, key `K_open`, `kr = G.k`, `wT`, `mw = uWords`). -/
local notation "jJI" => jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1) (some P.kOpen)
  xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH posT rows xW2 rA rH Q hle k

/-- The event's chain: the adaptive chain of J's head program. -/
local notation "jXC" => cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
  (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
    (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])


include hU in
/-- **The BAT round is alive on the event's chain** (module header): on an accepting tower verifier, the executable's
values exist and, for every prover log `Pl` and statement `x` read at the head's window with the draws' vector `θ`,
`batFin_J`'s named links at those values give `rdAlive` of the BAT at `a₃ = n1J + n2J + wB`. -/
theorem batChain_J (hsw : P.G.a.width = shieldA.width) (core : Core) (t0 : Tr) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (t0' : Tr)
    (hacc : blockSlots (liftH G) (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) core t0 = .ok (bga, rs, acc, t0'))
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some o.src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ P.G.k)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ P.wT)
    (hrows : P.G.a.rows = 36) (hmw : P.G.uWords ≤ P.G.a.width) (hu2 : 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads)
    (h64 : P.G.a.width < 2 ^ 64) (hfit : P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width)
    -- the tower verifier's acceptance (`win_exec`'s premises) and the head count
    (C : BlockCfg) (nttLog : ℕ) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr)
    (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hpA : (anchorPre (liftH G) P.kOpen pk).state = o.prevA)
    (hpC : (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hfA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hfC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hfF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)), NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it))
    (h2ok : ∀ x, Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o x))
    (h2fit : ∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it))
    (h3ok : ∀ pt gens, Link.StpOK (fun c => W (c + off (some P.kOpen)))
      (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps pt gens ++ batStps P.wB))
    (h3fit : ∀ pt gens, ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (Link.stpsOps (t3Stps pt gens ++ batStps P.wB)), NIt.Fits R L (.std (some P.kOpen) it))
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hv : towerVerify (liftH G) tags C (firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
    ∃ (ws : List Fp2) (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (point : List Fp2) (ptarget : Fp2) (posE : List ℕ)
      (gens : List (ℕ × Fp2 × Fp2)) (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (wg : List Fp2),
      claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts)
      ∧ (∃ tb, drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
          (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb))
      ∧ (∃ t2, (firstStartT (liftH G) P.G (firstT0 (liftH G) P.kOpen P.G
          (ctxTr domain pr (liftH G) P o (anchorPre (liftH G) P.kOpen pk)
            (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)).state)
          o.aRoot o.hRoot tgt o.rung.fold.maskSum).challengeFp2 (liftH G) = (eps, t2)
        ∧ ∃ t3 c', foldRounds (liftH G) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 []
          = some (point, ptarget, t3, c')
        ∧ ∃ t4, (t3.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
          (liftH G) P.G.a.checks P.G.a.domain = some (posE, t4)
        ∧ oldCols (liftH G) tags P.G o.aRoot o.hRoot point posE o.rung.cols = some gens
        ∧ ∃ t5, draws (liftH G) (blockT3 (liftH G) t4 ptarget gens) (ascii "b6b-w2-bat-weights") ptarget gens P.z
          = some (sc, tg, ps, t5))
      ∧ generatorWeights nttLog P.G.a P.G.uWords P.G.w2 ps = some wg
      ∧ ∀ (Pl : List (QB L × Dig)) (x : SxJ), x.2.2 = acc →
        (∀ (q : Fin P.G.a.checks) (j : Fin (2 ^ P.G.a.codeLog)), (j : ℕ) = posE.getD q 0 →
          ((jJI).childG Pl (some (x, bdTh U P.wT ws))).folded (fun i => (point.getD i Fp2.zero).toK U)
            ((jJI).datB Pl x).V j = (gens.getD q gd0).2.1.toK U) →
        (∀ (q : Fin P.G.a.checks) (j : Fin (2 ^ P.G.a.codeLog)), (j : ℕ) = posE.getD q 0 →
          (jJI).uB Pl x j = (gens.getD q gd0).2.2.toK U) →
        dotK U (firstW P.G.a wg ts sc eps point) ((jJI).gYP Pl o.rung.w2Root.toList) = tg.toK U →
        (jJI).childX ((jXC).take (n1J pr P o + 1)) = some (x, bdTh U P.wT ws) →
        rdAlive W ((jJI).batJ (n1J pr P o + n2J P o + P.wB) (jfBatLab (some P.kOpen)) Pl) (jXC) := by
  obtain ⟨ws, tb, tgt, ts, eps, t2, point, ptarget, t3, c', pos, t4, gens, sc, tg, ps, t5, wg, hws, hcb, heps, hfr,
    hpos, hold, hbt, hwc, hkrr, hch, hm0, hlen, hgw⟩ := win_execX domain pr R L off W hW hW64 hs hL G tags P o C nttLog
      expand outer bytes t' hkO hGg hzB houter hwT pk hpk hsq hpA hpC hpF hdec hm2 hwB h1ok h1fit hfA hfC hfF hcnt hctx
      hgeo h2ok h2fit h3ok h3fit hv
  refine ⟨ws, tgt, ts, eps, point, ptarget, pos, gens, sc, tg, ps, wg, hcb, ⟨tb, hws⟩,
    ⟨t2, heps, t3, c', hfr, t4, hpos, hold, t5, hbt⟩, hgw, ?_⟩
  intro Pl x hx hF hUu hrecv hcx
  -- counts on acceptance
  have hplen : pos.length = P.G.a.checks := by
    rw [challengeIndices_idxOf (liftH G) _ _ _ pos t4 hch hpos, Link.idxOf_length, Link.sqDs_length]
    have := (idxCnt_bounds P.G.a.checks P.G.a.checks hch (by omega)).1
    omega
  have hgl : gens.length = P.G.a.checks := by
    rw [oldCols_length (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold, ← hlen, min_self, hplen]
  have hwB' : P.wB = 1 + 2 * P.G.a.checks := by rw [hwB, ← hlen, hplen]
  -- the positions' transcript (before rewriting `t2`)
  have h4 := exec_seg2 (liftH G) domain pr P o (anchorPre (liftH G) P.kOpen pk)
    (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen) tgt eps t2 heps (point, ptarget, t3, c') hfr pos
    t4 hpos hm2
  have hc4 : t4.counter = UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2) := by
    rw [h4]
    exact seg2Tr_counter (liftH G) domain pr P o _ _ tgt
  -- the chain
  have hok := segOK_J R L pr off W hW hW64 P.key domain hs hL G P o h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit
  have hC1 := len_seg1 R L pr off W hW hW64 P o h1ok h1fit hfA hfC hfF hcnt hctx hgeo
  have hC2 := len_seg2 R L off W hW hW64 P o tgt (h2ok tgt) (h2fit tgt)
  have hX : (jXC) = ((nestEncB R P.key domain hs L hL).chainFrom G
      ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))
      ((seg3 R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))).flatMap
          (stepsK R L off W hW hW64).items)).map (toTE (toTK R L off)) := by
    unfold cChain
    rw [adaptHeads_J R L pr off W hW hW64 P.key domain hs hL G P o n hl hok, segHeads_J3,
      tau3_eq domain pr R L off W hW hW64 hs hL G P o h1ok h1fit hfA hfC hfF hcnt hctx hgeo ws tb hws tgt ts hcb
        (h2ok tgt) (h2fit tgt),
      tgtJ_seg1 R L off W hW hW64 domain hs hL G pr P o h1ok h1fit (n1J pr P o) (by unfold n1J; omega) ws tb hws tgt
        ts hcb,
      List.flatMap_append, List.flatMap_append, ChainEnc.chainFrom_append, ChainEnc.chainFrom_append]
  have hl1 : ((nestEncB R P.key domain hs L hL).chainFrom G []
      ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items)).length = n1J pr P o := by
    rw [ChainEnc.chainFrom_length, List.length_nil, Nat.zero_add, hC1]
  have hl2 : ((nestEncB R P.key domain hs L hL).chainFrom G
      ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
      ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items)).length = n1J pr P o + n2J P o := by
    rw [ChainEnc.chainFrom_length, hl1, hC2]
  obtain ⟨e3, he3, -⟩ := ChainEnc.chainFrom_eq_append (nestEncB R P.key domain hs L hL) G
    ((seg3 R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))).flatMap (stepsK R L off W hW hW64).items)
    ((nestEncB R P.key domain hs L hL).chainFrom G
      ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
      ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))
  have h3a := tRem_a3_acc domain pr R L off W hW hW64 hs hL G tags P o C nttLog expand outer bytes t' hkO hGg hzB houter
    hwT pk hpk hsq hpA hpC hpF hdec hm2 hwB n hl hok h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit h3ok h3fit hv
  have ht := tRem_a2J R L off P.key domain hs hL W hW hW64 pr G P o n hl hok h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2fit
  have hn2 : 3 ≤ n2J P o := by unfold n2J; omega
  -- the cut pieces
  have hsplit1 : (jXC).take (n1J pr P o + 1) ++ ((jXC).take (n1J pr P o + n2J P o)).drop (n1J pr P o + 1)
      = (jXC).take (n1J pr P o + n2J P o) := by
    have e1 : ((jXC).take (n1J pr P o + n2J P o)).take (n1J pr P o + 1) = (jXC).take (n1J pr P o + 1) := by
      rw [List.take_take]
      congr 1
      omega
    rw [← e1, List.take_append_drop]
  have hsplit2 : (jXC).take (n1J pr P o + n2J P o) ++ ((jXC).drop (n1J pr P o + n2J P o)).take P.wB
      = (jXC).take (n1J pr P o + n2J P o + P.wB) := List.take_add.symm
  have hhd : ((jXC).take (n1J pr P o + 1)).length = n1J pr P o + 1 := by
    rw [List.length_take]
    omega
  have hins : (((jXC).drop (n1J pr P o + n2J P o)).take P.wB).length = 1 + 2 * P.G.a.checks := by
    rw [List.length_take, List.length_drop]
    omega
  have hidx : ((jXC).take (n1J pr P o + 1) ++ ((jXC).take (n1J pr P o + n2J P o)).drop (n1J pr P o + 1)
      ++ ((jXC).drop (n1J pr P o + n2J P o)).take P.wB).length = n1J pr P o + n2J P o + P.wB := by
    rw [hsplit1, hsplit2, List.length_take]
    omega
  have hall : (jXC).take (n1J pr P o + 1) ++ ((jXC).take (n1J pr P o + n2J P o)).drop (n1J pr P o + 1)
      ++ ((jXC).drop (n1J pr P o + n2J P o)).take P.wB ++ ((jXC).drop (n1J pr P o + n2J P o)).drop P.wB = jXC := by
    rw [hsplit1, List.append_assoc, List.take_append_drop, List.take_append_drop]
  -- segment 2's trace
  have hE : ((jXC).take (n1J pr P o + 1) ++ ((jXC).take (n1J pr P o + n2J P o)).drop (n1J pr P o + 1)).drop
      (n1J pr P o + 1 - 1) = (opTrace (liftH G) (seg1Tr domain pr (liftH G) P o (anchorPre (liftH G) P.kOpen pk)
        (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)
        (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen)) (Link.stpsOps (s2 P o tgt))).map
        (keyE (some P.kOpen) off) := by
    have h2s := (seg2_state R L off W hW hW64 domain hs hL G pr P o (anchorPre (liftH G) P.kOpen pk)
      (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)
      (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen) (anchorPre_key (liftH G) P.kOpen pk) rfl rfl
      (anchorPre_counter (liftH G) P.kOpen pk) rfl rfl hpA hpC hpF h1ok h1fit hfA hfC hfF hcnt hctx hgeo tgt (h2ok tgt)
      (h2fit tgt)).2
    rw [hl1] at h2s
    rw [hsplit1, Nat.add_sub_cancel, hX, ← List.map_take, he3, List.take_left' hl2, ← List.map_drop]
    exact h2s
  -- segment 3's trace
  have hF3 : ((jXC).drop (n1J pr P o + n2J P o)).take P.wB ++ ((jXC).drop (n1J pr P o + n2J P o)).drop P.wB
      = (opTrace (liftH G) t4 (Link.stpsOps (t3Stps ptarget gens ++ batStps (1 + 2 * P.G.a.checks)))).map
        (keyE (some P.kOpen) off) := by
    obtain ⟨-, hw2⟩ := hwc
    rw [hl2, hwB'] at hw2
    rw [List.take_append_drop, hX, ← List.map_drop]
    exact hw2
  -- the executable's values in `batAlive_J`'s forms
  rw [firstStart_seg (liftH G) domain pr P o _ _ tgt] at heps
  have ht2 : t2 = ((Tr.absorb (liftH G) (Tr.absorb (liftH G) (seg1Tr domain pr (liftH G) P o
      (anchorPre (liftH G) P.kOpen pk) (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)
      (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen)) (ascii "b6b-source-fold-target") (fpB [tgt]))
      (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze (liftH G)).2 :=
    (congrArg Prod.snd heps).symm
  subst ht2
  have hft := foldRounds_tr (liftH G) _ _ _ _ _ _ hfr
  dsimp only at hft
  rw [hft] at hpos
  rw [blockT3_ops] at hbt
  have hcb' : claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (36, o.src.h)] ws = some (tgt, ts) := by
    rw [← hrows]
    exact hcb
  have hTt := ZK60.Lib.SegmentRun.JTowerSound.TgtValJ.hTt_J U hU tag ioIn ioOut checkOpening Rp hbij P.G.a hn hnQ
    P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1) (some P.kOpen) xOf tags h64L A absOf nA dA dH posT rows xW2
    rA rH Q hle k acc hsrc hnw (bdTh U P.wT ws) hcb' (fun q => rfl) Pl x hx
  have hal := batAlive_J U hU hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1)
    (some P.kOpen) xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH posT rows xW2 rA rH Q hle k hsw
    (liftH G) core t0 bga rs acc t0' hacc hsrc hrA hrH hkr hnw (bdTh U P.wT ws) hcb' (fun q => rfl) hmw hu2 h64 Pl x hx off P o
    hm2 hkrr ((jXC).take (n1J pr P o + 1)) (((jXC).take (n1J pr P o + n2J P o)).drop (n1J pr P o + 1))
    (((jXC).drop (n1J pr P o + n2J P o)).take P.wB) (((jXC).drop (n1J pr P o + n2J P o)).drop P.wB) hhd (by omega) ht
    (by rw [hsplit1, hsplit2]; exact h3a.1) _ (seg1Tr_counter domain pr (liftH G) P o _ _ _ rfl) tgt hE (h2ok tgt) t4
    _ hc4 ptarget gens hF3 (by rw [← hwB']; exact h3ok ptarget gens) hins hm0 eps heps point ptarget _ c' hfr pos t4 hpos
    hch P.z sc tg ps t5 hbt hgl nttLog P.G.w2 wg hgw hfit
    (hgp_of_oldCols (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold P.G.a.checks hgl) hTt hF hUu
    hrecv hcx
  rw [hidx, hall] at hal
  exact hal

end Chain

/-- The fixture's chain: forty entries. -/
def nvCut : List ℕ := List.range 40

/-- The component's non-vacuity (gate convention, module header): at `n1J = 20`, `n2J = 9`, `wB = 5` on a 40-entry
chain, the head `take 21`, segment 2's rest, the `wB` absorbs and the BAT have lengths `21`, `8`, `5`, `6` and rejoin
to the chain (`batChain_J`'s cut); failure fixture: a cut at `n1J` (not `n1J + 1`) gives a different head. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := nvCut.length = 40
  honestAccepts _ := (nvCut.take 21).length = 21 ∧ ((nvCut.take 29).drop 21).length = 8
    ∧ ((nvCut.drop 29).take 5).length = 5 ∧ ((nvCut.drop 29).drop 5).length = 6
    ∧ nvCut.take 21 ++ (nvCut.take 29).drop 21 ++ (nvCut.drop 29).take 5 ++ (nvCut.drop 29).drop 5 = nvCut
    ∧ nvCut.take 20 ≠ nvCut.take 21

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), by dsimp only [nonVacuitySpec]; decide, by dsimp only [nonVacuitySpec]; decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.BatChainJ
