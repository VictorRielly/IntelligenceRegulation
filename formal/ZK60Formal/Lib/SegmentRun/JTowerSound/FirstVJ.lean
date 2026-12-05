/-
D102 step 7, lane J7 tower soundness, the first rung's chain conjuncts, part (7): **the verifier part of the first
rung's extraction event, and `batChain_JW` with no named link**.

`BatChainW.batChain_JW` left two named links on the verifier part `V` of the side event `EvFirstAH`: `hqA`/`hqH`, the
queries of `A.bind V` contain the A and H openings of every opened old column. Here `V` is fixed as J's verifier's
Merkle work on the first rung's old columns (the twin of `blockVJ` for `M`):

* `fvOps n sel cs`: the openings (at each column's own position) of the first `n` old columns' `sel` parts that fit
  `L`;
* **`firstVJ`**: the tower wire's decode with the first decode asked (`jcDecTowerOC` at the expansion `E.oc`), then
  `checkAll` of the A openings at depth `dA` and of the H openings at depth `dH`; **`firstVJ_bounded`**: at most
  `E.q + (n·(dA + 2) + n·(dH + 2))` queries (so the side event's bound is
  `B6bFirstAH.firstAH_code_extract_fail` at `T = qA + E.q + n·(dA + 2) + n·(dH + 2)`);
* **`firstVJ_q`**: when the output's bytes decode (at the expansion `E.expandH (liftH G)`) to a rung whose columns the
  executable's column loop `oldCols` accepts at at most `n` positions, every zipped column's A and H openings are
  among the queries of `A.bind (firstVJ ..)` (`hqA`/`hqH` discharged);
* **`batChain_JV`**: `batChain_JW` at the expansion `E.expandH (liftH G)` and `V := firstVJ .. P.G.a.checks
  P.G.a.codeLog P.G.h.codeLog`, with no named link.

Premises added (none carries the conclusion): the expansion `E` (`FirstExpandOC`, its run equation and budget), at
which the tie `hf` is stated (the installed instance's `expand` is `E.expandH (liftH G)`). No new probability bound.
Witness `nonVacuity`: `mem_zip_take` at `[0, 0]` and `[1, 2, 3]`: the second component `2` of a zipped pair is in
`[1, 2, 3].take 2`; failure fixture: `3` is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.BatChainW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermReplay

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstVJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Link (merkleEncV ColV)
open ZK60.J.Blk (EvFirstAH JOut)
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights keyBytes Role claimBatch draws foldRounds BlockSrc canon NIt NItB
  nestEncB firstT0 firstStartT firstOpeningProfile oldCols drawFields blockT3 BlockCfg firstBlock firstBlockReplay
  firstBatchW towerVerify context decodeTower FirstRungP FirstBlock Batch LaterTail bindBlock firstBlockReplay_eq_some_iff
  towerVerify_ok_iff OldCol Col LaterGeo authenticate)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC jcDecTowerOC_run jcDecTowerOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Circuit (GF gP)

/-! ## 1. List facts -/

/-- **A zipped pair's second component is among the first `|l₁|` entries of `l₂`.** -/
theorem mem_zip_take {α β : Type} : ∀ (l₁ : List α) (l₂ : List β) (y : α × β), y ∈ List.zip l₁ l₂ →
    y.2 ∈ l₂.take l₁.length
  | [], _, y, h => by simp at h
  | _ :: _, [], y, h => by simp at h
  | a :: l₁, b :: l₂, y, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · rw [List.length_cons, List.take_succ_cons]
      exact List.mem_cons_of_mem _ (mem_zip_take l₁ l₂ y h)

/-- **Every member of an accepting `mapM` is accepted.** -/
theorem fvMapM_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ x ∈ l, ∃ b, f x = some b
  | [], _, _, x, hx => by simp at hx
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, -⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hb⟩
    · exact fvMapM_mem f l bs hbs x hx

/-! ## 2. The verifier part -/

section Part

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- The openings, at each column's own position, of the first `n` old columns' `sel` parts that fit `L`. -/
def fvOps (n : ℕ) (sel : OldCol → Col) (cs : List OldCol) : List (ℕ × MerkleOpening Dig Dig (ColV L)) :=
  (cs.take n).filterMap fun c =>
    if h : 8 * (sel c).words.length ≤ L then some (c.pos, ⟨⟨(sel c).words, h⟩, (sel c).salt, (sel c).path⟩) else none

theorem fvOps_length (n : ℕ) (sel : OldCol → Col) (cs : List OldCol) : (fvOps L n sel cs).length ≤ n :=
  (List.length_filterMap_le _ _).trans (List.length_take_le _ _)

/-- **J's verifier's Merkle work on the first rung's old columns** (the twin of `blockVJ` for `M`): the tower wire's
decode (the first decode asked), then the A openings at depth `dA` and the H openings at depth `dH` of the decoded
rung's first `n` old columns. -/
def firstVJ (Gm : LaterGeo) (E : FirstExpandOC L) (n dA dH : ℕ) (out : JOut) : OC (QB L) Dig Unit :=
  (jcDecTowerOC Gm (E.oc out.2.aRoot out.2.hRoot) (out.1.2.getD [])).bind fun d =>
    match d with
    | none => .ret ()
    | some d => ((merkleEncV (tags .a) L h64).checkAll dA (fvOps L n OldCol.a d.1.cols)).bind fun _ =>
        (merkleEncV (tags .h) L h64).checkAll dH (fvOps L n OldCol.h d.1.cols)

/-- **The verifier part's budget**: `E.q + (n·(dA + 2) + n·(dH + 2))`. -/
theorem firstVJ_bounded (Gm : LaterGeo) (E : FirstExpandOC L) (n dA dH : ℕ) (out : JOut) :
    (firstVJ tags L h64 Gm E n dA dH out).Bounded (E.q + (n * (dA + 2) + n * (dH + 2))) := by
  unfold firstVJ
  refine OC.Bounded.bind (jcDecTowerOC_bounded Gm _ E.q (E.bd out.2.aRoot out.2.hRoot) _) fun d => ?_
  rcases d with _ | d
  · trivial
  · exact OC.Bounded.bind
      (((merkleEncV (tags .a) L h64).checkAll_bounded dA _).mono
        (Nat.mul_le_mul_right _ (fvOps_length L n OldCol.a d.1.cols)))
      fun _ => ((merkleEncV (tags .h) L h64).checkAll_bounded dH _).mono
        (Nat.mul_le_mul_right _ (fvOps_length L n OldCol.h d.1.cols))

/-- A member of a zipped (position, column) list of an accepting column loop, inside the first `n` columns, gives its
`sel` opening at the zipped position in `fvOps`. -/
theorem fvOps_mem (n : ℕ) (sel : OldCol → Col) (pos : List ℕ) (cs : List OldCol) (hn : pos.length ≤ n)
    (y : ℕ × OldCol) (hy : y ∈ List.zip pos cs) (hp : y.1 = y.2.pos) (hc : 8 * (sel y.2).words.length ≤ L) :
    (y.1, (⟨⟨(sel y.2).words, hc⟩, (sel y.2).salt, (sel y.2).path⟩ : MerkleOpening Dig Dig (ColV L)))
      ∈ fvOps L n sel cs := by
  unfold fvOps
  refine List.mem_filterMap.mpr ⟨y.2, ?_, ?_⟩
  · have h1 := mem_zip_take pos cs y hy
    have h2 : cs.take pos.length = (cs.take n).take pos.length := by
      rw [List.take_take, Nat.min_eq_left hn]
    rw [h2] at h1
    exact List.mem_of_mem_take h1
  · rw [dite_eq_left_of_eq_true (eq_true hc), hp]

/-- **The verifier part asks every accepted column's openings** (`hqA`/`hqH` discharged): when the output's bytes
decode, at the expansion's run, to a rung whose columns the executable's column loop accepts at at most `n` positions,
every zipped column's A opening (depth `codeLog` of `Gf.a`) and H opening are among the queries of `A.bind firstVJ`. -/
theorem firstVJ_q (Gm : LaterGeo) (E : FirstExpandOC L) (n : ℕ) (Gf : ZK60.B6b.TowerExec.FirstGeo)
    (hra : Gf.a.role = .a) (hrh : Gf.h.role = .h) (hLa : 8 * Gf.a.lanes ≤ L) (hLh : 8 * Gf.h.lanes ≤ L)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bytes : List UInt8) (hb : (A.run G).1.2 = some bytes)
    (fp : FirstRungP) (tail : LaterTail)
    (hd : decodeTower Gm (E.expandH (liftH G) (A.run G).2.aRoot (A.run G).2.hRoot) bytes = some (fp, tail))
    (aR hR : Dig) (point : List Fp2) (posE : List ℕ) (gens : List (ℕ × Fp2 × Fp2))
    (hold : oldCols (liftH G) tags Gf aR hR point posE fp.cols = some gens) (hn : posE.length ≤ n) :
    (∀ y ∈ List.zip posE fp.cols, ∀ hc : 8 * y.2.a.words.length ≤ L,
        ∀ v ∈ (merkleEncV (tags .a) L h64).openQs G y.1 ⟨⟨y.2.a.words, hc⟩, y.2.a.salt, y.2.a.path⟩,
          v ∈ OC.queries G (A.bind (firstVJ tags L h64 Gm E n Gf.a.codeLog Gf.h.codeLog)))
      ∧ (∀ y ∈ List.zip posE fp.cols, ∀ hc : 8 * y.2.h.words.length ≤ L,
        ∀ v ∈ (merkleEncV (tags .h) L h64).openQs G y.1 ⟨⟨y.2.h.words, hc⟩, y.2.h.salt, y.2.h.path⟩,
          v ∈ OC.queries G (A.bind (firstVJ tags L h64 Gm E n Gf.a.codeLog Gf.h.codeLog))) := by
  -- the verifier part's queries after a successful decode
  have hdec : (jcDecTowerOC Gm (E.oc (A.run G).2.aRoot (A.run G).2.hRoot) ((A.run G).1.2.getD [])).run G
      = some (fp, tail) := by
    rw [jcDecTowerOC_run, hb, Option.getD_some]
    have hf : (fun x => (E.oc (A.run G).2.aRoot (A.run G).2.hRoot x).run G)
        = E.expandH (liftH G) (A.run G).2.aRoot (A.run G).2.hRoot := by
      funext x
      exact E.run_eq G _ _ x
    rw [hf]
    exact hd
  have hQ : OC.queries G (A.bind (firstVJ tags L h64 Gm E n Gf.a.codeLog Gf.h.codeLog))
      = OC.queries G A ++ (OC.queries G (jcDecTowerOC Gm (E.oc (A.run G).2.aRoot (A.run G).2.hRoot)
          ((A.run G).1.2.getD []))
        ++ (OC.queries G ((merkleEncV (tags .a) L h64).checkAll Gf.a.codeLog (fvOps L n OldCol.a fp.cols))
          ++ OC.queries G ((merkleEncV (tags .h) L h64).checkAll Gf.h.codeLog (fvOps L n OldCol.h fp.cols)))) := by
    rw [OC.queries_bind]
    unfold firstVJ
    rw [OC.queries_bind, hdec]
    dsimp only
    rw [OC.queries_bind]
  -- each zipped column passes the loop's guards
  have hacc : ∀ y ∈ List.zip posE fp.cols, y.1 = y.2.pos ∧ authenticate (liftH G) tags Gf.a aR y.1 y.2.a = true
      ∧ authenticate (liftH G) tags Gf.h hR y.1 y.2.h = true := by
    intro y hy
    unfold oldCols at hold
    obtain ⟨b, hfy⟩ := fvMapM_mem _ _ gens hold y hy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff, Option.pure_def,
      Option.some.injEq, exists_const] at hfy
    obtain ⟨h1, h2, h3, -⟩ := hfy
    exact ⟨h1, h2, h3⟩
  refine ⟨fun y hy hc v hv => ?_, fun y hy hc v hv => ?_⟩
  · obtain ⟨hp, hauA, -⟩ := hacc y hy
    obtain ⟨hc', hop⟩ := ZK60.J.Blk.authenticate_opensV tags L h64 G Gf.a aR y.1 y.2.a hLa hauA
    rw [hra] at hop
    have hl : y.2.a.path.length = Gf.a.codeLog := hop.1
    have hm := fvOps_mem L n OldCol.a posE fp.cols hn y hy hp hc
    have hq := (merkleEncV (tags .a) L h64).checkAll_queries G Gf.a.codeLog _ _ hm hl v hv
    rw [hQ]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hq))
  · obtain ⟨hp, -, hauH⟩ := hacc y hy
    obtain ⟨hc', hop⟩ := ZK60.J.Blk.authenticate_opensV tags L h64 G Gf.h hR y.1 y.2.h hLh hauH
    rw [hrh] at hop
    have hl : y.2.h.path.length = Gf.h.codeLog := hop.1
    have hm := fvOps_mem L n OldCol.h posE fp.cols hn y hy hp hc
    have hq := (merkleEncV (tags .h) L h64).checkAll_queries G Gf.h.codeLog _ _ hm hl v hv
    rw [hQ]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hq))

end Part

/-! ## 3. `batChain_JW` at the fixed verifier part -/

section ChainV

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (domain : List UInt8) {SrcC : Type} {Jp : ZK60.J.Blk.JParams SrcC FirstRungP} (pr : ZK60.J.Blk.JMProf Jp)
variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ) (hdrLen : ℕ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L) (A : OC (QB L) Dig JOut)
  {μ ι Rw : Type} [Fintype ι] (enc : (μ → K) →ₗ[K] (ι → K)) (eW : ℕ) (rowOf : ℕ → Rw) (colOf : ℕ → μ)
  (rd : List Fp → Rw → K) (pos : ι → ℕ) (depth : ℕ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (k : ℕ)

/-- J's first-rung instance at J's windows (as in `BatChainW`). -/
local notation "jJW" => jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1)
  (some P.kOpen) (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)) tag ioIn
  ioOut checkOpening Rp tags h64L A (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.a.codeLog
  P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
  (xW2D enc eW rowOf colOf P.G.w2.width (xW2J tags L h64L rd pos depth)) rA rH Q hle k

/-- The event's chain: the adaptive chain of J's head program. -/
local notation "jXC" => cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
  (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
    (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])

include hU in
/-- **The BAT round is alive on the event's chain, no named link at all** (module header): `batChain_JW` at the
expansion `E.expandH (liftH G)` and the verifier part `firstVJ .. C.later E P.G.a.checks P.G.a.codeLog
P.G.h.codeLog`, whose queries contain the opened columns' openings (`firstVJ_q`). -/
theorem batChain_JV (hsw : P.G.a.width = shieldA.width)
    (f : SrcC → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hA : A.run G = o.jo)
    (hWa : ZK60.J.Blk.JAccW P.key domain { Jp with first := f } k hdrLen G o.jo bga rs acc)
    (hP : Jp.P = ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k)
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some o.src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ P.G.k)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ P.wT)
    (hrows : P.G.a.rows = 36) (hmw : P.G.uWords ≤ P.G.a.width) (hu2 : 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads)
    (h64 : P.G.a.width < 2 ^ 64) (hfit : P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width)
    (hPm : Jp.P.maskVerify = ZK60.Exec.maskField pr.tag pr.S)
    (hd1 : ∀ i, i < o.jo.2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
    (C : BlockCfg) (nttLog : ℕ) (E : FirstExpandOC L) (scJ : SrcC)
    (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some scJ)
    (hf : f scJ = firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src (E.expandH (liftH G)))
    (htg : Jp.tags = tags) (hcf : Jp.cfg = C) (hoA : o.jo.2.aRoot = o.aRoot) (hoH : o.jo.2.hRoot = o.hRoot)
    (hva : acc.claims.a.map Block.ZClaim.value = o.va)
    (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hpA : (anchorPre (liftH G) P.kOpen pk).state = o.prevA)
    (hpC : (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (hdec : ∀ bytes, o.jo.1.2 = some bytes → ∀ fp tail,
      decodeTower C.later (E.expandH (liftH G) o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hfA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hfC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hfF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)),
      NIt.Fits R L (.std (some P.kOpen) it))
    (h2ok : ∀ x, Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o x))
    (h2fit : ∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)),
      NIt.Fits R L (.std (some P.kOpen) it))
    (h3ok : ∀ pt gens, Link.StpOK (fun c => W (c + off (some P.kOpen)))
      (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps pt gens ++ batStps P.wB))
    (h3fit : ∀ pt gens, ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (Link.stpsOps (t3Stps pt gens ++ batStps P.wB)), NIt.Fits R L (.std (some P.kOpen) it))
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hW2 : W2GoodB P.key domain { Jp with first := f } A U enc eW rowOf colOf
      (Vw2J tags L h64L (ascii "b6b-bind-w2-before-old-positions") rd pos depth) G)
    (hra : P.G.a.role = .a) (hrh : P.G.h.role = .h) (hLa : 8 * P.G.a.lanes ≤ L) (hLh : 8 * P.G.h.lanes ≤ L)
    (hrowsK : P.G.a.rows + P.G.h.rows ≤ 2 ^ P.G.k) :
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
      ∧ ∀ (Rl : List (QB L × Dig)),
        ¬ EvFirstAH (merkleEncV (tags .a) L h64L) (merkleEncV (tags .h) L h64L)
          (absDigC (chainEncB P.key domain hs L hL)) A (fun o => o.2.aRoot) (fun o => o.2.hRoot)
          (firstVJ tags L h64L C.later E P.G.a.checks P.G.a.codeLog P.G.h.codeLog) G →
        rdAlive W ((jJW).batJ (n1J pr P o + n2J P o + P.wB) (jfBatLab (some P.kOpen)) ((A.runLog G).2 ++ Rl))
          (jXC) := by
  obtain ⟨ws, tgt, ts, eps, point, ptarget, posE, gens, sc, tg, ps, wg, hcb, hws,
      ⟨t2, heps, t3, c', hfr, t4, hpos, hold, t5, hdr⟩, hgw, hall⟩ :=
    BatChainW.batChain_JW U hU hbij domain pr R L off W hW hW64 hs hL G P o n hn hnQ e B hdrLen tag ioIn ioOut
      checkOpening Rp tags h64L A enc eW rowOf colOf rd pos depth rA rH Q hle k hsw f bga rs acc hA hWa hP hsrc hrA
      hrH hkr hnw hrows hmw hu2 h64 hfit hPm hd1 C nttLog (E.expandH (liftH G)) scJ hse hf htg hcf hoA hoH hva hvh
      hkO hGg hzB hwT pk hpk hsq hpA hpC hpF hdec hm2 hwB h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit h3ok
      h3fit hl hW2 hra hrh hLa hLh hrowsK
  refine ⟨ws, tgt, ts, eps, point, ptarget, posE, gens, sc, tg, ps, wg, hcb, hws,
    ⟨t2, heps, t3, c', hfr, t4, hpos, hold, t5, hdr⟩, hgw, ?_⟩
  intro Rl hX
  -- the accepted wire's decode
  obtain ⟨bytes, t', hb, htv⟩ := W2HandJ.jAccW_tv P.key domain Jp f k hdrLen G o.jo bga rs acc pr hPm hd1 tags C
    P.G P.kOpen nttLog P.z o.src scJ (E.expandH (liftH G)) o.aRoot o.hRoot o.va o.vh hse hf htg hcf hoA hoH hva hvh
    hWa
  obtain ⟨fp, tail, -, -, -, -, -, hd, -, -, -, -⟩ :=
    (towerVerify_ok_iff (liftH G) tags C _ _ o.aRoot o.hRoot o.va o.vh bytes t').mp htv
  have hfp : fp = o.rung := hdec bytes hb fp tail hd
  rw [hfp] at hd
  have hb' : (A.run G).1.2 = some bytes := by rw [hA]; exact hb
  have hd' : decodeTower C.later (E.expandH (liftH G) (A.run G).2.aRoot (A.run G).2.hRoot) bytes
      = some (o.rung, tail) := by
    rw [hA, hoA, hoH]
    exact hd
  have hq := firstVJ_q tags L h64L C.later E P.G.a.checks P.G hra hrh hLa hLh A G bytes hb' o.rung tail hd' o.aRoot
    o.hRoot point posE gens hold (ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay.jcChIdx_length _ _ _ _ _ _ hpos)
  exact hall Rl _ hq.1 hq.2 hX

end ChainV

/-! ## Fixtures -/

/-- The component's non-vacuity (gate convention, module header): `mem_zip_take` at `[0, 0]` and `[1, 2, 3]`: the
second component `2` of the zipped pair `(0, 2)` is in `[1, 2, 3].take 2`; failure fixture: `3` is not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ((0 : ℕ), (2 : ℕ)) ∈ List.zip [0, 0] [1, 2, 3]
  honestAccepts _ := (2 : ℕ) ∈ ([1, 2, 3] : List ℕ).take 2 ∧ (3 : ℕ) ∉ ([1, 2, 3] : List ℕ).take 2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), by dsimp only [nonVacuitySpec]; decide,
    ⟨mem_zip_take [(0 : ℕ), 0] [(1 : ℕ), 2, 3] (0, 2) (by decide), by decide⟩⟩

end ZK60.Lib.SegmentRun.JTowerSound.FirstVJ
