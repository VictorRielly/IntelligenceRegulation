/-
Profile J v2 (D109), the coordinator's item 2b, part 2 (generic): **the tower twins' records have the tower's run
shape, or a prefix of it, at every oracle**.

* the rungs: **`okR_first`** (the first rung, zero draws allowed: one unit run for `ε`, `G.k` for the fold rounds,
  ONE run of `idxN c c` for the positions, ONE run of `1 + 2·c` for the BAT draws, `c = G.a.checks`; its batch allows
  zero draws), **`okR_replay`** (a later rung at a batch that allows zero draws: the same shape at its source shape),
  **`okR_base`** (`[1, idxN c c]`), **`okR_later`** (`rsLat`); every absorb within `L`. A refused guard or a refused
  primitive stops BETWEEN two runs: the index loop and the draws record their runs whole (`SWTwA.idx_rec`,
  `SWTwA.draws_rec`), and every position count is the shape's (`r3.1.length = c`, then `|gens| = c` by the column
  loops' lengths `oldCols_len`, `laterCols_len`);
* the terminal part and the block: **`okR_termTower`**, **`pr_term`**, **`pr_blk`** (`PR A rs`: the record is a
  prefix of `rs` at every oracle);
* the pass: **`spLoopT_pr`**, **`vSingOCT_pr`**, **`vOCJsTG_pr`**: every tower record of the recording pass is a
  prefix of `rsF ++ rsLat cfg.later` when the first rung's replay meets `rsF`.

Named premises (none carries a conclusion): `hL : 65,536 ≤ L`; the later geometry's checks are positive and the
base's width and pads at most `2,048` words (public geometry, `laterV2`'s at S); the first rung's shape `hF`
(generic; at S it is `okR_first`). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWTwA`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTwA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstT0Ops jcFirstStartOps jcBlockT3Ops jcBatTail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermTowerOCHT jcTermOCHT jcBlkOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (StT spStepT spLoopT outOCT vSingOCT vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunOpsJ (inPre_pred)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwA

/-! ## 1. Absorb lists and option lifts -/

section Abs

variable (L : ℕ) (hL : 65536 ≤ L) {α : Type}

include hL in
/-- Absorbs only, labels within `64` bytes, data within `32,768` bytes. -/
theorem shR_absAll (ops : List Op)
    (h : ∀ op ∈ ops, ∃ l x, op = .absorb l x ∧ l.length ≤ 64 ∧ x.length ≤ 32768) : ShR L [] ops :=
  shR_abs L ops (fun op hop => by
    obtain ⟨l, x, e, -⟩ := h op hop
    exact ⟨l, x, e⟩) (fun op hop => by
    obtain ⟨l, x, rfl, hl, hx⟩ := h op hop
    show 48 + l.length + x.length ≤ L
    omega)

include hL in
theorem shR_t0 (G : FirstGeo) (parent : Dig) : ShR L [] (jcFirstT0Ops G parent) := by
  refine shR_absAll L hL _ fun op hop => ?_
  simp only [jcFirstT0Ops, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, by decide +kernel, by simp [Shp.bytes, length_le64]⟩

include hL in
theorem shR_start (G : FirstGeo) (aRoot hRoot : Dig) (tgt ms : Fp2) :
    ShR L [] (jcFirstStartOps G aRoot hRoot tgt ms) := by
  refine shR_absAll L hL _ fun op hop => ?_
  simp only [jcFirstStartOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, by decide +kernel, by simp [length_le64, Fp2.toBytes_length]⟩

include hL in
theorem shR_bT3 (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : ShR L [] (jcBlockT3Ops pt gens) := by
  refine shR_absAll L hL _ fun op hop => ?_
  simp only [jcBlockT3Ops, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | ⟨g, -, rfl | rfl⟩ <;>
    exact ⟨_, _, rfl, by decide +kernel, by simp [length_le64, Fp2.toBytes_length]⟩

include hL in
theorem shR_lT0 (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : ShR L [] (jcLaterT0Ops T root b p) := by
  refine shR_absAll L hL _ fun op hop => ?_
  simp only [jcLaterT0Ops, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, by decide +kernel, by simp [Shp.bytes, length_le64, Fp2.toBytes_length]⟩

include hL in
theorem shR_lT3 (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : ShR L [] (jcLaterT3Ops pt gens) := by
  refine shR_absAll L hL _ fun op hop => ?_
  simp only [jcLaterT3Ops, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | ⟨g, -, rfl | rfl⟩ <;>
    exact ⟨_, _, rfl, by decide +kernel, by simp [length_le64, Fp2.toBytes_length]⟩

theorem run_wLift (A : OC (QB L) Dig α) (G : QB L → Dig) : (wLift A).run G = (A.run G, []) := by
  unfold wLift
  rw [OC.run_bind]
  rfl

theorem okR_wLift (A : OC (QB L) Dig (Option α)) (P : α → Prop) (hP : ∀ G a, A.run G = some a → P a) :
    OkR L (wLift A) [] P := fun G => by
  rw [run_wLift]
  exact ⟨fun a ha => ⟨hP G a ha, shR_nil L⟩, pfxR_nil L []⟩

theorem okR_wRetOpt (o : Option α) (P : α → Prop) (hP : ∀ a, o = some a → P a) :
    OkR L (wRet (I := QB L) (O := Dig) o) [] P :=
  fun _ => ⟨fun a ha => ⟨hP a ha, shR_nil L⟩, pfxR_nil L []⟩

theorem oldCols_len (au : AuOC L) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2)
    (H : QB L → Dig) : ∀ (xs : List (ℕ × OldCol)) (r : List (ℕ × Fp2 × Fp2)),
    (jcOldColsOCA au tags G aRoot hRoot point xs).run H = some r → r.length = xs.length
  | [], r, h => by
    have h' : (some [] : Option (List (ℕ × Fp2 × Fp2))) = some r := h
    cases h'
    rfl
  | x :: xs, r, h => by
    rw [jcOldColsOCA, OC.run_bind, OC.run_bind] at h
    split at h
    · cases h
    · rw [OC.run_bind] at h
      generalize hq : (jcOldColsOCA au tags G aRoot hRoot point xs).run H = q at h
      rcases q with _ | q
      · cases h
      · have h' : (some (_ :: q) : Option (List (ℕ × Fp2 × Fp2))) = some r := h
        cases h'
        rw [List.length_cons, List.length_cons, oldCols_len au tags G aRoot hRoot point H xs q hq]

theorem laterCols_len (au : AuOC L) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2)
    (H : QB L → Dig) : ∀ (xs : List (ℕ × Opened)) (r : List (ℕ × Fp2 × Fp2)),
    (jcLaterColsOCA au tags T root point xs).run H = some r → r.length = xs.length
  | [], r, h => by
    have h' : (some [] : Option (List (ℕ × Fp2 × Fp2))) = some r := h
    cases h'
    rfl
  | x :: xs, r, h => by
    rw [jcLaterColsOCA, OC.run_bind] at h
    split at h
    · cases h
    · rw [OC.run_bind] at h
      generalize hq : (jcLaterColsOCA au tags T root point xs).run H = q at h
      rcases q with _ | q
      · cases h
      · have h' : (some (_ :: q) : Option (List (ℕ × Fp2 × Fp2))) = some r := h
        cases h'
        rw [List.length_cons, List.length_cons, laterCols_len au tags T root point H xs q hq]

end Abs

/-! ## 2. The rungs -/

section Rungs

variable (L : ℕ) (hL : 65536 ≤ L)

include hL in
/-- **THE FIRST RUNG'S RECORD HAS THE RUN SHAPE `1, (1)^k, idxN c c, 1 + 2c`, OR A PREFIX OF IT**, at every oracle
(zero draws allowed); an accepted replay returns a batch that allows zero draws. -/
theorem okR_first (au : AuOC L) (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    OkR L (jcFirstReplayOCT au tags G kOpen nttLog true src parent ws aRoot hRoot p)
      (1 :: (List.replicate G.k 1 ++ (idxN G.a.checks G.a.checks :: [1 + 2 * G.a.checks])))
      (fun b => b.allowZero = true) := by
  unfold jcFirstReplayOCT
  refine okR_wOGuard L _ fun _ => ?_
  generalize claimBatch G.k G.a.width true [(0, src.a), (G.a.rows, src.h)] ws = cb
  rcases cb with _ | ⟨tgt, ts⟩
  · exact okR_wRetNone L _ _
  · refine okR_wOGuard L _ fun hk => okR_wOGuard L _ fun hc => okR_wOGuard L _ fun _ => ?_
    have h0 : FullR L (jcFirstT0OCT (L := L) kOpen G parent) [] := by
      unfold jcFirstT0OCT
      exact fullR_wBind L (a := []) (b := []) (fullR_wLift L _) (fun t => fullR_wOps L t _ (shR_t0 L hL G parent))
    refine okR_wBindF L (a := []) h0 (fun t0 => ?_)
    refine okR_wBindF L (a := []) (fullR_wOps L t0 _ (shR_start L hL G aRoot hRoot tgt p.fold.maskSum))
      (fun t1 => ?_)
    refine okR_wBindF L (a := [1]) (fullR_chFp2 L hL t1) (fun e => ?_)
    refine okR_wOGuard L _ fun _ => ?_
    refine okR_wOBind L (a := List.replicate G.k 1)
      (okR_congr L (okR_fold L hL _ _ _ _ _) (by rw [hk])) (fun r2 _ => ?_)
    refine okR_wBindF L (a := []) (fullR_ab L _ _ _ (by
      rw [show (ascii "b6b-bind-w2-before-old-positions").length = 32 by decide +kernel,
        List.Vector.toList_length]
      omega)) (fun t3 => ?_)
    refine okR_wOBind L (a := [idxN G.a.checks G.a.checks]) (okR_chIdx L hL t3 _ _ hc.1) (fun r3 hr3 => ?_)
    refine okR_wOGuard L _ fun hcol => okR_wOGuard L _ fun _ => ?_
    refine okR_wOBind L (a := []) (okR_wLift L _ (fun gens => gens.length = (List.zip r3.1 p.cols).length)
      (fun H a ha => oldCols_len L au tags G aRoot hRoot r2.1 H _ a ha)) (fun gens hg => ?_)
    refine okR_wOGuard L _ fun _ => ?_
    refine okR_wBindF L (a := []) (fullR_wOps L _ _ (shR_bT3 L hL _ _)) (fun t4 => ?_)
    have hgl : gens.length = G.a.checks := by
      rw [hg, List.length_zip, ← hcol, Nat.min_self, hr3]
    refine okR_wOBind L (a := [1 + 2 * G.a.checks])
      (okR_congr L (okR_draws L hL _ _ _ _ (by
        rw [show (ascii "b6b-w2-bat-weights").length = 18 by decide +kernel]
        omega)) (by rw [hgl])) (fun r5 _ => ?_)
    refine okR_wRetOpt L _ _ (fun b hb => ?_)
    simp only [jcBatTail, Option.map_eq_some_iff] at hb
    obtain ⟨w, -, rfl⟩ := hb
    rfl

/-- The later rung's run shape at its source shape. -/
def rsRep (s : Shp) : List ℕ := 1 :: (List.replicate s.rowVars 1 ++ (idxN s.checks s.checks :: [1 + 2 * s.checks]))

include hL in
/-- **A LATER RUNG'S RECORD HAS THE RUN SHAPE `rsRep T.src`, OR A PREFIX OF IT**, at a batch that allows zero draws;
an accepted replay returns batches that allow zero draws. -/
theorem okR_replay (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) (hz : b.allowZero = true) (hc : 0 < T.src.checks) :
    OkR L (jcReplayOCT au tags nttLog T root b p) (rsRep T.src) (fun b' => b'.allowZero = true) := by
  unfold jcReplayOCT rsRep
  refine okR_wOGuard L _ fun hk => okR_wOGuard L _ fun _ => okR_wOGuard L _ fun _ => ?_
  refine okR_wBindF L (a := []) (fullR_wOps L _ _ (shR_lT0 L hL T root b p)) (fun t0 => ?_)
  refine okR_wOBind L (a := [1]) (okR_of_fullR L (fullR_drawField L hL t0 b.allowZero) (fun _ _ _ => trivial))
    (fun r1 _ => ?_)
  refine okR_wOGuard L _ fun _ => ?_
  refine okR_wOBind L (a := List.replicate T.src.rowVars 1)
    (okR_congr L (okR_fold L hL _ _ _ _ _) (by rw [hk])) (fun r2 _ => ?_)
  refine okR_wBindF L (a := []) (fullR_ab L _ _ _ (by
    rw [show (ascii "b6b-later-bind-next-before-old-positions").length = 40 by decide +kernel,
      List.Vector.toList_length]
    omega)) (fun t3 => ?_)
  refine okR_wOBind L (a := [idxN T.src.checks T.src.checks]) (okR_chIdx L hL t3 _ _ hc) (fun r3 hr3 => ?_)
  refine okR_wOGuard L _ fun hcol => okR_wOGuard L _ fun _ => ?_
  refine okR_wOBind L (a := []) (okR_wLift L _ (fun gens => gens.length = (List.zip r3.1 p.cols).length)
    (fun H a ha => laterCols_len L au tags T root r2.1 H _ a ha)) (fun gens hg => ?_)
  refine okR_wOGuard L _ fun _ => ?_
  refine okR_wBindF L (a := []) (fullR_wOps L _ _ (shR_lT3 L hL _ _)) (fun t4 => ?_)
  have hgl : gens.length = T.src.checks := by
    rw [hg, List.length_zip, ← hcol, Nat.min_self, hr3]
  rw [hz]
  refine okR_wOBind L (a := [1 + 2 * T.src.checks])
    (okR_congr L (okR_draws L hL _ _ _ _ (by
      rw [show (ascii "b6b-later-bat-weights").length = 21 by decide +kernel]
      omega)) (by rw [hgl])) (fun r5 _ => ?_)
  refine okR_wRetOpt L _ _ (fun b' hb => ?_)
  simp only [Option.map_eq_some_iff] at hb
  obtain ⟨w, -, rfl⟩ := hb
  rfl

include hL in
/-- **THE BASE RUNG'S RECORD HAS THE RUN SHAPE `[1, idxN c c]`, OR A PREFIX OF IT** (base width and pads at most
`2,048` words). -/
theorem okR_base (au : AuOC L) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP)
    (hc : 0 < s.checks) (hw : s.width ≤ 2048) (hp : s.pads ≤ 2048) :
    OkR L (jcVerifyBaseOCT au tags s root b p) (1 :: [idxN s.checks s.checks]) (fun _ => True) := by
  unfold jcVerifyBaseOCT
  refine okR_wOGuard L _ fun _ => okR_wOGuard L _ fun _ => ?_
  refine okR_wBindF L (a := []) (fullR_wOps L _ _ (shR_absAll L hL _ fun op hop => ?_)) (fun t1 => ?_)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, by decide +kernel, by simp [Shp.bytes, length_le64, Fp2.toBytes_length]⟩
  refine okR_wOBind L (a := [1]) (okR_of_fullR L (fullR_drawField L hL t1 b.allowZero) (fun _ _ _ => trivial))
    (fun r1 _ => ?_)
  refine okR_wOGuard L _ fun hm => okR_wOGuard L _ fun _ => ?_
  refine okR_wBindF L (a := []) (fullR_wOps L _ _ (shR_absAll L hL _ fun op hop => ?_)) (fun t2 => ?_)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl
    · refine ⟨_, _, rfl, by decide +kernel, ?_⟩
      rw [flatMap_toBytes_length, hm.1]
      omega
    · refine ⟨_, _, rfl, by decide +kernel, ?_⟩
      rw [flatMap_toBytes_length, hm.2]
      omega
  refine okR_wOBind L (a := [idxN s.checks s.checks]) (okR_weak L (okR_chIdx L hL t2 _ _ hc) (fun _ _ => trivial))
    (fun r3 _ => ?_)
  refine okR_wOGuard L _ fun _ => okR_wOGuard L _ fun _ => okR_wOGuard L _ fun _ => ?_
  refine okR_wOBind L (a := []) (okR_wLift L _ (fun _ => True) (fun _ _ _ => trivial)) (fun _ _ => ?_)
  exact okR_wRetSome L _ (fun _ => True) trivial

/-- The later chain's run shape (W2, W3, then the base). -/
def rsLat (Gm : LaterGeo) : List ℕ := rsRep Gm.w2 ++ (rsRep Gm.w3 ++ (1 :: [idxN Gm.w4.checks Gm.w4.checks]))

/-- The public geometry facts the later chain's shape uses. -/
def LatOK (Gm : LaterGeo) : Prop :=
  0 < Gm.w2.checks ∧ 0 < Gm.w3.checks ∧ 0 < Gm.w4.checks ∧ Gm.w4.width ≤ 2048 ∧ Gm.w4.pads ≤ 2048

include hL in
/-- **THE LATER CHAIN'S RECORD HAS THE RUN SHAPE `rsLat Gm`, OR A PREFIX OF IT**, from a batch that allows zero
draws. -/
theorem okR_later (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (hG : LatOK Gm) (w2Root : Dig)
    (b2 : Batch) (p : LaterTail) (hz : b2.allowZero = true) :
    OkR L (jcLaterChainOCT au tags nttLog Gm w2Root b2 p) (rsLat Gm) (fun _ => True) := by
  obtain ⟨h2, h3, h4, hw, hp⟩ := hG
  unfold jcLaterChainOCT rsLat
  exact okR_wOBind L (okR_replay L hL au tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second hz h2)
    (fun b3 hb3 => okR_wOBind L (okR_replay L hL au tags nttLog ⟨Gm.w3, Gm.w4⟩ _ b3 p.third hb3 h3)
      (fun b4 _ => okR_base L hL au tags Gm.w4 _ b4 p.base h4 hw hp))

end Rungs

/-! ## 3. The terminal part and the block -/

section Term

variable (L : ℕ) (hL : 65536 ≤ L) {SrcC FP α β : Type}

/-- **The twin's record is a prefix of the run shape `rs` at every oracle.** -/
def PR (A : OC (QB L) Dig (α × List Op)) (rs : List ℕ) : Prop := ∀ G : QB L → Dig, PfxR L rs (A.run G).2

theorem pr_wBindL {A : OC (QB L) Dig (α × List Op)} {k : α → OC (QB L) Dig (β × List Op)} {rs : List ℕ}
    (hA : FullR L A []) (hk : ∀ x, PR L (k x) rs) : PR L (wBind A k) rs := fun G => by
  rw [run_wBind]
  exact pfxR_append L (a := []) (hA G) (hk _ G)

theorem pr_wBindR {A : OC (QB L) Dig (α × List Op)} {k : α → OC (QB L) Dig (β × List Op)} {rs : List ℕ}
    (hA : PR L A rs) (hk : ∀ x, FullR L (k x) []) : PR L (wBind A k) rs := fun G => by
  rw [run_wBind]
  obtain ⟨r, hr, hs⟩ := hA G
  exact ⟨r, hr, by simpa using shR_append L hs (hk _ G)⟩

include hL in
/-- **THE TERMINAL TOWER TWIN'S RECORD IS THE FIRST RUNG'S SHAPE THEN THE LATER CHAIN'S, OR A PREFIX**, given the
first rung's shape `rsF` (with batches that allow zero draws). -/
theorem okR_termTower (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (hG : LatOK cfg.later)
    (F : FirstOCT L SrcC FP) (rsF : List ℕ)
    (hF : ∀ sc cx ws a h fp, OkR L (F.repT sc cx ws a h fp) rsF (fun b => b.allowZero = true)) (sc : SrcC)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    OkR L (jcTermTowerOCHT au tags cfg F sc outer aRoot hRoot va vh bytes) (rsF ++ rsLat cfg.later)
      (fun _ => True) := by
  unfold jcTermTowerOCHT
  refine okR_wOBind L (a := []) (okR_wLift L _ (fun _ => True) (fun _ _ _ => trivial)) (fun d _ => ?_)
  refine okR_wOBind L (a := []) (okR_wLift L _ (fun _ => True) (fun _ _ _ => trivial)) (fun r _ => ?_)
  refine okR_wBindF L (a := []) (fullR_wLift L _) (fun cx => ?_)
  exact okR_wOBind L (hF _ _ _ _ _ _) (fun b2 hb2 => okR_later L hL au tags cfg.nttLog cfg.later hG _ b2 _ hb2)

include hL in
theorem pr_term (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (hG : LatOK cfg.later)
    (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ) (rsF : List ℕ)
    (hF : ∀ sc cx ws a h fp, OkR L (F.repT sc cx ws a h fp) rsF (fun b => b.allowZero = true)) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) :
    PR L (jcTermOCHT au tags cfg F nB j fr sc tM) (rsF ++ rsLat cfg.later) := by
  unfold jcTermOCHT
  split_ifs
  · intro G
    rw [run_wBind]
    have h := ((okR_termTower L hL au tags cfg hG F rsF hF sc.1 tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2
      (fr.2.getD [])) G).2
    have e : ∀ x : Tr, ((wRet (I := QB L) (O := Dig) x).run G).2 = [] := fun _ => rfl
    rw [e, List.append_nil]
    exact h
  · exact fun _ => pfxR_nil L _

/-- **A block computation's tower record is its terminal part's.** -/
theorem pr_blkT (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
    (rs : List ℕ) (hT : ∀ j fr sc t, PR L (termOCT j fr sc t) rs) (j : ℕ) (fr : Core × Option (List UInt8))
    (t : Tr) : PR L (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t) rs := by
  unfold jcBlkOCT
  refine pr_wBindL L (fullR_wLift L _) (fun t0 => ?_)
  refine pr_wBindL L (fullR_wLift L _) (fun sc => ?_)
  refine pr_wBindL L (fullR_wLift L _) (fun tM => ?_)
  exact pr_wBindR L (hT _ _ _ _) (fun _ => fullR_wBind L (a := []) (b := []) (fullR_wLift L _)
    (fun _ => fullR_wRet L _))

include hL in
theorem pr_blk (au : AuOC L) (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (hG : LatOK cfg.later)
    (F : FirstOCT L BlockSrc FP) (rsF : List ℕ)
    (hF : ∀ sc cx ws a h fp, OkR L (F.repT sc cx ws a h fp) rsF (fun b => b.allowZero = true)) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t : Tr) :
    PR L (blkOCJT au J bdig0 nB d0 tags cfg F j fr t) (rsF ++ rsLat cfg.later) :=
  pr_blkT L J _ bdig0 nB _ _ _ (fun j' fr' sc t' => pr_term L hL au tags cfg hG F nB rsF hF j' fr' sc t') j fr t

end Term

/-! ## 4. The recording pass -/

section Pass

variable (L : ℕ) {Bytes InSeg Oo : Type}

/-- **Every record in the list is a prefix of the run shape `rs`.** -/
def AllP (rs : List ℕ) (xs : List (List Op)) : Prop := ∀ r ∈ xs, PfxR L rs r

theorem allP_snoc {rs : List ℕ} {xs : List (List Op)} {r : List Op} (h : AllP L rs xs) (hr : PfxR L rs r) :
    AllP L rs (xs ++ [r]) := by
  intro x hx
  rcases List.mem_append.mp hx with h1 | h1
  · exact h x h1
  · rw [List.mem_singleton.mp h1]
    exact hr

theorem allP_rep (rs : List ℕ) (n : ℕ) : AllP L rs (List.replicate n []) := fun r hr => by
  rw [List.eq_of_mem_replicate hr]
  exact pfxR_nil L rs

theorem allP_getD {rs : List ℕ} {xs : List (List Op)} (h : AllP L rs xs) (k : ℕ) : PfxR L rs (xs.getD k []) := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : xs[k]? with
  | none => exact pfxR_nil L rs
  | some r => exact h r (List.mem_of_getElem? hk)

theorem spLoopT_pr (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (bdig0 : ℕ → Dig)
    (o0 : JOut) (segs : List Bytes) (rs : List ℕ) (hB : ∀ j fr t, PR L (blkOCT j fr t) rs) (x : Tr × List Op) :
    ∀ n, AllP L rs ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).2
  | 0 => by
    intro r hr
    cases hr
  | n + 1 => by
    rw [spLoopT, OC.run_bind]
    have ih := spLoopT_pr G decFC posC b blkOCT bdig0 o0 segs rs hB x n
    generalize (spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G = y at ih
    unfold spStepT
    have hd : AllP L rs (y.2 ++ [[]]) := allP_snoc L ih (pfxR_nil L rs)
    rcases segs[n + 1]? with _ | raw
    · exact hd
    · simp only [OC.run_bind]
      rcases (decFC n raw b ((posC y.1.1.1).run G)).run G with _ | d
      · exact hd
      · dsimp only
        rw [OC.run_bind]
        exact allP_snoc L ih (hB n d.1 y.1.1.1 G)

theorem vSingOCT_pr (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (rs : List ℕ)
    (hB : ∀ j fr t, PR L (blkOCT j fr t) rs) :
    AllP L rs ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs).run
      G).2 := by
  unfold vSingOCT
  refine inPre_pred (fun r : ((List JOut × Option Oo) × List (List Op) × List Op) × List (List Op) => AllP L rs r.2)
    G domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ (allP_rep L rs nb) ?_
  intro t0 x
  rw [OC.run_bind]
  have h := spLoopT_pr L G decFC posC (st0 t0) blkOCT bdig0 o0 segs rs hB x nb
  generalize (spLoopT decFC posC (st0 t0) blkOCT bdig0 o0 segs x nb).run G = y at h
  unfold outOCT
  rw [OC.run_bind]
  exact h

end Pass

section J

open ZK60.Exec.StageV (IncV StageSeg IncCtx)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)

variable (L : ℕ) (hL : 65536 ≤ L) {PB FPj : Type}

include hL in
/-- **J's recording pass: every tower record is a prefix of `rsF ++ rsLat cfg.later`** (generic in the
authenticator and the decoders, given the first rung's shape `rsF`). -/
theorem vOCJsTG_pr (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (hG : LatOK cfg.later)
    (F : FirstOCT L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8)) (rsF : List ℕ)
    (hF : ∀ sc cx ws a h fp, OkR L (F.repT sc cx ws a h fp) rsF (fun b => b.allowZero = true)) :
    AllP L (rsF ++ rsLat cfg.later)
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).2 :=
  vSingOCT_pr L G domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs _
    (pr_blk L hL au J V.blockDigest nB d0 tags cfg hG F rsF hF)

end J

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWTwA.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWTwA.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB
