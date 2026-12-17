/-
Profile J v2 (D109), lane J7b (the coordinator's request for the per-block pins of the later side event `XwLS`):
**the objects of the later side event and its query bound**, shared by every block and by the census.

`CenSrcSJ.XwLS .. A rW r3f rBf rMf V` asks for a root reader per later rung and a verifier `V` whose queries contain
every later column's salted opening (`CenLatJSJ.LaterRootQueriesS`). This file fixes them:

* **`colOC`**, **`colsOC`**, **`VL s2 s3 sB .. t`**: the salted opening queries of a later tail `t` (W2's columns at
  `s2`, W3's at `s3`, BASE's data at `sB` and mask at `sB.withRole .baseMask`; at most `checks` columns per rung,
  a column only at the shape's word count and depth);
* **`nVL s2 s3 sB`** and **`VL_bounded`**: `VL` asks at most `nVL` queries; **`bind_VL_bounded`**: ONE shared bound
  `qA + nVL` for `A.bind (fun x => VL .. (tl x))` whenever `A` asks at most `qA`;
* **`VL_q2`**, **`VL_q3`**, **`VL_qd`**, **`VL_qm`**: the four query fields of `LaterRootQueriesS` at
  `V := fun x => VL .. (tl x)` from the column counts and depths (an accepted tail meets both);
* the block readers: **`rawFirstW2`** (the first opening's W2 root: the bytes after its 8-byte magic),
  **`rawTower Gl b`** (the tower wire's W2 root and later tail, no first-rung expansion), **`rawTower_of_decode`**
  (on every wire `decodeTower` accepts with a first decoder whose W2 root is `rawFirstW2`'s, `rawTower` returns the
  decoded root and tail), **`firstDecodeR_w2`** (S's first decoder `firstDecodeR` is such a decoder);
* the block pins at a block output `o : JOut`: **`tlB`**, **`rWB`**, **`r3fB`**, **`rBfB`**, **`rMfB`** (read off the
  compact opening's bytes `o.1.2` by `rawTower`), **`VB`** (`VL` at `tlB`); **`rB_of_decode`**: the four root pins
  on a decoded tower.

No premise carries a conclusion. No new probability bound: `FixNXS3.xwLS_units` applies with `T := qA + nVL`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the reader of a first opening returns its root; failure control: a first
opening shorter than its magic gives none; the shared bound of the zero-query prover is `nVL`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FixNXS3
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleProver
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b.TowerExec
open ZK60.J.Blk (JOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (firstDecodeR)

/-! ## 1. The later columns' opening queries -/

section V

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **One column's salted opening queries** under role `ro` at `nw` words and depth `dp` (none otherwise). -/
def colOC (ro : Role) (nw dp : ℕ) (hr : 32 + 8 * nw ≤ L) (pos : ℕ) (c : Col) : OC (QB L) Dig Unit :=
  if hc : c.words.length = nw then
    if c.path.length = dp then
      ((encS tags L h64 ro nw hr).openOC pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩).bind (fun _ => OC.ret ())
    else OC.ret ()
  else OC.ret ()

/-- Each element's computation in order. -/
def colsOC {γ : Type} (f : γ → OC (QB L) Dig Unit) : List γ → OC (QB L) Dig Unit
  | [] => OC.ret ()
  | x :: xs => (f x).bind (fun _ => colsOC f xs)

/-- **The later tail's opening queries**: W2's, W3's, BASE's data and mask columns (at most `checks` per rung). -/
def VL (s2 s3 sB : Shp) (hL2 : 32 + 8 * s2.lanes ≤ L) (hL3 : 32 + 8 * s3.lanes ≤ L) (hLB : 32 + 8 * sB.lanes ≤ L)
    (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L) (t : LaterTail) : OC (QB L) Dig Unit :=
  (colsOC L (fun o : Opened => colOC tags L h64 s2.role s2.lanes s2.codeLog hL2 o.pos o.col)
      (t.second.cols.take s2.checks)).bind fun _ =>
  (colsOC L (fun o : Opened => colOC tags L h64 s3.role s3.lanes s3.codeLog hL3 o.pos o.col)
      (t.third.cols.take s3.checks)).bind fun _ =>
  colsOC L (fun c : BaseCol => (colOC tags L h64 sB.role sB.lanes sB.codeLog hLB c.pos c.data).bind fun _ =>
      colOC tags L h64 .baseMask (sB.withRole .baseMask).lanes sB.codeLog hLm c.pos c.mask)
    (t.base.cols.take sB.checks)

/-- **`VL`'s query count**. -/
def nVL (s2 s3 sB : Shp) : ℕ :=
  s2.checks * (s2.codeLog + 1) + s3.checks * (s3.codeLog + 1) + sB.checks * ((sB.codeLog + 1) + (sB.codeLog + 1))

theorem colOC_bounded (ro : Role) (nw dp : ℕ) (hr : 32 + 8 * nw ≤ L) (pos : ℕ) (c : Col) :
    (colOC tags L h64 ro nw dp hr pos c).Bounded (dp + 1) := by
  unfold colOC
  split_ifs with h1 h2
  · have h := ((encS tags L h64 ro nw hr).openOC_bounded pos ⟨⟨c.words, h1⟩, c.salt, c.path⟩).bind
      (k := fun _ => (OC.ret () : OC (QB L) Dig Unit)) (q := 0) (fun _ => trivial)
    rw [Nat.add_zero] at h
    exact h.mono (by show c.path.length + 1 ≤ dp + 1; omega)
  · exact trivial
  · exact trivial

theorem colsOC_bounded {γ : Type} (f : γ → OC (QB L) Dig Unit) (b : ℕ) (hf : ∀ x, (f x).Bounded b) :
    ∀ xs : List γ, (colsOC L f xs).Bounded (xs.length * b)
  | [] => trivial
  | x :: xs => by
    have h := (hf x).bind (fun _ => colsOC_bounded f b hf xs)
    refine h.mono ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem colsOC_take_bounded {γ : Type} (f : γ → OC (QB L) Dig Unit) (b n : ℕ) (hf : ∀ x, (f x).Bounded b)
    (xs : List γ) : (colsOC L f (xs.take n)).Bounded (n * b) :=
  (colsOC_bounded L f b hf (xs.take n)).mono (Nat.mul_le_mul_right _ (List.length_take_le _ _))

/-- **`VL` asks at most `nVL` queries.** -/
theorem VL_bounded (s2 s3 sB : Shp) (hL2 : 32 + 8 * s2.lanes ≤ L) (hL3 : 32 + 8 * s3.lanes ≤ L)
    (hLB : 32 + 8 * sB.lanes ≤ L) (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L) (t : LaterTail) :
    (VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm t).Bounded (nVL s2 s3 sB) := by
  unfold VL nVL
  rw [Nat.add_assoc]
  refine OC.Bounded.bind (colsOC_take_bounded L _ _ _ (fun o => colOC_bounded tags L h64 _ _ _ _ _ _) _)
    (fun _ => OC.Bounded.bind (colsOC_take_bounded L _ _ _ (fun o => colOC_bounded tags L h64 _ _ _ _ _ _) _)
      (fun _ => colsOC_take_bounded L _ _ _ (fun c => OC.Bounded.bind (colOC_bounded tags L h64 _ _ _ _ _ _)
        (fun _ => colOC_bounded tags L h64 _ _ _ _ _ _)) _))

/-- **ONE SHARED BOUND**: a prover asking at most `qA` queries, then `VL` at any tail reader, asks at most
`qA + nVL`. -/
theorem bind_VL_bounded {α : Type} (s2 s3 sB : Shp) (hL2 : 32 + 8 * s2.lanes ≤ L) (hL3 : 32 + 8 * s3.lanes ≤ L)
    (hLB : 32 + 8 * sB.lanes ≤ L) (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L) (A : OC (QB L) Dig α)
    (tl : α → LaterTail) (qA : ℕ) (hA : A.Bounded qA) :
    (A.bind (fun x => VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm (tl x))).Bounded (qA + nVL s2 s3 sB) :=
  hA.bind (fun x => VL_bounded tags L h64 s2 s3 sB hL2 hL3 hLB hLm (tl x))

/-! ### The queries -/

theorem colOC_mem (G : QB L → Dig) (ro : Role) (nw dp : ℕ) (hr : 32 + 8 * nw ≤ L) (pos : ℕ) (c : Col)
    (hc : c.words.length = nw) (hd : c.path.length = dp) :
    ∀ v ∈ (encS tags L h64 ro nw hr).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
      v ∈ OC.queries G (colOC tags L h64 ro nw dp hr pos c) := by
  intro v hv
  unfold colOC
  rw [dif_pos hc, if_pos hd, OC.queries_bind, List.mem_append]
  left
  rw [(encS tags L h64 ro nw hr).openOC_queries]
  exact hv

theorem colsOC_mem {γ : Type} (G : QB L → Dig) (f : γ → OC (QB L) Dig Unit) (v : QB L) :
    ∀ (xs : List γ) (x : γ), x ∈ xs → v ∈ OC.queries G (f x) → v ∈ OC.queries G (colsOC L f xs)
  | [], _, hx, _ => absurd hx List.not_mem_nil
  | y :: ys, x, hx, hv => by
    show v ∈ OC.queries G ((f y).bind (fun _ => colsOC L f ys))
    rw [OC.queries_bind, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inl hv
    · exact Or.inr (colsOC_mem G f v ys x hx' hv)

theorem mem_take_of_len {γ : Type} {xs : List γ} {n : ℕ} {x : γ} (hl : xs.length ≤ n) (hx : x ∈ xs) :
    x ∈ xs.take n := by
  rw [List.take_of_length_le hl]
  exact hx

variable (s2 s3 sB : Shp) (hL2 : 32 + 8 * s2.lanes ≤ L) (hL3 : 32 + 8 * s3.lanes ≤ L)
  (hLB : 32 + 8 * sB.lanes ≤ L) (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L)

/-- `VL`'s queries are in the composition's. -/
theorem mem_bind_VL {α : Type} (G : QB L → Dig) (A : OC (QB L) Dig α) (tl : α → LaterTail) (v : QB L)
    (h : v ∈ OC.queries G (VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm (tl (A.run G)))) :
    v ∈ OC.queries G (A.bind (fun x => VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm (tl x))) := by
  rw [OC.queries_bind, List.mem_append]
  exact Or.inr h

/-- **`hq2c` at `V := VL .. ∘ tl`**: every W2 column of the tail, at the shape's depth, has its opening queries asked
(when the tail has at most `s2.checks` W2 columns). -/
theorem VL_q2 {α : Type} (G : QB L → Dig) (A : OC (QB L) Dig α) (tl : α → LaterTail)
    (hn : (tl (A.run G)).second.cols.length ≤ s2.checks)
    (hdp : ∀ o ∈ (tl (A.run G)).second.cols, o.col.path.length = s2.codeLog) :
    ∀ o ∈ (tl (A.run G)).second.cols, ∀ hc : o.col.words.length = s2.lanes,
      ∀ v ∈ (encS tags L h64 s2.role s2.lanes hL2).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (A.bind (fun x => VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm (tl x))) := by
  intro o ho hc v hv
  refine mem_bind_VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm G A tl v ?_
  unfold VL
  rw [OC.queries_bind, List.mem_append]
  exact Or.inl (colsOC_mem L G _ v _ o (mem_take_of_len hn ho)
    (colOC_mem tags L h64 G _ _ _ hL2 o.pos o.col hc (hdp o ho) v hv))

/-- **`hq3c` at `V := VL .. ∘ tl`.** -/
theorem VL_q3 {α : Type} (G : QB L → Dig) (A : OC (QB L) Dig α) (tl : α → LaterTail)
    (hn : (tl (A.run G)).third.cols.length ≤ s3.checks)
    (hdp : ∀ o ∈ (tl (A.run G)).third.cols, o.col.path.length = s3.codeLog) :
    ∀ o ∈ (tl (A.run G)).third.cols, ∀ hc : o.col.words.length = s3.lanes,
      ∀ v ∈ (encS tags L h64 s3.role s3.lanes hL3).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (A.bind (fun x => VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm (tl x))) := by
  intro o ho hc v hv
  refine mem_bind_VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm G A tl v ?_
  unfold VL
  rw [OC.queries_bind, List.mem_append]
  right
  rw [OC.queries_bind, List.mem_append]
  exact Or.inl (colsOC_mem L G _ v _ o (mem_take_of_len hn ho)
    (colOC_mem tags L h64 G _ _ _ hL3 o.pos o.col hc (hdp o ho) v hv))

/-- **`hqd` at `V := VL .. ∘ tl`.** -/
theorem VL_qd {α : Type} (G : QB L → Dig) (A : OC (QB L) Dig α) (tl : α → LaterTail)
    (hn : (tl (A.run G)).base.cols.length ≤ sB.checks)
    (hdp : ∀ c ∈ (tl (A.run G)).base.cols, c.data.path.length = sB.codeLog) :
    ∀ c ∈ (tl (A.run G)).base.cols, ∀ hc : c.data.words.length = sB.lanes,
      ∀ v ∈ (encS tags L h64 sB.role sB.lanes hLB).openQs G c.pos ⟨⟨c.data.words, hc⟩, c.data.salt, c.data.path⟩,
        v ∈ OC.queries G (A.bind (fun x => VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm (tl x))) := by
  intro c hcm hc v hv
  refine mem_bind_VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm G A tl v ?_
  unfold VL
  rw [OC.queries_bind, List.mem_append]
  right
  rw [OC.queries_bind, List.mem_append]
  right
  refine colsOC_mem L G _ v _ c (mem_take_of_len hn hcm) ?_
  rw [OC.queries_bind, List.mem_append]
  exact Or.inl (colOC_mem tags L h64 G _ _ _ hLB c.pos c.data hc (hdp c hcm) v hv)

/-- **`hqm` at `V := VL .. ∘ tl`.** -/
theorem VL_qm {α : Type} (G : QB L → Dig) (A : OC (QB L) Dig α) (tl : α → LaterTail)
    (hn : (tl (A.run G)).base.cols.length ≤ sB.checks)
    (hdp : ∀ c ∈ (tl (A.run G)).base.cols, c.mask.path.length = sB.codeLog) :
    ∀ c ∈ (tl (A.run G)).base.cols, ∀ hc : c.mask.words.length = (sB.withRole .baseMask).lanes,
      ∀ v ∈ (encS tags L h64 .baseMask (sB.withRole .baseMask).lanes hLm).openQs G c.pos
          ⟨⟨c.mask.words, hc⟩, c.mask.salt, c.mask.path⟩,
        v ∈ OC.queries G (A.bind (fun x => VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm (tl x))) := by
  intro c hcm hc v hv
  refine mem_bind_VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm G A tl v ?_
  unfold VL
  rw [OC.queries_bind, List.mem_append]
  right
  rw [OC.queries_bind, List.mem_append]
  right
  refine colsOC_mem L G _ v _ c (mem_take_of_len hn hcm) ?_
  rw [OC.queries_bind, List.mem_append]
  exact Or.inr (colOC_mem tags L h64 G _ _ _ hLm c.pos c.mask hc (hdp c hcm) v hv)

end V

/-! ## 2. The block tower's root readers -/

section Raw

/-- **The first opening's W2 root**: the digest after its 8-byte magic. -/
def rawFirstW2 (first : List UInt8) : Option Dig :=
  match rdTake 8 first with
  | some (_, r) => (rdDig r).map Prod.fst
  | none => none

/-- **The tower wire's W2 root and later tail**, read without expanding the first opening (`decodeTower`'s framing). -/
def rawTower (Gl : LaterGeo) (b : List UInt8) : Option (Dig × LaterTail) :=
  match rdTake 8 b with
  | some (m, r) =>
    if m = towerMagic then
      match rdU32 r with
      | some (n, r) =>
        match rdTake n r with
        | some (first, r) =>
          match rawFirstW2 first with
          | some w2 =>
            match rdTail Gl r with
            | some (t, []) => some (w2, t)
            | _ => none
          | none => none
        | none => none
      | none => none
    else none
  | none => none

/-- **On every wire `decodeTower` accepts** (first decoder whose W2 root is `rawFirstW2`'s), `rawTower` returns the
decoded W2 root and later tail. -/
theorem rawTower_of_decode {FP : Type} (Gl : LaterGeo) (fdec : List UInt8 → Option FP) (w2Of : FP → Dig)
    (hf : ∀ first fp, fdec first = some fp → rawFirstW2 first = some (w2Of fp))
    (b : List UInt8) (fp : FP) (t : LaterTail) (h : decodeTower Gl fdec b = some (fp, t)) :
    rawTower Gl b = some (w2Of fp, t) := by
  unfold decodeTower at h
  unfold rawTower
  split at h
  · next m r h1 =>
    rw [h1]
    dsimp only
    split_ifs at h ⊢ with hm
    split at h
    · next n r2 h2 =>
      rw [h2]
      dsimp only
      split at h
      · next first r3 h3 =>
        rw [h3]
        dsimp only
        split at h
        · next fp' h4 =>
          rw [hf first fp' h4]
          dsimp only
          split at h
          · next t' h5 =>
            rw [h5]
            cases h
            rfl
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- One `Option` bind step. -/
theorem obS {α β : Type} {x : Option α} {f : α → Option β} {y : β} (h : (x >>= f) = some y) :
    ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- **S's first decoder returns `rawFirstW2`'s root.** -/
theorem firstDecodeR_w2 (lr : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.LeafRule) (H : HIn → Dig)
    (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (first : List UInt8) (fp : FirstRungP)
    (h : firstDecodeR lr H tags G aRoot hRoot first = some fp) : rawFirstW2 first = some fp.w2Root := by
  unfold firstDecodeR at h
  unfold rawFirstW2
  obtain ⟨_, _, h⟩ := obS h
  obtain ⟨⟨m, rest⟩, h1, h⟩ := obS h
  obtain ⟨_, _, h⟩ := obS h
  obtain ⟨⟨w2, rest2⟩, h3, h⟩ := obS h
  rw [h1]
  show (rdDig rest).map Prod.fst = _
  rw [h3]
  show some w2 = some fp.w2Root
  obtain ⟨⟨_, _⟩, _, h⟩ := obS h
  obtain ⟨⟨_, _⟩, _, h⟩ := obS h
  obtain ⟨⟨_, _⟩, _, h⟩ := obS h
  obtain ⟨_, _, h⟩ := obS h
  obtain ⟨⟨_, _⟩, _, h⟩ := obS h
  obtain ⟨⟨_, _⟩, _, h⟩ := obS h
  obtain ⟨_, _, h⟩ := obS h
  obtain ⟨_, _, h⟩ := obS h
  obtain ⟨_, _, h⟩ := obS h
  obtain ⟨⟨_, _⟩, _, h⟩ := obS h
  obtain ⟨⟨_, _⟩, _, h⟩ := obS h
  obtain ⟨_, _, h⟩ := obS h
  obtain ⟨_, _, h⟩ := obS h
  cases h
  rfl

end Raw

/-! ## 3. The block pins -/

section Block

variable (Gl : LaterGeo)

/-- An empty later tail (the readers' default). -/
def tail0 : LaterTail := ⟨⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩, ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩, ⟨zeroDig, Fp2.zero, [], [], []⟩⟩

/-- **Block output `o`'s tower, raw** (its compact opening's bytes `o.1.2`). -/
def rawB (o : JOut) : Option (Dig × LaterTail) := o.1.2.bind (rawTower Gl)

/-- **Block `o`'s later tail.** -/
def tlB (o : JOut) : LaterTail := ((rawB Gl o).map Prod.snd).getD tail0

/-- **Block `o`'s W2 root** (`rW`). -/
def rWB (o : JOut) : Dig := ((rawB Gl o).map Prod.fst).getD zeroDig

/-- **Block `o`'s W3 root** (`r3f`). -/
def r3fB (o : JOut) : Dig := (tlB Gl o).second.nextRoot

/-- **Block `o`'s BASE root** (`rBf`). -/
def rBfB (o : JOut) : Dig := (tlB Gl o).third.nextRoot

/-- **Block `o`'s BASE mask root** (`rMf`). -/
def rMfB (o : JOut) : Dig := (tlB Gl o).base.maskRoot

/-- **THE FOUR ROOT PINS ON A DECODED TOWER**: when `decodeTower` (with S's first decoder) accepts block `o`'s bytes,
the readers return the decoded W2 root and later roots, and `tlB` is the decoded tail. -/
theorem rB_of_decode (lr : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.LeafRule) (H : HIn → Dig)
    (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (o : JOut) (b : List UInt8) (hb : o.1.2 = some b)
    (fp : FirstRungP) (t : LaterTail) (h : decodeTower Gl (firstDecodeR lr H tags G aRoot hRoot) b = some (fp, t)) :
    tlB Gl o = t ∧ rWB Gl o = fp.w2Root ∧ r3fB Gl o = t.second.nextRoot ∧ rBfB Gl o = t.third.nextRoot
      ∧ rMfB Gl o = t.base.maskRoot := by
  have hr := rawTower_of_decode Gl _ FirstRungP.w2Root
    (fun first fp' hf => firstDecodeR_w2 lr H tags G aRoot hRoot first fp' hf) b fp t h
  have hB : rawB Gl o = some (fp.w2Root, t) := by
    unfold rawB
    rw [hb]
    exact hr
  have ht : tlB Gl o = t := by
    unfold tlB
    rw [hB]
    rfl
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · unfold rWB
    rw [hB]
    rfl
  · unfold r3fB
    rw [ht]
  · unfold rBfB
    rw [ht]
  · unfold rMfB
    rw [ht]

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **Block `o`'s side verifier** (`V`): `VL` at block `o`'s later tail. -/
def VB (s2 s3 sB : Shp) (hL2 : 32 + 8 * s2.lanes ≤ L) (hL3 : 32 + 8 * s3.lanes ≤ L)
    (hLB : 32 + 8 * sB.lanes ≤ L) (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L) (o : JOut) :
    OC (QB L) Dig Unit :=
  VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm (tlB Gl o)

/-- **THE SHARED BOUND AT A BLOCK**: block `k`'s prover `(P.bind V0).bind (ret ∘ f k)` (`b4Prv`'s form, `SBInst.b4S`),
then `VB`, asks at most `qa + qV + nVL` queries; the same `T` for every block. -/
theorem blockT_bounded {σ β : Type} (s2 s3 sB : Shp) (hL2 : 32 + 8 * s2.lanes ≤ L) (hL3 : 32 + 8 * s3.lanes ≤ L)
    (hLB : 32 + 8 * sB.lanes ≤ L) (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L)
    (P : OC (QB L) Dig σ) (V0 : σ → OC (QB L) Dig β) (f : ℕ → β → JOut) (qa qV : ℕ) (hP : P.Bounded qa)
    (hV0 : ∀ x, (V0 x).Bounded qV) (k : ℕ) :
    (((P.bind V0).bind (fun x => OC.ret (f k x))).bind (VB Gl tags L h64 s2 s3 sB hL2 hL3 hLB hLm)).Bounded
      (qa + qV + nVL s2 s3 sB) := by
  have h1 : ((P.bind V0).bind (fun x => OC.ret (f k x))).Bounded (qa + qV + 0) :=
    (hP.bind hV0).bind (fun _ => trivial)
  rw [Nat.add_zero] at h1
  exact bind_VL_bounded tags L h64 s2 s3 sB hL2 hL3 hLB hLm _ (tlB Gl) _ h1

/-- **`T ≤ qa + 2^63`** whenever the replay asks at most `2^62` queries and `nVL ≤ 2^62`. -/
theorem blockT_le (qa qV n : ℕ) (hqV : qV ≤ 2 ^ 62) (hn : n ≤ 2 ^ 62) : qa + qV + n ≤ qa + 2 ^ 63 := by
  have : (2 : ℕ) ^ 63 = 2 ^ 62 + 2 ^ 62 := by norm_num
  omega

/-- **The block later shapes' count** (`laterV2`): at most `2^20`. -/
theorem nVL_V2_le : nVL ZK60.J.Blk.laterV2.w2 ZK60.J.Blk.laterV2.w3 ZK60.J.Blk.laterV2.w4 ≤ 2 ^ 20 := by
  decide

end Block

/-! ## 4. Non-vacuity -/

/-- The fixture first opening: 8 magic bytes, then a 32-byte root of sevens. -/
def fxFirst : List UInt8 := List.replicate 8 1 ++ List.replicate 32 7

/-- **The reader of a first opening returns its root; a first opening shorter than its magic gives none; the shared
bound of the zero-query prover at the fixture shapes is `nVL`.** -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 8
  honestAccepts n :=
    (rawFirstW2 fxFirst).isSome = true ∧ rawFirstW2 (fxFirst.take (n - 1)) = none
      ∧ nVL ⟨.w2, 1, 1, 0, 2, 3⟩ ⟨.w3, 1, 1, 0, 1, 1⟩ ⟨.w4, 1, 1, 0, 1, 1⟩ = 14

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(8 : ℕ), rfl, by decide, by decide, by decide⟩


end ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl
