/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 3 (a), session 10:
**J's concrete segment list `segsJ`** (`HeadSeg.lean`'s form) and **`SegOK`** for it.

J's first-rung verifier emits its transcript heads, on the nest chain from the block's start, in three segments (the
record's S1-S10 grouped by what they read):

* **segment 1** (reads nothing; S1-S6): the block transcript's run through `M` (`vSJ pr o.jo`), the bind's four
  absorbs (both roots, both value lists) and its `wT` draws as ONE run; the anchor hand-off (`rekey` from the block
  transcript's state, `prev = o.prevA`) and the draw counter `cnt`; the context hand-off (`o.prevC`) and W3's and W4's
  shapes; the first rung's hand-off (`o.prevF`), its four geometry absorbs and `firstStartT`'s fold shape and three
  roots;
* **segment 2** (reads the chain through segment 1; S7-S8): the batched target `tgtRd …` read off the bind's draw run
  (`ChainRead.lean`), the mask sum, `ε`, the fold rounds (`advance`: the message, one squeeze), the W2 root, the
  positions' `m2` squeezes;
* **segment 3** (reads the chain through segment 2; S9-S10): `blockT3`'s absorbs (the scalar target `ptarget` and
  the point from `foldRd` of the chain's fold digests at `ε` from the chain; the positions from `idxRd` of the
  positions' digests; per position the index and `srcCol`'s pair, WITHOUT the Merkle checks, which only gate
  acceptance), the BAT label absorb and the BAT's `wB` squeezes.

The off-chain values the program cannot read off the chain are carried in the prover's output `o : JHd` (the record's
WRAPPER prover): the header `jo`, the bind's roots and values, the three hand-offs' `prev` digests, the source claims
`src` and the decoded rung.

* `JSegP` (the profile's fixed parameters), `JHd` (the output), `rkH` (a hand-off head), the step lists `bindAb`,
  `ctxAb`, `geoAb`, `startAb`, `s2`, `t3Stps`, `batStps`;
* the indices `i0J` (the bind's first draw), `n1J`, `n2J` (the item counts of segments 1 and 2), `iEps`;
* the readers `tgtJ`, `ptJ` (point and `ptarget`), `posJ`, `gensJ`;
* `seg1`, `seg2`, `seg3`, **`segsJ`**;
* `len_nHeads`, `len_rkH`, `len_seg1`, `len_seg2` (item counts, every head fitting and the widths agreeing);
* **`segOK_J`**: `SegOK` for `segsJ o` at every oracle, from the step parses and fits of segments 1 and 2;
* **`adaptHeads_J`**: the adaptive heads of `nxtJ := nxtOf S (segProg ∘ segsJ)` ARE `segHeads … (segsJ o)` (at most
  `n` heads), by `adaptHeads_seg`.

No probability bound. Witness `nonVacuity`: a concrete `JSegP`/`JHd` (empty header list is not used; see the spec)
for which the item-count premises hold and segment 2's heads are counted.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.ChainRead
import ZK60Formal.Lib.SegmentRun.JTowerSound.NestPre
import ZK60Formal.Lib.SegmentRun.JTowerSound.Widths

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB FirstGeo LaterGeo FirstRungP BlockSrc TermJ claimBatch srcCol eqW
  firstOpeningProfile)

section SegJ

/-- **J's first-rung window's fixed parameters**: the block key, `K_open`, the bind's draw count `wT` and the block
counter after it `cnt`, the first rung's and the later rungs' geometries, the bind's and the rung's zero policies, the
positions' squeezes `m2` and the BAT's `wB`. -/
structure JSegP where
  key : Option Dig
  kOpen : Dig
  wT : ℕ
  cnt : ℕ
  G : FirstGeo
  Gg : LaterGeo
  zB : Bool
  z : Bool
  m2 : ℕ
  wB : ℕ

/-- **The prover output J's head program reads** (the wrapper prover's): the header, the bind's roots and values, the
`prev` digests of the anchor, the context and the first rung (each a new transcript's state before its parent absorb,
queried off the chain), the source claims, the decoded rung. -/
structure JHd where
  jo : ZK60.J.Blk.JOut
  aRoot : Dig
  hRoot : Dig
  va : List Fp2
  vh : List Fp2
  prevA : Dig
  prevC : Dig
  prevF : Dig
  src : BlockSrc
  rung : FirstRungP

/-- The bytes `absorbFp2` absorbs. -/
def fpB (xs : List Fp2) : List UInt8 := xs.flatMap Fp2.toBytes

variable (R : List UInt8 → Bool) (L : ℕ)

open Classical in
/-- **A hand-off head** (`rekey k prev l`), when it fits. -/
noncomputable def rkH (k : Option Dig) (prev : Dig) (l : List UInt8) : List (NItB R L) :=
  if h : NIt.Fits R L (.rekey k prev l) then [⟨.rekey k prev l, h⟩] else []

/-- The bind's four absorbs (`bindBlock`). -/
def bindAb (o : JHd) : List Link.Stp :=
  [.ab (ascii "b6b-source-bat-a-root") o.aRoot.toList, .ab (ascii "b6b-source-bat-h-root") o.hRoot.toList,
    .ab (ascii "b6b-source-bat-a-values") (fpB o.va), .ab (ascii "b6b-source-bat-h-values") (fpB o.vh)]

/-- The context's two absorbs after its hand-off (`context`). -/
def ctxAb (Gg : LaterGeo) : List Link.Stp :=
  [.ab (ascii "b6b-tower-w3-geometry") Gg.w3.bytes, .ab (ascii "b6b-tower-w4-geometry") Gg.w4.bytes]

/-- The first rung's four geometry absorbs after its hand-off (`firstT0`). -/
def geoAb (G : FirstGeo) : List Link.Stp :=
  [.ab (ascii "b6b-a-geometry") G.a.bytes, .ab (ascii "b6b-h-geometry") G.h.bytes,
    .ab (ascii "b6b-u-coefficients-in-h") (le64 (UInt64.ofNat G.uWords)), .ab (ascii "b6b-w2-geometry") G.w2.bytes]

/-- `firstStartT`'s fold shape and three roots. -/
def startAb (G : FirstGeo) (o : JHd) : List Link.Stp :=
  [.ab (ascii "b6b-source-fold-shape") (le64 (UInt64.ofNat G.a.rows) ++ le64 (UInt64.ofNat G.h.rows)
      ++ le64 (UInt64.ofNat G.a.width) ++ le64 (UInt64.ofNat G.a.pads) ++ le64 (UInt64.ofNat G.a.checks)),
    .ab (ascii "b6b-source-fold-a") o.aRoot.toList, .ab (ascii "b6b-source-fold-h") o.hRoot.toList,
    .ab (ascii "b6b-source-fold-mask") o.hRoot.toList]

/-- The fold rounds' steps (`advance`: the message, one squeeze). -/
def foldAb (o : JHd) : List (List UInt8 × List UInt8) :=
  o.rung.fold.rounds.map (fun m => (ascii "b6b-source-fold-round", fpB [m.1, m.2]))

/-- **Segment 2's steps** at the target `x`: the target, the mask sum, `ε`, the fold rounds, the W2 root, the
positions. -/
def s2 (P : JSegP) (o : JHd) (x : Fp2) : List Link.Stp :=
  .ab (ascii "b6b-source-fold-target") (fpB [x]) :: .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])
    :: .sq 1 :: (foldStps (foldAb o) ++ [.ab (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList, .sq P.m2])

/-- `blockT3`'s absorbs. -/
def t3Stps (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : List Link.Stp :=
  .ab (ascii "b6b-w2-scalar-target") (fpB [ptarget]) :: gens.flatMap (fun g =>
    [.ab (ascii "b6b-w2-old-index") (le64 (UInt64.ofNat g.1)), .ab (ascii "b6b-w2-old-targets") (fpB [g.2.1, g.2.2])])

/-- The BAT label absorb and the BAT's draws (`draws`). -/
def batStps (wB : ℕ) : List Link.Stp :=
  [.ab (ascii "b6b-w2-bat-weights") (ascii "scalar,ordered-source-and-u"), .sq wB]

variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- **The chain index of the bind's first draw**: after the run through `M` and the bind's four absorbs. -/
def i0J (o : JHd) : ℕ := (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)).length + 4

/-- **Segment 1's item count**: the run through `M`, the bind (four absorbs, `wT` draws), the anchor (two items),
the context (three), the first rung's hand-off and geometry (five), `firstStartT`'s four absorbs. -/
def n1J (P : JSegP) (o : JHd) : ℕ := i0J pr o + P.wT + 2 + 3 + 5 + 4

/-- **Segment 2's item count**: two absorbs, `ε`, two per fold round, the W2 root, the positions. -/
def n2J (P : JSegP) (o : JHd) : ℕ := 3 + 2 * o.rung.fold.rounds.length + 1 + P.m2

/-- The chain index of `ε`'s squeeze. -/
def iEps (P : JSegP) (o : JHd) : ℕ := n1J pr P o + 2

/-- **The batched target read off the chain** (`tgtRd` at the bind's draw run). -/
def tgtJ (P : JSegP) (o : JHd) (τ : List (NItB R L × Dig)) : Fp2 :=
  tgtRd P.G.k P.G.a.width P.zB P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] (i0J pr o) P.wT τ

/-- The digests of the fold rounds' squeezes (every second entry after `ε`). -/
def foldDs (P : JSegP) (o : JHd) (τ : List (NItB R L × Dig)) : List Dig :=
  (List.range o.rung.fold.rounds.length).filterMap (fun j => (τ[iEps pr P o + 2 + 2 * j]?).map Prod.snd)

/-- `ε` read off the chain. -/
def epsJ (P : JSegP) (o : JHd) (τ : List (NItB R L × Dig)) : Fp2 :=
  ((τ[iEps pr P o]?).map (fun e => challengeFp2Of e.2)).getD Fp2.zero

/-- **The point and `ptarget` read off the chain** (`foldRd` from `maskSum + ε·tgt`; `([], 0)` on refusal). -/
def ptJ (P : JSegP) (o : JHd) (τ : List (NItB R L × Dig)) : List Fp2 × Fp2 :=
  (foldRd o.rung.fold.rounds (foldDs R L pr P o τ) []
    (o.rung.fold.maskSum.add ((epsJ R L pr P o τ).mul (tgtJ R L pr P o τ)))).getD ([], Fp2.zero)

/-- **The positions read off the chain** (`idxRd` of the positions' `m2` digests). -/
def posJ (P : JSegP) (o : JHd) (τ : List (NItB R L × Dig)) : List ℕ :=
  idxRd P.G.a.domain P.G.a.checks (digsAt τ (iEps pr P o + 2 + 2 * o.rung.fold.rounds.length) P.m2) P.G.a.checks []

/-- **The pairs `blockT3` absorbs**, read off the chain: per position and old column, `srcCol` of A's then H's words
at the point (no Merkle check; `[]` on refusal). -/
def gensJ (P : JSegP) (o : JHd) (τ : List (NItB R L × Dig)) : List (ℕ × Fp2 × Fp2) :=
  ((List.zip (posJ R L pr P o τ) o.rung.cols).mapM (fun x =>
    (srcCol ((List.range (P.G.a.rows + P.G.h.rows)).map (eqW (ptJ R L pr P o τ).1)) (P.G.a.rows + P.G.h.rows)
      (x.2.a.words ++ x.2.h.words)).map (fun fu => (x.1, fu.1, fu.2)))).getD []

/-- **Segment 1** (reads nothing). -/
noncomputable def seg1 (P : JSegP) (o : JHd) : List (NItB R L) :=
  nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))
    ++ (rkH R L (some P.kOpen) o.prevA (ascii "b6b-outer-state")
      ++ nHeads R L (some P.kOpen) 0 [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))])
    ++ (rkH R L (some P.kOpen) o.prevC (ascii "b6b-tower-parent") ++ nHeads R L (some P.kOpen) 0 (ctxAb P.Gg))
    ++ (rkH R L (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")
      ++ nHeads R L (some P.kOpen) 0 (geoAb P.G ++ startAb P.G o))

/-- **Segment 2** at the target `x`. -/
noncomputable def seg2 (P : JSegP) (o : JHd) (x : Fp2) : List (NItB R L) :=
  nHeads R L (some P.kOpen) 0 (s2 P o x)

/-- **Segment 3** (reads the chain through segment 2). -/
noncomputable def seg3 (P : JSegP) (o : JHd) (τ : List (NItB R L × Dig)) : List (NItB R L) :=
  nHeads R L (some P.kOpen) (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
    (t3Stps (ptJ R L pr P o τ).2 (gensJ R L pr P o τ) ++ batStps P.wB)

/-- **J's segment list.** -/
noncomputable def segsJ (P : JSegP) (o : JHd) : List (HSeg (NItB R L) Dig) :=
  [(0, fun _ => seg1 R L pr P o), (n1J pr P o, fun τ => seg2 R L P o (tgtJ R L pr P o τ)),
    (n1J pr P o + n2J P o, fun τ => seg3 R L pr P o τ)]

/-! ### Item counts -/

variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

/-- The `std` items of a fitting list are as many as the list. -/
theorem liftN_length (k : Option Dig) (its : List TItem) (h : ∀ it ∈ its, NIt.Fits R L (.std k it)) :
    (liftN R L k its).length = its.length := by
  have := congrArg List.length (liftN_val R L k its h)
  rwa [List.length_map, List.length_map] at this

/-- **A run's expanded heads are as many items as its operations.** -/
theorem len_nHeads (k : Option Dig) (c : UInt64) (ss : List Link.Stp)
    (hok : Link.StpOK (fun c' => W (c' + off k)) c ss)
    (hfit : ∀ it ∈ opItems c (Link.stpsOps ss), NIt.Fits R L (.std k it)) :
    ((nHeads R L k c ss).flatMap (stepsK R L off W hW hW64).items).length = (Link.stpsOps ss).length := by
  rw [nHeads_items R L off W hW hW64 k c ss hok hfit, liftN_length R L k _ hfit, opItems_length]

/-- A fitting hand-off is one item. -/
theorem len_rkH (k : Option Dig) (prev : Dig) (l : List UInt8) (h : NIt.Fits R L (.rekey k prev l)) :
    ((rkH R L k prev l).flatMap (stepsK R L off W hW hW64).items).length = 1 := by
  unfold rkH
  rw [dif_pos h, List.flatMap_singleton, stepsK_items_rk R L off W hW hW64 k prev l h]
  rfl

/-- A list of absorbs parses under any widths. -/
theorem stpOK_abOnly (W' : UInt64 → ℕ) (c : UInt64) (a : List Link.Stp) (ha : AbOnly a) : Link.StpOK W' c a := by
  have := stpOK_ab W' c a [] ha trivial
  rwa [List.append_nil] at this

/-- The operations of a list of absorbs are as many as its steps. -/
theorem len_ops_ab : ∀ (a : List Link.Stp), AbOnly a → (Link.stpsOps a).length = a.length
  | [], _ => rfl
  | s :: a, ha => by
    obtain ⟨l, x, rfl⟩ := ha s List.mem_cons_self
    rw [Link.stpsOps_cons, List.length_append, len_ops_ab a (fun t ht => ha t (List.mem_cons_of_mem _ ht))]
    simp [Link.Stp.ops, Nat.add_comm]

/-- An absorb-only run's expanded heads are as many items as its steps. -/
theorem len_nHeads_ab (k : Option Dig) (c : UInt64) (a : List Link.Stp) (ha : AbOnly a)
    (hfit : ∀ it ∈ opItems c (Link.stpsOps a), NIt.Fits R L (.std k it)) :
    ((nHeads R L k c a).flatMap (stepsK R L off W hW hW64).items).length = a.length := by
  rw [len_nHeads R L off W hW hW64 k c a (stpOK_abOnly _ c a ha) hfit, len_ops_ab a ha]

theorem abOnly_bind (o : JHd) : AbOnly (bindAb o) := by
  intro s hs
  simp only [bindAb, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem abOnly_ctx (Gg : LaterGeo) : AbOnly (ctxAb Gg) := by
  intro s hs
  simp only [ctxAb, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem abOnly_geoStart (G : FirstGeo) (o : JHd) : AbOnly (geoAb G ++ startAb G o) := by
  intro s hs
  simp only [geoAb, startAb, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- The operations of the run through `M` and the bind: `i0J` and the draws. -/
theorem len_ops_bind (P : JSegP) (o : JHd) :
    (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))).length = i0J pr o + P.wT := by
  rw [Link.stpsOps_append, Link.stpsOps_append, List.length_append, List.length_append,
    len_ops_ab _ (abOnly_bind o)]
  simp [i0J, bindAb, Link.stpsOps, Link.Stp.ops, Nat.add_assoc]

/-- **Segment 1's item count is `n1J`**, every head fitting and the block run's widths agreeing. -/
theorem len_seg1 (P : JSegP) (o : JHd)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hrA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hrC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hrF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)), NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it)) :
    ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items).length = n1J pr P o := by
  unfold seg1
  simp only [List.flatMap_append, List.length_append]
  rw [len_nHeads R L off W hW hW64 _ 0 _ h1ok h1fit, len_ops_bind,
    len_rkH R L off W hW hW64 _ _ _ hrA, len_rkH R L off W hW hW64 _ _ _ hrC, len_rkH R L off W hW hW64 _ _ _ hrF,
    len_nHeads_ab R L off W hW hW64 _ 0 _ (fun s hs => ⟨_, _, List.mem_singleton.mp hs⟩) hcnt,
    len_nHeads_ab R L off W hW hW64 _ 0 _ (abOnly_ctx P.Gg) hctx,
    len_nHeads_ab R L off W hW hW64 _ 0 _ (abOnly_geoStart P.G o) hgeo]
  simp [n1J, ctxAb, geoAb, startAb]

/-- The operations of the fold rounds' steps: two per round. -/
theorem len_ops_folds : ∀ fs : List (List UInt8 × List UInt8), (Link.stpsOps (foldStps fs)).length = 2 * fs.length
  | [] => rfl
  | f :: fs => by
    have ih := len_ops_folds fs
    simp only [foldStps, List.flatMap_cons] at ih ⊢
    rw [Link.stpsOps_append, List.length_append, ih]
    simp [Link.stpsOps, Link.Stp.ops]
    omega

/-- **Segment 2's item count is `n2J`** (at every target `x`), every head fitting and the widths agreeing. -/
theorem len_seg2 (P : JSegP) (o : JHd) (x : Fp2)
    (h2ok : Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o x))
    (h2fit : ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it)) :
    ((seg2 R L P o x).flatMap (stepsK R L off W hW hW64).items).length = n2J P o := by
  unfold seg2
  rw [len_nHeads R L off W hW hW64 _ 0 _ h2ok h2fit]
  unfold s2
  rw [Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_append]
  simp only [List.length_append, len_ops_folds, foldAb, List.length_map]
  simp [n2J, Link.stpsOps, Link.Stp.ops]
  omega

/-! ### `SegOK` -/

variable (key0 : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **`SegOK` for J's segment list**: segment 2 reads within segment 1's items, segment 3 within segments 1 and 2's,
at every oracle, given the item counts' premises (the block run's and segment 2's widths at every target, and every
head fitting). -/
theorem segOK_J (G : QB L → Dig) (P : JSegP) (o : JHd)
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
    (h2fit : ∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it)) :
    SegOK (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [] := by
  have h1 := len_seg1 R L pr off W hW hW64 P o h1ok h1fit hrA hrC hrF hcnt hctx hgeo
  refine ⟨Nat.zero_le _, ?_, ?_, trivial⟩
  · rw [List.nil_append, h1]
  · rw [List.nil_append, List.flatMap_append, List.length_append, h1,
      len_seg2 R L off W hW hW64 P o _ (h2ok _) (h2fit _)]

/-- **The adaptive heads of J's head program are its segment heads** (`adaptHeads_seg` at `segsJ`). -/
theorem adaptHeads_J (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
    (hl : (segHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []) :
    adaptHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n []
      = segHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [] :=
  adaptHeads_seg _ _ G (segsJ R L pr P) o n hl hok

end SegJ

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.SegJ

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (NIt Shp)

/-- The fixture's shape (every count `1`). -/
def nvShp : Shp := ⟨.a, 1, 1, 1, 1, 1⟩

/-- The fixture's parameters: no block key, `K_open` the zero digest, one draw, one position squeeze, one BAT draw. -/
def nvP : JSegP := ⟨none, zeroDig, 1, 0, ⟨nvShp, nvShp, nvShp⟩, ⟨nvShp, nvShp, nvShp⟩, true, true, 1, 1⟩

/-- The fixture's output: empty header and core, zero digests, no claims, a rung with no fold rounds and no columns. -/
def nvO : JHd :=
  ⟨(([], none), ⟨zeroDig, zeroDig, zeroDig, [], ⟨[], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩⟩), zeroDig, zeroDig, [], [],
    zeroDig, zeroDig, zeroDig, ⟨[], [], false⟩, ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩⟩

/-- The fixture's widths: every run one squeeze. -/
def nvW1 : UInt64 → ℕ := fun _ => 1

/-- The component's non-vacuity (gate convention): at the fixture (`L = 256`, no rekey labels, offsets `0`, widths
`1`, no fold rounds, `m2 = 1`) the premises of `len_seg2` (segment 2's widths and fits at the target `0`) HOLD, and
segment 2 has `n2J = 5` items (target, mask sum, `ε`, W2 root, one position squeeze); with `m2 = 2` its parse under the
same widths FAILS (the positions' run is two squeezes, the width one). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Link.StpOK (fun c => nvW1 (c + (fun _ => (0 : UInt64)) (some nvP.kOpen))) 0 (s2 nvP nvO Fp2.zero)
    ∧ ∀ it ∈ opItems 0 (Link.stpsOps (s2 nvP nvO Fp2.zero)), NIt.Fits (fun _ => false) 256 (.std (some nvP.kOpen) it)
  honestAccepts _ := ((seg2 (fun _ => false) 256 nvP nvO Fp2.zero).flatMap
      (stepsK (fun _ => false) 256 (fun _ => 0) nvW1 (fun _ => Nat.one_pos) (fun _ => by norm_num [nvW1])).items).length
      = 5
    ∧ n2J nvP nvO = 5
    ∧ ¬ Link.StpOK nvW1 0 (s2 { nvP with m2 := 2 } nvO Fp2.zero)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hok : Link.StpOK (fun c => nvW1 (c + (fun _ => (0 : UInt64)) (some nvP.kOpen))) 0 (s2 nvP nvO Fp2.zero) := by
    simp [s2, nvP, nvO, nvW1, foldAb, foldStps, Link.StpOK]
  have hfit : ∀ it ∈ opItems 0 (Link.stpsOps (s2 nvP nvO Fp2.zero)),
      NIt.Fits (fun _ => false) 256 (.std (some nvP.kOpen) it) := by
    intro it hit
    simp only [s2, nvO, nvP, foldAb, foldStps, List.map_nil, List.flatMap_nil, List.nil_append, Link.stpsOps,
      List.flatMap_cons, Link.Stp.ops, List.replicate, List.cons_append, List.append_nil, ZK60.Exec.opItems,
      List.mem_cons, List.mem_nil_iff, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, fun h => absurd h.1 (by decide)⟩
    · exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, fun h => absurd h.1 (by decide)⟩
    · exact ⟨trivial, by decide +kernel, fun h => h⟩
    · exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, fun h => absurd h.1 (by decide)⟩
    · exact ⟨trivial, by decide +kernel, fun h => h⟩
  refine ⟨(), ⟨hok, hfit⟩, ?_, rfl, ?_⟩
  · exact len_seg2 (fun _ => false) 256 (fun _ => 0) nvW1 (fun _ => Nat.one_pos) (fun _ => by norm_num [nvW1]) nvP nvO
      Fp2.zero hok hfit
  · simp [s2, nvO, nvW1, foldAb, foldStps, Link.StpOK]

end ZK60.Lib.SegmentRun.JTowerSound.SegJ
