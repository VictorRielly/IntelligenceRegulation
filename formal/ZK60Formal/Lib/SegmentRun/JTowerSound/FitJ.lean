/-
D102 step 7, lane J7 tower soundness, record item 6, chain part (a) (session 16): **the fit and width premises of
J's three segments at the installed rekey predicate and widths.**

`segOK_J`, `adaptHeads_J`, `stmt_adapt` and `win_exec` take as premises that every head of J's three segments fits the
nest encoding (`NIt.Fits R L`) and that the segments' squeeze runs agree with the widths. Here they are proved at the
code's rekey predicate `rekeyR` (the five hand-off labels, `B6bFirstChain.rekeyLabels`), at `L` with `2^20 ≤ L < 2^64`,
and at J's width function `wJ` with the counter offsets `offJ`:

* generic: `fits_opItems` (operations within `L` bytes whose absorbs are not hand-off-shaped give fitting items),
  `fits_stps` (the same for steps whose absorb labels are not rekey labels), `stpOK_left`/`stpOK_right` (the width
  agreement of a concatenation splits);
* labels: `rekey_len` (every rekey label has 15 to 29 bytes), `blkLbl_rk` (the block verifier's fourteen labels are not
  rekey labels), `jStrs_ok` (the 23 labels of J's first-rung window are not rekey labels and have at most 64 bytes),
  `vSJ_lbl` (an absorb of J's run through `M` is a header absorb or carries one of the fourteen labels);
* `vSJ_fit_acc`: on J's acceptance with a core of the profile's shape, every operation of the run through `M` fits `L`
  (the part of `JBlockM.run_accJ`'s proof that reads only the acceptance; restated, not imported);
* **`h1fit_J`, `rk_fits`, `hcnt_J`, `hctx_J`, `hgeo_J`, `h2fit_J`, `h3fit_J`**: every fit premise of `win_exec` and
  `segOK_J`;
* **`h2ok_J`, `h3ok_J`**: segment 2's and segment 3's width agreement under `wJ` at `offJ` (`rungStps` is segment 2's
  steps followed by segment 3's, `rung_s2_s3`); segment 1's is `Widths.stpOK_vSJ_bind_off`;
* **`segOK_JI`**: `SegOK` of J's segment list at the installed predicate and widths;
* **`nJ`, `hl_J`**: the heads J's segments emit number at most `nJ pr kr wB = aM + 2·kr + wB + 31` at every oracle, on
  an output of the profile's shape (the head-count premise `hl` of `adaptHeads_J`/`stmt_adapt` at `n := nJ ..`).

Named premises (each strictly weaker than the fit premises it replaces): `hhdr` (the header's absorbs are not
hand-off-shaped: Neon's ruling 02:53:00Z, the same premise in the trace form), `hv15` (`|va| + |vh| ≤ 2^15`: the bind's
value count), `hkr` (the decoded rung has `kr` fold rounds), `hwB` (`wB = 1 + 2·|cols|`, as `win_exec`), `hsq`/`hsh` (as
`stpOK_vSJ_bind_off`; `hsh` also follows from a core of the shape, `Link.slots_shape`), `hk` (the block key is not
`K_open`).

No probability bound. Witness `nonVacuity`: the window labels are not rekey labels and the hand-off labels are, at
the concrete strings; `stpOK_left` on a concrete two-step list.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.InclJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.WinExec
import ZK60Formal.B6bFirstJoin
import ZK60Formal.JBlockM

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyR rekeyLabels rekeyShaped rekeyStrs rekeyR_ascii rekeyStrs_rekey
  FirstGeo LaterGeo Shp)

/-! ## 1. Generic fits -/

section Generic

theorem absorb_mem_opItems : ∀ (c : UInt64) (ops : List Op) (l x : List UInt8),
    TItem.absorb l x ∈ opItems c ops → Op.absorb l x ∈ ops
  | _, [], _, _, h => by simp [ZK60.Exec.opItems] at h
  | c, .absorb l' x' :: ops, l, x, h => by
    simp only [ZK60.Exec.opItems, List.mem_cons] at h
    rcases h with h | h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (absorb_mem_opItems c ops l x h)
  | c, .squeeze :: ops, l, x, h => by
    simp only [ZK60.Exec.opItems, List.mem_cons] at h
    rcases h with h | h
    · cases h
    · exact List.mem_cons_of_mem _ (absorb_mem_opItems (c + 1) ops l x h)

/-- **Operations within `L < 2^64` bytes whose absorbs are not hand-off-shaped give fitting items.** -/
theorem fits_opItems (R : List UInt8 → Bool) (L : ℕ) (hL : L < 2 ^ 64) (k : Option Dig) (c : UInt64) (ops : List Op)
    (hlen : ∀ op ∈ ops, op.len ≤ L) (hrk : ∀ l x, Op.absorb l x ∈ ops → ¬ (R l = true ∧ x.length = 32)) :
    ∀ it ∈ opItems c ops, NIt.Fits R L (.std k it) := by
  intro it hit
  have h := opItems_fit L hL c ops hlen it hit
  cases it with
  | absorb l x => exact ⟨h.1, h.2, hrk l x (absorb_mem_opItems c ops l x hit)⟩
  | squeeze c' => exact ⟨h.1, h.2, fun h' => h'⟩

theorem absorb_mem_stpsOps (ss : List Link.Stp) (l x : List UInt8) (h : Op.absorb l x ∈ Link.stpsOps ss) :
    Link.Stp.ab l x ∈ ss := by
  unfold Link.stpsOps at h
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp h
  cases s with
  | ab l' x' =>
    simp only [Link.Stp.ops, List.mem_singleton, Op.absorb.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact hs
  | sq n => simp [Link.Stp.ops] at hm

theorem len_mem_stpsOps (L : ℕ) (hL : 47 ≤ L) (ss : List Link.Stp)
    (h : ∀ l x, Link.Stp.ab l x ∈ ss → 48 + l.length + x.length ≤ L) : ∀ op ∈ Link.stpsOps ss, op.len ≤ L := by
  intro op hop
  cases op with
  | absorb l x => exact h l x (absorb_mem_stpsOps ss l x hop)
  | squeeze => exact hL

/-- **Steps whose absorbs fit `L` and carry no rekey label give fitting items** (from any counter). -/
theorem fits_stps (R : List UInt8 → Bool) (L : ℕ) (hL47 : 47 ≤ L) (hL : L < 2 ^ 64) (k : Option Dig) (c : UInt64)
    (ss : List Link.Stp) (h : ∀ l x, Link.Stp.ab l x ∈ ss → 48 + l.length + x.length ≤ L ∧ R l = false) :
    ∀ it ∈ opItems c (Link.stpsOps ss), NIt.Fits R L (.std k it) :=
  fits_opItems R L hL k c _ (len_mem_stpsOps L hL47 ss (fun l x hm => (h l x hm).1)) (fun l x hm hr => by
    have e := (h l x (absorb_mem_stpsOps ss l x hm)).2
    rw [e] at hr
    exact Bool.false_ne_true hr.1)

/-- The width agreement of a concatenation gives its left part's. -/
theorem stpOK_left (W : UInt64 → ℕ) : ∀ (c : UInt64) (a b : List Link.Stp), Link.StpOK W c (a ++ b) →
    Link.StpOK W c a
  | _, [], _, _ => trivial
  | c, .ab _ _ :: a, b, h => stpOK_left W c a b h
  | _, .sq _ :: a, b, h => ⟨h.1, h.2.1, stpOK_left W _ a b h.2.2⟩

/-- The width agreement of a concatenation gives its right part's, after the left part's squeezes. -/
theorem stpOK_right (W : UInt64 → ℕ) : ∀ (c : UInt64) (a b : List Link.Stp), Link.StpOK W c (a ++ b) →
    Link.StpOK W (c + UInt64.ofNat (Link.stpsSq a)) b
  | c, [], b, h => by
    rw [show Link.stpsSq [] = 0 from rfl, Link.u64_add_ofNat_zero]
    exact h
  | c, .ab l x :: a, b, h => by
    rw [Link.stpsSq_cons, show (Link.Stp.ab l x).nsq = 0 from rfl, Nat.zero_add]
    exact stpOK_right W c a b h
  | c, .sq n :: a, b, h => by
    have := stpOK_right W _ a b h.2.2
    rw [Link.stpsSq_cons, show (Link.Stp.sq n).nsq = n from rfl, ← Link.u64_ofNat_add, ← UInt64.add_assoc]
    exact this

end Generic

/-! ## 2. Labels -/

section Labels

theorem rekeyR_mem {l : List UInt8} (h : rekeyR l = true) : l ∈ rekeyLabels := by
  have e : List.elem l rekeyLabels = true := h
  exact List.elem_iff.mp e

/-- **Every rekey label has 15 to 29 bytes.** -/
theorem rekey_len : ∀ l ∈ rekeyLabels, 15 ≤ l.length ∧ l.length ≤ 29 := by decide +kernel

/-- **Every rekey label has at most 64 bytes.** -/
theorem rkStrs_len : ∀ t ∈ rekeyStrs, (ascii t).length ≤ 64 := by decide +kernel

/-- The block verifier's labels through `M`. -/
def blkLbl : List (List UInt8) :=
  [labA, labH, labM, labRows, labLogCols, labDataRows, labCodeLog, labPads, labPbSlot, labPbScalar, labPbTerm, scLabel,
    labMaskQ, labMaskProx]

/-- **No block verifier label through `M` is a rekey label.** -/
theorem blkLbl_rk : ∀ l ∈ blkLbl, rekeyR l = false := by decide +kernel

/-- The labels of J's first-rung window after `M`, as strings. -/
def jStrs : List String :=
  ["b6b-source-bat-a-root", "b6b-source-bat-h-root", "b6b-source-bat-a-values", "b6b-source-bat-h-values",
    "b6b-outer-counter", "b6b-tower-w3-geometry", "b6b-tower-w4-geometry", "b6b-a-geometry", "b6b-h-geometry",
    "b6b-u-coefficients-in-h", "b6b-w2-geometry", "b6b-source-fold-shape", "b6b-source-fold-a", "b6b-source-fold-h",
    "b6b-source-fold-mask", "b6b-source-fold-target", "b6b-source-fold-mask-sum", "b6b-source-fold-round",
    "b6b-bind-w2-before-old-positions", "b6b-w2-scalar-target", "b6b-w2-old-index", "b6b-w2-old-targets",
    "b6b-w2-bat-weights"]

/-- **The window's labels are not rekey labels and have at most 64 bytes.** -/
theorem jStrs_ok : ∀ t ∈ jStrs, rekeyR (ascii t) = false ∧ (ascii t).length ≤ 64 := by decide +kernel

/-- The BAT label's data has at most 64 bytes. -/
theorem batData_len : (ascii "scalar,ordered-source-and-u").length ≤ 64 := by decide +kernel

/-- A window absorb with at most `L - 112` data bytes fits and is not a hand-off. -/
theorem jLbl (L : ℕ) (t : String) (ht : t ∈ jStrs) (x : List UInt8) (hx : 112 + x.length ≤ L) :
    48 + (ascii t).length + x.length ≤ L ∧ rekeyR (ascii t) = false := by
  have h := jStrs_ok t ht
  exact ⟨by omega, h.1⟩

theorem fullOps_lbl (P : BlockParams) (l x : List UInt8) : ∀ (j : ℕ) (sps : List SlotProof),
    Op.absorb l x ∈ fullOps P j sps → l ∈ blkLbl
  | _, [], h => by simp [fullOps] at h
  | j, sp :: sps, h => by
    simp only [fullOps, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · simp only [slotPreOps, drawOps, List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff,
        or_false] at h
      rcases h with h | h | h | h
      · simp at h
      · simp only [Op.absorb.injEq] at h
        simp [h.1, blkLbl]
      · simp at h
      · simp only [Op.absorb.injEq] at h
        simp [h.1, blkLbl]
    · simp only [scOps, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at h
      obtain ⟨s, -, h | h⟩ := h
      · simp only [Op.absorb.injEq] at h
        simp [h.1, blkLbl]
      · simp at h
    · simp only [termOp, List.mem_singleton, Op.absorb.injEq] at h
      simp [h.1, blkLbl]
    · exact fullOps_lbl P l x (j + 1) sps h

/-- **An absorb of J's run through `M` is a header absorb or carries a block verifier label.** -/
theorem vSJ_lbl {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (o : JOut) (l x : List UInt8)
    (h : Op.absorb l x ∈ Link.stpsOps (vSJ pr o)) : Op.absorb l x ∈ o.1.1 ∨ l ∈ blkLbl := by
  rcases mem_vSJ_ops pr o _ h with h | h
  · simp only [jAllOps, List.mem_append] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · right
      simp only [jRootOps, jRootOpsA, jRootOpsH, srcOps, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_nil_iff, or_false, Op.absorb.injEq, reduceCtorEq, false_or] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h.1, blkLbl]
    · exact Or.inr (fullOps_lbl _ l x 0 _ h)
  · right
    have hs := absorb_mem_stpsOps _ l x h
    simp only [Link.mStps, Link.mPre, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false,
      Link.Stp.ab.injEq, reduceCtorEq, false_or] at hs
    rcases hs with h | h <;> simp [h.1, blkLbl]

end Labels

/-! ## 3. The fits of J's three segments at `rekeyR` -/

section AtJ

theorem fpB_length (xs : List Fp2) : (fpB xs).length = 16 * xs.length := flatMap_toBytes_length xs

theorem shp_bytes_length (s : Shp) : s.bytes.length = 40 := by
  simp [Shp.bytes, length_le64]

/-- **On J's acceptance with a core of the profile's shape, every operation of the run through `M` fits `L`**
(`JBlockM.run_accJ`'s fit step, from the acceptance alone). -/
theorem vSJ_fit_acc {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (key : Option Dig) (domain : List UInt8) (k hdrLen : ℕ) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L
      ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccW key domain J k hdrLen G out bga rs acc) (hsh : CoreShape J.P.geom out.2) :
    ∀ op ∈ Link.stpsOps (vSJ pr out), op.len ≤ L := by
  obtain ⟨⟨-, hfitH, -⟩, -, t4, t5, bytes, t', -, -, hmv, -, -⟩ := hw
  rw [hPm] at hmv
  have hMok : MaskOk (liftH G) pr.tag (rootFp 9) (rootFp 12) out.2.maskRoot pr.S
      ((acc.fs ++ acc.hostFs).map toMF) (toMO out.2.maskOpen) t4 t5 := by
    have h1 := hmv
    rw [maskField, mapErr_ok, w16r2MCheck_ok_iff] at h1
    exact h1
  intro op hop
  rcases mem_vSJ_ops pr out op hop with hop | hop
  · exact jAllOps_fit J.P J.srcA J.srcH out L (by omega) hfitH hsh hgt hgeomL op hop
  · have hq : out.2.maskOpen.q.length ≤ 2 ^ 15 := by
      have e : out.2.maskOpen.q.length = 2 * mMsg := hMok.1
      rw [e]
      norm_num [mMsg]
    have hp : out.2.maskOpen.prox.length ≤ 2 ^ 15 := by
      have e : out.2.maskOpen.prox.length = 2 * mMsg := hMok.2.2.1
      rw [e]
      norm_num [mMsg]
    exact Link.mStps_fit pr.S _ hq hp L hL20 op hop

/-- **Segment 1's block-run fit premise** (`h1fit`): the run through `M` fits (`hvS`, from `vSJ_fit_acc`), its header
absorbs are not hand-off-shaped (`hhdr`, ruling 02:53:00Z), and the bind's values number at most `2^15`. -/
theorem h1fit_J {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (P : JSegP) (o : JHd) (hvS : ∀ op ∈ Link.stpsOps (vSJ pr o.jo), op.len ≤ L)
    (hhdr : ∀ l x, Op.absorb l x ∈ o.jo.1.1 → ¬ rekeyShaped rekeyR (.absorb l x))
    (hv15 : o.va.length + o.vh.length ≤ 2 ^ 15) :
    ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))), NIt.Fits rekeyR L (.std P.key it) := by
  have hb : ∀ l x, Link.Stp.ab l x ∈ bindAb o ++ [Link.Stp.sq P.wT] →
      48 + l.length + x.length ≤ L ∧ rekeyR l = false := by
    intro l x h
    simp only [bindAb, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false,
      Link.Stp.ab.injEq, reduceCtorEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [List.Vector.toList_length]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [List.Vector.toList_length]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [fpB_length]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [fpB_length]; omega)
  rw [Link.stpsOps_append]
  refine fits_opItems rekeyR L hL64 P.key 0 _ ?_ ?_
  · intro op hop
    rcases List.mem_append.mp hop with h | h
    · exact hvS op h
    · exact len_mem_stpsOps L (by omega) _ (fun l x hm => (hb l x hm).1) op h
  · intro l x hm
    rcases List.mem_append.mp hm with h | h
    · rcases vSJ_lbl pr o.jo l x h with h | h
      · exact hhdr l x h
      · intro hr
        rw [blkLbl_rk l h] at hr
        exact Bool.false_ne_true hr.1
    · intro hr
      rw [(hb l x (absorb_mem_stpsOps _ l x h)).2] at hr
      exact Bool.false_ne_true hr.1

/-- **A hand-off head at a rekey label fits** (`hrA`, `hrC`, `hrF`). -/
theorem rk_fits (L : ℕ) (hL : 144 ≤ L) (k : Option Dig) (prev : Dig) (t : String) (ht : t ∈ rekeyStrs) :
    NIt.Fits rekeyR L (.rekey k prev (ascii t)) := by
  have := rkStrs_len t ht
  exact ⟨rekeyStrs_rekey t ht, by omega, by omega⟩

/-- The anchor's counter absorb fits (`hcnt`). -/
theorem hcnt_J (L : ℕ) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (k : Option Dig) (n : ℕ) :
    ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat n))]),
      NIt.Fits rekeyR L (.std k it) :=
  fits_stps rekeyR L (by omega) hL64 k 0 _ (fun l x h => by
    simp only [List.mem_singleton, Link.Stp.ab.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact jLbl L _ (by simp [jStrs]) _ (by rw [length_le64]; omega))

/-- The context's two absorbs fit (`hctx`). -/
theorem hctx_J (L : ℕ) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (k : Option Dig) (Gg : LaterGeo) :
    ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb Gg)), NIt.Fits rekeyR L (.std k it) :=
  fits_stps rekeyR L (by omega) hL64 k 0 _ (fun l x h => by
    simp only [ctxAb, List.mem_cons, List.mem_nil_iff, or_false, Link.Stp.ab.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [shp_bytes_length]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [shp_bytes_length]; omega))

/-- The first rung's geometry and `firstStartT`'s absorbs fit (`hgeo`). -/
theorem hgeo_J (L : ℕ) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (k : Option Dig) (G : FirstGeo) (o : JHd) :
    ∀ it ∈ opItems 0 (Link.stpsOps (geoAb G ++ startAb G o)), NIt.Fits rekeyR L (.std k it) :=
  fits_stps rekeyR L (by omega) hL64 k 0 _ (fun l x h => by
    simp only [geoAb, startAb, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false,
      Link.Stp.ab.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [shp_bytes_length]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [shp_bytes_length]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [length_le64]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [shp_bytes_length]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by simp only [List.length_append, length_le64]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [List.Vector.toList_length]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [List.Vector.toList_length]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [List.Vector.toList_length]; omega))

/-- Segment 2's absorbs fit, at every target (`h2fit`). -/
theorem h2fit_J (L : ℕ) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (k : Option Dig) (P : JSegP) (o : JHd) (x : Fp2) :
    ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits rekeyR L (.std k it) :=
  fits_stps rekeyR L (by omega) hL64 k 0 _ (fun l y h => by
    simp only [s2, foldStps, foldAb, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_nil_iff,
      or_false, Link.Stp.ab.injEq, reduceCtorEq, false_or] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨f, ⟨m, -, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [fpB_length]; simp only [List.length_singleton]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [fpB_length]; simp only [List.length_singleton]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [fpB_length]; simp only [List.length_cons, List.length_nil]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [List.Vector.toList_length]; omega))

/-- Segment 3's absorbs fit, at every scalar target, pair list and counter (`h3fit`). -/
theorem h3fit_J (L : ℕ) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (k : Option Dig) (wB : ℕ) (c : UInt64) (pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ it ∈ opItems c (Link.stpsOps (t3Stps pt gens ++ batStps wB)), NIt.Fits rekeyR L (.std k it) :=
  fits_stps rekeyR L (by omega) hL64 k c _ (fun l y h => by
    simp only [t3Stps, batStps, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_nil_iff,
      or_false, Link.Stp.ab.injEq, reduceCtorEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨g, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [fpB_length]; simp only [List.length_singleton]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [length_le64]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by rw [fpB_length]; simp only [List.length_cons, List.length_nil]; omega)
    · exact jLbl L _ (by simp [jStrs]) _ (by have := batData_len; omega))

end AtJ

/-! ## 4. The widths of segments 2 and 3, and `SegOK` -/

section WidthsJ

/-- The BAT label absorb. -/
def batLb : Link.Stp := .ab (ascii "b6b-w2-bat-weights") (ascii "scalar,ordered-source-and-u")

theorem abOnly_t3 (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : AbOnly (t3Stps pt gens ++ [batLb]) := by
  intro s hs
  simp only [t3Stps, batLb, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_nil_iff,
    or_false] at hs
  rcases hs with rfl | ⟨g, -, rfl | rfl⟩ | rfl <;> exact ⟨_, _, rfl⟩

theorem abOnly_s2pre (o : JHd) (x : Fp2) :
    AbOnly [.ab (ascii "b6b-source-fold-target") (fpB [x]),
      .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])] := by
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem abOnly_w2 (o : JHd) : AbOnly [.ab (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList] := by
  intro s hs
  rw [List.mem_singleton] at hs
  exact ⟨_, _, hs⟩

/-- **The first rung's run is segment 2's steps followed by segment 3's.** -/
theorem rung_s2_s3 (P : JSegP) (o : JHd) (x pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    rungStps [.ab (ascii "b6b-source-fold-target") (fpB [x]),
        .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])] (foldAb o)
      [.ab (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList] (t3Stps pt gens ++ [batLb]) P.m2 P.wB
      = s2 P o x ++ (t3Stps pt gens ++ batStps P.wB) := by
  simp only [rungStps, s2, batStps, batLb, List.cons_append, List.nil_append, List.append_assoc]

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (wT g kr : ℕ)

/-- The first rung's run parses under `wJ` at `offJ`, at every target and segment-3 data. -/
theorem rung_ok (P : JSegP) (o : JHd) (hp : 0 < wT ∧ 0 < g ∧ 0 < P.m2 ∧ 0 < P.wB)
    (h64 : oJ pr wT g + kr + 1 + P.m2 + P.wB < 2 ^ 64) (hkr : o.rung.fold.rounds.length = kr) (x pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) :
    Link.StpOK (fun c => wJ pr wT g kr P.m2 P.wB (c + offJ P.kOpen (oJ pr wT g) (some P.kOpen))) (UInt64.ofNat 0)
      (s2 P o x ++ (t3Stps pt gens ++ batStps P.wB)) := by
  rw [← rung_s2_s3 P o x pt gens]
  exact stpOK_rung_off pr wT g kr P.m2 P.wB hp h64 P.kOpen _ _ _ _ (abOnly_s2pre o x)
    (by simp only [foldAb, List.length_map, hkr]) (abOnly_w2 o) (abOnly_t3 pt gens)

/-- **Segment 2's widths agree** (`h2ok`), at every target. -/
theorem h2ok_J (P : JSegP) (o : JHd) (hp : 0 < wT ∧ 0 < g ∧ 0 < P.m2 ∧ 0 < P.wB)
    (h64 : oJ pr wT g + kr + 1 + P.m2 + P.wB < 2 ^ 64) (hkr : o.rung.fold.rounds.length = kr) (x : Fp2) :
    Link.StpOK (fun c => wJ pr wT g kr P.m2 P.wB (c + offJ P.kOpen (oJ pr wT g) (some P.kOpen))) 0 (s2 P o x) :=
  stpOK_left _ _ _ _ (rung_ok pr wT g kr P o hp h64 hkr x Fp2.zero [])

/-- **Segment 3's widths agree** (`h3ok`), at every scalar target and pair list. -/
theorem h3ok_J (P : JSegP) (o : JHd) (hp : 0 < wT ∧ 0 < g ∧ 0 < P.m2 ∧ 0 < P.wB)
    (h64 : oJ pr wT g + kr + 1 + P.m2 + P.wB < 2 ^ 64) (hkr : o.rung.fold.rounds.length = kr) (pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) :
    Link.StpOK (fun c => wJ pr wT g kr P.m2 P.wB (c + offJ P.kOpen (oJ pr wT g) (some P.kOpen)))
      (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps pt gens ++ batStps P.wB) := by
  have h := stpOK_right _ _ _ _ (rung_ok pr wT g kr P o hp h64 hkr Fp2.zero pt gens)
  rw [stpsSq_s2, Link.u64_ofNat_add, Nat.zero_add] at h
  exact h

variable (key0 : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)

/-- **`SegOK` of J's segment list at the installed rekey predicate and widths**: from the block key not being
`K_open`, the header's squeeze count and the slots' (`hsq`, `hsh`), the run through `M` fitting `L` (`hvS`), the
header's absorbs not hand-off-shaped (`hhdr`), the bind's value count, and the decoded rung's fold-round count. -/
theorem segOK_JI (L : ℕ) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hL : (startMsg domain).length ≤ L)
    (G : QB L → Dig) (P : JSegP) (o : JHd) (hwT : P.wT = wT) (hp : 0 < wT ∧ 0 < g ∧ 0 < P.m2 ∧ 0 < P.wB)
    (h64 : oJ pr wT g + kr + 1 + P.m2 + P.wB < 2 ^ 64) (hk : P.key ≠ some P.kOpen)
    (hsq : Link.sqN o.jo.1.1 = pr.hdrSq) (hsh : Link.fullSq J.P 0 o.jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hvS : ∀ op ∈ Link.stpsOps (vSJ pr o.jo), op.len ≤ L)
    (hhdr : ∀ l x, Op.absorb l x ∈ o.jo.1.1 → ¬ rekeyShaped rekeyR (.absorb l x))
    (hv15 : o.va.length + o.vh.length ≤ 2 ^ 15) (hkr : o.rung.fold.rounds.length = kr) :
    SegOK (nestEncB rekeyR key0 domain hs L hL)
      (stepsK rekeyR L (offJ P.kOpen (oJ pr wT g)) (wJ pr wT g kr P.m2 P.wB)
        (wJ_pos pr wT g kr P.m2 P.wB hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
        (wJ_le pr wT g kr P.m2 P.wB (by unfold oJ at h64; omega) (by unfold oJ at h64; omega) (by omega) (by omega))) G
      (segsJ rekeyR L pr P o) [] := by
  have h1ok : Link.StpOK (fun c => wJ pr wT g kr P.m2 P.wB (c + offJ P.kOpen (oJ pr wT g) P.key)) 0
      (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) := by
    rw [hwT]
    exact stpOK_vSJ_bind_off pr wT g kr P.m2 P.wB hp h64 P.kOpen P.key hk o.jo hsq hsh (bindAb o) (abOnly_bind o)
  exact segOK_J rekeyR L pr _ _ _ _ key0 domain hs hL G P o h1ok (h1fit_J pr L hL20 hL64 P o hvS hhdr hv15)
    (rk_fits L (by omega) _ _ _ (by simp [rekeyStrs])) (rk_fits L (by omega) _ _ _ (by simp [rekeyStrs]))
    (rk_fits L (by omega) _ _ _ (by simp [rekeyStrs])) (hcnt_J L hL20 hL64 _ _) (hctx_J L hL20 hL64 _ _)
    (hgeo_J L hL20 hL64 _ _ _) (h2ok_J pr wT g kr P o hp h64 hkr) (h2fit_J L hL20 hL64 _ P o)

end WidthsJ

/-! ## 5. The head count -/

section HeadCount

variable (R : List UInt8 → Bool) (L : ℕ)

theorem liftN_length_le (k : Option Dig) : ∀ its : List TItem, (liftN R L k its).length ≤ its.length
  | [] => le_rfl
  | it :: its => by
    have ih := liftN_length_le k its
    rw [liftN]
    split
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

theorem stpHeads_length : ∀ (c : UInt64) (ss : List Link.Stp), (Link.stpHeads c ss).length = ss.length
  | _, [] => rfl
  | c, .ab _ _ :: ss => by simp only [Link.stpHeads, List.length_cons, stpHeads_length c ss]
  | c, .sq _ :: ss => by simp only [Link.stpHeads, List.length_cons, stpHeads_length _ ss]

/-- **A run of steps has at most as many heads as steps.** -/
theorem nHeads_length_le (k : Option Dig) (c : UInt64) (ss : List Link.Stp) : (nHeads R L k c ss).length ≤ ss.length :=
  (liftN_length_le R L k _).trans (stpHeads_length c ss).le

theorem rkH_length_le (k : Option Dig) (prev : Dig) (l : List UInt8) : (rkH R L k prev l).length ≤ 1 := by
  unfold rkH
  split <;> simp

theorem mapM_getD_length_le {α β : Type} (f : α → Option β) (l : List α) : ((l.mapM f).getD []).length ≤ l.length := by
  cases h : l.mapM f with
  | none => simp
  | some v =>
    rw [Option.getD_some, mapM_some_length f l v h]

theorem gensJ_length_le {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (P : JSegP) (o : JHd)
    (τ : List (NItB R L × Dig)) : (gensJ R L pr P o τ).length ≤ o.rung.cols.length := by
  unfold gensJ
  refine (mapM_getD_length_le _ _).trans ?_
  rw [List.length_zip]
  exact min_le_right _ _

theorem foldStps_length : ∀ fs : List (List UInt8 × List UInt8), (foldStps fs).length = 2 * fs.length
  | [] => rfl
  | f :: fs => by
    have ih := foldStps_length fs
    simp only [foldStps, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem t3Stps_length (pt : Fp2) : ∀ gens : List (ℕ × Fp2 × Fp2), (t3Stps pt gens).length = 1 + 2 * gens.length
  | [] => rfl
  | g :: gens => by
    have ih := t3Stps_length pt gens
    simp only [t3Stps, List.flatMap_cons, List.length_cons, List.length_append, List.length_nil] at ih ⊢
    omega

/-- **J's head count bound**: the run through `M`, the bind, the three hand-offs and their absorbs, segment 2 at
`kr` fold rounds, segment 3 at `wB = 1 + 2·|cols|`. -/
def nJ {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (kr wB : ℕ) : ℕ := pr.aM + 2 * kr + wB + 31

/-- **The heads J's segments emit number at most `nJ`**, at every oracle, on an output of the profile's shape (the
header's length, a core of the shape), `kr` fold rounds and `wB = 1 + 2·|cols|`. -/
theorem hl_J {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) {Q : Type} (C : ChainEnc (NItB R L) Q Dig)
    (S : Steps (NItB R L)) (H : Q → Dig) (P : JSegP) (o : JHd) (kr : ℕ)
    (hlen : o.jo.1.1.length = pr.hdrLen) (hshape : CoreShape J.P.geom o.jo.2)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length) (hkr : o.rung.fold.rounds.length = kr)
    (hwB : P.wB = 1 + 2 * o.rung.cols.length) :
    (segHeads C S H (segsJ R L pr P o) []).length ≤ nJ pr kr P.wB := by
  have hfl := (Link.slots_shape J.P ([], o.jo.2) hshape hgt).1
  have hX : (Link.stpsOps (vSJ pr o.jo)).length = pr.aM + (2 * pr.S + 69) := by
    rw [vSJ_ops_length]
    simp only [jAllOps, List.length_append, hlen, jRootOps_length, Link.fullOps_length, hfl, JMProf.aM]
  have hv : (vSJ pr o.jo).length ≤ pr.aM + 5 := by
    rw [vSJ, List.length_append, Link.opsStps, List.length_map]
    have e : (jAllOps J.P J.srcA J.srcH o.jo).length = pr.aM := by
      simp only [jAllOps, List.length_append, hlen, jRootOps_length, Link.fullOps_length, hfl, JMProf.aM]
    rw [e]
    simp [Link.mStps, Link.mPre]
  simp only [segHeads, segsJ, List.nil_append, List.length_append]
  have h1 : (seg1 R L pr P o).length ≤ pr.aM + 24 := by
    unfold seg1
    simp only [List.length_append]
    have a1 := nHeads_length_le R L P.key 0 (vSJ pr o.jo ++ (bindAb o ++ [Link.Stp.sq P.wT]))
    have a2 := nHeads_length_le R L (some P.kOpen) 0 [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]
    have a3 := nHeads_length_le R L (some P.kOpen) 0 (ctxAb P.Gg)
    have a4 := nHeads_length_le R L (some P.kOpen) 0 (geoAb P.G ++ startAb P.G o)
    have r1 := rkH_length_le R L (some P.kOpen) o.prevA (ascii "b6b-outer-state")
    have r2 := rkH_length_le R L (some P.kOpen) o.prevC (ascii "b6b-tower-parent")
    have r3 := rkH_length_le R L (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")
    have b1 : (vSJ pr o.jo ++ (bindAb o ++ [Link.Stp.sq P.wT])).length = (vSJ pr o.jo).length + 5 := by
      simp [bindAb]
    have b3 : (ctxAb P.Gg).length = 2 := rfl
    have b4 : (geoAb P.G ++ startAb P.G o).length = 8 := rfl
    rw [b1] at a1
    rw [b3] at a3
    rw [b4] at a4
    simp only [List.length_singleton] at a2
    omega
  have h2 : ∀ x, (seg2 R L P o x).length ≤ 2 * kr + 5 := by
    intro x
    have a := nHeads_length_le R L (some P.kOpen) 0 (s2 P o x)
    have e : (s2 P o x).length = 2 * kr + 5 := by
      simp only [s2, List.length_cons, List.length_append, foldStps_length, foldAb, List.length_map, hkr,
        List.length_nil]
      try omega
    unfold seg2
    omega
  have h3 : ∀ τ, (seg3 R L pr P o τ).length ≤ P.wB + 2 := by
    intro τ
    have a := nHeads_length_le R L (some P.kOpen) (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (t3Stps (ptJ R L pr P o τ).2 (gensJ R L pr P o τ) ++ batStps P.wB)
    have g := gensJ_length_le R L pr P o τ
    have e : (t3Stps (ptJ R L pr P o τ).2 (gensJ R L pr P o τ) ++ batStps P.wB).length
        = 3 + 2 * (gensJ R L pr P o τ).length := by
      rw [List.length_append, t3Stps_length]
      simp only [batStps, List.length_cons, List.length_nil]
      omega
    unfold seg3
    omega
  have := h2 (tgtJ R L pr P o ((C.chainFrom H [] ((seg1 R L pr P o).flatMap S.items)).take (n1J pr P o)))
  have := h3 ((C.chainFrom H [] ((seg1 R L pr P o ++ seg2 R L P o (tgtJ R L pr P o
    ((C.chainFrom H [] ((seg1 R L pr P o).flatMap S.items)).take (n1J pr P o)))).flatMap S.items)).take
      (n1J pr P o + n2J P o))
  unfold nJ
  omega

end HeadCount

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.FitJ

open ZK60.Exec ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (NIt rekeyR rekeyStrs)

/-- The component's non-vacuity (gate convention): the 23 labels of J's first-rung window are not rekey labels
(`jStrs_ok`), and a hand-off head at the anchor's rekey label fits the nest at `L = 256` for every previous state
(`rk_fits`), so the fit premises `segOK_JI` discharges are met by concrete heads. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ t ∈ jStrs, rekeyR (ascii t) = false
  honestAccepts _ := ∀ d : Dig, NIt.Fits rekeyR 256 (.rekey none d (ascii "b6b-outer-state"))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun t ht => (jStrs_ok t ht).1, fun d => rk_fits 256 (by norm_num) none d _ (by simp [rekeyStrs])⟩

end ZK60.Lib.SegmentRun.JTowerSound.FitJ
