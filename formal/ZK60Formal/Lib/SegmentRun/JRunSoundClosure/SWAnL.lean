/-
Profile J v2 (D109), the S bundle's `hposN` with the anchor and plan listings of ruling J7c-pos1 (a), part 3: **the
anchor and plan listings, defined directly from the pass's own state and the frame decoder** (the direct-definition
variant the coordinator accepted: functions of the oracle only, pinned to the actual run, no pass twin).

At the oracle `H`, block `j` of the single pass runs from the state `sA H … x j` after the entry `x` when its segment is
present and the frame decoder accepts it with the frame `fr` (`frmA`). From that state the block computation
(`TwTerm.blkOCJT`, `BlkRep.jcBlkOC`) absorbs the stage operations, runs the source part and the frame's operations
(`tmA`: the source claims `sc` and the transcript `tM` entering the terminal part); the terminal part decodes the tower
wire and binds the block; under the cap, with a decoded wire and an accepting bind `r` (`bndA`), it asks the outer
anchor's chain over `anchorOps key r.1` and the tower plan's chain over `ctxOps cfg.later r.2.1`. Here:

* `tmA`, **`bndA`** (the bind the terminal part accepts, or `none` exactly where the code asks neither chain),
  **`ancA`**, **`plnA`** (the lifted items of the anchor's and the plan's operations under `some cfg.kOpen` at an
  accepting bind; empty elsewhere), `frmA` (block `j`'s frame and state on the pass's path, or `none`), **`ancP`**,
  **`plnP`** (the pass's listings: block `j`'s `ancA` / `plnA` at `frmA`);
* **`frmA_path`** (on block `j`'s path, `frmA` is the path's frame at the pass's state);
* **`bndA_eq`** (under the cap and a decoded wire, `bndA` is the bind's run);
* **`anc_items`**, **`ctx_items`**, **`anc_pfx`**, **`ctx_pfx`** (the listed chains' items are exactly the operations'
  items: the prefix facts `SWTmG.jcTermOCH_posOKG` asks, by `RunHd.heads_items` and `RungFitJ.anchor_fits` /
  `ctx_fits`);
* **`term_posOK_lst`**: block `j`'s terminal part at its inputs `tmA … j fr t` meets `PosOK` with no counted position
  when `ancA … j fr t` and `plnA … j fr t` are listed on the anchor and plan roots (under the cap by
  `SWTmG.jcTermOCH_posOKG`, the guarded prefix facts from `bndA_eq`, `ancA_some`, `anc_pfx`, `ctx_pfx`; over the cap
  the part asks nothing).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RungFitJ`'s (the parent absorb fits under the empty predicate; failure
control as there).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTrpP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTmG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungFitJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwTerm
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (anchorOps ctxOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun (x1A sA t0A)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungFitJ (RmPins anchor_fits ctx_fits)

/-! ## 1. One block's terminal inputs, its bind, its two listings -/

section Blk

variable {L : ℕ} {FP : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
variable (H : QB L → Dig) (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
  (d0 : BlockSrc × List Fp2 × List Fp2) (cfg : BlockCfg) (F : FirstOC L BlockSrc FP)

/-- **Block `j`'s terminal inputs** from the transcript `t`: the source claims and the transcript after the stage
absorbs and the frame's operations (`BlkRep.jcBlkOC`'s `sc` and `tM`). -/
noncomputable def tmA (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) : (BlockSrc × List Fp2 × List Fp2) × Tr :=
  ((jcSrcOCs J nB d0 j fr ((jcOpsN 2 t (jStageOps j (bdig0 j))).run H)).run H,
    (jcOpsN (nB j) ((jcOpsN 2 t (jStageOps j (bdig0 j))).run H) (jcPreOps J (fun _ => 23) j fr)).run H)

/-- **The bind the terminal part accepts**: under the cap and a decoded tower wire, the bind's run; `none` exactly
where the terminal part asks neither the anchor nor the plan chain. -/
noncomputable def bndA (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) : Option (Tr × Dig × List Fp2) :=
  if (tmA H J bdig0 nB d0 j fr t).1.2.1.length + (tmA H J bdig0 nB d0 j fr t).1.2.2.length ≤ nB j then
    match (jcDecTowerOC cfg.later (F.dec (tmA H J bdig0 nB d0 j fr t).1.1 fr.1.aRoot fr.1.hRoot)
        (fr.2.getD [])).run H with
    | none => none
    | some _ => (jcBindBlockOC (L := L) cfg.kOpen (tmA H J bdig0 nB d0 j fr t).2 fr.1.aRoot fr.1.hRoot
        (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2 cfg.allowZero).run H
  else none

/-- **Under the cap and a decoded tower wire, `bndA` is the bind's run.** -/
theorem bndA_eq (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr)
    (hv : (tmA H J bdig0 nB d0 j fr t).1.2.1.length + (tmA H J bdig0 nB d0 j fr t).1.2.2.length ≤ nB j)
    (d : FP × LaterTail)
    (hd : (jcDecTowerOC cfg.later (F.dec (tmA H J bdig0 nB d0 j fr t).1.1 fr.1.aRoot fr.1.hRoot)
        (fr.2.getD [])).run H = some d) :
    bndA H J bdig0 nB d0 cfg F j fr t
      = (jcBindBlockOC (L := L) cfg.kOpen (tmA H J bdig0 nB d0 j fr t).2 fr.1.aRoot fr.1.hRoot
        (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2 cfg.allowZero).run H := by
  unfold bndA
  split_ifs
  rw [hd]

variable (hkO : Ks (some cfg.kOpen))

/-- **Block `j`'s anchor listing**: at an accepting bind `r`, the lifted items of `anchorOps key r.1` under
`some cfg.kOpen` (`key` the transcript's key); empty elsewhere. -/
noncomputable def ancA (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) : List (ItF R Ks L) :=
  match bndA H J bdig0 nB d0 cfg F j fr t with
  | none => []
  | some r => liftF R Ks L (some cfg.kOpen) hkO
      (opItems 0 (anchorOps (((tmA H J bdig0 nB d0 j fr t).2.key).getD zeroDig) r.1))

/-- **Block `j`'s plan listing**: at an accepting bind `r`, the lifted items of `ctxOps cfg.later r.2.1` under
`some cfg.kOpen`; empty elsewhere. -/
noncomputable def plnA (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) : List (ItF R Ks L) :=
  match bndA H J bdig0 nB d0 cfg F j fr t with
  | none => []
  | some r => liftF R Ks L (some cfg.kOpen) hkO (opItems 0 (ctxOps cfg.later r.2.1))

theorem ancA_some (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (r : Tr × Dig × List Fp2)
    (h : bndA H J bdig0 nB d0 cfg F j fr t = some r) :
    ancA R Ks H J bdig0 nB d0 cfg F hkO j fr t = liftF R Ks L (some cfg.kOpen) hkO
      (opItems 0 (anchorOps (((tmA H J bdig0 nB d0 j fr t).2.key).getD zeroDig) r.1)) := by
  unfold ancA
  rw [h]

theorem plnA_some (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (r : Tr × Dig × List Fp2)
    (h : bndA H J bdig0 nB d0 cfg F j fr t = some r) :
    plnA R Ks H J bdig0 nB d0 cfg F hkO j fr t
      = liftF R Ks L (some cfg.kOpen) hkO (opItems 0 (ctxOps cfg.later r.2.1)) := by
  unfold plnA
  rw [h]

end Blk

/-! ## 2. The pass's listings -/

section Pass

variable {L : ℕ} {FP : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
variable (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) {InSeg : Type}
  (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decFC : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List (List UInt8))

/-- **Block `j`'s frame and state on the pass's path** at `H`: `none` without an entry, a segment or an accepted
frame. -/
noncomputable def frmA (j : ℕ) : Option ((Core × Option (List UInt8)) × Tr) :=
  match x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs with
  | none => none
  | some x =>
    match segs[j + 1]? with
    | none => none
    | some raw =>
      match (decFC j raw (st0 (t0A H domain key hdr))
          ((posC (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).1).run H)).run H with
      | none => none
      | some e => some (e.1, (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).1)

/-- **On block `j`'s path, `frmA` is the path's frame at the pass's state.** -/
theorem frmA_path (x : Tr × List Op) (hx : x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x)
    (j : ℕ) (raw : List UInt8) (q : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (hp : PathF decFC posC (st0 (t0A H domain key hdr)) segs H j raw q fr fin
      (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).1) :
    frmA H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs j
      = some (fr, (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).1) := by
  obtain ⟨hr, hq, hd⟩ := hp
  unfold frmA
  rw [hx]
  dsimp only
  rw [hr]
  dsimp only
  rw [hq, hd]

variable (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
  (cfg : BlockCfg) (F : FirstOC L BlockSrc FP) (hkO : Ks (some cfg.kOpen))

/-- **THE PASS'S ANCHOR LISTING** at `H`, block `j`: `ancA` at the path's frame and state; empty off the path. -/
noncomputable def ancP (j : ℕ) : List (ItF R Ks L) :=
  match frmA H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs j with
  | none => []
  | some e => ancA R Ks H J bdig0 nB d0 cfg F hkO j e.1 e.2

/-- **THE PASS'S PLAN LISTING** at `H`, block `j`: `plnA` at the path's frame and state; empty off the path. -/
noncomputable def plnP (j : ℕ) : List (ItF R Ks L) :=
  match frmA H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs j with
  | none => []
  | some e => plnA R Ks H J bdig0 nB d0 cfg F hkO j e.1 e.2

theorem ancP_path (x : Tr × List Op) (hx : x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x)
    (j : ℕ) (raw : List UInt8) (q : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (hp : PathF decFC posC (st0 (t0A H domain key hdr)) segs H j raw q fr fin
      (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).1) :
    ancP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO j
      = ancA R Ks H J bdig0 nB d0 cfg F hkO j fr (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).1 := by
  unfold ancP
  rw [frmA_path H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs x hx j raw q fr fin hp]

theorem plnP_path (x : Tr × List Op) (hx : x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x)
    (j : ℕ) (raw : List UInt8) (q : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (hp : PathF decFC posC (st0 (t0A H domain key hdr)) segs H j raw q fr fin
      (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).1) :
    plnP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO j
      = plnA R Ks H J bdig0 nB d0 cfg F hkO j fr (sA H decFC posC (st0 (t0A H domain key hdr)) blkOC segs x j).1 := by
  unfold plnP
  rw [frmA_path H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs x hx j raw q fr fin hp]

end Pass

/-! ## 3. The listed chains' items -/

section Items

variable {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable (hR : RmPins R) (hL : 256 ≤ L) (kS : Option Dig) (hk : Ks kS)

include hR hL in
/-- **The anchor listing's items are exactly the anchor operations' items.** -/
theorem anc_items (key : Dig) (t : Tr) :
    ((liftF R Ks L kS hk (opItems 0 (anchorOps key t))).flatMap (stepsF R Ks L off W hW hW64).items).map
      (fun y => y.1.1) = (opItems 0 (anchorOps key t)).map (NIt.std kS) :=
  RunHd.heads_items R Ks L off W hW hW64 kS hk 0
    [.ab (ascii "b6b-outer-profile-key") key.toList, .ab (ascii "b6b-outer-state") t.state.toList,
      .ab (ascii "b6b-outer-counter") (le64 t.counter)] trivial (anchor_fits R L hR hL kS key t)

include hR hL in
/-- **The plan listing's items are exactly the plan operations' items.** -/
theorem ctx_items (Gm : LaterGeo) (parent : Dig) :
    ((liftF R Ks L kS hk (opItems 0 (ctxOps Gm parent))).flatMap (stepsF R Ks L off W hW hW64).items).map
      (fun y => y.1.1) = (opItems 0 (ctxOps Gm parent)).map (NIt.std kS) :=
  RunHd.heads_items R Ks L off W hW hW64 kS hk 0
    [.ab (ascii "b6b-tower-parent") parent.toList, .ab (ascii "b6b-tower-w3-geometry") Gm.w3.bytes,
      .ab (ascii "b6b-tower-w4-geometry") Gm.w4.bytes] trivial (ctx_fits R L hR hL kS Gm parent)

include hR hL in
theorem anc_pfx (key : Dig) (t : Tr) :
    (opItems 0 (anchorOps key t)).map (NIt.std kS)
      <+: ((liftF R Ks L kS hk (opItems 0 (anchorOps key t))).flatMap (stepsF R Ks L off W hW hW64).items).map
        (fun y => y.1.1) := by
  rw [anc_items R Ks off W hW hW64 hR hL kS hk key t]

include hR hL in
theorem ctx_pfx (Gm : LaterGeo) (parent : Dig) :
    (opItems 0 (ctxOps Gm parent)).map (NIt.std kS)
      <+: ((liftF R Ks L kS hk (opItems 0 (ctxOps Gm parent))).flatMap (stepsF R Ks L off W hW hW64).items).map
        (fun y => y.1.1) := by
  rw [ctx_items R Ks off W hW hW64 hR hL kS hk Gm parent]

end Items

/-! ## 4. The terminal part at the listings -/

section Term

open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK posOK_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (bindOps TailPos)

variable {L : ℕ} {FP : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

/-- **THE TERMINAL PART MEETS `PosOK` AT BLOCK `j`'S LISTINGS**: at the terminal inputs `tmA … j fr t`, with the block's
anchor listing `ancA … j fr t` and plan listing `plnA … j fr t` listed on the anchor and plan roots, the terminal part
asks no counted position (`SWTmG.jcTermOCH_posOKG` under the cap; nothing over it). -/
theorem term_posOK_lst (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (tags : Role → MTag)
    (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (cfg : BlockCfg) (F : FirstOC L BlockSrc FP) (hkO : Ks (some cfg.kOpen)) (hR : RmPins R) (hL : 256 ≤ L)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (P : List (QB L × Dig))
    (hdec : ∀ s a h b, AllQ (fun z : QB L => ¬ Ks z.1) (F.dec s a h b))
    (c : ι) (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (key : Dig) (m : ℕ)
    (hk : (tmA H J bdig0 nB d0 j fr t).2.key = some key)
    (hs : (tmA H J bdig0 nB d0 j fr t).2.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H []
        ((hds.flatMap (stepsF R Ks L off W hW hW64).items).take m)))
    (hpfx1 : (ZK60.Exec.opItems (tmA H J bdig0 nB d0 j fr t).2.counter (bindOps fr.1.aRoot fr.1.hRoot
        (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2)).map (NIt.std (some key))
      <+: ((hds.flatMap (stepsF R Ks L off W hW hW64).items).drop m).map (fun x => x.1.1))
    (hpfx2 : (ZK60.Exec.opItems (tmA H J bdig0 nB d0 j fr t).2.counter (List.replicate
        ((tmA H J bdig0 nB d0 j fr t).1.2.1.length + (tmA H J bdig0 nB d0 j fr t).1.2.2.length) .squeeze)).map
        (NIt.std (some key))
      <+: ((hds.flatMap (stepsF R Ks L off W hW hW64).items).drop (m + 4)).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC
      ((hds.flatMap (stepsF R Ks L off W hW hW64).items).take m)), z ∈ P.map Prod.fst)
    (ca : ι) (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcstA : st ca = (some cfg.kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (hmA : (ca, ancA R Ks H J bdig0 nB d0 cfg F hkO j fr t) ∈ rep)
    (cp : ι) (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcstP : st cp = (some cfg.kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hmP : (cp, plnA R Ks H J bdig0 nB d0 cfg F hkO j fr t) ∈ rep)
    (htail : TailPos (hinj := hinj) (hst := hst) (stepsF R Ks L off W hW hW64) H rep tags cfg F
      (tmA H J bdig0 nB d0 j fr t).1 fr (tmA H J bdig0 nB d0 j fr t).2) :
    PosOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep ∅ P
      ((jcTermOCH tags cfg F nB j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2).runLog H).2 := by
  by_cases hv : (tmA H J bdig0 nB d0 j fr t).1.2.1.length + (tmA H J bdig0 nB d0 j fr t).1.2.2.length ≤ nB j
  swap
  · unfold jcTermOCH
    rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
    exact posOK_nil _ _ H rep ∅ P
  have hkey : ((tmA H J bdig0 nB d0 j fr t).2.key).getD zeroDig = key := by
    rw [hk]
    rfl
  refine SWTmG.jcTermOCH_posOKG (stepsF R Ks L off W hW hW64) H rep tags cfg F nB j fr _ _ P hdec c hds hc key m hk
    hs hpfx1 hpfx2 hpre ca hLA hcstA (fun d hd r hr => ⟨_, hmA, ?_⟩) cp hLP hcstP (fun d hd r hr => ⟨_, hmP, ?_⟩)
    htail
  · have hb : bndA H J bdig0 nB d0 cfg F j fr t = some r := by
      rw [bndA_eq H J bdig0 nB d0 cfg F j fr t hv d hd]
      exact hr
    rw [ancA_some R Ks H J bdig0 nB d0 cfg F hkO j fr t r hb, hkey]
    exact anc_pfx R Ks off W hW hW64 hR hL (some cfg.kOpen) hkO key r.1
  · have hb : bndA H J bdig0 nB d0 cfg F j fr t = some r := by
      rw [bndA_eq H J bdig0 nB d0 cfg F j fr t hv d hd]
      exact hr
    rw [plnA_some R Ks H J bdig0 nB d0 cfg F hkO j fr t r hb]
    exact ctx_pfx R Ks off W hW hW64 hR hL (some cfg.kOpen) hkO cfg.later r.2.1

end Term

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention): `RungFitJ`'s (the parent absorb fits under the empty predicate). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RungFitJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RungFitJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL
