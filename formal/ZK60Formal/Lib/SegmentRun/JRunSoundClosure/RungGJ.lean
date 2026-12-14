/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), `HcovJ.RungTr` at J's recording pass: **the rung heads gated
on the run's own block layout, and `RungTrJ.TermW` for them**.

`TermW`'s span clause asks that block `k`'s bind be reached at a run-chain length in `[lo k, hi k)`. Ungated rung
heads (`RungHdJ.rungHd`) are nonempty on runs where an EARLIER block's frame did not decode (the loop keeps its state,
so block `k`'s operations start early) or where a replay cap cut an earlier block; there the run chain at the bind is
shorter or different, and the span clause fails. So the rung heads are gated, as the block windows are gated on their
header length (`RunHdJ`, `OKRB`), on a fact of the pass's OWN output (`GateR`):

* block `k`'s `JOut` carries at least `lo k` operations; no block before `k` was cut (`RunPassJ.NBo`); block `k`'s
  frame operations are within the cap; block `k`'s per-block operations, plus the two terminal absorbs' room, end
  within `hi k`; every item of block `k`'s per-block operations fits the forest under the run key;
* **`rungHdG`** (the rung heads when `GateR` holds, else `[]`), `rungHdG_of`;
* `runChain_of_fa` (a faithful transcript sits on the run chain of the lifted operation items: key, state, next
  items, queries), `log_lift` (a query of the pass is one of `Adv.bind`'s);
* **`termW_J`**: `TermW` at `Adv.bind (vOCJsTG …)` for any window whose heads are `rungHdG` and whose start is at
  least `1`, from `RunPassJ.pass_blk`, `TwHead.jcTermOCHT_hd`, `RungLogJ.jcTermOCHT_sub` and `RungFitJ`'s fits;
* **`rungTr_J`** (`RungTrJ.rungTr_of_termW`), **`hcovL_JG`**: the bundle's `hcovL` at J's pass from `WinOK` on every
  window, the rung windows' root and their heads gated.

Named premises (public facts, none carrying a conclusion): the run root's start query (`hcR`), the run key and
`kOpen` in `Ks`, `RungFitJ.RmPins` and `256 ≤ L`, IN-C's cap (`hIn`, `VInJ.jcIn_full`), the plan and anchor roots'
start queries, `4 ≤ f`, `hi k ≤ f`, the rung windows' start `≥ 1` and heads `rungHdG` (a family choice).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty output meets the gate at `lo = 0`, `hi = 2` (`fxGate_ok`);
failure fixture: at `lo 0 = 1` it fails the gate (`fxGate_fail`), so the gate is satisfiable and load-bearing. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunPassJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungHdJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungTrJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungFitJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG gHdG_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vSingOCT vOCJsTG)
open ZK60.B6b.TowerExec (NIt BlockSrc Role BlockCfg LaterGeo keyBytes)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (ctxOps anchorOps bindOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcBlkOCT jcTermOCHT FirstOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (parentOp FirstOCTH jcTermOCHT_hd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ (Sub sub_trans jcTermOCHT_sub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungChJ (liftF_full)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungHdJ (rungHd runHd_head runHd_nil flatMap_items_head)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungTrJ (TermW rungTr_of_termW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HcovJ (RungTr hcovL_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungFitJ (RmPins ctx_fits anchor_fits parent_fits)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFaJ (frOC Fa frOC_key frOC_counter jStageOps_length)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPassJ (NBo pass_blk)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.CtInWR (ctInWR)
open scoped ENNReal

/-! ## 1. The gate and the gated rung heads -/

section Gate

variable {L : ℕ} {SrcC FP Oo : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]

/-- **The rung gate on the pass's output** for block `k`: block `k`'s `JOut` carries at least `lo k` operations, no
block before `k` was cut, block `k`'s frame operations are within the cap, its per-block operations with the two
terminal absorbs' room end within `hi k`, and every item of them fits the forest under the run key `key`. -/
def GateR (key : Option Dig) (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (lo hi : ℕ → ℕ) (o0 : JOut) (k : ℕ)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) : Prop :=
  lo k ≤ (o.1.1.1.getD k o0).1.1.length
  ∧ (∀ j < k, NBo J (fun _ => 23) nB j (o.1.1.1.getD j o0) (o.1.2.1.getD j []))
  ∧ (jcPreOps J (fun _ => 23) k ((o.1.1.1.getD k o0).2, (o.1.1.1.getD k o0).1.2)).length ≤ nB k
  ∧ (o.1.2.1.getD k []).length + 2 ≤ hi k
  ∧ ∀ t ∈ opItems 0 (o.1.2.1.getD k []), (NIt.std key t).Fits R L

/-- **Block `k`'s gated rung heads**: `RungHdJ.rungHd` when the gate holds, else `[]`. -/
noncomputable def rungHdG (S : Steps (ItF R Ks L)) (kO : Dig) (hk : Ks (some kO)) (W : UInt64 → ℕ)
    (sHd sEnt nH mH : ℕ) (key : Option Dig) (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (lo hi : ℕ → ℕ) (o0 : JOut)
    (k : ℕ) (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) : List (ItF R Ks L) :=
  @ite _ (GateR (L := L) R key J nB lo hi o0 k o) (Classical.propDecidable _)
    (rungHd R Ks S kO hk W sHd sEnt nH mH k o) []

theorem rungHdG_of (S : Steps (ItF R Ks L)) (kO : Dig) (hk : Ks (some kO)) (W : UInt64 → ℕ)
    (sHd sEnt nH mH : ℕ) (key : Option Dig) (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (lo hi : ℕ → ℕ) (o0 : JOut)
    (k : ℕ) (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (pre : List (ItF R Ks L))
    (it : ItF R Ks L) (post : List (ItF R Ks L))
    (h : rungHdG R Ks S kO hk W sHd sEnt nH mH key J nB lo hi o0 k o = pre ++ it :: post) :
    GateR (L := L) R key J nB lo hi o0 k o ∧ rungHd R Ks S kO hk W sHd sEnt nH mH k o = pre ++ it :: post := by
  unfold rungHdG at h
  by_cases hg : GateR (L := L) R key J nB lo hi o0 k o
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at h
    exact ⟨hg, h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at h
    exact absurd h.symm (by simp)

end Gate

/-! ## 2. The run chain at a faithful transcript -/

section Chain

variable {L : ℕ} {ι : Type} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks]
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

theorem take_app_len {α : Type} (a b : List α) (n : ℕ) (h : a.length = n) : (a ++ b).take n = a := by
  subst h
  simp

theorem drop_app_len {α : Type} (a b : List α) (n : ℕ) (h : a.length = n) : (a ++ b).drop n = b := by
  subst h
  simp

/-- **A faithful transcript sits on the run chain** of the lifted items of its operations followed by `tw`: its key,
its state the chain's last digest after `|ops|` items, the chain's next items `tw`'s, the chain's queries in `B`'s log. -/
theorem runChain_of_fa (H : QB L → Dig) (cR : ι) (domain : List UInt8) (kR : Dig) (hkR : Ks (some kR))
    (hL : (startMsg domain).length ≤ L) (hcR : st cR = (some kR, ⟨startMsg domain, hL⟩)) (ops tw : List Op)
    (hfit : ∀ t ∈ opItems 0 (ops ++ tw), (NIt.std (some kR) t).Fits R L) (tM : Tr) {β : Type}
    (B : OC (QB L) Dig β) (hF : Fa H domain (some kR) B (tM, ops)) :
    tM.key = some kR
    ∧ tM.state = ((forestJ R Ks L st hinj hst).toEnc cR).lastD H (((forestJ R Ks L st hinj hst).toEnc cR).chainFrom H
        [] ((liftF R Ks L (some kR) hkR (opItems 0 (ops ++ tw))).take ops.length))
    ∧ (opItems tM.counter tw).map (NIt.std (some kR))
        <+: ((liftF R Ks L (some kR) hkR (opItems 0 (ops ++ tw))).drop ops.length).map (fun x => x.1.1)
    ∧ ∀ y ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc cR).chainOC
          ((liftF R Ks L (some kR) hkR (opItems 0 (ops ++ tw))).take ops.length)),
        y ∈ (OC.runLog H B).2.map Prod.fst := by
  have hl0 := liftF_full (R := R) (Ks := Ks) (L := L) (some kR) hkR _ hfit
  have hl : (liftF R Ks L (some kR) hkR (opItems 0 (ops ++ tw))).map (fun x => x.1.1)
      = (opItems 0 ops).map (NIt.std (some kR)) ++ (opItems (opsCtr 0 ops) tw).map (NIt.std (some kR)) := by
    rw [hl0, opItems_append, List.map_append]
  have hlen : ((opItems 0 ops).map (NIt.std (some kR))).length = ops.length := by
    rw [List.length_map, opItems_length]
  have h1 : ((liftF R Ks L (some kR) hkR (opItems 0 (ops ++ tw))).take ops.length).map (fun x => x.1.1)
      = (opItems 0 ops).map (NIt.std (some kR)) := by
    rw [List.map_take, hl, take_app_len _ _ _ hlen]
  have h2 : ((liftF R Ks L (some kR) hkR (opItems 0 (ops ++ tw))).drop ops.length).map (fun x => x.1.1)
      = (opItems (opsCtr 0 ops) tw).map (NIt.std (some kR)) := by
    rw [List.map_drop, hl, drop_app_len _ _ _ hlen]
  obtain ⟨n1, n2⟩ := RungChJ.newOps_chain (hinj := hinj) (hst := hst) H cR _ domain (some kR) hL hcR ops h1
  obtain ⟨f1', f2⟩ := hF
  have f1 : tM = (frOC domain (some kR) ops).run H := f1'
  have e : tM = ((jcNewOC (L := L) domain (some kR)).bind fun t0 => jOpsOC t0 ops).run H := f1'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f1]
    exact frOC_key H domain (some kR) ops
  · rw [e]
    exact n1
  · rw [h2, f1, frOC_counter]
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (n2 y hy)
    exact List.mem_map_of_mem (f2 q hq)

theorem opItems_map_pfx (f : TItem → NIt) (c : UInt64) (a b : List Op) :
    (opItems c a).map f <+: (opItems c (a ++ b)).map f := by
  rw [opItems_append, List.map_append]
  exact List.prefix_append _ _

/-- **A query of the pass is one of `Adv.bind`'s.** -/
theorem log_lift {α β : Type} (H : QB L → Dig) (Adv : OC (QB L) Dig (List (List UInt8)))
    (vOC : List (List UInt8) → OC (QB L) Dig α) (X : OC (QB L) Dig β) (h : Sub H X (vOC (Adv.run H))) :
    ∀ y ∈ (X.runLog H).2.map Prod.fst, y ∈ (OC.runLog H (Adv.bind vOC)).2.map Prod.fst := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
  refine List.mem_map_of_mem ?_
  rw [OC.runLog_bind]
  exact List.mem_append_right _ (h q hq)

end Chain

/-! ## 3. `TermW` at J's recording pass -/

section J

variable {L : ℕ} {ι PB FPj : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (S : Steps (ItF R Ks L)) (W : UInt64 → ℕ)
  (au : AuOC L) (domain : List UInt8) (kR : Dig) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx)
  (V : PublicInstance PB) (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
  (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag)
  (cfg : BlockCfg) (F : FirstOCTH L BlockSrc FPj) (o0 : JOut) (lo hi : ℕ → ℕ)
  (Adv : OC (QB L) Dig (List (List UInt8)))

/-- J's recording pass as a function of the wire. -/
noncomputable abbrev passJR (segs : List (List UInt8)) :=
  vOCJsTG au domain (some kR) hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F.toFirstOCT o0 segs

/-- **`TermW` AT J's RECORDING PASS** for a window whose heads are block `k`'s gated rung heads and whose start is at
least `1`. -/
theorem termW_J (hkR : Ks (some kR)) (hkO : Ks (some cfg.kOpen)) (hR : RmPins R) (hL : 256 ≤ L)
    (hLR : (startMsg domain).length ≤ L) (cR : ι) (hcR : st cR = (some kR, ⟨startMsg domain, hLR⟩))
    (hIn : ∀ a r s, (jBindOps a r ++ inOpsJ Vi p cx0 s).length ≤ 2 + (jIncPart p).len)
    (Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig
      (((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
        × List (List Op)))
    (k : Fin blocks) (w : JWin5) (sHd sEnt nH mH : ℕ)
    (hheads : ∀ a, Wd.heads w a = rungHdG R Ks S cfg.kOpen hkO W sHd sEnt nH mH (some kR) J nB lo hi o0 k.1 a)
    (hs1 : 1 ≤ Wd.s w) (H : QB L → Dig) :
    TermW R Ks st hinj hst S Wd (Adv.bind (passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0))
      cfg.kOpen cR lo hi k w H := by
  intro pre it post hh hs
  have hpre : pre ≠ [] := by
    rintro rfl
    rw [List.length_nil] at hs
    omega
  rw [hheads, OC.run_bind] at hh
  obtain ⟨hG, hh2⟩ := rungHdG_of R Ks S cfg.kOpen hkO W sHd sEnt nH mH (some kR) J nB lo hi o0 k.1 _ pre it post hh
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := hG
  have hP := pass_blk H domain (some kR) hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn decF
    J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F.toFirstOCT nB) o0 blocks decOut
    (Adv.run H) hIn k.1 k.2 hg2 hg3
  obtain ⟨a, pre', rfl⟩ := List.exists_cons_of_ne_nil hpre
  have hpf := gHdG_pfx S sHd sEnt nH mH (runHd R Ks L (some cfg.kOpen) hkO W
    (((passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (Adv.run H)).run H).2.getD k.1 []))
  unfold rungHd at hh2
  rw [hh2] at hpf
  rcases hP with h0 | ⟨fr, sc, tM, opsK, q1, q2, q3, q4, q5⟩
  · exfalso
    have h0' : ((passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (Adv.run H)).run H).2.getD
        k.1 [] = [] := h0
    rw [h0', runHd_nil R Ks (some cfg.kOpen) hkO W] at hpf
    exact List.cons_ne_nil _ _ (List.prefix_nil.mp hpf)
  have q3' : ((passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (Adv.run H)).run H).2.getD
      k.1 [] = ((jcTermOCHT au tags cfg F.toFirstOCT nB k.1 fr sc tM).run H).2 := q3
  rcases jcTermOCHT_hd H au tags cfg F nB k.1 fr sc tM with h4 | ⟨d, r, rest, hd, hr, h4⟩
  · exfalso
    rw [q3', h4, runHd_nil R Ks (some cfg.kOpen) hkO W] at hpf
    exact List.cons_ne_nil _ _ (List.prefix_nil.mp hpf)
  have hcap : sc.2.1.length + sc.2.2.length ≤ nB k.1 := by
    by_contra hc
    have h5 : ((jcTermOCHT au tags cfg F.toFirstOCT nB k.1 fr sc tM).run H).2 = [] := by
      unfold jcTermOCHT
      rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
      rfl
    rw [h5] at h4
    cases h4
  obtain ⟨hB, hC⟩ := jcTermOCHT_sub H au tags cfg F.toFirstOCT nB k.1 fr sc tM hcap d hd r hr
  -- the head
  rw [q3', h4] at hpf
  obtain ⟨it1, h1, h2⟩ := runHd_head R Ks (some cfg.kOpen) hkO W _ _ rest
    (parent_fits R L hR hL (some cfg.kOpen) ((jcContextOC (L := L) cfg.kOpen cfg.later r.2.1).run H))
  have ha : a = it1 := by
    obtain ⟨u, hu⟩ := hpf
    unfold parentOp at hu
    rw [← hu, List.cons_append, List.cons_append, List.getElem?_cons_zero] at h1
    exact Option.some.inj h1
  subst ha
  -- the run chain
  set ops := opsK ++ (jStageOps k.1 (V.blockDigest k.1) ++ jcPreOps J (fun _ => 23) k.1 fr) with hops
  set tw := jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((jcTermOCHT au tags cfg F.toFirstOCT nB k.1 fr sc tM).run
    H).1 with htw
  have hsnap : ((passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (Adv.run H)).run
      H).1.2.1.getD k.1 [] = ops ++ tw := by
    have q2' : ((passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (Adv.run H)).run
        H).1.2.1.getD k.1 [] = opsK ++ (jStageOps k.1 (V.blockDigest k.1) ++ (jcPreOps J (fun _ => 23) k.1 fr ++ tw)) :=
      q2
    rw [q2', hops]
    simp only [List.append_assoc]
  have hjo : ((passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (Adv.run H)).run
      H).1.1.1.getD k.1 o0 = ((opsK ++ jStageOps k.1 (V.blockDigest k.1), fr.2), fr.1) := q1
  rw [hsnap] at hg4 hg5
  rw [hjo] at hg1
  obtain ⟨c1, c2, c3, c4⟩ := runChain_of_fa (hinj := hinj) (hst := hst) H cR domain kR hkR hLR hcR ops tw hg5 tM _ q4
  have hlog : ∀ (β : Type) (X : OC (QB L) Dig β), Sub H X (vSingOCT domain (some kR) hdr (inOpsJ Vi p cx0)
      (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn decF
      (jcBlkOCT J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F.toFirstOCT nB)) o0
      blocks decOut (Adv.run H)) →
      ∀ y ∈ (X.runLog H).2.map Prod.fst, y ∈ (OC.runLog H (Adv.bind (passJR au domain kR hdr Vi p cx0 V decIn decF
        decOut J nB d0 tags cfg F o0))).2.map Prod.fst :=
    fun β X hX => log_lift H Adv _ X hX
  have hT := sub_trans H hB q5
  have hTC := sub_trans H hC q5
  have htwE : tw = (bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ++ List.replicate (sc.2.1.length + sc.2.2.length)
      Op.squeeze) ++ [.absorb (ascii "b6b-checked-tower-terminal")
        ((jcTermOCHT au tags cfg F.toFirstOCT nB k.1 fr sc tM).run H).1.state.toList,
      .absorb (ascii "b6b-checked-tower-draws") (le64 ((jcTermOCHT au tags cfg F.toFirstOCT nB k.1 fr sc tM).run
        H).1.counter)] := rfl
  refine ⟨a, cfg.later, r, tM, kR, fr.1.aRoot, fr.1.hRoot, sc.2.1, sc.2.2, cfg.allowZero,
    liftF R Ks L (some kR) hkR (opItems 0 (ops ++ tw)), ops.length, flatMap_items_head S a pre', h2, hr, c1, c2, ?_,
    fun y hy => hlog _ _ (fun q hq => hq) y (c4 y hy), hlog _ _ hT, hlog _ _ hTC,
    ctx_fits R L hR hL (some cfg.kOpen) cfg.later r.2.1, anchor_fits R L hR hL (some cfg.kOpen) kR r.1, ?_, ?_⟩
  · refine List.IsPrefix.trans ?_ c3
    rw [htwE]
    exact opItems_map_pfx _ _ _ _
  · rw [hops]
    simp only [List.length_append, jStageOps_length] at hg1 ⊢
    omega
  · have hl := jTowerOps_length fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2
      ((jcTermOCHT au tags cfg F.toFirstOCT nB k.1 fr sc tM).run H).1
    rw [← htw] at hl
    simp only [List.length_append] at hg4
    omega

/-- **`RungTr` AT J's RECORDING PASS** on every rung window (`iP = 0`, `iA = 1`, the parent's keyed label) whose heads
are block `k`'s gated rung heads and whose start is at least `1`. -/
theorem rungTr_J (hkR : Ks (some kR)) (hkO : Ks (some cfg.kOpen)) (hR : RmPins R) (hL : 256 ≤ L)
    (hLR : (startMsg domain).length ≤ L) (cR : ι) (hcR : st cR = (some kR, ⟨startMsg domain, hLR⟩))
    (hIn : ∀ a r s, (jBindOps a r ++ inOpsJ Vi p cx0 s).length ≤ 2 + (jIncPart p).len)
    (off : Option Dig → UInt64) (cT cA cP : ι)
    (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcP : st cP = (some cfg.kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcA : st cA = (some cfg.kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (f : ℕ) (hf4 : 4 ≤ f) (hfk : ∀ k : Fin blocks, hi k.1 ≤ f)
    (Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig
      (((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
        × List (List Op)))
    (hheads : ∀ (k : Fin blocks) (j : JBW8), (j = .first ∨ j = .later) → ∃ sHd sEnt nH mH : ℕ,
      ∀ a, Wd.heads (.inr (k, j)) a = rungHdG R Ks S cfg.kOpen hkO W sHd sEnt nH mH (some kR) J nB lo hi o0 k.1 a)
    (hs1 : ∀ (k : Fin blocks) (j : JBW8), (j = .first ∨ j = .later) → 1 ≤ Wd.s (.inr (k, j))) :
    ∀ (k : Fin blocks) (j : JBW8), (j = .first ∨ j = .later) → ∀ H,
      RungTr R Ks off st hinj hst S Wd (Adv.bind (passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg
        F o0)) 0 1 f (keyBytes (some cfg.kOpen) ++ ascii "b6b-native-rung-parent") cR cT cA cP lo hi k (.inr (k, j))
        H := by
  intro k j hj H
  obtain ⟨sHd, sEnt, nH, mH, hh⟩ := hheads k j hj
  exact rungTr_of_termW R Ks off st hinj hst S Wd _ cfg.kOpen cR lo hi hkO cT cA cP hLP hcP hLA hcA f hf4 k (hfk k)
    _ H (termW_J R Ks st hinj hst S W au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 lo hi Adv
      hkR hkO hR hL hLR cR hcR hIn Wd k _ sHd sEnt nH mH hh (hs1 k j hj) H)

/-- **THE BUNDLE'S `hcovL` AT J's RECORDING PASS**: from `WinOK` on every window, the rung windows' root `cT`, and
their heads gated (`rungHdG`) with start at least `1`, at `iP = 0`, `iA = 1` and the parent's keyed label. -/
theorem hcovL_JG (hkR : Ks (some kR)) (hkO : Ks (some cfg.kOpen)) (hR : RmPins R) (hL : 256 ≤ L)
    (hLR : (startMsg domain).length ≤ L) (cR : ι) (hcR : st cR = (some kR, ⟨startMsg domain, hLR⟩))
    (hIn : ∀ a r s, (jBindOps a r ++ inOpsJ Vi p cx0 s).length ≤ 2 + (jIncPart p).len)
    (off : Option Dig → UInt64) (cT cA cP : ι)
    (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcP : st cP = (some cfg.kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcA : st cA = (some cfg.kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (f : ℕ) (hf4 : 4 ≤ f) (hfk : ∀ k : Fin blocks, hi k.1 ≤ f)
    (Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig
      (((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
        × List (List Op)))
    (hheads : ∀ (k : Fin blocks) (j : JBW8), (j = .first ∨ j = .later) → ∃ sHd sEnt nH mH : ℕ,
      ∀ a, Wd.heads (.inr (k, j)) a = rungHdG R Ks S cfg.kOpen hkO W sHd sEnt nH mH (some kR) J nB lo hi o0 k.1 a)
    (hs1 : ∀ (k : Fin blocks) (j : JBW8), (j = .first ∨ j = .later) → 1 ≤ Wd.s (.inr (k, j)))
    (chs : (((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
        × List (List Op)) → List (ι × List (ItF R Ks L)))
    (εw : JWin5 → ℝ≥0∞) (nw : JWin5 → ℕ) (hok : ∀ w, WinOK (forestJ R Ks L st hinj hst) S Wd (εw w) (nw w) w)
    (hroot : ∀ (k : Fin blocks) (j : JBW8), (j = .first ∨ j = .later) → Wd.root (.inr (k, j)) = cT) :
    ∀ w (H : QB L → Dig) (P : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L))
      (pre : List (ItF R Ks L)) (it : ItF R Ks L) (post : List (ItF R Ks L)),
      ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (OC.runLog H (runF (forestJ R Ks L st hinj hst) S
        (Adv.bind (passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0)) chs)).2 →
      NoCollL (OC.runLog H (runF (forestJ R Ks L st hinj hst) S
        (Adv.bind (passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0)) chs)).2 →
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (Adv.bind (passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0)))
        = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom H [] (pre.flatMap S.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: (OC.runLog H (runF (forestJ R Ks L st hinj hst) S
        (Adv.bind (passJR au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0)) chs)).2 →
      (wdCT Wd (fun k => ctInWR (forestJ R Ks L st hinj hst) (toTFK R Ks L off) 0 1 f
        (keyBytes (some cfg.kOpen) ++ ascii "b6b-native-rung-parent") cR lo hi k.1)).inW w P τ :=
  hcovL_J R Ks off st hinj hst S Wd _ 0 1 f _ cR cT cA cP lo hi chs εw nw hok hroot
    (rungTr_J R Ks st hinj hst S W au domain kR hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 lo hi Adv hkR hkO
      hR hL hLR cR hcR hIn off cT cA cP hLP hcP hLA hcA f hf4 hfk Wd hheads hs1)

end J

/-! ## Non-vacuity -/

section NonVac

/-- An output with no `JOut`, no per-block operations and no records. -/
def fxOutG : ((List JOut × Unit) × List (List Op) × List Op) × List (List Op) := ((([], ()), [], []), [])

/-- **Witness**: the empty output meets the gate at `lo = 0`, `hi = 2` (block `0`, empty default `JOut`). -/
theorem fxGate_ok : GateR (L := 64) (fun _ => false) none (fun _ => ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep.ncJP)
    (fun _ => 1000) (fun _ => 0) (fun _ => 2) ((([] : List Op), none), Replay.ncCore) 0 fxOutG := by
  refine ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, le_refl _, ?_⟩
  · decide +kernel
  · intro t ht
    cases ht

/-- **Failure fixture**: at `lo 0 = 1` the empty output fails the gate. -/
theorem fxGate_fail : ¬ GateR (L := 64) (fun _ => false) none
    (fun _ => ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep.ncJP) (fun _ => 1000) (fun _ => 1) (fun _ => 2)
    ((([] : List Op), none), Replay.ncCore) 0 fxOutG := by
  rintro ⟨h, -⟩
  cases h

/-- The component's non-vacuity (gate convention): the empty output meets the gate at `lo 0 = 0` and fails it at
`lo 0 = 1`, so the gate is satisfiable and load-bearing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ((List JOut × Unit) × List (List Op) × List Op) × List (List Op)
  premises o := o = fxOutG
  honestAccepts o := GateR (L := 64) (fun _ => false) none (fun _ => ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep.ncJP)
      (fun _ => 1000) (fun _ => 0) (fun _ => 2) ((([] : List Op), none), Replay.ncCore) 0 o
    ∧ ¬ GateR (L := 64) (fun _ => false) none (fun _ => ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep.ncJP)
      (fun _ => 1000) (fun _ => 1) (fun _ => 2) ((([] : List Op), none), Replay.ncCore) 0 o

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxOutG, rfl, fxGate_ok, fxGate_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ
