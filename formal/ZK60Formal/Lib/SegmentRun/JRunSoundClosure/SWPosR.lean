/-
Profile J v2 (D109), the S bundle's `hposN` (the coordinator's session-21 item 1), part 1: **the replay parts of the
final pass ask only replayed steps**, and the listing bridge. The final pass `RDSe2.vOCSE2` logs S's recording pass
`vOCS`, then the run replay `repE` (its first `nE` extended operations from a fresh keyed transcript), then the block
chains' replays `repL … (towRecs …)` (each tower record from a fresh transcript at `dT`, then the anchor and plan
starts). Here:

* generic: `ExtL` (every listed chain's items extend to a chain of the same root in another listing), **`repAt_ext`**,
  **`posOK_ext`**, **`posN_ext`** (a replayed step stays one along such an extension: the bridge from the recording
  pass's own run listing to the bundle's), **`posN_append`** (two log segments: the counts add);
* on J's forest: **`rep1_posN`** (a fresh transcript and the first `n` of operations whose items begin a listed chain
  of the root it starts: `PosN 0`), **`repL_posN`** (a list of such replays), **`pfx_trI_runHd`** (when the
  operations parse with the rule and fit, and number at most `ℓ`, the items of every prefix begin the cut run-chain
  heads `trI ℓ (runHd …)`);
* at the final pass: **`repE_posN`** (the run replay at the run root's listing `hRSE2`), **`towR_posN`** (the block
  chains' replays at the tower listings `hTSE2 … k`, the anchor and plan starts at ANY listed chain of their roots), and
  **`hposN_red`**: `PosN n` of the final pass's log follows from `PosN n` of the recording pass's log alone.

Named premises (none carries a conclusion): the run and tower records parse with the rule and fit (at S: `RDPa.hpar_S`,
`RDPb.hfit_SR`, `SWTwS.hparT_SE2`, `SWTwS.hfitT_SE2`), they number at most the cut `ℓ` (at S: `RDOc.vOCS_opsELenS`),
the roots' start queries and the listing's members (at S: `ForestJT.stT` by `rfl`, `RepJ.repJ_memR` / `_memT` /
`_memA` / `_memP`). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RDSe2`'s (an output's block chains' list carries `26 + 2` replays;
failure control: `26 + 2 ≠ 26`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSe2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosR

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b.TowerExec (NIt NItB)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd heads_lp_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (trI pfx_trI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InvR (trp_newP trp_opsP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK posOK_append shiftX card_shiftX_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN trp_bind posN_bind posN_ret posN_mono)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (repL towRecs vOCSE2 vOCSE2_log vOCSE2_run hRSE2 hTSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS opsE repE vOCSE vOCSE_log vOCSE_run)

/-! ## 1. The listing bridge and the log algebra (generic) -/

section Gen

variable {ι It Q D : Type} [DecidableEq Q] [DecidableEq D] (C : ChainEncF ι It Q D) (S : Steps It) (H : Q → D)

/-- **The listing `rep'` extends `rep`**: each chain of `rep` has a chain of the same root in `rep'` whose items begin
with its items. -/
def ExtL (rep rep' : List (ι × List It)) : Prop :=
  ∀ c hds, (c, hds) ∈ rep → ∃ hds', (c, hds') ∈ rep' ∧ hds.flatMap S.items <+: hds'.flatMap S.items

/-- **A replayed step stays one along an extension of the listing.** -/
theorem repAt_ext {rep rep' : List (ι × List It)} (hE : ExtL S rep rep') {P : List (Q × D)} {y : Q}
    (h : RepAt C S H rep P y) : RepAt C S H rep' P y := by
  obtain ⟨j, c, hds, m, it, hj, hit, hy, hpre⟩ := h
  obtain ⟨hds', hm', r, hr⟩ := hE c hds (List.mem_of_getElem? hj)
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp hm'
  have hlt : m < (hds.flatMap S.items).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hit
    cases hit
  have htk : (hds'.flatMap S.items).take m = (hds.flatMap S.items).take m := by
    rw [← hr, List.take_append_of_le_length hlt.le]
  refine ⟨j', c, hds', m, it, hj', ?_, ?_, ?_⟩
  · rw [← hr, List.getElem?_append_left hlt]
    exact hit
  · rw [htk]
    exact hy
  · rw [htk]
    exact hpre

theorem posOK_ext {rep rep' : List (ι × List It)} (hE : ExtL S rep rep') {X : Finset ℕ} {P LV : List (Q × D)}
    (h : PosOK C S H rep X P LV) : PosOK C S H rep' X P LV := fun t e he =>
  (h t e he).imp_right (Or.imp_right (repAt_ext C S H hE))

end Gen

section GenL

variable {ι It : Type} {L : ℕ} (C : ChainEncF ι It (QB L) Dig) (S : Steps It) (H : QB L → Dig)

theorem posN_ext {rep rep' : List (ι × List It)} (hE : ExtL S rep rep') {n : ℕ} {P LV : List (QB L × Dig)}
    (h : PosN C S H rep n P LV) : PosN C S H rep' n P LV := by
  obtain ⟨X, hX, hp⟩ := h
  exact ⟨X, hX, posOK_ext C S H hE hp⟩

/-- **Two log segments**: the counted positions add. -/
theorem posN_append {rep : List (ι × List It)} {n1 n2 : ℕ} {P L1 L2 : List (QB L × Dig)}
    (h1 : PosN C S H rep n1 P L1) (h2 : PosN C S H rep n2 (P ++ L1) L2) : PosN C S H rep (n1 + n2) P (L1 ++ L2) := by
  obtain ⟨X1, c1, p1⟩ := h1
  obtain ⟨X2, c2, p2⟩ := h2
  exact ⟨X1 ∪ shiftX L1.length X2,
    (Finset.card_union_le _ _).trans (add_le_add c1 ((card_shiftX_le _ _).trans c2)), posOK_append C S H p1 p2⟩

end GenL

/-! ## 2. Replays on J's forest -/

section Forest

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **ONE FRESH-START REPLAY ASKS ONLY REPLAYED STEPS**: the fresh transcript at a root's start, then the first `n`
operations whose items begin a listed chain of that root. -/
theorem rep1_posN (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (domain : List UInt8) (key : Option Dig)
    (hL : (startMsg domain).length ≤ L) (hcst : st c = (key, ⟨startMsg domain, hL⟩)) (n : ℕ) (ops : List Op)
    (hl : (opItems 0 (ops.take n)).map (NIt.std key) <+: (hds.flatMap S.items).map (fun x => x.1.1))
    (P : List (QB L × Dig)) :
    PosN (forestJ R Ks L st hinj hst) S H rep 0 P
      (((jcNewOC (L := L) domain key).bind fun t => jcOpsN n t ops).runLog H).2 :=
  (trp_bind (forestJ R Ks L st hinj hst) S H rep (jcNewOC (L := L) domain key) (fun t => jcOpsN n t ops)
    (trp_newP (st := st) (hinj := hinj) (hst := hst) S H rep c hds hc domain key hL hcst P)
    (fun P' t ht => trp_opsP S H rep c hds key P' t [] (ops.take n) ht (by rw [List.nil_append]; exact hl))).1

/-- **A LIST OF FRESH-START REPLAYS ASKS ONLY REPLAYED STEPS**, each at a listed chain of the root it starts. -/
theorem repL_posN (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (key : Option Dig)
    (n : ℕ) : ∀ (xs : List (List UInt8 × List Op)) (P : List (QB L × Dig)),
      (∀ x ∈ xs, ∃ (c : ι) (hds : List (ItF R Ks L)) (hL : (startMsg x.1).length ≤ L), (c, hds) ∈ rep
        ∧ st c = (key, ⟨startMsg x.1, hL⟩)
        ∧ (opItems 0 (x.2.take n)).map (NIt.std key) <+: (hds.flatMap S.items).map (fun y => y.1.1)) →
      PosN (forestJ R Ks L st hinj hst) S H rep 0 P ((repL (L := L) key n xs).runLog H).2
  | [], P, _ => posN_ret (forestJ R Ks L st hinj hst) S H rep 0 P ()
  | x :: xs, P, hx => by
    obtain ⟨c, hds, hL, hc, hcst, hl⟩ := hx x List.mem_cons_self
    have h1 := rep1_posN (hinj := hinj) (hst := hst) S H rep c hds hc x.1 key hL hcst n x.2 hl P
    have h2 := repL_posN S H rep key n xs
      (P ++ (((jcNewOC (L := L) x.1 key).bind fun t => jcOpsN n t x.2).runLog H).2)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    exact posN_bind (forestJ R Ks L st hinj hst) S H rep _ (fun _ => repL key n xs) h1 h2

/-- **The cut run-chain heads begin with the items of every prefix** of operations that parse with the rule, fit,
and number at most the cut. -/
theorem pfx_trI_runHd (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (ℓ : ℕ) (k : Option Dig) (hk : Ks k) (ops pre : List Op) (hpre : pre <+: ops)
    (hpar : ∃ Z : List Link.Stp, Link.stpsOps Z = ops ∧ Link.StpOK (fun c => Wf (c + off k)) 0 Z)
    (hfit : ∀ t ∈ opItems 0 ops, (NIt.std k t).Fits R L) (hlen : ops.length ≤ ℓ) :
    (opItems 0 pre).map (NIt.std k)
      <+: ((trI (stepsF R Ks L off Wf hWf hW64) ℓ (runHd R Ks L k hk (fun c => Wf (c + off k)) ops)).flatMap
        (stepsF R Ks L off Wf hWf hW64).items).map (fun y => y.1.1) := by
  obtain ⟨Z, hZ, hok⟩ := hpar
  have hh := heads_lp_pfx R Ks L k hk (fun c => Wf (c + off k)) ops Z hok ⟨[], by rw [List.append_nil, hZ]⟩
  have hi := RunHd.heads_items R Ks L off Wf hWf hW64 k hk 0 Z hok (by rw [hZ]; exact hfit)
  rw [hZ] at hi
  have hlenI : ((liftF R Ks L k hk (Link.stpHeads 0 Z)).flatMap (stepsF R Ks L off Wf hWf hW64).items).length
      = ops.length := by
    have h := congrArg List.length hi
    rw [List.length_map, List.length_map, opItems_length] at h
    exact h
  have ht := pfx_trI (stepsF R Ks L off Wf hWf hW64) ℓ hh (by rw [hlenI]; exact hlen)
  have hit := (CBPfx.items_pfx (stepsF R Ks L off Wf hWf hW64) ht).map (fun y : ItF R Ks L => y.1.1)
  rw [hi] at hit
  obtain ⟨r, rfl⟩ := hpre
  rw [opItems_append, List.map_append] at hit
  exact (List.prefix_append _ _).trans hit

end Forest

/-! ## 3. At the final pass -/

section AtSE

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS vOCS)

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0) (Lq : ℕ)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
  (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
variable (Rm : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (ℓ : ℕ) (hk : Ks cfg.key) (hkO : Ks (some kO))
variable {ι : Type} {st : ι → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- The final pass's run operations are the extended operations of the recording pass. -/
theorem ropsS_SE2 (G : QB Lq → Dig) :
    ropsS ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).run G)
      = opsE cfg (Adv.run G).1.verdict ((vOCS Lq cfg sJ decOut d0 o0 (Adv.run G)).run G) := by
  rw [vOCSE2_run, vOCSE_run]
  rfl

/-- **THE RUN REPLAY ASKS ONLY REPLAYED STEPS** of the run root's listing `hRSE2`, when the extended operations parse
with the rule, fit, and number at most the cut `ℓ`. -/
theorem repE_posN (cR : ι) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hcst : st cR = (cfg.key, ⟨startMsg cfg.domain, hL⟩)) (rep : List (ι × List (ItF Rm Ks Lq))) (G : QB Lq → Dig)
    (hc : (cR, hRSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv Rm Ks off Wf hWf hW64 ℓ hk G) ∈ rep)
    (hpar : ∃ Z : List Link.Stp,
      Link.stpsOps Z = opsE cfg (Adv.run G).1.verdict ((vOCS Lq cfg sJ decOut d0 o0 (Adv.run G)).run G)
      ∧ Link.StpOK (fun c => Wf (c + off cfg.key)) 0 Z)
    (hfit : ∀ t ∈ opItems 0 (opsE cfg (Adv.run G).1.verdict ((vOCS Lq cfg sJ decOut d0 o0 (Adv.run G)).run G)),
      (NIt.std cfg.key t).Fits Rm Lq)
    (hlen : (opsE cfg (Adv.run G).1.verdict ((vOCS Lq cfg sJ decOut d0 o0 (Adv.run G)).run G)).length ≤ ℓ)
    (P : List (QB Lq × Dig)) :
    PosN (forestJ Rm Ks Lq st hinj hst) (stepsF Rm Ks Lq off Wf hWf hW64) G rep 0 P
      ((repE cfg Lq nE (Adv.run G).1.verdict ((vOCS Lq cfg sJ decOut d0 o0 (Adv.run G)).run G)).runLog G).2 := by
  unfold hRSE2 at hc
  rw [ropsS_SE2] at hc
  have hl := pfx_trI_runHd (R := Rm) off Wf hWf hW64 ℓ cfg.key hk _ _ (List.take_prefix nE _) hpar hfit hlen
  unfold repE
  exact rep1_posN (hinj := hinj) (hst := hst) _ G rep cR _ hc cfg.domain cfg.key hL hcst nE _ hl P

/-- **THE BLOCK CHAINS' REPLAYS ASK ONLY REPLAYED STEPS**: each tower record at block `k`'s tower listing `hTSE2 … k`
(the record parses with the rule, fits and numbers at most `ℓ`), the anchor and plan starts at any listed chain of
their roots. -/
theorem towR_posN (cT cA cP : ι) (rep : List (ι × List (ItF Rm Ks Lq))) (G : QB Lq → Dig)
    (hLT : (startMsg dT).length ≤ Lq) (hcT : st cT = (some kO, ⟨startMsg dT, hLT⟩))
    (hLA : (startMsg dA).length ≤ Lq) (hcA : st cA = (some kO, ⟨startMsg dA, hLA⟩))
    (hLP : (startMsg dP).length ≤ Lq) (hcP : st cP = (some kO, ⟨startMsg dP, hLP⟩))
    (hT : ∀ k, k < blocks →
      (cT, hTSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv Rm Ks off Wf hWf hW64 ℓ hkO G k) ∈ rep)
    (hA : ∃ hds, (cA, hds) ∈ rep) (hP : ∃ hds, (cP, hds) ∈ rep)
    (hpar : ∀ k, ∃ Z : List Link.Stp,
      Link.stpsOps Z = ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).run G).2.getD k []
      ∧ Link.StpOK (fun c => Wf (c + off (some kO))) 0 Z)
    (hfit : ∀ k, ∀ t ∈ opItems 0 (((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).run G).2.getD k []),
      (NIt.std (some kO) t).Fits Rm Lq)
    (hlen : ∀ k, (((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).run G).2.getD k []).length ≤ ℓ)
    (P : List (QB Lq × Dig)) :
    PosN (forestJ Rm Ks Lq st hinj hst) (stepsF Rm Ks Lq off Wf hWf hW64) G rep 0 P
      ((repL (L := Lq) (some kO) nT
        (towRecs dT dA dP ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).run G))).runLog G).2 := by
  rw [← vOCSE2_run cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G) G]
  refine repL_posN (hinj := hinj) (hst := hst) _ G rep (some kO) nT _ P ?_
  intro x hx
  unfold towRecs at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hx
    have hkb := List.mem_range.mp hk'
    refine ⟨cT, _, hLT, hT k hkb, hcT, ?_⟩
    unfold hTSE2
    exact pfx_trI_runHd (R := Rm) off Wf hWf hW64 ℓ (some kO) hkO _ _ (List.take_prefix nT _) (hpar k) (hfit k)
      (hlen k)
  · rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨hds, hm⟩ := hA
      exact ⟨cA, hds, hLA, hm, hcA, by dsimp only; rw [List.take_nil]; exact List.nil_prefix⟩
    · rcases List.mem_singleton.mp hx with rfl
      obtain ⟨hds, hm⟩ := hP
      exact ⟨cP, hds, hLP, hm, hcP, by dsimp only; rw [List.take_nil]; exact List.nil_prefix⟩

/-- **`hposN` REDUCES TO THE RECORDING PASS**: `PosN n` of the final pass's log after a prefix `P`, from `PosN n` of
the recording pass's log and the two replay parts' `PosN 0`. -/
theorem hposN_red (rep : List (ι × List (ItF Rm Ks Lq))) (G : QB Lq → Dig) (n : ℕ) (P : List (QB Lq × Dig))
    (h0 : PosN (forestJ Rm Ks Lq st hinj hst) (stepsF Rm Ks Lq off Wf hWf hW64) G rep n P
      ((vOCS Lq cfg sJ decOut d0 o0 (Adv.run G)).runLog G).2)
    (hE : PosN (forestJ Rm Ks Lq st hinj hst) (stepsF Rm Ks Lq off Wf hWf hW64) G rep 0
      (P ++ ((vOCS Lq cfg sJ decOut d0 o0 (Adv.run G)).runLog G).2)
      ((repE cfg Lq nE (Adv.run G).1.verdict ((vOCS Lq cfg sJ decOut d0 o0 (Adv.run G)).run G)).runLog G).2)
    (hR : PosN (forestJ Rm Ks Lq st hinj hst) (stepsF Rm Ks Lq off Wf hWf hW64) G rep 0
      (P ++ ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).runLog G).2)
      ((repL (L := Lq) (some kO) nT
        (towRecs dT dA dP ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).run G))).runLog G).2) :
    PosN (forestJ Rm Ks Lq st hinj hst) (stepsF Rm Ks Lq off Wf hWf hW64) G rep n P
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).runLog G).2 := by
  have h1 := posN_append (forestJ Rm Ks Lq st hinj hst) (stepsF Rm Ks Lq off Wf hWf hW64) G h0 hE
  rw [← vOCSE_log] at h1
  have h2 := posN_append (forestJ Rm Ks Lq st hinj hst) (stepsF Rm Ks Lq off Wf hWf hW64) G h1 hR
  rw [← vOCSE2_log] at h2
  exact posN_mono _ _ _ _ (by omega) h2

end AtSE

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RDSe2.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RDSe2.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosR
