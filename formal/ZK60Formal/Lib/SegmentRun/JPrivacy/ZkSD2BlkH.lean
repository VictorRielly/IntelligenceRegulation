/-
Route (b1), D110, piece [D], `D2`: the block segments' code-checked premises from an accepted run, and the HOST slots
(`2`, `14`-`18`) of every block: the host identity `hsumH` at every admissible input and every Level-1 coin, with
host coefficients read from the answers.

A host slot's definition carries the hosted slots and their coefficients (`df.hosted`); its unmasked polynomial's cube
sum is the coefficient-weighted sum of the hosted slots' cube sums at the SAME history (the legacy
`blkU1_host_cubeSum_eq_hosted` on the records of the answer-read draws). The coefficients are code values read from
the answers alone (`define` on the answer-read history), and do not depend on the verdict: J's block parameters read
only the instance's tag, IO rows, opening check and statement (`mid_vd`).

* **`blk_premises_of_jAccepts`**: the block guard and `define` success at every block from `jAccepts .. v`;
* `blkBga_beta_canon`, `mid_vd`, `blkDfU_vd`, `mid_define`;
* `mkRec`, `mkRecs`, `histOf_mkRecs`, `spSum_take`, **`host_cube_legacy`** (the legacy host identity on answer-read
  draws), **`blk_host_cube`** (at the normal form `pJV`), **`jBlk_host_cube`** (at J's own block parameters, under the
  code's block guard);
* `loopDr_take`, `loopDr_getD`, `loopDr_length`, **`blkPolyL1_host`** (the host identity of `blkPolyL1` at every input
  and Level-1 coin);
* `νBlkOf` (the host coefficients read from the answers), `blkFL1` (segment form, cast to `shdP_L2Spec (k + 1)`),
  `cubeSum_castN`, **`blkFL1_hsumH`** (the `hsumH` field of every block segment).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): slot `2` is a host in the code's kinds and in the segment kinds;
failure control (`nonVacuity_discriminates`): slot `3` is not a host.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2BlkG
import ZK60Formal.Lib.SegmentRun.JHonest.BlkHostJ
import ZK60Formal.HonestShieldU1ZKProgHelpers

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand blkU1SlotPolyK blkU1AlphaBad shdU1_layer shdU1_blkPub
  shdU1_blk_hosted_spec blkU1_host_cubeSum_eq_hosted blkU1_hosted_align)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Block (BlockPublic)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance CompactBlockCoins)
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (csG blkRdJ blk_poly_eq)
open ZK60.Lib.SegmentRun.JHonest.BlkGhostJ (ghostBlkRnd tbE)
open ZK60.Lib.SegmentRun.JHonest.BlkHostJ (blkPoly_eq_polyS)
open ZK60.Lib.SegmentRun.JHonest.BlkTabBridgeJ (blkU1AlphaBad_false_of_tab)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 jPkR maskFieldR pcsFieldR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic jBlkBase JAdmInput verdictOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (blkBga)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (DefOk loopDf loopDf_spec loopHist loopDr slotDr)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (withV slotPolynomial_withV)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkV (jPkR_withV)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg dInst_stmt admOf verdictOf_admOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkF (pJV blk_lt jMid_eq jMid_withV jMid_endpointLogN)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg segOf_ns blkBgaU blkB0 blkHistU blkDfU blkPolyL1 blkN_eq
  blkBga_canon pairAt)

/-! ## 1. The block premises from an accepted run -/

section Acc

open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- **The code-checked block premises from `jAccepts .. v`**: at every verdict with an admissible input and every block,
the code's block guard is false and `define` succeeds at all `23` slots on the answer-read histories. -/
theorem blk_premises_of_jAccepts (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hR : ShieldU1Run R)
    (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (vd : ℕ) (e : AdmissibleFor R vd) (k : Fin blocks) :
    shieldBad (dInstStatic cfg vd) k (blkBgaU (extend v) k) = false ∧
      ∀ j, j < 23 → DefOk ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) (extend v)
        (blkBgaU (extend v) k).1 (blkBgaU (extend v) k).2.1 (blkBgaU (extend v) k).2.2 [] (blkB0 k) 0 j := by
  have hv := verdictOf_admOf e
  have hc := ((ZkSD2Run.jAccepts_checks Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v hacc (admOf e)
    default).2.1 k).1
  have hd := (ZkSD2Def.jAccepts_defs Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v hacc (admOf e)
    default).2.1 k
  rw [hv] at hc hd
  exact ⟨hc, hd⟩

end Acc

/-! ## 2. Small facts -/

theorem blkBga_beta_canon (tidA tidM : ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge.JTreeId) (u : ℕ → Dig)
    (base : ℕ) : (blkBga tidA tidM u base).1.Canon := by
  simp only [blkBga, ZK60.Lib.SegmentRun.JPrivacy.B1StageProg.bgaOfList]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  exact challengeFp2Of_canon _

section Cfg

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- J's block parameters do not depend on the verdict. -/
theorem mid_vd (vd : ℕ) (k : Fin blocks) : (incCfg cfg vd).middle k = (incCfg cfg 0).middle k :=
  (jMid_eq (dInstStatic cfg vd) k).trans (jMid_eq (dInstStatic cfg 0) k).symm

/-- The answer-read block definitions do not depend on the verdict. -/
theorem blkDfU_vd (vd : ℕ) (u : ℕ → Dig) (k : Fin blocks) (t : ℕ) : blkDfU cfg vd u k t = blkDfU cfg 0 u k t := by
  unfold blkDfU
  rw [mid_vd cfg vd k]

end Cfg

/-- J's block `define` at any log is the legacy `shdU1_Pk0`'s (one-sided). -/
theorem mid_define (P : ShieldInstance) (k : Fin blocks) (e : ℕ) :
    (atLog ((shieldConfigR lrV2 P).middle k) e).define =
      (shdU1_Pk0 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).define := by
  rw [jMid_eq, jPkR_withV lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val]
  rfl

/-! ## 3. The host identity on answer-read draws (generic) -/

/-- A record carrying only define draws. -/
def mkRec (dr : List Fp2) : SlotRec := ⟨dr, Fp2.zero, Fp2.zero, Fp2.zero, [], [], [], Fp2.zero⟩

/-- The records of a list of define draws. -/
def mkRecs (drs : List (List Fp2)) : List SlotRec := drs.map mkRec

theorem histOf_mkRecs (b g a : Fp2) (drs : List (List Fp2)) : histOf b g a (mkRecs drs) = ⟨b, g, a, drs⟩ := by
  unfold histOf mkRecs
  rw [List.map_map]
  show Hist.mk b g a (drs.map fun x => x) = _
  rw [List.map_id']

theorem mkRecs_take (drs : List (List Fp2)) (j : ℕ) : (mkRecs drs).take j = mkRecs (drs.take j) := by
  unfold mkRecs
  rw [List.map_take]

theorem mkRecs_get (drs : List (List Fp2)) (j : ℕ) (r : SlotRec) (h : (mkRecs drs)[j]? = some r) :
    j < drs.length ∧ r = mkRec (drs.getD j []) := by
  unfold mkRecs at h
  rw [List.getElem?_map] at h
  rcases hd : drs[j]? with _ | d <;> rw [hd] at h
  · cases h
  · obtain ⟨hj, hdj⟩ := List.getElem?_eq_some_iff.mp hd
    refine ⟨hj, ?_⟩
    rw [List.getD_eq_getElem _ _ hj, hdj]
    exact (Option.some.inj h).symm

theorem mkRecs_get_lt (drs : List (List Fp2)) (j : ℕ) (hj : j < drs.length) :
    (mkRecs drs)[j]? = some (mkRec (drs.getD j [])) := by
  unfold mkRecs
  rw [List.getElem?_map, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
  rfl

/-- A slot's unmasked sum reads only the records up to it. -/
theorem spSum_take {K : Type} [Field K] [Algebra GF K] (P : BlockParams)
    (Poly : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (j : ℕ) (r : SlotRec) (hr : rs[j]? = some r) :
    spSum P Poly bga rs j = spSum P Poly bga (rs.take j ++ [r]) j := by
  have hj : j < rs.length := (List.getElem?_eq_some_iff.mp hr).1
  have h1 : rs.take (j + 1) = rs.take j ++ [r] := by
    rw [List.take_add_one, hr]
    rfl
  have h2 : (rs.take j ++ [r]).take (j + 1) = rs.take j ++ [r] := by
    apply List.take_of_length_le
    rw [List.length_append, List.length_take, List.length_singleton]
    omega
  unfold spSum seenOf
  rw [h1, h2]

section Generic

variable (tag : MTag) (ioIn ioOut : ℕ)
  (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
  (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)

/-- **The legacy host identity on answer-read draws**: a host slot's unmasked cube sum is the coefficient-weighted
sum of its hosted slots' cube sums, each at its own definition on the same draws. -/
theorem host_cube_legacy (bga : Fp2 × Fp2 × Fp2) (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad Ly Pb bga = false) (s : ℕ) (hs : s < 23)
    (hk : (shdU1_blkParams tag ioIn ioOut co Ly Pb).kind s = .host)
    (drs : List (List Fp2)) (hlen : drs.length = s) (Dj : ℕ → SlotDef)
    (hDj : ∀ j, j < s → (shdU1_blkParams tag ioIn ioOut co Ly Pb).define j ⟨bga.1, bga.2.1, bga.2.2, drs.take j⟩
      (drs.getD j []) = .ok (Dj j))
    (dr : List Fp2) (df : SlotDef)
    (hdf : (shdU1_blkParams tag ioIn ioOut co Ly Pb).define s ⟨bga.1, bga.2.1, bga.2.2, drs⟩ dr = .ok df)
    (X : ℕ → shdP_K)
    (hX : ∀ j, j < s → X j = cubeSum (blkU1SlotPolyK (shdU1_blkParams tag ioIn ioOut co Ly Pb) (csG w rnd c bga) j
      (Dj j))) :
    cubeSum (blkU1SlotPolyK (shdU1_blkParams tag ioIn ioOut co Ly Pb) (csG w rnd c bga) s df) =
      (df.hosted.map fun hk => hk.2.toK shdP_U * X hk.1).sum := by
  have hlenR : (mkRecs drs).length = s := by
    unfold mkRecs
    rw [List.length_map, hlen]
  have hdf' : (shdU1_blkParams tag ioIn ioOut co Ly Pb).define s (histOf bga.1 bga.2.1 bga.2.2 (mkRecs drs)) dr =
      .ok df := by
    rw [histOf_mkRecs]
    exact hdf
  have hdefJ : ∀ j, j < s → (shdU1_blkParams tag ioIn ioOut co Ly Pb).define j
      (histOf bga.1 bga.2.1 bga.2.2 ((mkRecs drs).take j)) (mkRec (drs.getD j [])).draws = .ok (Dj j) := by
    intro j hj
    rw [mkRecs_take, histOf_mkRecs]
    exact hDj j hj
  have hdef : ∀ j r, (mkRecs drs)[j]? = some r →
      ∃ df', (shdU1_blkParams tag ioIn ioOut co Ly Pb).define j
        (histOf bga.1 bga.2.1 bga.2.2 ((mkRecs drs).take j)) r.draws = .ok df' ∧
        ((shdU1_blkParams tag ioIn ioOut co Ly Pb).kind j = .host ↔ df'.hosted ≠ []) := by
    intro j r hr
    obtain ⟨hj, rfl⟩ := mkRecs_get drs j r hr
    have h1 := hdefJ j (by omega)
    exact ⟨Dj j, h1, (shdU1_blk_hosted_spec tag ioIn ioOut co Ly Pb j (by omega) _ _ _ h1).1⟩
  have hz := blkU1_host_cubeSum_eq_hosted tag ioIn ioOut co w tbE tbE (ghostBlkRnd rnd c) bga hβ hα hbad s hs hk
    (mkRecs drs) hlenR hdef dr df hdf'
  refine hz.trans (congrArg List.sum (List.map_congr_left fun hk hm => ?_))
  obtain ⟨hlt, h23, -, -⟩ := (shdU1_blk_hosted_spec tag ioIn ioOut co Ly Pb s hs _ dr df hdf).2.2 hk hm
  have hrj := mkRecs_get_lt drs hk.1 (by omega)
  have hp := blkPoly_eq_polyS tag ioIn ioOut co w rnd c bga hk.1 h23 ((mkRecs drs).take hk.1)
    (mkRec (drs.getD hk.1 [])) (by rw [List.length_take, hlenR]; omega) (Dj hk.1) (hdefJ hk.1 hlt)
  rw [hX hk.1 hlt]
  exact congrArg (hk.2.toK shdP_U * ·) ((spSum_take _ _ bga (mkRecs drs) hk.1 _ hrj).trans hp.symm)

variable (mv : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
  (pv : (HIn → Dig) → Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **The host identity at the normal form `pJV`** (J's installed slot polynomial, unselected). -/
theorem blk_host_cube (bga : Fp2 × Fp2 × Fp2) (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad Ly Pb bga = false) (s : ℕ) (hs : s < 23)
    (hk : (shdU1_blkParams tag ioIn ioOut co Ly Pb).kind s = .host)
    (drs : List (List Fp2)) (hlen : drs.length = s) (Dj : ℕ → SlotDef)
    (hDj : ∀ j, j < s → (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14).define j
      ⟨bga.1, bga.2.1, bga.2.2, drs.take j⟩ (drs.getD j []) = .ok (Dj j))
    (dr : List Fp2) (df : SlotDef)
    (hdf : (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14).define s ⟨bga.1, bga.2.1, bga.2.2, drs⟩ dr =
      .ok df)
    (plane : Lane → List Fp) (pair : Fp2) (X : ℕ → shdP_K)
    (hX : ∀ j, j < s → X j = cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
      (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14)
      (blkRdJ w rnd c ⟨bga.1, bga.2.1, bga.2.2, drs.take j⟩) none plane pair j (Dj j))) :
    cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14)
        (blkRdJ w rnd c ⟨bga.1, bga.2.1, bga.2.2, drs⟩) none plane pair s df) =
      (df.hosted.map fun hk => hk.2.toK shdP_U * X hk.1).sum := by
  have hdf' : (shdU1_blkParams tag ioIn ioOut co Ly Pb).define s ⟨bga.1, bga.2.1, bga.2.2, drs⟩ dr = .ok df := hdf
  have hDj' : ∀ j, j < s → (shdU1_blkParams tag ioIn ioOut co Ly Pb).define j ⟨bga.1, bga.2.1, bga.2.2, drs.take j⟩
      (drs.getD j []) = .ok (Dj j) := hDj
  rw [slotPolynomial_withV, blk_poly_eq tag ioIn ioOut co w rnd c plane pair s _ dr df hdf']
  refine host_cube_legacy tag ioIn ioOut co w rnd c bga hβ hα hbad s hs hk drs hlen Dj hDj' dr df hdf' X
    (fun j hj => ?_)
  rw [hX j hj, slotPolynomial_withV, blk_poly_eq tag ioIn ioOut co w rnd c plane pair j _ _ (Dj j) (hDj' j hj)]
  rfl

end Generic

/-! ## 4. At J's own block parameters -/

/-- **The host identity at J's own block parameters and log**, under the code's block guard. -/
theorem jBlk_host_cube (P : ShieldInstance) {R : ClassifyRunPublicP shieldS0} (hS : P.statement = R)
    (hR : ShieldU1Run R) (k : Fin blocks) {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness (shdU1_layer k.val (blk_lt k)) (shdU1_blkPub R hR k.val (blk_lt k)) xIn xOut)
    (rnd : BlkU1Rand) (c : CompactBlockCoins) (bga : Fp2 × Fp2 × Fp2) (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hbad : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC.jBlkTabBad R k.val bga = false) (s : ℕ) (hs : s < 23)
    (hk : shdP_slotKind s = .host) (drs : List (List Fp2)) (hlen : drs.length = s) (Dj : ℕ → SlotDef)
    (hDj : ∀ j, j < s → (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN).define
      j ⟨bga.1, bga.2.1, bga.2.2, drs.take j⟩ (drs.getD j []) = .ok (Dj j))
    (dr : List Fp2) (df : SlotDef)
    (hdf : (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN).define s
      ⟨bga.1, bga.2.1, bga.2.2, drs⟩ dr = .ok df)
    (plane : Lane → List Fp) (pair : Fp2) (X : ℕ → shdP_K)
    (hX : ∀ j, j < s → X j = cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
      (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN)
      (blkRdJ w rnd c ⟨bga.1, bga.2.1, bga.2.2, drs.take j⟩) none plane pair j (Dj j))) :
    cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
        (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN)
        (blkRdJ w rnd c ⟨bga.1, bga.2.1, bga.2.2, drs⟩) none plane pair s df) =
      (df.hosted.map fun hk => hk.2.toK shdP_U * X hk.1).sum := by
  rw [jMid_endpointLogN P k] at hDj hdf hX ⊢
  rw [jMid_withV P hS hR k] at hDj hdf hX ⊢
  exact blk_host_cube _ _ _ _ w rnd c _ _ bga hβ hα (blkU1AlphaBad_false_of_tab R hR k.val (blk_lt k) bga hα hbad)
    s hs hk drs hlen Dj hDj dr df hdf plane pair X hX

/-! ## 5. The host identity of `blkPolyL1` -/

theorem loopDr_length (P : BlockParams) (u : ℕ → Dig) (b s j : ℕ) : (loopDr P u b s j).length = j := by
  unfold loopDr
  rw [List.length_map, List.length_range]

theorem loopDr_take (P : BlockParams) (u : ℕ → Dig) (b s t j : ℕ) (hj : j ≤ t) :
    (loopDr P u b s t).take j = loopDr P u b s j := by
  unfold loopDr
  rw [← List.map_take, List.take_range, Nat.min_eq_left hj]

theorem loopDr_getD (P : BlockParams) (u : ℕ → Dig) (b s t j : ℕ) (hj : j < t) :
    (loopDr P u b s t).getD j [] = slotDr P u (b + slotsFixedLen P s j) (s + j) := by
  unfold loopDr
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hj), List.getElem_map,
    List.getElem_range]

/-- The block slot selection is empty off the IO slots `21`, `22`. -/
theorem selected_none (k j : ℕ) (h21 : j ≠ 21) (h22 : j ≠ 22) : ZK60.J.Blk.selected k j = none := by
  unfold ZK60.J.Blk.selected
  simp [ZK60.J.Blk.scIoIn, ZK60.J.Blk.scIoOut, h21, h22]

theorem host_le (t : ℕ) (ht : t < 23) (hk : shdP_slotKind t = .host) : t ≤ 18 := by
  have : ∀ t : Fin 23, shdP_slotKind t.val = .host → t.val ≤ 18 := by decide
  exact this ⟨t, ht⟩ hk

section Blocks

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem blkHistU_eq (vd : ℕ) (u : ℕ → Dig) (k : Fin blocks) (t j : ℕ) (hj : j ≤ t) :
    blkHistU cfg vd u k j = ⟨(blkBgaU u k).1, (blkBgaU u k).2.1, (blkBgaU u k).2.2,
      (loopDr ((incCfg cfg vd).middle k) u (blkB0 k) 0 t).take j⟩ := by
  unfold blkHistU loopHist
  rw [List.nil_append, loopDr_take _ _ _ _ _ _ hj]

theorem blkDfU_spec (vd : ℕ) (u : ℕ → Dig) (k : Fin blocks)
    (hdef : ∀ j, j < 23 → DefOk ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 j)
    (t j : ℕ) (_ht : t < 23) (hj : j ≤ t) (hjt : j < 23) :
    (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN).define j
      ⟨(blkBgaU u k).1, (blkBgaU u k).2.1, (blkBgaU u k).2.2,
        (loopDr ((incCfg cfg vd).middle k) u (blkB0 k) 0 t).take j⟩
      (slotDr ((incCfg cfg vd).middle k) u (blkB0 k + slotsFixedLen ((incCfg cfg vd).middle k) 0 j) j) =
      .ok (blkDfU cfg vd u k j) := by
  have hd := loopDf_spec (hdef j hjt)
  rw [Nat.zero_add] at hd
  rw [← blkHistU_eq cfg vd u k t j hj]
  exact hd

/-- **The host identity of J's installed block slot polynomial at every input and Level-1 coin**: at a host slot `t`,
`cubeSum (blkPolyL1 .. t)` is the sum over the code's hosted list of `κ · cubeSum (blkPolyL1 .. j)`. -/
theorem blkPolyL1_host (vd : ℕ) (u : ℕ → Dig) (k : Fin blocks)
    (hbad : shieldBad (dInstStatic cfg vd) k (blkBgaU u k) = false)
    (hdef : ∀ j, j < 23 → DefOk ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 j)
    (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : ℕ) (ht : t < 23)
    (hk : shdP_slotKind t = .host) :
    cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k t) =
      ((blkDfU cfg vd u k t).hosted.map fun hk =>
        hk.2.toK shdP_U * cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k hk.1)).sum := by
  have h18 := host_le t ht hk
  have hb : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC.jBlkTabBad R k.val (blkBgaU u k) = false := by
    rw [← dInst_stmt cfg vd]
    exact hbad
  have hlen := loopDr_length ((incCfg cfg vd).middle k) u (blkB0 k) 0 t
  have hDj : ∀ j, j < t → (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN).define j
      ⟨(blkBgaU u k).1, (blkBgaU u k).2.1, (blkBgaU u k).2.2,
        (loopDr ((incCfg cfg vd).middle k) u (blkB0 k) 0 t).take j⟩
      ((loopDr ((incCfg cfg vd).middle k) u (blkB0 k) 0 t).getD j []) = .ok (blkDfU cfg vd u k j) := by
    intro j hj
    rw [loopDr_getD _ _ _ _ _ _ hj, Nat.zero_add]
    exact blkDfU_spec cfg vd u k hdef t j ht (by omega) (by omega)
  have hdf := blkDfU_spec cfg vd u k hdef t t ht le_rfl ht
  rw [List.take_of_length_le (le_of_eq hlen)] at hdf
  have hT := blkHistU_eq cfg vd u k t t le_rfl
  rw [List.take_of_length_le (le_of_eq hlen)] at hT
  refine Eq.trans ?_ (jBlk_host_cube (dInstStatic cfg vd) (dInst_stmt cfg vd) hR k
    (ZkSD2BlkG.blkW hR hWeights hIn vd e k) ((ZkSD2BlkG.drL1 dBase l2₀ ω₁).block k)
    ((ZkSD2BlkG.drL1 dBase l2₀ ω₁).compact k) (blkBgaU u k)
    (blkBga_beta_canon _ _ u _) (blkBga_canon _ _ u _) hb t ht hk
    (loopDr ((incCfg cfg vd).middle k) u (blkB0 k) 0 t) hlen (blkDfU cfg vd u k) hDj _ _ hdf
    (ZkSD2BlkG.blkPlaneL1 hR hWeights hIn vd e ω₁ k) (pairAt ω₁ (.block k.val) none)
    (fun j => cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k j)) (fun j hj => ?_))
  · unfold blkPolyL1
    rw [selected_none k.val t (by omega) (by omega), hT]
  · unfold blkPolyL1
    rw [selected_none k.val j (by omega) (by omega), blkHistU_eq cfg vd u k t j (by omega)]

end Blocks

/-! ## 6. Segment form and `hsumH` -/

/-- **The block host coefficients read from the answers**: the code's hosted coefficient of slot `j` in slot `t`'s
definition (`0` if `j` is not hosted there). -/
noncomputable def νBlkOf {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (u : ℕ → Dig) : Fin 26 → Fin 23 → ℕ → shdP_K :=
  fun k t j => (((blkDfU cfg 0 u k t.val).hosted.find? (fun p => p.1 == j)).map (fun p => p.2.toK shdP_U)).getD 0

theorem cubeSum_castN {n m : ℕ} (h : n = m) (Q : (Fin n → shdP_K) → shdP_K) :
    cubeSum (fun z : Fin m → shdP_K => Q (fun i => z (Fin.cast h i))) = cubeSum Q := by
  subst h
  rfl

theorem kind_host (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) (h : shdSegKind (blkSeg k) t = .host) :
    shdP_slotKind t.val = .host ∧ t.val < 23 := by
  have ht : t.val < 23 := by
    have h1 := t.isLt
    have h2 := segOf_ns k
    omega
  have hb := blk_lt k
  have h' : ZK60.Exec.Slot.W16R2.kindOf t.val = .host := by
    unfold shdSegKind at h
    rw [dite_eq_right (by simp [blkSeg]), dite_eq_right (by simp [blkSeg]; omega)] at h
    exact h
  have hall : ∀ t : Fin 23, ZK60.Exec.Slot.W16R2.kindOf t.val = .host → shdP_slotKind t.val = .host := by decide
  exact ⟨hall ⟨t.val, ht⟩ h', ht⟩

section Seg

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **Block `k`'s segment slot polynomial**: `blkPolyL1` cast to `shdP_L2Spec (k + 1)`'s variable count. -/
noncomputable def blkFL1 (vd : ℕ) (u : ℕ → Dig) (e : AdmissibleFor R vd)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) :
    (Fin ((shdP_L2Spec (blkSeg k)).n t + 1) → shdP_K) → shdP_K :=
  fun z => blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k t.val
    (fun i => z (Fin.cast (blkN_eq (dInstStatic cfg vd) k ((incCfg cfg vd).middle k).endpointLogN t) i))

theorem blkFL1_cubeSum (vd : ℕ) (u : ℕ → Dig) (e : AdmissibleFor R vd)
    (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) :
    cubeSum (blkFL1 hR hWeights hIn cfg dBase l2₀ vd u e ω₁ k t) =
      cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k t.val) := by
  unfold blkFL1
  exact cubeSum_castN _ _

/-- **`hsumH` of block `k`'s segment** at every input and Level-1 coin, at host coefficients whose block part is read
from the answers (`νBlkOf`), from the code's block guard and `define` success. -/
theorem blkFL1_hsumH (vd : ℕ) (u : ℕ → Dig) (k : Fin blocks)
    (hbad : shieldBad (dInstStatic cfg vd) k (blkBgaU u k) = false)
    (hdef : ∀ j, j < 23 → DefOk ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 j)
    (hc : ShdHostCoeffs shdP_K) (hν : hc.νBlk = νBlkOf cfg u)
    (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : Fin (shdSegNS (blkSeg k)))
    (h : shdSegKind (blkSeg k) t = .host) :
    cubeSum (blkFL1 hR hWeights hIn cfg dBase l2₀ vd u e ω₁ k t) =
      ((shdSegHosts hc (blkSeg k) t).map
        (fun p => p.2 * cubeSum (blkFL1 hR hWeights hIn cfg dBase l2₀ vd u e ω₁ k p.1))).sum := by
  obtain ⟨hk, ht⟩ := kind_host k t h
  let P := dInstStatic cfg vd
  have hdefA : ∀ t' : Fin 23, ∃ hist dr, (shdU1_Pk0 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).define
      t'.val hist dr = .ok (blkDfU cfg vd u k t'.val) := by
    intro t'
    have hd := blkDfU_spec cfg vd u k hdef t'.val t'.val t'.isLt le_rfl t'.isLt
    rw [mid_define] at hd
    exact ⟨_, _, hd⟩
  have hhc : ∀ (t' : Fin 23) (j : ℕ), hc.νBlk k t' j =
      (((blkDfU cfg vd u k t'.val).hosted.find? (fun p => p.1 == j)).map (fun p => p.2.toK shdP_U)).getD 0 := by
    intro t' j
    rw [hν, blkDfU_vd cfg vd u k t'.val]
    rfl
  have hal := (blkU1_hosted_align P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k hc
    (fun t' => blkDfU cfg vd u k t'.val) hdefA hhc t).1
  rw [blkFL1_cubeSum, blkPolyL1_host hR hWeights hIn cfg dBase l2₀ vd u k hbad hdef e ω₁ t.val ht hk]
  have hR1 : ((blkDfU cfg vd u k t.val).hosted.map fun hk =>
      hk.2.toK shdP_U * cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k hk.1)) =
      (((blkDfU cfg vd u k t.val).hosted.map fun hk => (hk.1, hk.2.toK shdP_U)).map fun q =>
        q.2 * cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k q.1)) := by
    rw [List.map_map]
    rfl
  have hR2 : ((shdSegHosts hc (blkSeg k) t).map
      (fun p => p.2 * cubeSum (blkFL1 hR hWeights hIn cfg dBase l2₀ vd u e ω₁ k p.1))) =
      (((shdSegHosts hc (blkSeg k) t).map fun p => (p.1.val, p.2)).map fun q =>
        q.2 * cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k q.1)) := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    show p.2 * cubeSum (blkFL1 hR hWeights hIn cfg dBase l2₀ vd u e ω₁ k p.1) =
      p.2 * cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k p.1.val)
    rw [blkFL1_cubeSum]
  rw [hR1, hR2]
  exact congrArg (fun l => (l.map fun q => q.2 *
    cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k q.1)).sum) hal

end Seg

/-! ## 7. Non-vacuity -/

/-- Premise: the slot is `2`. Honest: it is a host in the code's kinds and in the W16R2 segment kinds. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ULift ℕ
  premises s := s.down = 2
  honestAccepts s := shdP_slotKind s.down = .host ∧ ZK60.Exec.Slot.W16R2.kindOf s.down = .host

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨2⟩, rfl, by decide, by decide⟩

/-- **Failure control**: slot `3` (standalone) is not a host. -/
theorem nonVacuity_discriminates : shdP_slotKind 3 ≠ .host := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH
