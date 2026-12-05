/-
D102 step 7, lane J7 CLOSURE, the FOUR-CUT LAYER, part 6: **the additive endpoint `jrun_knowledge_4c`**:
`jrun_knowledge4` (run soundness over four-cut blocks) at J's replayed blocks, with
* `hcsIO` DISCHARGED (`Pfx.jcHcsIO4`: each block's claim semantics is `withIO4` of an A/H part and J's matrix read
  at the fourth cut, `xc4J xJ`; on every accepted run the fourth cut is the common log's, `Pfx.cut4_trace`);
* `hSc`, `hRel`, `hLk`, `hIO` DISCHARGED by `jsc_bound4`, `jrel_bound4`, `jlk_bound4`, `jio_bound_run4`, from block
  `k`'s deterministic facts at the four-cut instance (`JcBlk4`, each field the premise of that theorem, unchanged);
  `jio_bound_run4`'s four-cut extraction stability `hXs4` is PROVED on the accepted runs (`Pfx.jcXr_four`);
* the blocks' query bounds DISCHARGED: block `k`'s prover (the `qa`-query adversary, then `jcRep … k`) asks at most
  `qa + (1 + (|hdr| + ((2 + inLen) + Σ_{j<k} qb j)))` queries (`jcProver_bounded`, `jcRep_bounded`).
The matrix the conclusion's census, stages and chaining read is the run's reading `jcXr` at the common log
(`jcX4`). Left as premises, as in `jrun_knowledge4`: the run–block bridge `hBr`, J's opening `hJ`, the stages `hIn`,
`hOut`, the first and later rungs, `M` (`jM_bound` at `base` needs no four-cut wrapper), the decoder guarantee `hdec`.
Added premise: `99 ≤ L` (`bind_root`'s root absorb fits a query).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Def
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Run

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Def
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open scoped ENNReal

section Blk

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **Block `k`'s deterministic facts at the four-cut instance**: `JcBlk`'s fields with the slot polynomials and the
claim semantics read at every fourth cut, the per-outcome facts on `AccTJ4`, the IO reading J's matrix at the fourth
cut (`xc4J xJ`), and the fourth-cut position inside the header (`hjpos`). Each field is the premise of `jsc_bound4`,
`jrel_bound4`, `jlk_bound4` or `jio_bound_run4` at `bi`, unchanged. -/
structure JcBlk4 (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (fams : List (ℕ × ℕ)) (πr : K → GF) (ix : Ct × Cw → ℕ)
    (ιL πL κL : Type) [Fintype ιL] [Fintype πL] [Fintype κL]
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay) where
  hjpos : bi.jpos < bi.hdrLen
  -- the slot geometry
  dmax : ℕ
  hdp : dmax < gP
  hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2 ∧ (slotShape bi.jp.P j).2.2 ≤ dmax
    ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L
  hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length
  -- the slot polynomials (`jsc_bound4`)
  hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), bi.jp.P.define j hist dr = .ok df →
    ∀ vs, (df.poly vs).Canon
  hEval : ∀ cu c4 jr rt, SlotEval U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt)
  hdeg : ∀ cu c4 jr rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (bi.F4 cu c4 jr rt j sn)
  -- the relations (`jrel_bound4`)
  nR : ℕ
  DR : ℕ → DefSched K L bi.jp.P
  ddR : ℕ
  NDdR : ℕ
  hksR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, j < bi.jp.P.geom.slots.length
  hdgR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, (DR i).dg j ≤ ddR
  hdegR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, ∀ cu rt h, IndDegLE ((DR i).dg j) ((DR i).Φ cu rt j h)
  hΦR : ∀ i, i < nR → ∀ cu rt j h, j ∈ (DR i).ks → (∀ x, (DR i).Φ cu rt j h x = 0) → (DR i).Gd cu rt j h
  hNDR : ∀ i, i < nR → defND bi.jp.P (DR i).ks (DR i).dg ≤ NDdR
  hvR : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc → ∀ i, i < nR →
    (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
    SchedVan U bi.jp.P (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs
  hgdR : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
    (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
    ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
  -- the lookups (`jlk_bound4`)
  HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop
  nH : ℕ
  DH : ℕ → DefSched K L bi.jp.P
  ddH : ℕ
  NDdH : ℕ
  hksH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, j < bi.jp.P.geom.slots.length
  hdgH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, (DH i).dg j ≤ ddH
  hdegH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, ∀ cu rt h, IndDegLE ((DH i).dg j) ((DH i).Φ cu rt j h)
  hΦH : ∀ i, i < nH → ∀ cu rt j h, j ∈ (DH i).ks → (∀ x, (DH i).Φ cu rt j h x = 0) → (DH i).Gd cu rt j h
  hNDH : ∀ i, i < nH → defND bi.jp.P (DH i).ks (DH i).dg ≤ NDdH
  hvH : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc → ∀ i, i < nH →
    (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
    SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs
  hgdH : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
    (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
    HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
  Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K
  T : κL → Tup K
  mlk : List (QB L × Dig) → κL → K
  hN : Fintype.card ιL + 2 * Fintype.card πL < ringChar K
  hbr : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
    ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
      fams →
    ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l
  hhr : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
    HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
    ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL bi.A G).1 l))
      (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL bi.A G).1) (bga.2.2.toK U)
        Hh
  -- the IO slots 21 and 22 (`jio_bound_run4`), the IO reading J's matrix at the fourth cut
  h22s : 22 < bi.jp.P.geom.slots.length
  n : ℕ
  h21 : n ≤ bi.jp.P.draws 21
  h22 : n ≤ bi.jp.P.draws 22
  aIn : Cuts3 L → RootsO → (Fin n → Bool) → K
  aOut : Cuts3 L → RootsO → (Fin n → Bool) → K
  bIn4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K
  bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K
  pos : Ct × Cw → (Fin n → Bool)
  hA : ∀ cu rt c, (bi.xtE cu rt).X c = πr (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = πr (aOut cu rt (pos c))
  hB : ∀ cu c4 jr rt c, bIn4 cu c4 jr rt (pos c) = xc4J xJ cu c4 jr rt (k * width + ix c)
    ∧ bOut4 cu c4 jr rt (pos c) = xc4J xJ cu c4 jr rt ((k + 1) * width + ix c)
  hvIO : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
    SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
        (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
        (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
      (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs

variable {U : K} {key : Option Dig} {domain : List UInt8} {hs : decodeLink (startMsg domain) = none}
  {hL : (startMsg domain).length ≤ L} {fams : List (ℕ × ℕ)} {πr : K → GF} {ix : Ct × Cw → ℕ}
  {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL] {xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K}
  {k : ℕ} {bi : BlkInst4 K L SrcC FP S Lay}

/-- The slots' term at budget `q` (`jsc_bound4`). -/
noncomputable def JcBlk4.eSc (f : JcBlk4 U key domain hs hL fams πr ix ιL πL κL xJ k bi) (q : ℕ) : ℝ≥0∞ :=
  jcEpsDef K (q * f.dmax + blockND bi.jp.P.geom.slots) (q + blockLen bi.jp.P.draws bi.jp.P.geom.slots (bi.hdrLen + 6))

/-- The relations' term at budget `q` (`jrel_bound4`). -/
noncomputable def JcBlk4.eRel (f : JcBlk4 U key domain hs hL fams πr ix ιL πL κL xJ k bi) (q : ℕ) : ℝ≥0∞ :=
  (f.nR : ℝ≥0∞) * jcEpsDef K (q * f.ddR + f.NDdR) (q + defLen bi.jp.P (bi.hdrLen + 6))

/-- The lookups' term at budget `q` (`jlk_bound4`). -/
noncomputable def JcBlk4.eLk (f : JcBlk4 U key domain hs hL fams πr ix ιL πL κL xJ k bi) (q : ℕ) : ℝ≥0∞ :=
  (f.nH : ℝ≥0∞) * jcEpsDef K (q * f.ddH + f.NDdH) (q + defLen bi.jp.P (bi.hdrLen + 6))
    + jcEpsDef K (q * (Fintype.card ιL + 2 * Fintype.card πL + 2 * (Finset.univ.image f.T).card)
        + 3 * (Fintype.card ιL + 2 * Fintype.card πL + 2 * (Finset.univ.image f.T).card))
      (q + (bi.hdrLen + 16))

/-- The IO slots' term at budget `q` (`jio_bound_run4`). -/
noncomputable def JcBlk4.eIO (_f : JcBlk4 U key domain hs hL fams πr ix ιL πL κL xJ k bi) (q : ℕ) : ℝ≥0∞ :=
  jcEpsDef K (q + defND bi.jp.P [21, 22] (fun _ => 1)) (q + defLen bi.jp.P (bi.hdrLen + 6))

end Blk

/-! ## The endpoint -/

section End

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The run's reading of J's matrix at the common log** (`jcXr` at `jcLg4`, on the code's chain). -/
abbrev jcX4 (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hdr : List Op)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)) :
    (QB L → Dig) → ℕ → K :=
  jcXr xJ (absOfC (chainEncB key domain hs L hL)) (jcLg4 domain key hdr stmtD0 st0 pos0 decIn0 Adv) E R (jcSegs Adv)

/-- **RUN SOUNDNESS FOR J OVER FOUR-CUT BLOCKS, THE IO EXTRACTION STABILITY DISCHARGED** (D102 step 7, J7 four-cut
layer, ruling 2026-12-05T01:59:00Z item 1): `jrun_knowledge4` at J's replayed blocks (`hbiA`: the adversary, then
`jcRep … k`; `hjpos`: the fourth cut at `bind_root`'s root absorb; `hcs`: `withIO4` of J's matrix read at the fourth
cut), with `hcsIO` DISCHARGED (`jcHcsIO4`), `hSc`, `hRel`, `hLk`, `hIO` DISCHARGED from `JcBlk4` (`jsc_bound4`,
`jrel_bound4`, `jlk_bound4`, `jio_bound_run4`, the last with `hXs4` proved by `jcXr_four`), and the blocks' query
bounds DISCHARGED (`qa` for the adversary plus the replay's). -/
theorem jrun_knowledge_4c (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (h99 : 99 ≤ L)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof) (l : ℕ)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    -- the run's schedule and the replay's components (`jcRep_run`)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRep R J tags cfg first mS bdig0 blkOC)
    (o0 : JOut)
    -- the run adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    -- the 26 blocks: the adversary then the replay, the fourth cut at J's root, J's IO at the fourth cut
    (bi : ℕ → BlkInst4 K L SrcC FP S Lay)
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      decF blkOC o0 k))
    (hjpos : ∀ k, (bi k).jpos = Rt.hdr.length + 1)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (bi k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ))
    -- the run–block bridge
    (hBr : ∀ G (T : JTrace E R I JT J tags cfg first l (jcSegs Adv) G) k (hk : k < blocks),
      BAcc key domain k (bi k).base G ∧ ∀ ios t', jBlockVerify (liftH G) (bi k).base.jp k ((bi k).A.run G).2
        ((bi k).A.run G).1.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) ((bi k).A.run G).1.1)
          = some (ios, t') → ios = (T.blk k hk).recs)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l (jcSegs Adv) G
      ∧ ¬ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks, prH (fun G => evFirst U key domain hs hL k ((bi k).atG key domain hs hL G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (evLater key domain k (bi k).base) ≤ εlater k)
    (hM : ∀ k < blocks, prH (evM U key domain hs hL k (bi k).base) ≤ εM k)
    (π : K → GF) (ix : Ct × Cw → ℕ) {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (hdec : ∀ k < blocks, ∀ G : QB L → Dig, JBlockAcc key domain (bi k).jp k (bi k).hdrLen G ((bi k).A.run G) →
      CoreCanon ((bi k).A.run G).2 ∧ CoreShape (bi k).jp.P.geom ((bi k).A.run G).2)
    (f : ∀ k, k < blocks → JcBlk4 U key domain hs hL fams π ix ιL πL κL xJ k (bi k)) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
            (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChain key domain hs hL π ix (fun k => (bi k).base)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k
          + (if h : k < blocks then (f k h).eSc (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, qb j)))) else 0)
          + (if h : k < blocks then (f k h).eRel (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, qb j)))) else 0)
          + (if h : k < blocks then (f k h).eLk (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, qb j)))) else 0))
        + ∑ k ∈ Finset.range blocks, (if h : k < blocks then (f k h).eIO (qa + (1 + (Rt.hdr.length
            + ((2 + Rt.inLen) + ∑ j ∈ Finset.range k, qb j)))) else 0) := by
  -- block `k`'s query budget
  have hAq : ∀ k, (bi k).A.Bounded (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
      + ∑ j ∈ Finset.range k, qb j)))) := fun k => by
    rw [hbiA k]
    exact jcProver_bounded hAdv (fun s => jcRep_bounded domain key _ _ _ stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
      qb hblkB k s)
  -- the four-cut extraction stability on the accepted runs
  have hX4 : ∀ k < blocks, ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l (jcSegs Adv) G →
      xc4J xJ (cutsOf key domain hs hL (bi k).A G) (cut4 key domain hs hL (bi k).jpos (bi k).A G)
        (jr4 (bi k).jpos (bi k).A G) (rootsOf ((bi k).A.run G).2)
        = jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R G := by
    intro k hk G hacc
    obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
    show xJ _ _ = _
    rw [hbiA k, hjpos k]
    exact jcXr_four xJ hs hL h99 Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv G
      T k hk
  refine jrun_knowledge4 U hU key domain hs hL E R (fun G => jBlockSteps (liftH G) J) I
    (fun G => jBlockTower (liftH G) tags cfg first) JT l (jcSegs Adv) ev
    (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) fams hF hW h24 bi hBr
    (jcHcsIO4 U ev xJ hs hL h99 Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv bi
      hbiA hjpos csAH4 hcs)
    InSat OutSat εJ εIn εOut εfirst εlater εM _ _ _ hJ hIn hOut hFirst hLater hM ?_ ?_ ?_ π ix _ ?_
  · intro k hk
    simp only [hk, ↓reduceDIte]
    exact jsc_bound4 U hU hK2 key domain hs hL hL64 hL81 k (bi k) (f k hk).hjpos _ (hAq k) (hdec k hk)
      (f k hk).hpolyC (f k hk).hEval (f k hk).hdeg (f k hk).dmax (f k hk).hdp (f k hk).hgeom (f k hk).hgt
  · intro k hk
    simp only [hk, ↓reduceDIte]
    exact jrel_bound4 U hU hK2 key domain hs hL hL64 hL81 k (bi k)
      (fun j hj => ⟨((f k hk).hgeom j hj).1, ((f k hk).hgeom j hj).2.2⟩) (f k hk).hgt _ (hAq k) (hdec k hk)
      (f k hk).nR (f k hk).DR (f k hk).ddR (f k hk).NDdR (f k hk).hksR (f k hk).hdgR (f k hk).hdegR (f k hk).hΦR
      (f k hk).hNDR (f k hk).hvR (f k hk).hgdR
  · intro k hk
    simp only [hk, ↓reduceDIte]
    exact jlk_bound4 U hU hK2 key domain hs hL hL64 hL81 fams k (bi k)
      (fun j hj => ⟨((f k hk).hgeom j hj).1, ((f k hk).hgeom j hj).2.2⟩) (f k hk).hgt _ (hAq k) (hdec k hk)
      (f k hk).HGd (f k hk).nH (f k hk).DH (f k hk).ddH (f k hk).NDdH (f k hk).hksH (f k hk).hdgH (f k hk).hdegH
      (f k hk).hΦH (f k hk).hNDH (f k hk).hvH (f k hk).hgdH (f k hk).Alk (f k hk).T (f k hk).mlk (f k hk).hN
      (f k hk).hbr (f k hk).hhr
  · intro k hk
    simp only [hk, ↓reduceDIte]
    exact jio_bound_run4 U hU hK2 key domain hs hL hL64 hL81 k (bi k) (f k hk).hjpos _ (hAq k)
      (fun j hj => ⟨((f k hk).hgeom j hj).1, ((f k hk).hgeom j hj).2.2⟩) (f k hk).hgt (f k hk).h22s (hdec k hk)
      (f k hk).n (f k hk).h21 (f k hk).h22 (f k hk).aIn (f k hk).aOut (f k hk).bIn4 (f k hk).bOut4 π ix (f k hk).pos
      (xc4J xJ) (f k hk).hA (f k hk).hB (f k hk).hvIO _ _ (hX4 k hk)

end End

/-- The component's non-vacuity (gate convention): Pfx's fixture, the step the endpoint's `hcsIO` and `hXs4` rest
on (`cut4_trace`): two blocks with different own queries after the common log `fcLog d` (a block root absorbed FIRST,
then J's data, then J's root) have the same fourth cut, which returns `d`, while the block cut is empty. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := Pfx.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := Pfx.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End
