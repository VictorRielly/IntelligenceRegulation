/-
D63 Item (7), Wave 4A-part2 (`HonestShieldU1ZKFixedProg.lean`):
full 28-segment fixed-schedule W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `w16r2Prm = ⟨14, 2, 280, 280⟩`,
depth `15`, `Q = 280`, `A = 2504`, `H = 2606`, `shdU1_runDomain`) honest-prover `PProg` (`shdU1_runFixedProg`):
1. **Recursive 26-block chain (`blkChainFixedU1Prog`, `blkChainFixedU1Sched`)**:
   chains interior W16R2 blocks `startIdx .. startIdx + count - 1` (`count ≤ 26`) together with their
   deduplicated inter-segment `posTagKeyed` draws (`211,752` `.pt`s / `314,152` queries per block,
   never unrolling 26 copies in Lean's elaborator), proving exact `.run` equivalence with
   `proveSegs` and inductive `SliceSpecU1`.
2. **Whole-run `PProg` (`shdU1_runFixedProg`, `shdU1_runFixedSched`)**:
   composes `TE` (`4,095`), `shdU1_hdrPProgF` (`7`), `s_IN` (`2`), `incSegFixedU1Prog` (`139,865`),
   `e_IN` (`2`), `blkChainFixedU1Prog 0 26` (`5,505,552`), `outcSegFixedU1Prog` (`74,528`), and
   `e_OUT` (`2`) into the exact `5,724,053`-`.pt` / `8,494,999`-query schedule (`shdU1_zkProg_counts`),
   proving:
   - `shdU1_runFixedProg_run`: exact `.run G` agreement with `(classifyProtocolP ... shdU1_honestRunP_zk ...).prove`,
   - `shdU1_runFixedSliceSpec`: full `[0, shdU1_zkPts)` `SliceSpecU1`,
   - `shdU1_runScheduleMatch`: full `ShdU1ScheduleMatch` (via `SliceSpecU1.finish`),
   - `shdU1_runFixedProg_bounds`: the five whole-run invariants (`PtLE`, `DepAbsorbed`, `QLE`, `DepIn`, `KCount`).
3. **Static 112-tree bases, opening-squeeze bases, pure `v`-only `shdU1OpenedCols`, and exact leaf-iff**:
   explicit static index map for every one of the `112` W16R2 Merkle trees (`shdU1BlkBase`, `shdU1OutcBase`,
   `shdU1TreeBase`, `shdU1TreeQOf`, `shdU1TreeSqLen`, `shdU1TreeSqBase`, `shdU1OpenedCols`), proving
   `shdU1_runFixedSched_leaf_at` and `shdU1_runFixedSched_leaf_iff` across all `2,770,944` leaves.

Reuses `proveSegs_append`, `proveSegs_three_stage`, `trSqueezeVecKeyed_run_key`,
`openingAuditFixedProg_run_key`, `incTreeSet`, `blkTreeSet`, `blkChainTreeSet`, `outcTreeSet`, and
all lifted `SliceSpecU1` combinators from `HonestShieldZKFixedProg` / `HonestShieldU1ZKFixedOps` verbatim.
Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); all proofs complete.
-/
import ZK60Formal.HonestShieldU1ZKFixedSegs
import ZK60Formal.HonestShieldZKFixedProg

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open Finset ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun ZK60.ZKHonest
open ZK60.HonestShield
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Block (BlockPublic)
open ZK60.Exec.Block (BlockParams Cm Hist Acc SlotDef SlotProof SlotRec Segment SegGeom)
open ZK60.Circuit (gP GF)

/-! ## 1. Key-Preservation & Segment Carry-Ownership Helpers -/

section HelpersU1

private theorem u1_run_andThen_key3 {Q R α β γ : Type} (p : PProg Q R α)
    (f : α → PProg Q R (β × γ × Tr)) (G : Q → R) (key : Option Dig)
    (h : ∀ a, ((f a).run G).2.2.key = key) : ((p.andThen f).run G).2.2.key = key := by
  rw [PProg.run_andThen]; exact h (p.run G)

private theorem u1_run_andThen_key3_end {Q R α β γ : Type} (p : PProg Q R (α × Tr))
    (f : α × Tr → PProg Q R (β × γ × Tr)) (G : Q → R) (key : Option Dig)
    (hf : ∀ x, ((f x).run G).2.2 = x.2) (hp : (p.run G).2.key = key) :
    ((p.andThen f).run G).2.2.key = key := by
  rw [PProg.run_andThen, hf]; exact hp

private theorem u1_run_andThen_key2 {Q R α β : Type} (p : PProg Q R α)
    (f : α → PProg Q R (β × Tr)) (G : Q → R) (key : Option Dig)
    (h : ∀ a, ((f a).run G).2.key = key) : ((p.andThen f).run G).2.key = key := by
  rw [PProg.run_andThen]; exact h (p.run G)

private theorem u1_run_andThen_key2_end {Q R α β : Type} (p : PProg Q R (α × Tr))
    (f : α × Tr → PProg Q R (β × Tr)) (G : Q → R) (key : Option Dig)
    (hf : ∀ x, ((f x).run G).2 = x.2) (hp : (p.run G).2.key = key) :
    ((p.andThen f).run G).2.key = key := by
  rw [PProg.run_andThen, hf]; exact hp

private theorem u1_run_andThen_posTag {Lq : ℕ} {h47 : 47 ≤ Lq} {key : Option Dig} {t : Tr}
    (htKey : t.key = key) {β : Type} (f : Dig → PProg (QB Lq) Dig β) (G : QB Lq → Dig) :
    ((posTagKeyed Lq h47 key t).andThen f).run G = (f (Exec.Block.posTag (liftH G) t)).run G := by
  rw [PProg.run_andThen, posTagKeyed_run Lq h47 key t htKey G]

private theorem u1_run_andThen_hdr {Hdr : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq} {key : Option Dig}
    {hw : Hdr → ClsHdrW} {hdr : Hdr}
    {hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq}
    {inRoot : Dig} {verdict : ℕ} {β : Type} (f : Tr → PProg (QB Lq) Dig β) (G : QB Lq → Dig) :
    ((shdU1_hdrPProgF Lq hL20 key (hw hdr) hfit inRoot verdict).andThen f).run G =
      (f (clsStart shdU1_runDomain key hw (liftH G) (honestStmt hdr inRoot verdict))).run G := by
  rw [PProg.run_andThen, shdU1_hdrPProgF_run Lq hL20 key hw hdr hfit inRoot verdict G]

theorem incSegFixedU1Prog_run_key {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ)
    (x : shieldS0.Tok → ℕ) (c : ShdU1Coins) (treeTE : MerkleLevels 11)
    (bnd startTag : Dig) (t : Tr) (G : QB Lq → Dig) :
    ((incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x c treeTE bnd startTag t).run G).2.2.key = key := by
  unfold incSegFixedU1Prog
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro slR
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro aR
  apply u1_run_andThen_key3; intro hR
  apply u1_run_andThen_key3_end
  · rintro ⟨oE, tE⟩; dsimp only
    cases slR.1 with
    | none => rfl
    | some v1 =>
      rcases v1 with ⟨_, _, _⟩
      cases aR.1 with
      | none => rfl
      | some _ =>
        cases hR.1 with
        | none => rfl
        | some _ =>
          cases oE with
          | none => rfl
          | some _ => split_ifs <;> rfl
  · exact openingAuditFixedProg_run_key Lq hL20 key shdP_epPrm (by show 0 < 256; omega) 11 1 6 1
      shdP_epOpenGeom _ treeTE _ _ _ _ G

theorem blkSegFixedU1Prog_run_key (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins)
    (k : Fin 26) (active : Bool) (cr : Carry) (treeBPrev : MerkleLevels 15)
    (bnd startTag : Dig) (t : Tr) (G : QB Lq → Dig) :
    ((blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x hx c k active cr treeBPrev bnd startTag t).run G).2.2.key = key := by
  unfold blkSegFixedU1Prog
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro slR
  apply u1_run_andThen_key3; intro _
  apply u1_run_andThen_key3; intro aR
  apply u1_run_andThen_key3; intro hR
  apply u1_run_andThen_key3_end
  · rintro ⟨oB, tB⟩; dsimp only
    cases slR.1 with
    | none => rfl
    | some v1 =>
      rcases v1 with ⟨_, _, _⟩
      cases aR.1 with
      | none => rfl
      | some _ =>
        cases hR.1 with
        | none => rfl
        | some _ =>
          cases oB with
          | none => rfl
          | some _ => split_ifs <;> rfl
  · exact openingAuditFixedProg_run_key Lq hL20 key w16r2Prm (by show 0 < 280; omega) 15 2 38 2
      shdP_bndOpenGeom _ treeBPrev _ _ _ _ G

theorem outcSegFixedU1Prog_run_key (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (wDigest : Dig) (bOutRow : ℕ)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins)
    (active : Bool) (cr : Carry) (treeB26 : MerkleLevels 15)
    (bnd startTag : Dig) (t : Tr) (G : QB Lq → Dig) :
    ((outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x hx c active cr treeB26 bnd startTag t).run G).2.key = key := by
  unfold outcSegFixedU1Prog
  apply u1_run_andThen_key2; intro _
  apply u1_run_andThen_key2; intro _
  apply u1_run_andThen_key2; intro _
  apply u1_run_andThen_key2; intro _
  apply u1_run_andThen_key2; intro _
  apply u1_run_andThen_key2; intro _
  apply u1_run_andThen_key2; intro _
  apply u1_run_andThen_key2; intro _
  apply u1_run_andThen_key2; intro _
  apply u1_run_andThen_key2; intro slR
  apply u1_run_andThen_key2; intro _
  apply u1_run_andThen_key2; intro aR
  apply u1_run_andThen_key2; intro hR
  apply u1_run_andThen_key2_end
  · rintro ⟨oB, tB⟩; dsimp only
    cases slR.1 with
    | none => rfl
    | some v1 =>
      rcases v1 with ⟨_, _, _⟩
      cases aR.1 with
      | none => rfl
      | some _ =>
        cases hR.1 with
        | none => rfl
        | some _ =>
          cases oB with
          | none => rfl
          | some _ => split_ifs <;> rfl
  · exact openingAuditFixedProg_run_key Lq hL20 key w16r2Prm (by show 0 < 280; omega) 15 2 38 2
      shdP_bndOpenGeom _ treeB26 _ _ _ _ G

private theorem shdU1_blkSegP_zkGuarded_ok_core {St X Coins : Type} (tag : MTag) (Pk : ℕ → BlockParams)
    (sgeom : St → ℕ → SegGeom) (check : St → ℕ → Except String Unit)
    (paths : St → Segment → Except String Unit) (digest : St → ℕ → Dig)
    (bRows bLogN : ℕ → ℕ)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (W : (HIn → Dig) → St → X → Coins → (k : ℕ) → ShdBlkTables Pk k)
    (k : ℕ) (H : HIn → Dig) (s : St) (x : X) (c : Coins) (bnd start : Dig) (cr : Carry) (t : Tr)
    (enc : Dig → List UInt8) (cr' : Carry) (t' : Tr)
    (wt : ShdBlkTables Pk k) (hW : W H s x c k = wt)
    (TBnext : Table) (CT : CoreTables (Pk k))
    (hBn : wt.TB_next = TBnext) (hCT : wt.coreT = CT)
    (hrun : (shdU1_blkSegP_zkGuarded tag Pk sgeom check paths digest bRows bLogN bndOpen Ly Pb W k).run
      H s x c bnd start cr t = .ok (enc, cr', t')) :
    let prof := d12aBlockProf Pk sgeom check paths digest bRows bLogN
      (fun _ _ cl t0 => checkOpeningExec H shdP_bndOpenGeom 14 cl t0) bndOpen
    let tFrame := blockFrame prof H s k (rootOf H tag 15 TBnext) t
    let D := coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 23 (Pk k) CT tFrame
    ∃ R : CoreRun, coreProve H (Pk k) D tFrame = .ok R
      ∧ cr' = ⟨R.acc.claims.out, rootOf H tag 15 TBnext⟩ := by
  subst hBn; subst hCT
  dsimp only [shdU1_blkSegP_zkGuarded, shdU1_blkSegP_guarded, shdU1_blkSegP] at hrun
  rw [hW] at hrun
  split_ifs at hrun
  cases hcp : coreProve H (Pk k) _ _ with
  | error _ => rw [hcp] at hrun; cases hrun
  | ok R =>
    rw [hcp] at hrun; dsimp only at hrun
    cases hbc : checkOpeningExec H shdP_bndOpenGeom 14 (cr.pending ++ R.acc.claims.inp) R.t7 with
    | error _ => rw [hbc] at hrun; cases hrun
    | ok u =>
      cases u; rw [hbc] at hrun
      simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
      exact ⟨R, hcp, hrun.2.1.symm⟩

/-- Helper extracting W16R2 `blk_outClaims` ownership (depth `15`) from a successful `shdU1_blkSegP_run_zk` step. -/
theorem shdU1_blkSegP_run_zk_out_own {Hdr : Type} (tag : MTag) (ioIn ioOut : ℕ)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (H : HIn → Dig) (st : ClsStmt Hdr) (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (c : ShdU1Coins) (k : Fin 26) (bnd startTag : Dig) (cr : Carry) (t : Tr)
    (enc : Dig → List UInt8) (cr' : Carry) (t' : Tr)
    (hrun : (shdU1_blkSegP_run_zk tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
      (fun b hb => (hweights b hb).act0) check0 digest shdU1IncRndOf shdU1BlkRndOf k.val).run
        H st x c bnd startTag cr t = .ok (enc, cr', t')) :
    let TBnext := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    cr'.root = rootOf H tag 15 TBnext
      ∧ ∀ cl ∈ cr'.pending, ClaimTrue shdP_U (2 ^ 14) 14 TBnext.rows (toZClaim cl) := by
  intro TBnext
  let Pk := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp
  let w := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) x hx k.val k.isLt
  let TBprev := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  let CT := blkU1CoreTables (Pk k.val) w TBprev TBnext (shdU1BlkRndOf c k)
  have hTabEq : shdU1_blkTables_total tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
      (fun b hb => (hweights b hb).act0) shdU1IncRndOf shdU1BlkRndOf H st x c k.val
      = shdU1_blkTables Pk k.val w TBprev TBnext (shdU1BlkRndOf c k) := by
    unfold shdU1_blkTables_total; exact dite_eq_left (And.intro hx k.isLt)
  have hRunEq : shdU1_blkSegP_run_zk tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
      (fun b hb => (hweights b hb).act0) check0 digest shdU1IncRndOf shdU1BlkRndOf k.val
      = shdU1_blkSegP_zkGuarded tag Pk (shdU1_sgeom Hdr Pk) (vdChk check0) shdU1_segPaths digest
          (fun _ => 38) (fun _ => 14) (shdU1_bndOpen tag 38) (shdU1_layer k.val k.isLt) (shdU1_blkPub Rp hR k.val k.isLt)
          (shdU1_blkTables_total tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
            (fun b hb => (hweights b hb).act0) shdU1IncRndOf shdU1BlkRndOf) k.val := by
    unfold shdU1_blkSegP_run_zk; exact dite_eq_left k.isLt
  rw [hRunEq] at hrun
  obtain ⟨R, hcp, hcr⟩ := shdU1_blkSegP_zkGuarded_ok_core tag Pk (shdU1_sgeom Hdr Pk) (vdChk check0) shdU1_segPaths
    digest (fun _ => 38) (fun _ => 14) (shdU1_bndOpen tag 38) (shdU1_layer k.val k.isLt) (shdU1_blkPub Rp hR k.val k.isLt)
    _ k.val H st x c bnd startTag cr t enc cr' t'
    (shdU1_blkTables Pk k.val w TBprev TBnext (shdU1BlkRndOf c k)) hTabEq TBnext CT rfl rfl hrun
  rw [hcr]
  refine ⟨rfl, ?_⟩
  exact shdU1_blk_outClaims_true_uncond H tag (Pk k.val) w TBprev TBnext
    (shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).rows_len
    (shdU1BlkRndOf c k) _ R hcp

private theorem u1_inSegP_shdP_incP_eq {Hdr Coins : Type} (tag : MTag)
    (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ)
    (C : (HIn → Dig) → ClsStmt Hdr → (shieldS0.Tok → ℕ) → Coins → IncTables (shdVi tag Rp embDigest bInRow)) :
    inSegP (incStageV (fun _ : Hdr => shdVi tag Rp embDigest bInRow) (fun _ => shdGi tag Rp embDigest bInRow))
        (shdP_incP tag Rp embDigest bInRow C)
      = inSegP (incStageV (fun _ : Hdr => shdVi tag Rp embDigest bInRow) (fun _ => rcIncGeom (shdVi tag Rp embDigest bInRow) 28))
          (incP_abs tag (shdVi tag Rp embDigest bInRow) C) := rfl

private theorem u1_inSegP_incP_abs_ok_core {Hdr Coins : Type} (tag : MTag) (V : IncV)
    (C : (HIn → Dig) → ClsStmt Hdr → (shieldS0.Tok → ℕ) → Coins → IncTables V)
    (H : HIn → Dig) (st : ClsStmt Hdr) (x : shieldS0.Tok → ℕ) (c : Coins)
    (bnd startTag : Dig) (cr0 : Carry) (t : Tr)
    (enc : Dig → List UInt8) (cr' : Carry) (t' : Tr)
    (hrun : (inSegP _ (incP_abs tag V C)).run H st x c bnd startTag cr0 t = .ok (enc, cr', t')) :
    ∃ R : IncRun,
      incProve H V (incDataAt H tag shdP_U shdP_hbij V 2 3 256 256 (C H st x c) t) t = .ok R
      ∧ cr' = ⟨R.acc.claims.out, (C H st x c).bRoot⟩ := by
  dsimp only [inSegP, incP_abs, Bind.bind, Except.bind] at hrun
  cases hinc : incProve H V (incDataAt H tag shdP_U shdP_hbij V 2 3 256 256 (C H st x c) t) t with
  | error _ => rw [hinc] at hrun; cases hrun
  | ok R =>
    rw [hinc] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    exact ⟨R, rfl, hrun.2.1.symm⟩

/-- Helper extracting W16R2 `inc_outClaims` ownership (depth `15`) from a successful `inSegP (shdP_incP ...)` step. -/
theorem shdU1_incSegP_out_own {Hdr : Type} (tag : MTag)
    (Rp : ClassifyRunPublicP shieldS0) (hinPub : Rp.inp.Valid) (hV131072 : Rp.inp.V = 131072)
    (embDigest : Dig) (bInRow : ℕ)
    (H : HIn → Dig) (st : ClsStmt Hdr) (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (c : ShdU1Coins) (bnd startTag : Dig) (t : Tr)
    (enc : Dig → List UInt8) (cr' : Carry) (t' : Tr)
    (hrun : (inSegP _ (shdP_incP tag Rp embDigest bInRow
      (fun H' _ x' c' => shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H' x' (shdU1EpBase c') (shdU1IncRndOf c')))).run
        H st x c bnd startTag carry0 t = .ok (enc, cr', t')) :
    let TB0 := shdU1_incTB Rp x (shdU1IncRndOf c)
    cr'.root = rootOf H tag 15 TB0
      ∧ ∀ cl ∈ cr'.pending, ClaimTrue shdP_U (2 ^ 14) 14 TB0.rows (toZClaim cl) := by
  intro TB0
  rw [u1_inSegP_shdP_incP_eq (Hdr := Hdr) tag Rp embDigest bInRow
    (fun H' _ x' c' => shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H' x' (shdU1EpBase c') (shdU1IncRndOf c'))] at hrun
  obtain ⟨R, hinc, hcr⟩ := u1_inSegP_incP_abs_ok_core tag (shdVi tag Rp embDigest bInRow)
    (fun H' _ x' c' => shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H' x' (shdU1EpBase c') (shdU1IncRndOf c'))
    H st x c bnd startTag carry0 t enc cr' t' hrun
  rw [hcr]
  refine ⟨by dsimp only [shdU1_incTables], ?_⟩
  exact (shdU1_inc_arith (Hdr := Hdr) H tag Rp hinPub hV131072 embDigest bInRow x hx
    (shdU1EpBase c) (shdU1IncRndOf c) t R hinc).2

end HelpersU1

/-! ## 2. Recursive 26-Block W16R2 Chain (`blkChainFixedU1Prog` + `.run` + `SliceSpecU1`) -/

section BlkChainU1

/-- Static `.pt` length (`211,752`) and total `QLE` (`314,152`) of one W16R2 block + its trailing `posTag`. -/
def blkStepFixedU1Len : ℕ := blkSegFixedU1Len + 2
def blkStepFixedU1Q : ℕ := blkSegFixedU1Q + 2

/-- **Recursive fixed-schedule chain of `count` interior W16R2 blocks starting at `startIdx`**
(`startIdx + count ≤ 26`), each followed by its deduplicated `posTagKeyed` (`e_Bk = s_{B_{k+1}}`).
Returns `(Option (List (List UInt8) × Carry), treeB_{startIdx + count}, t_after, endTag)`. -/
noncomputable def blkChainFixedU1Prog (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins) :
    (startIdx count : ℕ) → startIdx + count ≤ 26 →
    Bool → Carry → MerkleLevels 15 → Dig → Dig → Tr →
    PProg (QB Lq) Dig (Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig)
  | _, 0, _, active, cr, treeB, _, startTag, t =>
    .ret (if active then some ([], cr) else none, treeB, t, startTag)
  | startIdx, count + 1, hEnd, active, cr, treeB, bnd, startTag, t =>
    (blkSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x hx c ⟨startIdx, by omega⟩ active cr treeB bnd startTag t).andThen fun bR =>
      (posTagKeyed Lq (by omega) key bR.2.2).andThen fun endTag =>
        let active' := bR.1.isSome
        let cr' := match bR.1 with | some (_, c') => c' | none => carry0
        (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x hx c (startIdx + 1) count (by omega) active' cr' bR.2.1 bnd endTag bR.2.2).andThen fun rest =>
          match bR.1, rest.1 with
          | some (enc, _), some (bs, crOut) =>
            .ret (some (enc endTag :: bs, crOut), rest.2.1, rest.2.2.1, rest.2.2.2)
          | _, _ => .ret (none, rest.2.1, rest.2.2.1, rest.2.2.2)

/-- Static point schedule of `blkChainFixedU1Prog` for `count` W16R2 blocks starting at `startIdx`. -/
def blkChainFixedU1Sched (Pk : ℕ → BlockParams) :
    (startIdx count : ℕ) → startIdx + count ≤ 26 → ℕ → ℕ → (ℕ → RawPtSpecU1)
  | _, 0, _, _, _ => fun _ => .absorb 0
  | startIdx, count + 1, hEnd, base, tip =>
    let bSeg := base + blkSegFixedU1Len
    let bStep := base + blkStepFixedU1Len
    spliceSchedU1 bSeg (blkSegFixedU1Sched (Pk startIdx) ⟨startIdx, by omega⟩ base tip)
      (spliceSchedU1 bStep (fun j => if j = bSeg then .squeeze (bSeg - 1) else .squeeze bSeg)
        (spliceSchedU1 (bStep + blkStepFixedU1Len * count)
          (blkChainFixedU1Sched Pk (startIdx + 1) count (by omega) bStep (bSeg - 1))
          (fun _ => .absorb 0)))

private theorem u1_run_andThen_fst_none3 {Q R α β γ δ ε : Type}
    (p : PProg Q R α) (f : α → PProg Q R (Option β × γ × δ × ε)) (G : Q → R)
    (hf : ∀ a, ((f a).run G).1 = none) : ((p.andThen f).run G).1 = none := by
  rw [PProg.run_andThen]; exact hf (p.run G)

private theorem u1_run_andThen_fst_none_of {Q R α β γ δ ε : Type}
    (p : PProg Q R (Option α × β × γ))
    (f : Option α × β × γ → PProg Q R (Option δ × β × γ × ε)) (G : Q → R)
    (hp : (p.run G).1 = none)
    (hf : ∀ bR, bR.1 = none → ((f bR).run G).1 = none) :
    ((p.andThen f).run G).1 = none := by
  rw [PProg.run_andThen]; exact hf (p.run G) hp

private theorem u1_run_andThen_fst_none_of_congr {Q R α β γ δ ε : Type}
    {p₁ p₂ : PProg Q R (Option α × β × γ)} (hpEq : p₁ = p₂)
    (f : Option α × β × γ → PProg Q R (Option δ × β × γ × ε)) (G : Q → R)
    (hp : (p₁.run G).1 = none)
    (hf : ∀ bR, bR.1 = none → ((f bR).run G).1 = none) :
    ((p₂.andThen f).run G).1 = none := by
  rw [← hpEq, PProg.run_andThen]; exact hf (p₁.run G) hp

private theorem u1_run_andThen_eq_const {Q R α β : Type}
    (p : PProg Q R α) (f : α → PProg Q R β) (G : Q → R) (y : β)
    (hf : ∀ a, (f a).run G = y) : (p.andThen f).run G = y := by
  rw [PProg.run_andThen]; exact hf (p.run G)

private theorem u1_run_andThen_eq_prop {Q R α β : Type}
    (p : PProg Q R α) (f : α → PProg Q R β) (G : Q → R) {A : α → Prop} {rhs : β}
    (hp : A (p.run G))
    (hf : ∀ a, A a → (f a).run G = rhs) : (p.andThen f).run G = rhs := by
  rw [PProg.run_andThen]; exact hf (p.run G) hp

private theorem u1_run_andThen_eq_prop_congr {Q R α β : Type}
    {p₁ p₂ : PProg Q R α} (hpEq : p₁ = p₂) (f : α → PProg Q R β) (G : Q → R)
    {A : α → Prop} {rhs : β}
    (hp : A (p₁.run G))
    (hf : ∀ a, A a → (f a).run G = rhs) : (p₂.andThen f).run G = rhs := by
  rw [← hpEq, PProg.run_andThen]; exact hf (p₁.run G) hp

private theorem u1_run_andThen_goal_congr {Q R α β : Type}
    {p₁ p₂ : PProg Q R α} (hpEq : p₁ = p₂) (f : α → PProg Q R β) (G : Q → R)
    {A : α → Prop} (B : β → Prop)
    (hp : A (p₁.run G))
    (hf : ∀ a, A a → B ((f a).run G)) : B ((p₂.andThen f).run G) := by
  rw [← hpEq, PProg.run_andThen]; exact hf (p₁.run G) hp

theorem blkChainFixedU1Prog_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins) (G : QB Lq → Dig) :
    ∀ (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26)
      (cr : Carry) (treeB : MerkleLevels 15) (bnd startTag : Dig) (t : Tr),
      ((blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x hx c startIdx count hEnd false cr treeB bnd startTag t).run G).1 = none
  | _, 0, _, _, _, _, _, _ => rfl
  | startIdx, count + 1, hEnd, cr, treeB, bnd, startTag, t => by
    unfold blkChainFixedU1Prog
    refine u1_run_andThen_fst_none_of _ _ G
      (blkSegFixedU1Prog_run_inactive Lq hL20 tag key Rp hR hweights hinPub
        ioIn ioOut blkDig x hx c ⟨startIdx, by omega⟩ cr treeB bnd startTag t G)
      fun bR hb => u1_run_andThen_fst_none3 _ _ G fun _ => u1_run_andThen_fst_none3 _ _ G fun rest => ?_
    rw [hb]; cases rest.1 <;> rfl

/-- **Exact `.run` equivalence for `blkChainFixedU1Prog`**:
inductively matches `proveSegs` on `((List.range' startIdx count).map (shdU1_blkSegP_run_zk ...))`
AND propagates depth-15 `treeB_{startIdx + count}` ownership and `endTag = posTag H t_after`! -/
theorem blkChainFixedU1Prog_run {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig) (blkDig : Fin 26 → Dig)
    (st : ClsStmt Hdr) (hdig : ∀ k : Fin 26, digest st k.val = blkDig k)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins) (bnd : Dig) (G : QB Lq → Dig) :
    ∀ (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26)
      (cr : Carry) (treeB : MerkleLevels 15) (t : Tr),
      t.key = key →
      (∀ (j : ℕ) (hj : j < 2 ^ 15),
        treeB.path j hj = pathOf (liftH G) tag 15
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx, by omega⟩) j) →
      (cr.root = rootOf (liftH G) tag 15
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx, by omega⟩)
        ∧ ∀ cl ∈ cr.pending, ClaimTrue shdP_U (2 ^ 14) 14
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx, by omega⟩).rows (toZClaim cl)) →
      let res := (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        x hx c startIdx count hEnd true cr treeB bnd (Exec.Block.posTag (liftH G) t) t).run G
      match proveSegs (liftH G) st x c bnd
          ((List.range' startIdx count).map (shdU1_blkSegP_run_zk tag ioIn ioOut (checkField shdU1_blkOpenGeom)
            Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) check0 digest shdU1IncRndOf shdU1BlkRndOf)) cr t with
      | .ok (bs, crOut, tOut) =>
        res.1 = some (bs, crOut)
          ∧ res.2.2.1 = tOut
          ∧ res.2.2.2 = Exec.Block.posTag (liftH G) tOut
          ∧ tOut.key = key
          ∧ (∀ (j : ℕ) (hj : j < 2 ^ 15),
              res.2.1.path j hj = pathOf (liftH G) tag 15
                (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + count, by omega⟩) j)
          ∧ (crOut.root = rootOf (liftH G) tag 15
                (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + count, by omega⟩)
              ∧ ∀ cl ∈ crOut.pending, ClaimTrue shdP_U (2 ^ 14) 14
                (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + count, by omega⟩).rows (toZClaim cl))
      | .error () => res.1 = none
  | startIdx, 0, hEnd, cr, treeB, t, htKey, htree, hOwn => by
    dsimp only [blkChainFixedU1Prog, List.range'_zero, List.map_nil, proveSegs, PProg.run]
    simp only [↓reduceIte]
    exact ⟨rfl, rfl, rfl, htKey, htree, hOwn⟩
  | startIdx, count + 1, hEnd, cr, treeB, t, htKey, htree, hOwn => by
    dsimp only
    let k : Fin 26 := ⟨startIdx, by omega⟩
    simp only [List.range'_succ, List.map_cons, proveSegs, Bind.bind, Except.bind]
    have hbRun := blkSegFixedU1Prog_run (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut
      check0 digest blkDig k st (hdig k) x hx c cr treeB bnd (Exec.Block.posTag (liftH G) t) t htKey G htree hOwn
    have hbKey := blkSegFixedU1Prog_run_key Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut
      blkDig x hx c k true cr treeB bnd (Exec.Block.posTag (liftH G) t) t G
    rcases hbRun with ⟨hbTree, hbMatch⟩
    cases h1 : (shdU1_blkSegP_run_zk tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
        (fun b hb => (hweights b hb).act0) check0 digest shdU1IncRndOf shdU1BlkRndOf startIdx).run
          (liftH G) st x c bnd (Exec.Block.posTag (liftH G) t) cr t with
    | error u =>
      cases u
      rw [h1] at hbMatch; dsimp only at hbMatch ⊢
      unfold blkChainFixedU1Prog
      refine u1_run_andThen_fst_none_of_congr (by congr) _ G hbMatch fun bR hb =>
        u1_run_andThen_fst_none3 _ _ G fun _ => u1_run_andThen_fst_none3 _ _ G fun rest => ?_
      rw [hb]; cases rest.1 <;> rfl
    | ok v1 =>
      rcases v1 with ⟨enc, cr1, t1⟩
      rw [h1] at hbMatch; dsimp only at hbMatch ⊢
      have hOwn1 := shdU1_blkSegP_run_zk_out_own tag ioIn ioOut Rp hR hweights hinPub check0 digest
        (liftH G) st x hx c k bnd (Exec.Block.posTag (liftH G) t) cr t enc cr1 t1 h1
      cases hrest : proveSegs (liftH G) st x c bnd
          ((List.range' (startIdx + 1) count).map (shdU1_blkSegP_run_zk tag ioIn ioOut (checkField shdU1_blkOpenGeom)
            Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) check0 digest shdU1IncRndOf shdU1BlkRndOf)) cr1 t1 with
      | error u =>
        cases u; dsimp only
        unfold blkChainFixedU1Prog
        refine u1_run_andThen_goal_congr
          (A := fun bR : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr =>
            (bR.2.1.getRoot = rootOf (liftH G) tag 15
                (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
              ∧ ∀ (j : ℕ) (hj : j < 2 ^ 15), bR.2.1.path j hj = pathOf (liftH G) tag 15
                  (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) j)
            ∧ (bR.1 = some (enc, cr1) ∧ bR.2.2 = t1)
            ∧ bR.2.2.key = key)
          (by congr) _ G
          (fun res : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig => res.1 = none)
          ⟨hbTree, hbMatch, hbKey⟩ fun bR ⟨hbTree', hbMatch', hbKey'⟩ => ?_
        rw [u1_run_andThen_posTag hbKey', hbMatch'.1, hbMatch'.2]
        dsimp only [Option.isSome_some]
        have ht1Key : t1.key = key := hbMatch'.2 ▸ hbKey'
        have ih := blkChainFixedU1Prog_run Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut check0 digest blkDig
          st hdig x hx c bnd G (startIdx + 1) count (by omega) cr1 bR.2.1 t1 ht1Key hbTree'.2 hOwn1
        rw [hrest] at ih; dsimp only at ih
        refine u1_run_andThen_goal_congr
          (A := fun restR : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig => restR.1 = none)
          (by congr) _ G
          (fun res : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig => res.1 = none)
          ih fun restR hnone => ?_
        rw [hnone]; rfl
      | ok v2 =>
        rcases v2 with ⟨bs, crOut, tOut⟩
        dsimp only
        unfold blkChainFixedU1Prog
        refine u1_run_andThen_goal_congr
          (A := fun bR : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr =>
            (bR.2.1.getRoot = rootOf (liftH G) tag 15
                (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
              ∧ ∀ (j : ℕ) (hj : j < 2 ^ 15), bR.2.1.path j hj = pathOf (liftH G) tag 15
                  (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) j)
            ∧ (bR.1 = some (enc, cr1) ∧ bR.2.2 = t1)
            ∧ bR.2.2.key = key)
          (by congr) _ G
          (fun res : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig =>
            res.1 = some (enc (Exec.Block.posTag (liftH G) t1) :: bs, crOut)
              ∧ res.2.2.1 = tOut
              ∧ res.2.2.2 = Exec.Block.posTag (liftH G) tOut
              ∧ tOut.key = key
              ∧ (∀ (j : ℕ) (hj : j < 2 ^ 15),
                  res.2.1.path j hj = pathOf (liftH G) tag 15
                    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + (count + 1), by omega⟩) j)
              ∧ (crOut.root = rootOf (liftH G) tag 15
                    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + (count + 1), by omega⟩)
                  ∧ ∀ cl ∈ crOut.pending, ClaimTrue shdP_U (2 ^ 14) 14
                    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + (count + 1), by omega⟩).rows (toZClaim cl)))
          ⟨hbTree, hbMatch, hbKey⟩ fun bR ⟨hbTree', hbMatch', hbKey'⟩ => ?_
        rw [u1_run_andThen_posTag hbKey', hbMatch'.1, hbMatch'.2]
        dsimp only [Option.isSome_some]
        have ht1Key : t1.key = key := hbMatch'.2 ▸ hbKey'
        have ih := blkChainFixedU1Prog_run Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut check0 digest blkDig
          st hdig x hx c bnd G (startIdx + 1) count (by omega) cr1 bR.2.1 t1 ht1Key hbTree'.2 hOwn1
        rw [hrest] at ih; dsimp only at ih
        refine u1_run_andThen_goal_congr
          (A := fun restR : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig =>
            restR.1 = some (bs, crOut) ∧ restR.2.2.1 = tOut ∧ restR.2.2.2 = Exec.Block.posTag (liftH G) tOut
              ∧ tOut.key = key
              ∧ (∀ (j : ℕ) (hj : j < 2 ^ 15), restR.2.1.path j hj = pathOf (liftH G) tag 15
                  (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + 1 + count, by omega⟩) j)
              ∧ (crOut.root = rootOf (liftH G) tag 15
                    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + 1 + count, by omega⟩)
                  ∧ ∀ cl ∈ crOut.pending, ClaimTrue shdP_U (2 ^ 14) 14
                    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + 1 + count, by omega⟩).rows (toZClaim cl)))
          (by congr) _ G
          (fun res : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig =>
            res.1 = some (enc (Exec.Block.posTag (liftH G) t1) :: bs, crOut)
              ∧ res.2.2.1 = tOut
              ∧ res.2.2.2 = Exec.Block.posTag (liftH G) tOut
              ∧ tOut.key = key
              ∧ (∀ (j : ℕ) (hj : j < 2 ^ 15),
                  res.2.1.path j hj = pathOf (liftH G) tag 15
                    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + (count + 1), by omega⟩) j)
              ∧ (crOut.root = rootOf (liftH G) tag 15
                    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + (count + 1), by omega⟩)
                  ∧ ∀ cl ∈ crOut.pending, ClaimTrue shdP_U (2 ^ 14) 14
                    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx + (count + 1), by omega⟩).rows (toZClaim cl)))
          ih fun restR ⟨h2o, h2t, h2e, h2k, h2tr, h2own⟩ => ?_
        rw [h2o]; dsimp only
        have hidx : (⟨startIdx + 1 + count, by omega⟩ : Fin 27) = ⟨startIdx + (count + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        exact ⟨rfl, h2t, h2e, h2k,
          fun j hj => (h2tr j hj).trans (congrArg (fun idx => pathOf (liftH G) tag 15
            (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx) j) hidx),
          h2own.1.trans (congrArg (fun idx => rootOf (liftH G) tag 15
            (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx)) hidx),
          fun cl hcl => (congrArg (fun idx => ClaimTrue shdP_U (2 ^ 14) 14
            (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx).rows (toZClaim cl)) hidx).mp
            (h2own.2 cl hcl)⟩

theorem blkChainFixedU1Prog_run_err {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig) (blkDig : Fin 26 → Dig)
    (st : ClsStmt Hdr) (hdig : ∀ k : Fin 26, digest st k.val = blkDig k)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins) (bnd : Dig) (G : QB Lq → Dig)
    (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26)
    (cr : Carry) (treeB : MerkleLevels 15) (t : Tr) (htKey : t.key = key)
    (htree : ∀ (j : ℕ) (hj : j < 2 ^ 15),
      treeB.path j hj = pathOf (liftH G) tag 15
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx, by omega⟩) j)
    (hOwn : cr.root = rootOf (liftH G) tag 15
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx, by omega⟩)
        ∧ ∀ cl ∈ cr.pending, ClaimTrue shdP_U (2 ^ 14) 14
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx, by omega⟩).rows (toZClaim cl))
    (herr : proveSegs (liftH G) st x c bnd
        ((List.range' startIdx count).map (shdU1_blkSegP_run_zk tag ioIn ioOut (checkField shdU1_blkOpenGeom)
          Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) check0 digest shdU1IncRndOf shdU1BlkRndOf)) cr t = .error ()) :
    ((blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x hx c startIdx count hEnd true cr treeB bnd (Exec.Block.posTag (liftH G) t) t).run G).1 = none := by
  have h := blkChainFixedU1Prog_run (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut check0 digest blkDig
    st hdig x hx c bnd G startIdx count hEnd cr treeB t htKey htree hOwn
  rw [herr] at h
  exact h

theorem blkChainFixedU1Prog_run_ok {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig) (blkDig : Fin 26 → Dig)
    (st : ClsStmt Hdr) (hdig : ∀ k : Fin 26, digest st k.val = blkDig k)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins) (bnd : Dig) (G : QB Lq → Dig)
    (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26)
    (cr : Carry) (treeB : MerkleLevels 15) (t : Tr) (htKey : t.key = key)
    (htree : ∀ (j : ℕ) (hj : j < 2 ^ 15),
      treeB.path j hj = pathOf (liftH G) tag 15
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx, by omega⟩) j)
    (hOwn : cr.root = rootOf (liftH G) tag 15
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx, by omega⟩)
        ∧ ∀ cl ∈ cr.pending, ClaimTrue shdP_U (2 ^ 14) 14
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx ⟨startIdx, by omega⟩).rows (toZClaim cl))
    (bs : List (List UInt8)) (crOut : Carry) (tOut : Tr)
    (idxEnd : Fin 27) (hidxEnd : idxEnd.val = startIdx + count)
    (hok : proveSegs (liftH G) st x c bnd
        ((List.range' startIdx count).map (shdU1_blkSegP_run_zk tag ioIn ioOut (checkField shdU1_blkOpenGeom)
          Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) check0 digest shdU1IncRndOf shdU1BlkRndOf)) cr t = .ok (bs, crOut, tOut)) :
    let res := (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x hx c startIdx count hEnd true cr treeB bnd (Exec.Block.posTag (liftH G) t) t).run G
    res.1 = some (bs, crOut)
      ∧ res.2.2.1 = tOut
      ∧ res.2.2.2 = Exec.Block.posTag (liftH G) tOut
      ∧ tOut.key = key
      ∧ (∀ (j : ℕ) (hj : j < 2 ^ 15),
          res.2.1.path j hj = pathOf (liftH G) tag 15
            (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idxEnd) j)
      ∧ (crOut.root = rootOf (liftH G) tag 15
            (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idxEnd)
          ∧ ∀ cl ∈ crOut.pending, ClaimTrue shdP_U (2 ^ 14) 14
            (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idxEnd).rows (toZClaim cl)) := by
  have h := blkChainFixedU1Prog_run (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut check0 digest blkDig
    st hdig x hx c bnd G startIdx count hEnd cr treeB t htKey htree hOwn
  rw [hok] at h
  have hEq : ∀ (hLt : startIdx + count < 27), idxEnd = ⟨startIdx + count, hLt⟩ := fun _ => Fin.ext hidxEnd
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, h4,
    fun j hj => by rw [hEq]; exact h5 j hj,
    by rw [hEq]; exact h6⟩

/-- **Inductive `SliceSpecU1` for `blkChainFixedU1Prog`**:
handles any `count` W16R2 blocks starting at `startIdx` (`startIdx + count ≤ 26`) in O(1) proof size! -/
theorem blkChainFixedU1SliceSpec {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {tag : MTag} {key : Option Dig} (hsep : KeySep tag key) (domain shape : List UInt8)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (ioIn ioOut : ℕ) (blkDig : Fin 26 → Dig)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (c : ShdU1Coins) :
    ∀ (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26)
      (active : Bool) (cr : Carry) (treeB : MerkleLevels 15) (bnd startTag : Dig) (t : Tr)
      (base : ℕ) (st : TrChainState base) (htip : st.hasTip = true),
      let Pk := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp
      let stOut : TrChainState (base + blkStepFixedU1Len * count) :=
        if hc : count = 0 then
          ⟨st.hasTip, st.trTip, fun h => by have := st.htip_lt h; omega, st.afterPosTag, st.hpos⟩
        else
          ⟨true, base + blkStepFixedU1Len * count - 3, fun _ => by unfold blkStepFixedU1Len blkSegFixedU1Len; omega,
            true, fun _ => rfl⟩
      SliceSpecU1 Lq tag key domain shape c
        (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
          x hx c startIdx count hEnd active cr treeB bnd startTag t)
        base (blkStepFixedU1Len * count) (blkStepFixedU1Q * count)
        (6956 * count) (6956 * count) (102400 * count) (102396 * count)
        st stOut (blkChainTreeSet startIdx count)
        (blkChainFixedU1Sched Pk startIdx count hEnd base st.trTip)
        (fun _ v => t.state = v st.trTip ∧ (count = 0 → treeB = levelsOfV v 15 (base - 2 - blkSegFixedU1Len)))
        (fun _ v res =>
          res.2.2.1.state = v stOut.trTip
            ∧ (0 < count → res.2.1 = levelsOfV v 15 (base + blkStepFixedU1Len * (count - 1)))
            ∧ (count = 0 → res.2.1 = treeB))
  | startIdx, 0, hEnd, active, cr, treeB, bnd, startTag, t, base, st, htip => by
    dsimp only
    unfold blkChainFixedU1Prog blkChainFixedU1Sched
    rw [dite_eq_left rfl]
    exact (retSliceSpecU1 (if active then some ([], cr) else none, treeB, t, startTag) base st
      (fun _ v => t.state = v st.trTip ∧ (0 = 0 → treeB = levelsOfV v 15 (base - 2 - blkSegFixedU1Len)))
      (fun _ v res => res.2.2.1.state = v st.trTip
        ∧ (0 < 0 → res.2.1 = levelsOfV v 15 (base + blkStepFixedU1Len * (0 - 1)))
        ∧ (0 = 0 → res.2.1 = treeB))
      (fun _ _ hp => ⟨hp.1, fun h => by omega, fun _ => rfl⟩)).congr
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by apply trChainState_heq (by omega) rfl rfl rfl)
      (fun _ hf => by cases hf) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  | startIdx, count + 1, hEnd, active, cr, treeB, bnd, startTag, t, base, st, htip => by
    dsimp only
    unfold blkChainFixedU1Prog blkChainFixedU1Sched
    let Pk := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp
    let k : Fin 26 := ⟨startIdx, by omega⟩
    let bSeg := base + blkSegFixedU1Len
    let bStep := base + blkStepFixedU1Len
    let stSeg := trChainTip base blkSegFixedU1Len (by unfold blkSegFixedU1Len; omega)
    let stStep : TrChainState bStep :=
      ⟨true, bSeg - 1, fun _ => by unfold bStep bSeg blkStepFixedU1Len blkSegFixedU1Len; omega, true, fun _ => rfl⟩
    let stOut : TrChainState (base + blkStepFixedU1Len * (count + 1)) :=
      ⟨true, base + blkStepFixedU1Len * (count + 1) - 3, fun _ => by unfold blkStepFixedU1Len blkSegFixedU1Len; omega,
        true, fun _ => rfl⟩
    rw [dite_eq_right (Nat.succ_ne_zero count)]
    have hBlk := blkSegFixedU1SliceSpec hL20 hsep domain shape Rp hR hweights hinPub
      ioIn ioOut blkDig x hx c k active cr treeB bnd startTag t base st htip
    have hAfterBlk : ∀ bR : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr,
        SliceSpecU1 Lq tag key domain shape c
          ((posTagKeyed Lq (by omega) key bR.2.2).andThen fun endTag =>
            (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
              x hx c (startIdx + 1) count (by omega) bR.1.isSome
              (match bR.1 with | some (_, c') => c' | none => carry0) bR.2.1 bnd endTag bR.2.2).andThen fun rest =>
              match bR.1, rest.1 with
              | some (enc, _), some (bs, crOut) =>
                .ret (some (enc endTag :: bs, crOut), rest.2.1, rest.2.2.1, rest.2.2.2)
              | _, _ => .ret (none, rest.2.1, rest.2.2.1, rest.2.2.2))
          bSeg (2 + blkStepFixedU1Len * count) (2 + blkStepFixedU1Q * count)
          (2 + 6956 * count) (2 + 6956 * count) (0 + 102400 * count) (0 + 102396 * count)
          stSeg (stOut.cast (show base + blkStepFixedU1Len * (count + 1) = bSeg + (2 + blkStepFixedU1Len * count) by unfold bSeg blkStepFixedU1Len; ring))
          (blkChainTreeSet (startIdx + 1) count)
          (spliceSchedU1 bStep (fun j => if j = bSeg then .squeeze (bSeg - 1) else .squeeze bSeg)
            (spliceSchedU1 (bStep + blkStepFixedU1Len * count)
              (blkChainFixedU1Sched Pk (startIdx + 1) count (by omega) bStep (bSeg - 1))
              (fun _ => .absorb 0)))
          (fun _ v => bR.2.1 = levelsOfV v 15 base ∧ bR.2.2.state = v (bSeg - 1))
          (fun _ v res =>
            res.2.2.1.state = v stOut.trTip
              ∧ res.2.1 = levelsOfV v 15 (base + blkStepFixedU1Len * count)) := by
      intro bR
      have hPos := posTagSliceSpecU1 (Lq := Lq) (by omega) hsep domain shape c bR.2.2 bSeg stSeg rfl rfl
      have hAfterPos : ∀ endTag : Dig,
          SliceSpecU1 Lq tag key domain shape c
            ((blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
              x hx c (startIdx + 1) count (by omega) bR.1.isSome
              (match bR.1 with | some (_, c') => c' | none => carry0) bR.2.1 bnd endTag bR.2.2).andThen fun rest =>
                match bR.1, rest.1 with
                | some (enc, _), some (bs, crOut) =>
                  .ret (some (enc endTag :: bs, crOut), rest.2.1, rest.2.2.1, rest.2.2.2)
                | _, _ => .ret (none, rest.2.1, rest.2.2.1, rest.2.2.2))
            bStep (blkStepFixedU1Len * count) (blkStepFixedU1Q * count)
            (6956 * count) (6956 * count) (102400 * count) (102396 * count)
            stStep (stOut.cast (show base + blkStepFixedU1Len * (count + 1) = bStep + blkStepFixedU1Len * count by unfold bStep blkStepFixedU1Len; ring))
            (blkChainTreeSet (startIdx + 1) count)
            (spliceSchedU1 (bStep + blkStepFixedU1Len * count)
              (blkChainFixedU1Sched Pk (startIdx + 1) count (by omega) bStep (bSeg - 1))
              (fun _ => .absorb 0))
            (fun _ v => bR.2.1 = levelsOfV v 15 base ∧ bR.2.2.state = v (bSeg - 1))
            (fun _ v res =>
              res.2.2.1.state = v stOut.trTip
                ∧ res.2.1 = levelsOfV v 15 (base + blkStepFixedU1Len * count)) := by
        intro endTag
        have ih := blkChainFixedU1SliceSpec hL20 hsep domain shape Rp hR hweights hinPub ioIn ioOut blkDig
          x hx c (startIdx + 1) count (by omega) bR.1.isSome
          (match bR.1 with | some (_, c') => c' | none => carry0) bR.2.1 bnd endTag bR.2.2
          bStep stStep rfl
        dsimp only at ih
        let stIH : TrChainState (bStep + blkStepFixedU1Len * count) :=
          if hc : count = 0 then
            ⟨stStep.hasTip, stStep.trTip, fun h => by have := stStep.htip_lt h; omega, stStep.afterPosTag, stStep.hpos⟩
          else
            ⟨true, bStep + blkStepFixedU1Len * count - 3, fun _ => by unfold blkStepFixedU1Len blkSegFixedU1Len; omega,
              true, fun _ => rfl⟩
        have hstIH : stOut.cast (show base + blkStepFixedU1Len * (count + 1) = bStep + blkStepFixedU1Len * count by unfold bStep blkStepFixedU1Len; ring) = stIH := by
          apply TrChainState.ext
          · unfold TrChainState.cast stIH; split_ifs <;> rfl
          · unfold TrChainState.cast stIH stOut stStep bStep bSeg blkStepFixedU1Len blkSegFixedU1Len
            split_ifs with hc
            · subst hc; dsimp only; omega
            · dsimp only; omega
          · unfold TrChainState.cast stIH; split_ifs <;> rfl
        have htrTipEq : stIH.trTip = stOut.trTip := congrArg TrChainState.trTip hstIH.symm
        have hRet : ∀ rest : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig,
            SliceSpecU1 Lq tag key domain shape c
              (match bR.1, rest.1 with
              | some (enc, _), some (bs, crOut) =>
                .ret (some (enc endTag :: bs, crOut), rest.2.1, rest.2.2.1, rest.2.2.2)
              | _, _ => .ret (none, rest.2.1, rest.2.2.1, rest.2.2.2))
              (bStep + blkStepFixedU1Len * count) 0 0 0 0 0 0 stIH stIH (fun _ => False) (fun _ => .absorb 0)
              (fun _ v => (rest.2.2.1.state = v stIH.trTip
                  ∧ (0 < count → rest.2.1 = levelsOfV v 15 (bStep + blkStepFixedU1Len * (count - 1))))
                ∧ (count = 0 → rest.2.1 = bR.2.1)
                ∧ bR.2.1 = levelsOfV v 15 base)
              (fun _ v res =>
                res.2.2.1.state = v stOut.trTip
                  ∧ res.2.1 = levelsOfV v 15 (base + blkStepFixedU1Len * count)) := by
          intro rest
          have hpostEq : ∀ (H : QB Lq → Dig) (v : ℕ → Dig),
              ((rest.2.2.1.state = v stIH.trTip
                  ∧ (0 < count → rest.2.1 = levelsOfV v 15 (bStep + blkStepFixedU1Len * (count - 1))))
                ∧ (count = 0 → rest.2.1 = bR.2.1)
                ∧ bR.2.1 = levelsOfV v 15 base) →
              rest.2.2.1.state = v stOut.trTip ∧ rest.2.1 = levelsOfV v 15 (base + blkStepFixedU1Len * count) := by
            intro _ v ⟨⟨h1, h2⟩, h3, h4⟩
            refine ⟨by rwa [htrTipEq] at h1, ?_⟩
            cases count with
            | zero => rw [h3 rfl, h4, Nat.mul_zero, Nat.add_zero]
            | succ c' =>
              have := h2 (Nat.succ_pos c')
              rw [this]; congr 1; simp only [Nat.add_sub_cancel]; unfold bStep blkStepFixedU1Len; ring
          cases bR.1 <;> cases rest.1 <;>
            exact retSliceSpecU1 _ _ stIH _ _ hpostEq
        have ih'' : SliceSpecU1 Lq tag key domain shape c
            (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
              x hx c (startIdx + 1) count (by omega) bR.1.isSome
              (match bR.1 with | some (_, c') => c' | none => carry0) bR.2.1 bnd endTag bR.2.2)
            bStep (blkStepFixedU1Len * count) (blkStepFixedU1Q * count)
            (6956 * count) (6956 * count) (102400 * count) (102396 * count)
            stStep stIH (blkChainTreeSet (startIdx + 1) count)
            (blkChainFixedU1Sched Pk (startIdx + 1) count (by omega) bStep (bSeg - 1))
            (fun _ v => bR.2.1 = levelsOfV v 15 base ∧ bR.2.2.state = v (bSeg - 1))
            (fun _ v rest =>
              (rest.2.2.1.state = v stIH.trTip
                ∧ (0 < count → rest.2.1 = levelsOfV v 15 (bStep + blkStepFixedU1Len * (count - 1))))
              ∧ (count = 0 → rest.2.1 = bR.2.1)
              ∧ bR.2.1 = levelsOfV v 15 base) :=
          { ih with
            hpt_match := fun H v j hp h1 h2 =>
              ih.hpt_match H v j
                ⟨hp.2, fun _ => hp.1.trans (congrArg (levelsOfV v 15) (by unfold bStep blkStepFixedU1Len; omega))⟩ h1 h2
            hpost := fun H v hp =>
              let hp' := ih.hpost H v
                ⟨hp.2, fun _ => hp.1.trans (congrArg (levelsOfV v 15) (by unfold bStep blkStepFixedU1Len; omega))⟩
              ⟨⟨hp'.1, hp'.2.1⟩, hp'.2.2, hp.1⟩ }
        exact (ih''.andThen hRet (fun _ _ hf => hf)).congr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by apply trChainState_heq (by omega) (congrArg TrChainState.hasTip hstIH.symm)
                (congrArg TrChainState.trTip hstIH.symm) (congrArg TrChainState.afterPosTag hstIH.symm))
          (fun _ h => by rcases h with h | h; exact h; cases h)
          (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
      have hPos' : SliceSpecU1 Lq tag key domain shape c (posTagKeyed Lq (by omega) key bR.2.2)
          bSeg 2 2 2 2 0 0 stSeg stStep (fun _ => False)
          (fun j => if j = bSeg then .squeeze (bSeg - 1) else .squeeze bSeg)
          (fun _ v => bR.2.1 = levelsOfV v 15 base ∧ bR.2.2.state = v (bSeg - 1))
          (fun _ v _ => bR.2.1 = levelsOfV v 15 base ∧ bR.2.2.state = v (bSeg - 1)) :=
        hPos.congr rfl le_rfl le_rfl le_rfl le_rfl le_rfl
          (TrChainState.ext rfl rfl rfl)
          (fun _ h => h) (fun _ _ hp => hp.2) (fun _ _ _ hp _ => hp)
      have hPos'' := hPos'.andThen hAfterPos (fun _ hf => by cases hf)
      exact hPos''.congr rfl le_rfl le_rfl le_rfl le_rfl le_rfl
        (TrChainState.ext rfl rfl rfl)
        (fun _ h => by rcases h with hf | h; cases hf; exact h)
        (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
    have hdisj : ∀ tid, blkTreeSet k tid → ¬ blkChainTreeSet (startIdx + 1) count tid := by
      rintro tid ht ⟨k', hk1, _, ht'⟩
      rcases ht with rfl | rfl | rfl | rfl <;> rcases ht' with h | h | h | h <;> cases h <;>
        exact Nat.not_succ_le_self k'.val hk1
    have hcomb := hBlk.andThen hAfterBlk hdisj
    exact hcomb.congr
      (by unfold blkStepFixedU1Len; ring) (le_of_eq (by unfold blkStepFixedU1Q; ring))
      (by omega) (by omega) (by omega) (by omega)
      (TrChainState.ext rfl rfl rfl)
      (fun tid h => by
        rcases h with ht | ⟨k', hk1, hk2, ht'⟩
        · exact ⟨k, le_rfl, by dsimp only [k]; omega, ht⟩
        · exact ⟨k', by omega, by omega, ht'⟩)
      (fun _ _ hp => hp.1)
      (fun _ _ res _ hr => ⟨hr.1, fun _ => by simpa [Nat.add_sub_cancel] using hr.2, fun h => by cases h⟩)

end BlkChainU1

/-! ## 3. Full 28-Segment W16R2 Run `PProg` (`shdU1_runFixedProg` + `.run` + `SliceSpecU1` + `ShdU1ScheduleMatch`) -/

section FullRunProgU1

/-- **Full 28-segment fixed-schedule W16R2 Shieldstral-1.0-3B T128 (`export_u1`) honest-prover `PProg`**
(`5,724,053` `.pt`s, `8,494,999` total queries, `112` Merkle trees, `0` duplicate `posTag` / opening draws). -/
noncomputable def shdU1_runFixedProg {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) :
    PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt) :=
  let verdict := (classifySpecP Rp x.1).getD 0
  let TE := shdP_epTable (Hdr := Hdr) tag x.1 (shdU1EpBase c)
  (merkleTableProg Lq (by omega) tag 11 6 (by omega) TE
      (fun j => (shdP_epTable_cols_length (Hdr := Hdr) tag x.1 (shdU1EpBase c) j.val).trans
        (shdP_epTable_rows_length (Hdr := Hdr) tag x.1 (shdU1EpBase c)))).andThen fun treeTE =>
    let inRoot := treeTE.getRoot
    (shdU1_hdrPProgF Lq hL20 key (hw hdr) hfit inRoot verdict).andThen fun t0 =>
      let bnd := t0.state
      (posTagKeyed Lq (by omega) key t0).andThen fun sIn =>
        (incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x.1 c treeTE bnd sIn t0).andThen fun incR =>
          (posTagKeyed Lq (by omega) key incR.2.2).andThen fun eIn =>
            let active0 := incR.1.isSome
            let cr0 := match incR.1 with | some (_, cr) => cr | none => carry0
            (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
              x.1 x.2 c 0 26 (by omega) active0 cr0 incR.2.1 bnd eIn incR.2.2).andThen fun blkR =>
              let active26 := blkR.1.isSome
              let cr26 := match blkR.1 with | some (_, cr) => cr | none => carry0
              (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
                x.1 x.2 c active26 cr26 blkR.2.1 bnd blkR.2.2.2 blkR.2.2.1).andThen fun outR =>
                (posTagKeyed Lq (by omega) key outR.2).andThen fun eOut =>
                  match incR.1, blkR.1, outR.1 with
                  | some (incEnc, _), some (blkBytes, _), some outEnc =>
                    .ret (honestStmt hdr inRoot verdict, incEnc eIn :: (blkBytes ++ [outEnc eOut]))
                  | _, _, _ => .ret (refused, [])

/-- Exact static point schedule of `shdU1_runFixedProg` across `[0, shdU1_zkPts)` (`5,724,053` `.pt`s). -/
noncomputable def shdU1_runFixedSched (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ) : ℕ → RawPtSpecU1 :=
  let P0in := shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow
  let P0out := shdP_P0out tag Rp wDigest bOutRow
  let Pk := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp
  let bTE := 4095
  let bHdr := 4102
  let bPosIn := 4104
  let bInc := 4104 + incSegFixedU1Len
  let bPosB0 := bInc + 2
  let bBlks := bPosB0 + blkStepFixedU1Len * 26
  let bOutc := bBlks + outcSegFixedU1Len
  let bEnd := bOutc + 2
  spliceSchedU1 bTE (merkleTreeSchedU1 .te 0)
    (spliceSchedU1 bHdr (rawPtSpecToU1 ∘ hdrSched bTE 4094)
      (spliceSchedU1 bPosIn (fun j => if j = bHdr then .squeeze 4101 else .squeeze bHdr)
        (spliceSchedU1 bInc (incSegFixedU1Sched P0in bPosIn 4101)
          (spliceSchedU1 bPosB0 (fun j => if j = bInc then .squeeze (bInc - 1) else .squeeze bInc)
            (spliceSchedU1 bBlks (blkChainFixedU1Sched Pk 0 26 (by omega) bPosB0 (bInc - 1))
              (spliceSchedU1 bOutc (outcSegFixedU1Sched P0out bBlks (bBlks - 3))
                (spliceSchedU1 bEnd (fun j => if j = bOutc then .squeeze (bOutc - 1) else .squeeze bOutc)
                  (fun _ => .absorb 0))))))))

private theorem u1_three_stage_bind_in_err
    (rIn : Except Unit ((Dig → List UInt8) × Carry × Tr))
    (fBlk : Carry → Tr → Except Unit (List (List UInt8) × Carry × Tr))
    (fOut : Carry → Tr → Except Unit ((Dig → List UInt8) × Carry × Tr))
    (posTag : Tr → Dig) (hIn : rIn = .error ()) :
    (rIn >>= fun r => fBlk r.2.1 r.2.2 >>= fun rb => fOut rb.2.1 rb.2.2 >>= fun ro =>
        .ok (r.1 (posTag r.2.2) :: (rb.1 ++ [ro.1 (posTag ro.2.2)]), ro.2.1, ro.2.2))
    = .error () := by
  rw [hIn]; rfl

private theorem u1_three_stage_bind_blk_err
    (rIn : Except Unit ((Dig → List UInt8) × Carry × Tr))
    (fBlk : Carry → Tr → Except Unit (List (List UInt8) × Carry × Tr))
    (fOut : Carry → Tr → Except Unit ((Dig → List UInt8) × Carry × Tr))
    (posTag : Tr → Dig) (incEnc : Dig → List UInt8) (cr0 : Carry) (t1 : Tr)
    (hIn : rIn = .ok (incEnc, cr0, t1)) (hBlk : fBlk cr0 t1 = .error ()) :
    (rIn >>= fun r => fBlk r.2.1 r.2.2 >>= fun rb => fOut rb.2.1 rb.2.2 >>= fun ro =>
        .ok (r.1 (posTag r.2.2) :: (rb.1 ++ [ro.1 (posTag ro.2.2)]), ro.2.1, ro.2.2))
    = .error () := by
  rw [hIn]; change fBlk cr0 t1 >>= _ = .error (); rw [hBlk]; rfl

private theorem u1_three_stage_bind_out_err
    (rIn : Except Unit ((Dig → List UInt8) × Carry × Tr))
    (fBlk : Carry → Tr → Except Unit (List (List UInt8) × Carry × Tr))
    (fOut : Carry → Tr → Except Unit ((Dig → List UInt8) × Carry × Tr))
    (posTag : Tr → Dig) (incEnc : Dig → List UInt8) (cr0 : Carry) (t1 : Tr)
    (blkBytes : List (List UInt8)) (cr26 : Carry) (t27 : Tr)
    (hIn : rIn = .ok (incEnc, cr0, t1)) (hBlk : fBlk cr0 t1 = .ok (blkBytes, cr26, t27))
    (hOut : fOut cr26 t27 = .error ()) :
    (rIn >>= fun r => fBlk r.2.1 r.2.2 >>= fun rb => fOut rb.2.1 rb.2.2 >>= fun ro =>
        .ok (r.1 (posTag r.2.2) :: (rb.1 ++ [ro.1 (posTag ro.2.2)]), ro.2.1, ro.2.2))
    = .error () := by
  rw [hIn]; change fBlk cr0 t1 >>= _ = .error (); rw [hBlk]
  change fOut cr26 t27 >>= _ = .error (); rw [hOut]; rfl

private theorem u1_three_stage_bind_all_ok
    (rIn : Except Unit ((Dig → List UInt8) × Carry × Tr))
    (fBlk : Carry → Tr → Except Unit (List (List UInt8) × Carry × Tr))
    (fOut : Carry → Tr → Except Unit ((Dig → List UInt8) × Carry × Tr))
    (posTag : Tr → Dig) (incEnc : Dig → List UInt8) (cr0 : Carry) (t1 : Tr)
    (blkBytes : List (List UInt8)) (cr26 : Carry) (t27 : Tr)
    (outEnc : Dig → List UInt8) (crEnd : Carry) (t28 : Tr)
    (hIn : rIn = .ok (incEnc, cr0, t1)) (hBlk : fBlk cr0 t1 = .ok (blkBytes, cr26, t27))
    (hOut : fOut cr26 t27 = .ok (outEnc, crEnd, t28)) :
    (rIn >>= fun r => fBlk r.2.1 r.2.2 >>= fun rb => fOut rb.2.1 rb.2.2 >>= fun ro =>
        .ok (r.1 (posTag r.2.2) :: (rb.1 ++ [ro.1 (posTag ro.2.2)]), ro.2.1, ro.2.2))
    = .ok (incEnc (posTag t1) :: (blkBytes ++ [outEnc (posTag t28)]), crEnd, t28) := by
  rw [hIn]; change fBlk cr0 t1 >>= _ = _; rw [hBlk]
  change fOut cr26 t27 >>= _ = _; rw [hOut]; rfl

private theorem u1_merkleTableProg_pi {Lq : ℕ} {h1 h1' : 64 ≤ Lq} {tag : MTag} {d r : ℕ}
    {h2 h2' : 8 * r ≤ Lq} {T : Table} {hc hc' : ∀ j : Fin (2 ^ d), (T.cols j.val).length = r} :
    merkleTableProg Lq h1 tag d r h2 T hc = merkleTableProg Lq h1' tag d r h2' T hc' := by
  cases Subsingleton.elim h1 h1'; cases Subsingleton.elim h2 h2'; cases Subsingleton.elim hc hc'; rfl

private theorem u1_blkChainFixedProg_pi {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {tag : MTag} {key : Option Dig} {Rp : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run Rp}
    {hweights : ∀ b ∈ Rp.blks, b.pub.Valid} {hinPub : Rp.inp.Valid}
    {ioIn ioOut : ℕ} {blkDig : Fin 26 → Dig}
    {x : shieldS0.Tok → ℕ} {hx hx' : (classifyModelP Rp).admissible x} {c : ShdU1Coins}
    {startIdx count : ℕ} {hEnd hEnd' : startIdx + count ≤ 26}
    {active active' : Bool} {cr cr' : Carry} {treeB : MerkleLevels 15} {bnd startTag : Dig} {t : Tr}
    (ha : active = active') (hcr : cr = cr') :
    blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x hx c startIdx count hEnd active cr treeB bnd startTag t
    = blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
      x hx' c startIdx count hEnd' active' cr' treeB bnd startTag t := by
  cases Subsingleton.elim hx hx'; cases Subsingleton.elim hEnd hEnd'; cases ha; cases hcr; rfl

private theorem u1_outcSegFixedProg_pi {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {tag : MTag} {key : Option Dig} {Rp : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run Rp}
    {hweights : ∀ b ∈ Rp.blks, b.pub.Valid} {hinPub : Rp.inp.Valid} {houtPub : Rp.out.Valid}
    {wDigest : Dig} {bOutRow : ℕ}
    {x : shieldS0.Tok → ℕ} {hx hx' : (classifyModelP Rp).admissible x} {c : ShdU1Coins}
    {active active' : Bool} {cr cr' : Carry} {treeB26 : MerkleLevels 15} {bnd startTag : Dig} {t : Tr}
    (ha : active = active') (hcr : cr = cr') :
    outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x hx c active cr treeB26 bnd startTag t
    = outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x hx' c active' cr' treeB26 bnd startTag t := by
  cases Subsingleton.elim hx hx'; cases ha; cases hcr; rfl

private theorem outcSegFixedU1Prog_run_err_via {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (wDigest : Dig) (bOutRow : ℕ)
    (st : ClsStmt Hdr) (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (hver : st.verdict = (classifySpecP Rp x).getD 0) (c : ShdU1Coins)
    (cr : Carry) (treeB26 : MerkleLevels 15) (bnd startTag : Dig) (t : Tr) (htKey : t.key = key)
    (G : QB Lq → Dig) (idx : Fin 27) (hidx : idx.val = 26)
    (hB26 : ∀ (j : ℕ) (hj : j < 2 ^ 15),
      treeB26.path j hj = pathOf (liftH G) tag 15
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx) j)
    (hOwn : cr.root = rootOf (liftH G) tag 15
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx)
        ∧ ∀ cl ∈ cr.pending, ClaimTrue shdP_U (2 ^ 14) 14
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx).rows (toZClaim cl))
    (herr : (outSegP _ (shdU1_outcP tag Rp wDigest bOutRow
        (shdU1_outcTables_total tag Rp wDigest bOutRow houtPub
          (shdU1_bndTableLast_total Rp hR hweights hinPub shdU1IncRndOf shdU1BlkRndOf) shdU1OutcRndOf))).run
          (liftH G) st x c bnd startTag cr t = .error ()) :
    ((outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x hx c true cr treeB26 bnd startTag t).run G).1 = none := by
  have hEq : ∀ (h26 : 26 < 27), idx = ⟨26, h26⟩ := fun _ => Fin.ext hidx
  exact (outcSegFixedU1Prog_run Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
    st x hx hver c cr treeB26 bnd startTag t htKey G
    (by intro j hj; rw [← hEq]; exact hB26 j hj)
    (by rw [← hEq]; exact hOwn)).1 herr

private theorem outcSegFixedU1Prog_run_ok_via {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (wDigest : Dig) (bOutRow : ℕ)
    (st : ClsStmt Hdr) (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (hver : st.verdict = (classifySpecP Rp x).getD 0) (c : ShdU1Coins)
    (cr : Carry) (treeB26 : MerkleLevels 15) (bnd startTag : Dig) (t : Tr) (htKey : t.key = key)
    (G : QB Lq → Dig) (idx : Fin 27) (hidx : idx.val = 26)
    (hB26 : ∀ (j : ℕ) (hj : j < 2 ^ 15),
      treeB26.path j hj = pathOf (liftH G) tag 15
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx) j)
    (hOwn : cr.root = rootOf (liftH G) tag 15
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx)
        ∧ ∀ cl ∈ cr.pending, ClaimTrue shdP_U (2 ^ 14) 14
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx).rows (toZClaim cl))
    (outEnc : Dig → List UInt8) (crEnd : Carry) (t28 : Tr)
    (hok : (outSegP _ (shdU1_outcP tag Rp wDigest bOutRow
        (shdU1_outcTables_total tag Rp wDigest bOutRow houtPub
          (shdU1_bndTableLast_total Rp hR hweights hinPub shdU1IncRndOf shdU1BlkRndOf) shdU1OutcRndOf))).run
          (liftH G) st x c bnd startTag cr t = .ok (outEnc, crEnd, t28)) :
    (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
      x hx c true cr treeB26 bnd startTag t).run G = (some outEnc, t28) := by
  have hEq : ∀ (h26 : 26 < 27), idx = ⟨26, h26⟩ := fun _ => Fin.ext hidx
  exact (outcSegFixedU1Prog_run Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
    st x hx hver c cr treeB26 bnd startTag t htKey G
    (by intro j hj; rw [← hEq]; exact hB26 j hj)
    (by rw [← hEq]; exact hOwn)).2 outEnc crEnd t28 hok

/-- **Exact whole-run `.run G` equivalence (`hprog` of `ShdU1ZKCountWitness`)**:
`(shdU1_runFixedProg ... x c).run G` equals `(classifyProtocolP ... shdU1_honestRunP_zk ...).prove G () x.1 c`! -/
theorem shdU1_runFixedProg_run {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheckV : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (hdig : ∀ r v (k : Fin 26), digest (honestStmt hdr r v) k.val = blkDig k)
    (G : QB Lq → Dig) (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) :
    (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c).run G
    = (classifyProtocolP Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp) check0 paths digest bndCheckV)
        (shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut
          (checkField shdU1_blkOpenGeom) embDigest bInRow wDigest bOutRow check0 digest
          shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
        (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag shdU1EpBase).base).prove G () x.1 c := by
  let V := shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
    (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp) check0 paths digest bndCheckV
  let P := shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut
    (checkField shdU1_blkOpenGeom) embDigest bInRow wDigest bOutRow check0 digest
    shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf
  let verdict := (classifySpecP Rp x.1).getD 0
  let TE := shdP_epTable (Hdr := Hdr) tag x.1 (shdU1EpBase c)
  change (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
    ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c).run G
    = runProve V P (classifyModelP Rp).admissible (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x.1 (shdU1EpBase c))
        verdict x.1 c
  unfold runProve
  rw [ite_eq_left x.2]
  unfold shdU1_runFixedProg
  dsimp only
  have hTEcols : ∀ j : Fin (2 ^ 11), (TE.cols j.val).length = 6 :=
    fun j => (shdP_epTable_cols_length (Hdr := Hdr) tag x.1 (shdU1EpBase c) j.val).trans
      (shdP_epTable_rows_length (Hdr := Hdr) tag x.1 (shdU1EpBase c))
  refine u1_run_andThen_eq_prop_congr
    (A := fun trTE : MerkleLevels 11 => trTE.getRoot = rootOf (liftH G) tag 11 TE
      ∧ ∀ (j : ℕ) (hj : j < 2 ^ 11), trTE.path j hj = pathOf (liftH G) tag 11 TE j)
    u1_merkleTableProg_pi _ G (merkleTableProg_run Lq (by omega) tag 11 6 (by omega) TE hTEcols G)
    fun trTE hTreeTE => ?_
  have hInRoot : trTE.getRoot = honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x.1 (shdU1EpBase c) :=
    hTreeTE.1.trans (shdP_epTable_root (Hdr := Hdr) tag Lq hL20 G x.1 (shdU1EpBase c))
  rw [u1_run_andThen_hdr]
  have ht0Key : (clsStart shdU1_runDomain key hw (liftH G) (honestStmt hdr trTE.getRoot verdict)).key = key := by
    rw [← shdU1_hdrPProgF_run Lq hL20 key hw hdr hfit trTE.getRoot verdict G]
    exact shdU1_hdrPProgF_run_key Lq hL20 key (hw hdr) hfit trTE.getRoot verdict G
  set t0 := clsStart shdU1_runDomain key hw (liftH G) (honestStmt hdr trTE.getRoot verdict)
  set st := honestStmt hdr trTE.getRoot verdict
  rw [u1_run_andThen_posTag ht0Key]
  have hPhdr : P.hdr = hdr := rfl
  have hPref : P.refused = refused := rfl
  have hVstart : V.start (liftH G) st = t0 := rfl
  have hVL : V.L = 26 := rfl
  have hPinC : P.inC = inSegP _ (shdP_incP tag Rp embDigest bInRow
      (fun H _ x' c' => shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H x' (shdU1EpBase c') (shdU1IncRndOf c'))) := rfl
  have hPblk : P.blk = shdU1_blkSegP_run_zk tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
      (fun b hb => (hweights b hb).act0) check0 digest shdU1IncRndOf shdU1BlkRndOf := rfl
  have hPoutC : P.outC = outSegP _ (shdU1_outcP tag Rp wDigest bOutRow
      (shdU1_outcTables_total tag Rp wDigest bOutRow houtPub
        (shdU1_bndTableLast_total Rp hR hweights hinPub shdU1IncRndOf shdU1BlkRndOf) shdU1OutcRndOf)) := rfl
  let rInE := (inSegP _ (shdP_incP tag Rp embDigest bInRow
      (fun H _ x' c' => shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H x' (shdU1EpBase c') (shdU1IncRndOf c')))).run
        (liftH G) st x.1 c t0.state (Exec.Block.posTag (liftH G) t0) carry0 t0
  let fBlkE : Carry → Tr → Except Unit (List (List UInt8) × Carry × Tr) := fun cr t =>
    proveSegs (liftH G) st x.1 c t0.state ((List.range' 0 26).map
      (shdU1_blkSegP_run_zk tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
        (fun b hb => (hweights b hb).act0) check0 digest shdU1IncRndOf shdU1BlkRndOf)) cr t
  let fOutE : Carry → Tr → Except Unit ((Dig → List UInt8) × Carry × Tr) := fun cr t =>
    (outSegP _ (shdU1_outcP tag Rp wDigest bOutRow
      (shdU1_outcTables_total tag Rp wDigest bOutRow houtPub
        (shdU1_bndTableLast_total Rp hR hweights hinPub shdU1IncRndOf shdU1BlkRndOf) shdU1OutcRndOf))).run
        (liftH G) st x.1 c t0.state (Exec.Block.posTag (liftH G) t) cr t
  have hHonest : honestSegs V P (liftH G)
      (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x.1 (shdU1EpBase c)) verdict x.1 c
      = (rInE >>= fun r => fBlkE r.2.1 r.2.2 >>= fun rb => fOutE rb.2.1 rb.2.2 >>= fun ro =>
          .ok (r.1 (Exec.Block.posTag (liftH G) r.2.2) :: (rb.1 ++ [ro.1 (Exec.Block.posTag (liftH G) ro.2.2)]),
            ro.2.1, ro.2.2)) := by
    have hr26 : List.range 26 = List.range' 0 26 := by decide
    unfold honestSegs RunP.parts
    rw [hPhdr, ← hInRoot, hVstart, hVL, hr26, hPinC, hPblk, hPoutC]
    exact proveSegs_three_stage (liftH G) st x.1 c t0.state _ _ _ carry0 t0
  -- Stage IN-C
  have hIncRun := incSegFixedU1Prog_run (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x.1 c trTE st
    t0.state (Exec.Block.posTag (liftH G) t0) t0 ht0Key G hTreeTE.2
  have hIncKey := incSegFixedU1Prog_run_key (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x.1 c trTE
    t0.state (Exec.Block.posTag (liftH G) t0) t0 G
  rcases hIncRun with ⟨hIncTree, hIncMatch⟩
  cases hInc : (inSegP _ (shdP_incP tag Rp embDigest bInRow
      (fun H _ x' c' => shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H x' (shdU1EpBase c') (shdU1IncRndOf c')))).run
        (liftH G) st x.1 c t0.state (Exec.Block.posTag (liftH G) t0) carry0 t0 with
  | error u =>
    cases u
    rw [hInc] at hIncMatch; dsimp only at hIncMatch
    have hSegs := hHonest.trans (u1_three_stage_bind_in_err rInE fBlkE fOutE (Exec.Block.posTag (liftH G)) hInc)
    rw [hSegs, hPref]
    refine u1_run_andThen_eq_prop
      (A := fun incR : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr => incR.1 = none)
      _ _ G hIncMatch fun incR hnone => ?_
    rw [hnone]
    refine u1_run_andThen_eq_const _ _ G _ fun _ =>
      u1_run_andThen_eq_const _ _ G _ fun blkR =>
        u1_run_andThen_eq_const _ _ G _ fun outR =>
          u1_run_andThen_eq_const _ _ G _ fun _ => ?_
    cases blkR.1 <;> cases outR.1 <;> rfl
  | ok vInc =>
    rcases vInc with ⟨incEnc, cr0, t1⟩
    rw [hInc] at hIncMatch; dsimp only at hIncMatch
    refine u1_run_andThen_eq_prop
      (A := fun incR : Option ((Dig → List UInt8) × Carry) × MerkleLevels 15 × Tr =>
        (incR.2.1.getRoot = rootOf (liftH G) tag 15 (shdU1_incTB Rp x.1 (shdU1IncRndOf c))
          ∧ ∀ (j : ℕ) (hj : j < 2 ^ 15), incR.2.1.path j hj = pathOf (liftH G) tag 15 (shdU1_incTB Rp x.1 (shdU1IncRndOf c)) j)
        ∧ (incR.1 = some (incEnc, cr0) ∧ incR.2.2 = t1)
        ∧ incR.2.2.key = key)
      _ _ G ⟨hIncTree, hIncMatch, hIncKey⟩ fun incR ⟨hIncTree', hIncMatch', hIncKey'⟩ => ?_
    rw [u1_run_andThen_posTag hIncKey', hIncMatch'.1, hIncMatch'.2]
    have ht1Key : t1.key = key := hIncMatch'.2 ▸ hIncKey'
    have hBnd0 : ∀ (h0 : 0 < 27),
        shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x.1 x.2 ⟨0, h0⟩
        = shdU1_incTB Rp x.1 (shdU1IncRndOf c) := fun _ => rfl
    have hOwn0' := shdU1_incSegP_out_own tag Rp hinPub hV131072 embDigest bInRow (liftH G) st x.1 x.2 c
      t0.state (Exec.Block.posTag (liftH G) t0) t0 incEnc cr0 t1 hInc
    -- 26-block chain + OUT-C
    cases hBlks : proveSegs (liftH G) st x.1 c t0.state ((List.range' 0 26).map
        (shdU1_blkSegP_run_zk tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
          (fun b hb => (hweights b hb).act0) check0 digest shdU1IncRndOf shdU1BlkRndOf)) cr0 t1 with
    | error u =>
      cases u
      have hSegs := hHonest.trans
        (u1_three_stage_bind_blk_err rInE fBlkE fOutE (Exec.Block.posTag (liftH G)) incEnc cr0 t1 hInc hBlks)
      rw [hSegs, hPref]
      have hBlkErr := blkChainFixedU1Prog_run_err (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut
        check0 digest blkDig st (hdig trTE.getRoot verdict) x.1 x.2 c t0.state G 0 26 (Nat.le_refl 26)
        cr0 incR.2.1 t1 ht1Key
        (fun j hj => (hIncTree'.2 j hj).trans (congrArg (fun T => pathOf (liftH G) tag 15 T j) (hBnd0 _).symm))
        ⟨hOwn0'.1.trans (congrArg (fun T => rootOf (liftH G) tag 15 T) (hBnd0 _).symm),
         fun cl hcl => (congrArg (fun T : Table => ClaimTrue shdP_U (2 ^ 14) 14 T.rows (toZClaim cl)) (hBnd0 _).symm).mp
           (hOwn0'.2 cl hcl)⟩ hBlks
      refine u1_run_andThen_eq_prop_congr
        (A := fun blkR : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig => blkR.1 = none)
        (u1_blkChainFixedProg_pi (hEnd' := Nat.le_refl 26) (active' := true) (cr' := cr0) rfl rfl) _ G hBlkErr fun blkR hnone => ?_
      rw [hnone]
      refine u1_run_andThen_eq_const _ _ G _ fun outR =>
        u1_run_andThen_eq_const _ _ G _ fun _ => ?_
      cases outR.1 <;> rfl
    | ok vBlks =>
      rcases vBlks with ⟨blkBytes, cr26, t27⟩
      let idx26 : Fin 27 := ⟨26, by decide⟩
      have hBlkOk := blkChainFixedU1Prog_run_ok (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut
        check0 digest blkDig st (hdig trTE.getRoot verdict) x.1 x.2 c t0.state G 0 26 (Nat.le_refl 26)
        cr0 incR.2.1 t1 ht1Key
        (fun j hj => (hIncTree'.2 j hj).trans (congrArg (fun T => pathOf (liftH G) tag 15 T j) (hBnd0 _).symm))
        ⟨hOwn0'.1.trans (congrArg (fun T => rootOf (liftH G) tag 15 T) (hBnd0 _).symm),
         fun cl hcl => (congrArg (fun T : Table => ClaimTrue shdP_U (2 ^ 14) 14 T.rows (toZClaim cl)) (hBnd0 _).symm).mp
           (hOwn0'.2 cl hcl)⟩ blkBytes cr26 t27 idx26 rfl hBlks
      refine u1_run_andThen_eq_prop_congr
        (A := fun blkR : Option (List (List UInt8) × Carry) × MerkleLevels 15 × Tr × Dig =>
          blkR.1 = some (blkBytes, cr26) ∧ blkR.2.2.1 = t27 ∧ blkR.2.2.2 = Exec.Block.posTag (liftH G) t27
            ∧ t27.key = key
            ∧ (∀ (j : ℕ) (hj : j < 2 ^ 15), blkR.2.1.path j hj = pathOf (liftH G) tag 15
                (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x.1 x.2 idx26) j)
            ∧ (cr26.root = rootOf (liftH G) tag 15
                  (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x.1 x.2 idx26)
                ∧ ∀ cl ∈ cr26.pending, ClaimTrue shdP_U (2 ^ 14) 14
                  (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x.1 x.2 idx26).rows (toZClaim cl)))
        (u1_blkChainFixedProg_pi (hEnd' := Nat.le_refl 26) (active' := true) (cr' := cr0) rfl rfl) _ G hBlkOk fun blkR ⟨hBo, hBt, hBe, hBk, hBtr, hBown⟩ => ?_
      rw [hBo, hBt, hBe]
      have hOutK := outcSegFixedU1Prog_run_key Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
        x.1 x.2 c true cr26 blkR.2.1 t0.state (Exec.Block.posTag (liftH G) t27) t27 G
      cases hOut : (outSegP _ (shdU1_outcP tag Rp wDigest bOutRow
          (shdU1_outcTables_total tag Rp wDigest bOutRow houtPub
            (shdU1_bndTableLast_total Rp hR hweights hinPub shdU1IncRndOf shdU1BlkRndOf) shdU1OutcRndOf))).run
            (liftH G) st x.1 c t0.state (Exec.Block.posTag (liftH G) t27) cr26 t27 with
      | error u =>
        cases u
        have hSegs := hHonest.trans
          (u1_three_stage_bind_out_err rInE fBlkE fOutE (Exec.Block.posTag (liftH G)) incEnc cr0 t1 blkBytes cr26 t27 hInc hBlks hOut)
        rw [hSegs, hPref]
        have hOutRun := outcSegFixedU1Prog_run_err_via Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
          st x.1 x.2 rfl c cr26 blkR.2.1 t0.state (Exec.Block.posTag (liftH G) t27) t27 hBk G
          idx26 rfl hBtr hBown hOut
        refine u1_run_andThen_eq_prop_congr (A := fun outR : Option (Dig → List UInt8) × Tr => outR.1 = none)
          (u1_outcSegFixedProg_pi (active' := true) (cr' := cr26) rfl rfl) _ G hOutRun fun outR hnone => ?_
        rw [hnone]
        exact u1_run_andThen_eq_const _ _ G _ fun _ => rfl
      | ok vOut =>
        rcases vOut with ⟨outEnc, crEnd, t28⟩
        have hSegs := hHonest.trans
          (u1_three_stage_bind_all_ok rInE fBlkE fOutE (Exec.Block.posTag (liftH G)) incEnc cr0 t1 blkBytes cr26 t27 outEnc crEnd t28 hInc hBlks hOut)
        rw [hSegs, hPhdr, ← hInRoot]
        have hOutRun := outcSegFixedU1Prog_run_ok_via Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
          st x.1 x.2 rfl c cr26 blkR.2.1 t0.state (Exec.Block.posTag (liftH G) t27) t27 hBk G
          idx26 rfl hBtr hBown outEnc crEnd t28 hOut
        refine u1_run_andThen_eq_prop_congr
          (A := fun outR : Option (Dig → List UInt8) × Tr => outR = (some outEnc, t28) ∧ outR.2.key = key)
          (u1_outcSegFixedProg_pi (active' := true) (cr' := cr26) rfl rfl) _ G ⟨hOutRun, hOutK⟩ fun outR ⟨hOutEq, hOutK'⟩ => ?_
        rw [hOutEq] at hOutK' ⊢
        rw [u1_run_andThen_posTag hOutK']
        rfl

private theorem u1_trChainState_cast3 {a b c d : ℕ} (h1 : a = b) (h2 : b = c) (h3 : c = d) (h4 : a = d)
    (s : TrChainState a) : ((s.cast h1).cast h2).cast h3 = s.cast h4 := by
  cases h1; cases h2; cases h3; rfl

private theorem u1_trChainState_cast2 {a b c : ℕ} (h1 : a = b) (h2 : b = c) (h3 : a = c)
    (s : TrChainState a) : (s.cast h1).cast h2 = s.cast h3 := by
  cases h1; cases h2; rfl

private theorem u1_trChainState_cast2_self {a b : ℕ} (h1 : a = b) (h2 : b = a)
    (s : TrChainState a) : (s.cast h1).cast h2 = s := by
  cases h1; rfl

/-- **Full `[0, shdU1_zkPts)` `SliceSpecU1` for `shdU1_runFixedProg`**, discharging ALL budget counts
(`5,724,053` `.pt`s, `8,494,999` queries, `182,279 ≤ 2^20` `nTrK`, `182,277` `.tr`, `2,770,944` leaves,
`2,770,832` nodes), `DepStrict`, `DepIn`, `KCount`, and all static schedule invariants! -/
theorem shdU1_runFixedSliceSpec {Hdr : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {tag : MTag} {key : Option Dig} (hsep : KeySep tag key)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) :
    let st0 : TrChainState 0 := ⟨false, 0, (fun h => by cases h), false, (fun h => by cases h)⟩
    let stEnd : TrChainState (0 + shdU1_zkPts) :=
      ⟨true, 5724050, fun _ => by rw [shdU1_zkProg_counts.2.2.2.2.2.2.1]; omega, true, fun _ => rfl⟩
    SliceSpecU1 Lq tag key shdU1_runDomain (hw hdr).shape c
      (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c)
      0 shdU1_zkPts shdU1_zkQueries shdU1_zkResT shdU1_zkTrPts shdU1_zkLeaves shdU1_zkNodes
      st0 stEnd (fun _ => True)
      (shdU1_runFixedSched tag Rp ioIn ioOut embDigest bInRow wDigest bOutRow)
      (fun _ _ => True) (fun _ _ _ => True) := by
  intro st0 stEnd
  unfold shdU1_runFixedProg shdU1_runFixedSched
  dsimp only
  let P0in := shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow
  let P0out := shdP_P0out tag Rp wDigest bOutRow
  let Pk := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp
  let bTE := 4095
  let bHdr := 4102
  let bPosIn := 4104
  let bInc := 4104 + incSegFixedU1Len
  let bPosB0 := bInc + 2
  let bBlks := bPosB0 + blkStepFixedU1Len * 26
  let bOutc := bBlks + outcSegFixedU1Len
  let bEnd := bOutc + 2
  let stTE : TrChainState bTE := ⟨false, 0, (fun h => by cases h), false, (fun h => by cases h)⟩
  let stHdr := trChainTip bTE 7 (by norm_num)
  let stPosIn : TrChainState bPosIn := ⟨true, 4101, fun _ => by omega, true, fun _ => rfl⟩
  let stInc := trChainTip bPosIn incSegFixedU1Len (by unfold incSegFixedU1Len; omega)
  let stPosB0 : TrChainState bPosB0 := ⟨true, bInc - 1, fun _ => by unfold bPosB0 bInc incSegFixedU1Len; omega, true, fun _ => rfl⟩
  let stBlks : TrChainState bBlks := ⟨true, bBlks - 3, fun _ => by unfold bBlks bPosB0 bInc blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len; omega, true, fun _ => rfl⟩
  let stOutc := trChainTip bBlks outcSegFixedU1Len (by unfold outcSegFixedU1Len; omega)
  let stEnd' : TrChainState bEnd := ⟨true, bOutc - 1, fun _ => by unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len; omega, true, fun _ => rfl⟩
  have hTEs : ∀ j : Fin (2 ^ 11), (shdP_epTable (Hdr := Hdr) tag x.1 (shdU1EpBase c)).salts j.val = shdU1LeafSalt c ⟨.te, j⟩ := fun j => by
    dsimp only [shdP_epTable, shdU1EpBase, shdU1LeafSalt]
    rw [dite_eq_left j.isLt]
  have hTE : SliceSpecU1 Lq tag key shdU1_runDomain (hw hdr).shape c
      (merkleTableProg Lq (by omega) tag 11 6 (by omega) (shdP_epTable (Hdr := Hdr) tag x.1 (shdU1EpBase c))
        (fun j => (shdP_epTable_cols_length (Hdr := Hdr) tag x.1 (shdU1EpBase c) j.val).trans
          (shdP_epTable_rows_length (Hdr := Hdr) tag x.1 (shdU1EpBase c))))
      0 bTE 6143 0 0 2048 2047 st0 stTE (fun tid => tid = .te) (merkleTreeSchedU1 .te 0)
      (fun _ _ => True) (fun _ v tr => tr.getRoot = v 4094) :=
    (merkleTableSliceSpecU1 (Lq := Lq) (by omega) hsep shdU1_runDomain (hw hdr).shape c .te 11 rfl 6 (by omega)
      (shdP_epTable (Hdr := Hdr) tag x.1 (shdU1EpBase c))
      (fun j => (shdP_epTable_cols_length (Hdr := Hdr) tag x.1 (shdU1EpBase c) j.val).trans
        (shdP_epTable_rows_length (Hdr := Hdr) tag x.1 (shdU1EpBase c))) hTEs 0 st0 (fun _ _ => True)).congr
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by apply trChainState_heq (by norm_num) rfl rfl rfl) (fun _ h => h) (fun _ _ hp => hp) (fun _ _ tr _ hr => hr.2)
  have hdisjTE : ∀ tid, tid = .te → ¬ (incTreeSet tid ∨ blkChainTreeSet 0 26 tid ∨ outcTreeSet tid) := by
    rintro tid rfl (hi | ⟨k, _, _, hb⟩ | ho)
    · rcases hi with h | h | h | h <;> cases h
    · rcases hb with h | h | h | h <;> cases h
    · rcases ho with h | h | h <;> cases h
  have hdisjIB : ∀ tid, incTreeSet tid → ¬ (blkChainTreeSet 0 26 tid ∨ outcTreeSet tid) := by
    rintro tid ht (⟨k, _, _, hb⟩ | ho)
    · rcases ht with rfl | rfl | rfl | rfl <;> rcases hb with h | h | h | h <;> cases h
    · rcases ht with rfl | rfl | rfl | rfl <;> rcases ho with h | h | h <;> cases h
  have hdisjBO : ∀ tid, blkChainTreeSet 0 26 tid → ¬ outcTreeSet tid := by
    rintro tid ⟨k, _, _, ht⟩ ho
    have hk := k.isLt
    rcases ht with rfl | rfl | rfl | rfl <;> rcases ho with h | h | h <;>
      (first | cases h | (injection h with h'; have := congrArg Fin.val h'; dsimp at this; omega))
  -- Step 1: TE (`0 .. bTE`)
  refine SliceSpecU1.congr (post := fun _ _ _ => True) (hTE.andThen
    (len₂ := shdU1_zkPts - bTE) (nQ₂ := shdU1_zkQueries - 6143)
    (nTrK₂ := 182279) (nT₂ := 182277) (nL₂ := 2768896) (nN₂ := 2768785)
    (st₂ := stEnd'.cast (show bEnd = 0 + bTE + (shdU1_zkPts - bTE) by
      rw [shdU1_zkProg_counts.2.2.2.2.2.2.1]; unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len bTE; norm_num))
    (trees₂ := fun tid => incTreeSet tid ∨ blkChainTreeSet 0 26 tid ∨ outcTreeSet tid)
    (fun treeTE => ?_) hdisjTE)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
  rotate_left 1
  · rw [shdU1_zkProg_counts.2.2.2.2.2.2.1]; unfold bTE; rfl
  · rw [shdU1_zkProg_counts.2.2.2.2.2.2.2.2.1]
  · unfold shdU1_zkResT; norm_num
  · rw [shdU1_zkProg_counts.2.2.2.2.2.1]
  · rw [shdU1_zkProg_counts.2.1]
  · rw [shdU1_zkProg_counts.2.2.1]
  · exact TrChainState.ext rfl
      (by dsimp only [TrChainState.cast, stEnd, stEnd', bOutc, bBlks, bPosB0, bInc, outcSegFixedU1Len, blkStepFixedU1Len, blkSegFixedU1Len, incSegFixedU1Len]) rfl
  -- Step 2: Header (`bTE .. bHdr`)
  have hHdr := shdU1_hdrSliceSpecU1 hL20 hsep c (hw hdr) hfit treeTE.getRoot ((classifySpecP Rp x.1).getD 0) bTE 4094 (by omega) stTE rfl
  refine SliceSpecU1.congr (post := fun _ _ _ => True) (hHdr.andThen
    (len₂ := bEnd - bHdr) (nQ₂ := shdU1_zkQueries - 6152)
    (nTrK₂ := 182270) (nT₂ := 182270) (nL₂ := 2768896) (nN₂ := 2768785)
    (st₂ := stEnd'.cast (show bEnd = bTE + 7 + (bEnd - bHdr) by
      unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len bHdr bTE; omega))
    (trees₂ := fun tid => incTreeSet tid ∨ blkChainTreeSet 0 26 tid ∨ outcTreeSet tid)
    (fun t0 => ?_) (fun _ hf => by cases hf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ h => by rcases h with hf | h; cases hf; exact h) (fun _ _ hp => hp) (fun _ _ _ _ _ => trivial)
  rotate_left 1
  · rw [shdU1_zkProg_counts.2.2.2.2.2.2.1]; unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len bHdr bTE; norm_num
  · rw [shdU1_zkProg_counts.2.2.2.2.2.2.2.2.1]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact u1_trChainState_cast3 _ _ _ _ stEnd'
  -- Step 3: sIn posTag (`bHdr .. bPosIn`)
  have hPosIn := (posTagSliceSpecU1 (Lq := Lq) (by omega) hsep shdU1_runDomain (hw hdr).shape c t0 bHdr stHdr rfl rfl).congr
    (stOut' := stPosIn)
    (pre' := fun _ v => t0.key = key ∧ t0.state = v (bTE + 6))
    (post' := fun _ v _ => t0.state = v 4101)
    rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (TrChainState.ext rfl rfl rfl)
    (fun _ h => h) (fun _ _ hp => hp.2) (fun _ _ _ hp _ => hp.2)
  refine SliceSpecU1.congr (post := fun _ _ _ => True) (hPosIn.andThen
    (len₂ := bEnd - bPosIn) (nQ₂ := shdU1_zkQueries - 6154)
    (nTrK₂ := 182268) (nT₂ := 182268) (nL₂ := 2768896) (nN₂ := 2768785)
    (st₂ := stEnd'.cast (show bEnd = bHdr + 2 + (bEnd - bPosIn) by
      unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len bPosIn bHdr; omega))
    (trees₂ := fun tid => incTreeSet tid ∨ blkChainTreeSet 0 26 tid ∨ outcTreeSet tid)
    (fun sIn => ?_) (fun _ hf => by cases hf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ h => by rcases h with hf | h; cases hf; exact h) (fun _ _ hp => hp) (fun _ _ _ _ _ => trivial)
  rotate_left 1
  · unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len bPosIn bHdr; omega
  · rw [shdU1_zkProg_counts.2.2.2.2.2.2.2.2.1]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact u1_trChainState_cast3 _ _ _ _ stEnd'
  -- Step 4: IN-C (`bPosIn .. bInc`)
  have hInc := incSegFixedU1SliceSpec (Hdr := Hdr) hL20 hsep shdU1_runDomain (hw hdr).shape Rp embDigest bInRow
    x.1 c treeTE t0.state sIn t0 bPosIn stPosIn rfl
  refine SliceSpecU1.congr (post := fun _ _ _ => True) (hInc.andThen
    (len₂ := bEnd - bInc) (nQ₂ := shdU1_zkQueries - 6154 - incSegFixedU1Q)
    (nTrK₂ := 181663) (nT₂ := 181663) (nL₂ := 2699264) (nN₂ := 2699157)
    (st₂ := stEnd'.cast (show bEnd = bPosIn + incSegFixedU1Len + (bEnd - bInc) by
      unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len bPosIn; omega))
    (trees₂ := fun tid => blkChainTreeSet 0 26 tid ∨ outcTreeSet tid)
    (fun incR => ?_) hdisjIB)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ _ => trivial)
  rotate_left 1
  · unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len bPosIn; omega
  · rw [shdU1_zkProg_counts.2.2.2.2.2.2.2.2.1]; unfold incSegFixedU1Q; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact u1_trChainState_cast3 _ _ _ _ stEnd'
  -- Step 5: eIn posTag (`bInc .. bPosB0`)
  have hPosB0 := (posTagSliceSpecU1 (Lq := Lq) (by omega) hsep shdU1_runDomain (hw hdr).shape c incR.2.2 bInc stInc rfl rfl).congr
    (stOut' := stPosB0)
    (pre' := fun _ v => incR.2.1 = levelsOfV v 15 bPosIn ∧ incR.2.2.state = v (bPosIn + incSegFixedU1Len - 1))
    (post' := fun _ v _ => incR.2.2.state = v (bInc - 1))
    rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (TrChainState.ext rfl rfl rfl)
    (fun _ h => h) (fun _ _ hp => hp.2) (fun _ _ _ hp _ => hp.2)
  refine SliceSpecU1.congr (post := fun _ _ _ => True) (hPosB0.andThen
    (len₂ := bEnd - bPosB0) (nQ₂ := shdU1_zkQueries - 6156 - incSegFixedU1Q)
    (nTrK₂ := 181661) (nT₂ := 181661) (nL₂ := 2699264) (nN₂ := 2699157)
    (st₂ := stEnd'.cast (show bEnd = bInc + 2 + (bEnd - bPosB0) by
      unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len; omega))
    (trees₂ := fun tid => blkChainTreeSet 0 26 tid ∨ outcTreeSet tid)
    (fun eIn => ?_) (fun _ hf => by cases hf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ h => by rcases h with hf | h; cases hf; exact h) (fun _ _ hp => hp) (fun _ _ _ _ _ => trivial)
  rotate_left 1
  · unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len; omega
  · rw [shdU1_zkProg_counts.2.2.2.2.2.2.2.2.1]; unfold incSegFixedU1Q; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact u1_trChainState_cast3 _ _ _ _ stEnd'
  -- Step 6: 26-block W16R2 chain (`bPosB0 .. bBlks`)
  have hBlks := blkChainFixedU1SliceSpec hL20 hsep shdU1_runDomain (hw hdr).shape Rp hR hweights hinPub
    ioIn ioOut blkDig x.1 x.2 c 0 26 (by omega) incR.1.isSome
    (match incR.1 with | some (_, cr) => cr | none => carry0) incR.2.1 t0.state eIn incR.2.2 bPosB0 stPosB0 rfl
  dsimp only at hBlks
  rw [dite_eq_right (by omega : (26 : ℕ) ≠ 0)] at hBlks
  have hBlks' := hBlks.congr
    (stOut' := stBlks)
    (pre' := fun _ v => incR.2.2.state = v (bInc - 1))
    (post' := fun _ v blkR => blkR.2.2.1.state = v (bBlks - 3))
    rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (TrChainState.ext rfl rfl rfl) (fun _ h => h)
    (fun _ _ hp => ⟨hp, fun h => by omega⟩) (fun _ _ _ _ hr => hr.1)
  refine SliceSpecU1.congr (post := fun _ _ _ => True) (hBlks'.andThen
    (len₂ := outcSegFixedU1Len + 2) (nQ₂ := outcSegFixedU1Q + 2)
    (nTrK₂ := 805) (nT₂ := 805) (nL₂ := 36864) (nN₂ := 36861)
    (st₂ := stEnd'.cast (show bEnd = bPosB0 + blkStepFixedU1Len * 26 + (outcSegFixedU1Len + 2) by
      unfold bEnd bOutc bBlks; omega))
    (trees₂ := outcTreeSet)
    (fun blkR => ?_) hdisjBO)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ _ => trivial)
  rotate_left 1
  · unfold bEnd bOutc bBlks bPosB0 bInc outcSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len incSegFixedU1Len; omega
  · rw [shdU1_zkProg_counts.2.2.2.2.2.2.2.2.1]; unfold outcSegFixedU1Q blkStepFixedU1Q blkSegFixedU1Q incSegFixedU1Q; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact u1_trChainState_cast3 _ _ _ _ stEnd'
  -- Step 7: OUT-C (`bBlks .. bOutc`)
  have hOut := outcSegFixedU1SliceSpec hL20 hsep shdU1_runDomain (hw hdr).shape Rp hR hweights hinPub houtPub
    wDigest bOutRow x.1 x.2 c blkR.1.isSome
    (match blkR.1 with | some (_, cr) => cr | none => carry0) blkR.2.1 t0.state blkR.2.2.2 blkR.2.2.1
    bBlks stBlks rfl
  refine SliceSpecU1.congr (post := fun _ _ _ => True) (hOut.andThen
    (len₂ := 2) (nQ₂ := 2) (nTrK₂ := 2) (nT₂ := 2) (nL₂ := 0) (nN₂ := 0)
    (st₂ := stEnd') (trees₂ := fun _ => False)
    (fun outR => ?_) (fun _ _ hf => hf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ h => by rcases h with h | hf; exact h; cases hf) (fun _ _ hp => hp) (fun _ _ _ _ _ => trivial)
  rotate_left 1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact u1_trChainState_cast2 _ _ _ stEnd'
  -- Step 8: eOut posTag + final ret (`bOutc .. bEnd`)
  have hPosOut := (posTagSliceSpecU1 (Lq := Lq) (by omega) hsep shdU1_runDomain (hw hdr).shape c outR.2 bOutc stOutc rfl rfl).congr
    (stOut' := stEnd')
    rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (TrChainState.ext rfl rfl rfl) (fun _ h => h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  refine SliceSpecU1.congr (post := fun _ _ _ => True) (hPosOut.andThen
    (len₂ := 0) (nQ₂ := 0) (nTrK₂ := 0) (nT₂ := 0) (nL₂ := 0) (nN₂ := 0)
    (st₂ := stEnd') (trees₂ := fun _ => False)
    (fun eOut => ?_) (fun _ hf => False.elim hf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ _ => trivial)
  rotate_left 1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact u1_trChainState_cast2_self _ _ stEnd'
  cases incR.1 <;> cases blkR.1 <;> cases outR.1 <;>
    exact retSliceSpecU1 _ (bOutc + 2) stEnd' _ _ (fun _ _ _ => trivial)

/-- **Master `ShdU1ScheduleMatch` for `shdU1_runFixedProg`**: discharges all 11 static W16R2 schedule
obligations (point counts, leaf/node injectivity, transcript causality, and pointwise query contracts)
via `SliceSpecU1.finish`! -/
theorem shdU1_runScheduleMatch {Hdr : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {tag : MTag} {key : Option Dig} (hsep : KeySep tag key)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (x₀ : {x // (classifyModelP Rp).admissible x}) (c₀ : ShdU1Coins) :
    let hSlice := fun x c => shdU1_runFixedSliceSpec hL20 hsep Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c
    let sched := shdU1_runFixedSched tag Rp ioIn ioOut embDigest bInRow wDigest bOutRow
    ShdU1ScheduleMatch Lq hL20 tag key shdU1_runDomain (hw hdr).shape
      (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig)
      (finishSchedU1 Lq sched
        (fun j L R hj hs => let hb := (hSlice x₀ c₀).hnode_bounds j L R (Nat.zero_le _) (by omega) hs; ⟨hb.2.1, hb.2.2⟩)
        (fun j hj htr => (hSlice x₀ c₀).htr_lt j (Nat.zero_le _) (by omega) htr)) :=
  SliceSpecU1.finish x₀ c₀
    (fun x c => shdU1_runFixedSliceSpec hL20 hsep Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c)

/-- **Whole-run `PProg` invariants** (`PtLE shdU1_zkPts`, `DepAbsorbed`, `QLE shdU1_zkQueries`,
`DepIn`, `KCount`) extracted directly from `shdU1_runFixedSliceSpec` via `SliceSpecU1.finish_bounds`. -/
theorem shdU1_runFixedProg_bounds {Hdr : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {tag : MTag} {key : Option Dig} (hsep : KeySep tag key)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig) :
    let prog := shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig
    (∀ x c, (prog x c).PtLE shdU1_zkPts)
      ∧ (∀ x c, DepAbsorbed (prog x c))
      ∧ (∀ x c, (prog x c).QLE shdU1_zkQueries)
      ∧ (∀ x c, (prog x c).DepIn (ShdRunDepSet Lq tag key shdU1_runDomain (hw hdr).shape))
      ∧ (∀ x c, (prog x c).KCount tag key shdU1_zkResT shdU1_zkLeaves shdU1_zkNodes) :=
  SliceSpecU1.finish_bounds
    (fun x c => shdU1_runFixedSliceSpec hL20 hsep Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c)
    le_rfl le_rfl le_rfl le_rfl

end FullRunProgU1

/-! ## 4. Exact 112-Tree Start Offsets, Pure `v`-Only `shdU1OpenedCols`, & Exact Leaf-Schedule Map -/

section TreeIndexMapU1

/-- Start point index in `[0, shdU1_zkPts)` of interior W16R2 block `k : Fin 26`. -/
def shdU1BlkBase (k : Fin 26) : ℕ :=
  143971 + blkStepFixedU1Len * k.val

/-- Start point index in `[0, shdU1_zkPts)` of Stage `OUT-C` (`5,649,523`). -/
def shdU1OutcBase : ℕ :=
  143971 + blkStepFixedU1Len * 26

/-- Start point index in `[0, shdU1_zkPts)` of each of the `112` W16R2 Merkle trees in `shdU1_runFixedProg`. -/
def shdU1TreeBase : ShdTreeId → ℕ
  | .te => 0
  | .bnd k =>
    if k.val = 0 then 4104
    else 143971 + blkStepFixedU1Len * (k.val - 1)
  | .a s =>
    if s.val = 0 then 4104 + 65535 + 5
    else if s.val = 27 then shdU1OutcBase + 2
    else 143971 + blkStepFixedU1Len * (s.val - 1) + 65535 + 5
  | .m s =>
    if s.val = 0 then 4104 + 65535 + 5 + 32767 + 3
    else if s.val = 27 then shdU1OutcBase + 2 + 32767 + 3
    else 143971 + blkStepFixedU1Len * (s.val - 1) + 65535 + 5 + 65535 + 3
  | .h s =>
    if s.val = 0 then 4104 + 65535 + 5 + 32767 + 3 + 8191 + 16
    else if s.val = 27 then shdU1OutcBase + 2 + 32767 + 3 + 8191 + 3
    else 143971 + blkStepFixedU1Len * (s.val - 1) + 65535 + 5 + 65535 + 3 + 8191 + 4

/-- Number of PCS / mask queries opened against each of the `112` W16R2 trees
(`280` for `B_0..26` and interior `A_1..26`/`H_1..26`; `256` for `TE`, stage `A/H`, and all `M`). -/
def shdU1TreeQOf : ShdTreeId → ℕ
  | .te => 256
  | .bnd _ => 280
  | .a s => if s.val = 0 ∨ s.val = 27 then 256 else 280
  | .h s => if s.val = 0 ∨ s.val = 27 then 256 else 280
  | .m _ => 256

/-- Number of column-sampling squeeze digests (`(nQ + 3) / 4`: `64` for `Q = 256`, `70` for `Q = 280`). -/
def shdU1TreeSqLen (tid : ShdTreeId) : ℕ :=
  (shdU1TreeQOf tid + 3) / 4

/-- Start point index in `[0, shdU1_zkPts)` of the `shdU1TreeSqLen tid` column-sampling squeezes (`idxOf`)
for each of the `112` W16R2 trees. -/
def shdU1TreeSqBase : ShdTreeId → ℕ
  | .te => 4104 + incSegFixedU1Len - 64
  | .bnd k =>
    if k.val < 26 then 143971 + blkStepFixedU1Len * k.val + blkSegFixedU1Len - 70
    else shdU1OutcBase + outcSegFixedU1Len - 70
  | .m s =>
    if s.val = 0 then 4104 + incSegFixedU1Len - 73 - 149 - 112 - 64
    else if s.val = 27 then shdU1OutcBase + outcSegFixedU1Len - 113 - 118 - 186 - 64
    else 143971 + blkStepFixedU1Len * (s.val - 1) + blkSegFixedU1Len - 113 - 2731 - 2722 - 64
  | .a s =>
    if s.val = 0 then 4104 + incSegFixedU1Len - 73 - 149 - 64
    else if s.val = 27 then shdU1OutcBase + outcSegFixedU1Len - 113 - 118 - 64
    else 143971 + blkStepFixedU1Len * (s.val - 1) + blkSegFixedU1Len - 113 - 2731 - 70
  | .h s =>
    if s.val = 0 then 4104 + incSegFixedU1Len - 73 - 64
    else if s.val = 27 then shdU1OutcBase + outcSegFixedU1Len - 113 - 64
    else 143971 + blkStepFixedU1Len * (s.val - 1) + blkSegFixedU1Len - 113 - 70

/-- Extend a finite oracle vector `v : Fin shdU1_zkResPts → Dig` to `ℕ → Dig` (matching `PProg.outOf`/`ptsOf`). -/
def shdU1ExtV (v : Fin shdU1_zkResPts → Dig) (i : ℕ) : Dig :=
  if h : i < shdU1_zkResPts then v ⟨i, h⟩ else default

/-- **Pure `v`-only list of opened column indices** (`256` or `280`) for tree `tid : ShdTreeId` across all `112` W16R2 trees. -/
def shdU1OpenedCols (v : Fin shdU1_zkResPts → Dig) (tid : ShdTreeId) : List ℕ :=
  idxOf (2 ^ shdU1TreeDepthOf tid) (shdU1TreeQOf tid)
    ((List.range (shdU1TreeSqLen tid)).map (fun k => shdU1ExtV v (shdU1TreeSqBase tid + k)))

theorem shdU1OpenedCols_length (v : Fin shdU1_zkResPts → Dig) (tid : ShdTreeId) :
    (shdU1OpenedCols v tid).length = shdU1TreeQOf tid := by
  unfold shdU1OpenedCols
  rw [idxOf_length, List.length_map, List.length_range]
  cases tid <;> unfold shdU1TreeSqLen shdU1TreeQOf <;> dsimp only <;>
    first | decide | (split_ifs <;> decide)

theorem shdU1OpenedCols_lt (v : Fin shdU1_zkResPts → Dig) (tid : ShdTreeId) :
    ∀ j ∈ shdU1OpenedCols v tid, j < 2 ^ shdU1TreeDepthOf tid := fun j hj =>
  idxOf_lt (2 ^ shdU1TreeDepthOf tid) (shdU1TreeQOf tid) (Nat.two_pow_pos _) _ j hj

/-- Every leaf index `shdU1TreeBase tid + r.val` across all `112` W16R2 trees lies strictly inside `[0, shdU1_zkPts)`. -/
theorem shdU1TreeBase_add_lt (tid : ShdTreeId) (r : Fin (2 ^ shdU1TreeDepthOf tid)) :
    shdU1TreeBase tid + r.val < shdU1_zkPts := by
  have hr := r.isLt
  rw [shdU1_zkProg_counts.2.2.2.2.2.2.1]
  cases tid with
  | te => unfold shdU1TreeBase; unfold shdU1TreeDepthOf at hr; dsimp only at hr ⊢; omega
  | bnd k =>
    have hk := k.isLt
    unfold shdU1TreeBase blkStepFixedU1Len blkSegFixedU1Len; unfold shdU1TreeDepthOf at hr
    dsimp only at hr ⊢; split_ifs <;> omega
  | a s =>
    have hs := s.isLt
    unfold shdU1TreeBase shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len
    unfold shdU1TreeDepthOf shdU1AHDepth at hr; dsimp only at hr ⊢
    split_ifs at hr ⊢ <;> omega
  | m s =>
    have hs := s.isLt
    unfold shdU1TreeBase shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len
    unfold shdU1TreeDepthOf at hr; dsimp only at hr ⊢
    split_ifs <;> omega
  | h s =>
    have hs := s.isLt
    unfold shdU1TreeBase shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len
    unfold shdU1TreeDepthOf shdU1AHDepth at hr; dsimp only at hr ⊢
    split_ifs at hr ⊢ <;> omega

/-- Exact block-chain schedule lookup: for `startIdx ≤ k < startIdx + count` and
`j ∈ [shdU1BlkBase k, shdU1BlkBase k + blkSegFixedU1Len)`, `blkChainFixedU1Sched` equals
`blkSegFixedU1Sched (Pk k) k (shdU1BlkBase k) tip' j` for some `tip'`. -/
theorem blkChainFixedU1Sched_at (Pk : ℕ → BlockParams) :
    ∀ (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26) (tip : ℕ) (k : Fin 26) (j : ℕ),
      startIdx ≤ k.val → k.val < startIdx + count →
      shdU1BlkBase k ≤ j → j < shdU1BlkBase k + blkSegFixedU1Len →
      ∃ tip', blkChainFixedU1Sched Pk startIdx count hEnd (143971 + blkStepFixedU1Len * startIdx) tip j
        = blkSegFixedU1Sched (Pk k.val) k (shdU1BlkBase k) tip' j
  | _, 0, _, _, _, _, h1, h2, _, _ => by omega
  | startIdx, count + 1, hEnd, tip, k, j, h1, h2, hj1, hj2 => by
    unfold shdU1BlkBase at hj1 hj2 ⊢
    unfold blkChainFixedU1Sched spliceSchedU1
    dsimp only
    by_cases hkeq : k.val = startIdx
    · have hkFin : (⟨startIdx, by omega⟩ : Fin 26) = k := Fin.ext hkeq.symm
      rw [hkeq] at hj1 hj2 ⊢
      rw [ite_eq_left hj2, hkFin]
      exact ⟨tip, rfl⟩
    · have hgt : startIdx + 1 ≤ k.val := by omega
      have hMul1 : blkStepFixedU1Len * startIdx + blkStepFixedU1Len ≤ blkStepFixedU1Len * k.val := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hgt
      have hMul2 : blkStepFixedU1Len * k.val + blkStepFixedU1Len ≤ blkStepFixedU1Len * startIdx + blkStepFixedU1Len + blkStepFixedU1Len * count := by
        have hm := Nat.mul_le_mul_left blkStepFixedU1Len (show k.val + 1 ≤ startIdx + 1 + count by omega)
        simp only [Nat.mul_add, Nat.mul_one] at hm; omega
      have hgeSeg : ¬ j < 143971 + blkStepFixedU1Len * startIdx + blkSegFixedU1Len := by
        unfold blkStepFixedU1Len at *; omega
      have hgeStep : ¬ j < 143971 + blkStepFixedU1Len * startIdx + blkStepFixedU1Len := by
        unfold blkStepFixedU1Len at *; omega
      have hltEnd : j < 143971 + blkStepFixedU1Len * startIdx + blkStepFixedU1Len + blkStepFixedU1Len * count := by
        unfold blkStepFixedU1Len at *; omega
      rw [ite_eq_right hgeSeg, ite_eq_right hgeStep, ite_eq_left hltEnd]
      have hbase : 143971 + blkStepFixedU1Len * startIdx + blkStepFixedU1Len = 143971 + blkStepFixedU1Len * (startIdx + 1) := by ring
      rw [hbase]
      exact blkChainFixedU1Sched_at Pk (startIdx + 1) count (by omega) _ k j hgt (by omega) hj1 hj2

/-- **Exact 112-tree leaf-schedule location**: for EVERY tree `tid : ShdTreeId` and leaf
`r : Fin (2 ^ shdU1TreeDepthOf tid)`, `shdU1_runFixedSched` at `shdU1TreeBase tid + r.val` equals `.leaf ⟨tid, r⟩`! -/
theorem shdU1_runFixedSched_leaf_at (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (tid : ShdTreeId) (r : Fin (2 ^ shdU1TreeDepthOf tid)) :
    shdU1_runFixedSched tag Rp ioIn ioOut embDigest bInRow wDigest bOutRow (shdU1TreeBase tid + r.val)
      = .leaf ⟨tid, r⟩ := by
  have hr := r.isLt
  have hmk : ∀ (t : ShdTreeId) (base : ℕ) (r' : Fin (2 ^ shdU1TreeDepthOf t)),
      merkleTreeSchedU1 t base (base + r'.val) = .leaf ⟨t, r'⟩ := fun t base r' => by
    unfold merkleTreeSchedU1; dsimp only
    have hlt : base + r'.val - base < 2 ^ shdU1TreeDepthOf t := by rw [Nat.add_sub_cancel_left]; exact r'.isLt
    rw [dite_eq_left hlt]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_sub_cancel_left base r'.val)))
  unfold shdU1_runFixedSched spliceSchedU1
  cases tid with
  | te =>
    have h4095 : shdU1TreeBase .te + r.val < 4095 := by unfold shdU1TreeBase; unfold shdU1TreeDepthOf at hr; dsimp only at hr ⊢; omega
    rw [ite_eq_left h4095]; exact hmk .te 0 r
  | bnd k =>
    by_cases hk0 : k.val = 0
    · have hkFin : k = ⟨0, by decide⟩ := Fin.ext hk0
      subst hkFin
      have hbase : shdU1TreeBase (.bnd ⟨0, by decide⟩) = 4104 := rfl
      rw [hbase]
      have hr15 : r.val < 2 ^ 15 := hr
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by unfold incSegFixedU1Len; omega)]
      unfold incSegFixedU1Sched spliceSchedU1
      rw [ite_eq_left (by omega)]
      exact hmk (.bnd ⟨0, by decide⟩) 4104 r
    · let k' : Fin 26 := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hbase : shdU1TreeBase (.bnd k) = 143971 + blkStepFixedU1Len * k'.val := by
        unfold shdU1TreeBase; dsimp only; rw [ite_eq_right hk0]
      rw [hbase]
      have hr15 : r.val < 2 ^ 15 := hr
      have hPosB0 : 4104 + incSegFixedU1Len + 2 = 143971 + blkStepFixedU1Len * 0 := by unfold incSegFixedU1Len; norm_num
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by unfold incSegFixedU1Len; omega), ite_eq_right (by unfold incSegFixedU1Len; omega),
          ite_eq_left (by unfold incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega), hPosB0]
      obtain ⟨tip', hblk⟩ := blkChainFixedU1Sched_at _ 0 26 (by omega) _ k' (143971 + blkStepFixedU1Len * k'.val + r.val)
        (Nat.zero_le _) k'.isLt (by unfold shdU1BlkBase; omega) (by unfold shdU1BlkBase blkSegFixedU1Len; omega)
      rw [hblk]
      unfold blkSegFixedU1Sched spliceSchedU1 shdU1BlkBase
      rw [ite_eq_left (by omega)]
      have hkf : (⟨k'.val + 1, by omega⟩ : Fin 27) = k := Fin.ext (by dsimp [k']; omega)
      rw [hkf]; exact hmk (.bnd k) (143971 + blkStepFixedU1Len * k'.val) r
  | a s =>
    by_cases hs0 : s.val = 0
    · have hsFin : s = ⟨0, by decide⟩ := Fin.ext hs0
      subst hsFin
      have hr14 : r.val < 2 ^ 14 := hr
      have hbase : shdU1TreeBase (.a ⟨0, by decide⟩) = 4104 + 65535 + 5 := rfl
      rw [hbase, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by unfold incSegFixedU1Len; omega)]
      unfold incSegFixedU1Sched spliceSchedU1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
      exact hmk (.a ⟨0, by decide⟩) (4104 + 65535 + 1 + 1 + 3) r
    · by_cases hs27 : s.val = 27
      · have hsFin : s = ⟨27, by decide⟩ := Fin.ext hs27
        subst hsFin
        have hr14 : r.val < 2 ^ 14 := hr
        have hbase : shdU1TreeBase (.a ⟨27, by decide⟩) = shdU1OutcBase + 2 := rfl
        rw [hbase, ite_eq_right (by unfold shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_left (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len outcSegFixedU1Len; omega)]
        have hBlks : 4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 = shdU1OutcBase := by
          unfold incSegFixedU1Len shdU1OutcBase; omega
        rw [hBlks]; unfold outcSegFixedU1Sched spliceSchedU1
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        exact hmk (.a ⟨27, by decide⟩) (shdU1OutcBase + 1 + 1) r
      · let k' : Fin 26 := ⟨s.val - 1, by have := s.isLt; omega⟩
        have hd15 : shdU1TreeDepthOf (.a s) = 15 := by unfold shdU1TreeDepthOf shdU1AHDepth; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]
        have hr15 : r.val < 2 ^ 15 := Nat.lt_of_lt_of_eq r.isLt (congrArg (2 ^ ·) hd15)
        have hbase : shdU1TreeBase (.a s) = 143971 + blkStepFixedU1Len * k'.val + 65535 + 5 := by
          unfold shdU1TreeBase; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]
        rw [hbase]
        have hPosB0 : 4104 + incSegFixedU1Len + 2 = 143971 + blkStepFixedU1Len * 0 := by unfold incSegFixedU1Len; norm_num
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by unfold incSegFixedU1Len; omega), ite_eq_right (by unfold incSegFixedU1Len; omega),
            ite_eq_left (by unfold incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega), hPosB0]
        obtain ⟨tip', hblk⟩ := blkChainFixedU1Sched_at _ 0 26 (by omega) _ k' (143971 + blkStepFixedU1Len * k'.val + 65535 + 5 + r.val)
          (Nat.zero_le _) k'.isLt (by unfold shdU1BlkBase; omega) (by unfold shdU1BlkBase blkSegFixedU1Len; omega)
        rw [hblk]; unfold blkSegFixedU1Sched spliceSchedU1 shdU1BlkBase
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
        have hsf : (⟨k'.val + 1, by omega⟩ : Fin 28) = s := Fin.ext (by dsimp [k']; omega)
        rw [hsf, show 143971 + blkStepFixedU1Len * k'.val + 65535 + 5 + r.val
          = (143971 + blkStepFixedU1Len * k'.val + 65535 + 1 + 1 + 3) + r.val by omega]
        exact hmk (.a s) _ r
  | m s =>
    by_cases hs0 : s.val = 0
    · have hsFin : s = ⟨0, by decide⟩ := Fin.ext hs0
      subst hsFin
      have hr12 : r.val < 2 ^ 12 := hr
      have hbase : shdU1TreeBase (.m ⟨0, by decide⟩) = 4104 + 65535 + 5 + 32767 + 3 := rfl
      rw [hbase, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by unfold incSegFixedU1Len; omega)]
      unfold incSegFixedU1Sched spliceSchedU1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      exact hmk (.m ⟨0, by decide⟩) _ r
    · by_cases hs27 : s.val = 27
      · have hsFin : s = ⟨27, by decide⟩ := Fin.ext hs27
        subst hsFin
        have hr12 : r.val < 2 ^ 12 := hr
        have hbase : shdU1TreeBase (.m ⟨27, by decide⟩) = shdU1OutcBase + 2 + 32767 + 3 := rfl
        rw [hbase, ite_eq_right (by unfold shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_left (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len outcSegFixedU1Len; omega)]
        have hBlks : 4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 = shdU1OutcBase := by
          unfold incSegFixedU1Len shdU1OutcBase; omega
        rw [hBlks]; unfold outcSegFixedU1Sched spliceSchedU1
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
        exact hmk (.m ⟨27, by decide⟩) _ r
      · let k' : Fin 26 := ⟨s.val - 1, by have := s.isLt; omega⟩
        have hr12 : r.val < 2 ^ 12 := hr
        have hbase : shdU1TreeBase (.m s) = 143971 + blkStepFixedU1Len * k'.val + 65535 + 5 + 65535 + 3 := by
          unfold shdU1TreeBase; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]
        rw [hbase]
        have hPosB0 : 4104 + incSegFixedU1Len + 2 = 143971 + blkStepFixedU1Len * 0 := by unfold incSegFixedU1Len; norm_num
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by unfold incSegFixedU1Len; omega), ite_eq_right (by unfold incSegFixedU1Len; omega),
            ite_eq_left (by unfold incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega), hPosB0]
        obtain ⟨tip', hblk⟩ := blkChainFixedU1Sched_at _ 0 26 (by omega) _ k' (143971 + blkStepFixedU1Len * k'.val + 65535 + 5 + 65535 + 3 + r.val)
          (Nat.zero_le _) k'.isLt (by unfold shdU1BlkBase; omega) (by unfold shdU1BlkBase blkSegFixedU1Len; omega)
        rw [hblk]; unfold blkSegFixedU1Sched spliceSchedU1 shdU1BlkBase
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hsf : (⟨k'.val + 1, by omega⟩ : Fin 28) = s := Fin.ext (by dsimp [k']; omega)
        rw [hsf, show 143971 + blkStepFixedU1Len * k'.val + 65535 + 5 + 65535 + 3 + r.val
          = (143971 + blkStepFixedU1Len * k'.val + 65535 + 1 + 1 + 3 + 65535 + 3) + r.val by omega]
        exact hmk (.m s) _ r
  | h s =>
    by_cases hs0 : s.val = 0
    · have hsFin : s = ⟨0, by decide⟩ := Fin.ext hs0
      subst hsFin
      have hr14 : r.val < 2 ^ 14 := hr
      have hbase : shdU1TreeBase (.h ⟨0, by decide⟩) = 4104 + 65535 + 5 + 32767 + 3 + 8191 + 16 := rfl
      rw [hbase, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by unfold incSegFixedU1Len; omega)]
      unfold incSegFixedU1Sched spliceSchedU1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      exact hmk (.h ⟨0, by decide⟩) _ r
    · by_cases hs27 : s.val = 27
      · have hsFin : s = ⟨27, by decide⟩ := Fin.ext hs27
        subst hsFin
        have hr14 : r.val < 2 ^ 14 := hr
        have hbase : shdU1TreeBase (.h ⟨27, by decide⟩) = shdU1OutcBase + 2 + 32767 + 3 + 8191 + 3 := rfl
        rw [hbase, ite_eq_right (by unfold shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_right (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega),
            ite_eq_left (by unfold shdU1OutcBase incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len outcSegFixedU1Len; omega)]
        have hBlks : 4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 = shdU1OutcBase := by
          unfold incSegFixedU1Len shdU1OutcBase; omega
        rw [hBlks]; unfold outcSegFixedU1Sched spliceSchedU1
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
        exact hmk (.h ⟨27, by decide⟩) _ r
      · let k' : Fin 26 := ⟨s.val - 1, by have := s.isLt; omega⟩
        have hd15 : shdU1TreeDepthOf (.h s) = 15 := by unfold shdU1TreeDepthOf shdU1AHDepth; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]
        have hr15 : r.val < 2 ^ 15 := Nat.lt_of_lt_of_eq r.isLt (congrArg (2 ^ ·) hd15)
        have hbase : shdU1TreeBase (.h s) = 143971 + blkStepFixedU1Len * k'.val + 65535 + 5 + 65535 + 3 + 8191 + 4 := by
          unfold shdU1TreeBase; dsimp only; rw [ite_eq_right hs0, ite_eq_right hs27]
        rw [hbase]
        have hPosB0 : 4104 + incSegFixedU1Len + 2 = 143971 + blkStepFixedU1Len * 0 := by unfold incSegFixedU1Len; norm_num
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by unfold incSegFixedU1Len; omega), ite_eq_right (by unfold incSegFixedU1Len; omega),
            ite_eq_left (by unfold incSegFixedU1Len blkStepFixedU1Len blkSegFixedU1Len; omega), hPosB0]
        obtain ⟨tip', hblk⟩ := blkChainFixedU1Sched_at _ 0 26 (by omega) _ k' (143971 + blkStepFixedU1Len * k'.val + 65535 + 5 + 65535 + 3 + 8191 + 4 + r.val)
          (Nat.zero_le _) k'.isLt (by unfold shdU1BlkBase; omega) (by unfold shdU1BlkBase blkSegFixedU1Len; omega)
        rw [hblk]; unfold blkSegFixedU1Sched spliceSchedU1 shdU1BlkBase
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hsf : (⟨k'.val + 1, by omega⟩ : Fin 28) = s := Fin.ext (by dsimp [k']; omega)
        rw [hsf, show 143971 + blkStepFixedU1Len * k'.val + 65535 + 5 + 65535 + 3 + 8191 + 4 + r.val
          = (143971 + blkStepFixedU1Len * k'.val + 65535 + 1 + 1 + 3 + 65535 + 3 + 8191 + 1 + 1 + 1 + 1) + r.val by omega]
        exact hmk (.h s) _ r

private theorem spliceSchedU1_leaf_elim {b : ℕ} {s₁ s₂ : ℕ → RawPtSpecU1} {j : ℕ} {id : ShdU1LeafId}
    (h : spliceSchedU1 b s₁ s₂ j = .leaf id) :
    (j < b ∧ s₁ j = .leaf id) ∨ (b ≤ j ∧ s₂ j = .leaf id) := by
  unfold spliceSchedU1 at h
  by_cases hj : j < b
  · rw [ite_eq_left hj] at h; exact Or.inl ⟨hj, h⟩
  · rw [ite_eq_right hj] at h; exact Or.inr ⟨by omega, h⟩

private theorem spliceSchedU1_skip {b : ℕ} {s₁ s₂ : ℕ → RawPtSpecU1} {j : ℕ} {id : ShdU1LeafId}
    (hne : s₁ j ≠ .leaf id) (h : spliceSchedU1 b s₁ s₂ j = .leaf id) :
    b ≤ j ∧ s₂ j = .leaf id := by
  rcases spliceSchedU1_leaf_elim h with ⟨_, h1⟩ | h2
  · exact absurd h1 hne
  · exact h2

private theorem merkleTreeSchedU1_leaf_eq (tid : ShdTreeId) (base j : ℕ) (hge : base ≤ j)
    (id : ShdU1LeafId) (h : merkleTreeSchedU1 tid base j = .leaf id) :
    ∃ r : Fin (2 ^ shdU1TreeDepthOf tid), id = ⟨tid, r⟩ ∧ j = base + r.val := by
  unfold merkleTreeSchedU1 at h; dsimp only at h
  by_cases hlt : j - base < 2 ^ shdU1TreeDepthOf tid
  · rw [dite_eq_left hlt] at h; cases h; exact ⟨⟨j - base, hlt⟩, rfl, by dsimp only; omega⟩
  · rw [dite_eq_right hlt] at h; cases h

private theorem incSegFixedU1Sched_leaf_imp (P0in : BlockParams) (tip j : ℕ) (hge : 4104 ≤ j)
    (id : ShdU1LeafId) (h : incSegFixedU1Sched P0in 4104 tip j = .leaf id) :
    j = shdU1TreeBase id.1 + id.2.val := by
  unfold incSegFixedU1Sched at h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hB⟩ | ⟨hge, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hB; exact hj
  obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; cases h') h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; cases h') h
  obtain ⟨hge, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hA⟩ | ⟨_, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hA; exact hj
  obtain ⟨hge, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hM⟩ | ⟨_, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hM; exact hj
  obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; cases h') h
  obtain ⟨hge, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hH⟩ | ⟨_, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hH; exact hj
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  cases h

private theorem blkSegFixedU1Sched_leaf_imp (P : BlockParams) (k : Fin 26) (tip j : ℕ)
    (hge : shdU1BlkBase k ≤ j) (id : ShdU1LeafId)
    (h : blkSegFixedU1Sched P k (shdU1BlkBase k) tip j = .leaf id) :
    j = shdU1TreeBase id.1 + id.2.val := by
  have hk := k.isLt
  unfold blkSegFixedU1Sched at h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hB⟩ | ⟨_, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hB
    unfold shdU1BlkBase at hj; unfold shdU1TreeBase; dsimp only
    rw [ite_eq_right (by omega)]; simpa [Nat.add_sub_cancel] using hj
  obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; cases h') h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; cases h') h
  obtain ⟨hge, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hA⟩ | ⟨_, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hA
    unfold shdU1BlkBase at hj; unfold shdU1TreeBase; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]; omega
  obtain ⟨hge, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hM⟩ | ⟨_, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hM
    unfold shdU1BlkBase at hj; unfold shdU1TreeBase; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]; omega
  obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; cases h') h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; unfold spliceSchedU1 at h'; split_ifs at h') h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; unfold spliceSchedU1 at h'; split_ifs at h') h
  obtain ⟨hge, h⟩ := spliceSchedU1_skip (by intro h'; unfold spliceSchedU1 at h'; split_ifs at h') h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hH⟩ | ⟨_, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hH
    unfold shdU1BlkBase at hj; unfold shdU1TreeBase; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]; omega
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  cases h

private theorem blkChainFixedU1Sched_leaf_imp (Pk : ℕ → BlockParams) :
    ∀ (startIdx count : ℕ) (hEnd : startIdx + count ≤ 26) (tip j : ℕ),
      143971 + blkStepFixedU1Len * startIdx ≤ j →
      ∀ id : ShdU1LeafId,
        blkChainFixedU1Sched Pk startIdx count hEnd (143971 + blkStepFixedU1Len * startIdx) tip j = .leaf id →
        j = shdU1TreeBase id.1 + id.2.val
  | _, 0, _, _, _, _, _, h => by unfold blkChainFixedU1Sched at h; cases h
  | startIdx, count + 1, hEnd, tip, j, hge, id, h => by
    unfold blkChainFixedU1Sched at h; dsimp only at h
    rcases spliceSchedU1_leaf_elim h with ⟨_, hBlk⟩ | ⟨_, h⟩
    · exact blkSegFixedU1Sched_leaf_imp (Pk startIdx) ⟨startIdx, by omega⟩ tip j hge id hBlk
    obtain ⟨hge', h⟩ := spliceSchedU1_skip (by intro h'; split_ifs at h') h
    rcases spliceSchedU1_leaf_elim h with ⟨_, hRest⟩ | ⟨_, h⟩
    · have hbase : 143971 + blkStepFixedU1Len * startIdx + blkStepFixedU1Len
          = 143971 + blkStepFixedU1Len * (startIdx + 1) := by ring
      rw [hbase] at hRest hge'
      exact blkChainFixedU1Sched_leaf_imp Pk (startIdx + 1) count (by omega) _ j hge' id hRest
    · cases h

private theorem outcSegFixedU1Sched_leaf_imp (P0out : BlockParams) (tip j : ℕ)
    (id : ShdU1LeafId) (h : outcSegFixedU1Sched P0out shdU1OutcBase tip j = .leaf id) :
    j = shdU1TreeBase id.1 + id.2.val := by
  unfold outcSegFixedU1Sched at h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; cases h') h
  obtain ⟨hge, h⟩ := spliceSchedU1_skip (by intro h'; cases h') h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hA⟩ | ⟨_, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hA; exact hj
  obtain ⟨hge, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hM⟩ | ⟨_, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hM; exact hj
  obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; cases h') h
  obtain ⟨hge, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  rcases spliceSchedU1_leaf_elim h with ⟨_, hH⟩ | ⟨_, h⟩
  · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ hge _ hH; exact hj
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
  cases h

/-- **Exact 112-tree leaf-schedule equivalence**: across ALL indices `j : ℕ` and ALL `2,770,944`
leaves `id : ShdU1LeafId`, `shdU1_runFixedSched` emits `.leaf id` at `j` if and only if
`j = shdU1TreeBase id.1 + id.2.val`! -/
theorem shdU1_runFixedSched_leaf_iff (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (j : ℕ) (id : ShdU1LeafId) :
    shdU1_runFixedSched tag Rp ioIn ioOut embDigest bInRow wDigest bOutRow j = .leaf id
      ↔ j = shdU1TreeBase id.1 + id.2.val := by
  constructor
  · intro h
    unfold shdU1_runFixedSched at h
    rcases spliceSchedU1_leaf_elim h with ⟨_, hTE⟩ | ⟨_, h⟩
    · obtain ⟨r, rfl, hj⟩ := merkleTreeSchedU1_leaf_eq _ _ _ (Nat.zero_le j) _ hTE; exact hj
    obtain ⟨_, h⟩ := spliceSchedU1_skip (rawPtSpecToU1_ne_leaf _ _) h
    obtain ⟨hge, h⟩ := spliceSchedU1_skip (by intro h'; split_ifs at h') h
    rcases spliceSchedU1_leaf_elim h with ⟨_, hInc⟩ | ⟨_, h⟩
    · exact incSegFixedU1Sched_leaf_imp _ _ j hge id hInc
    obtain ⟨hge, h⟩ := spliceSchedU1_skip (by intro h'; split_ifs at h') h
    rcases spliceSchedU1_leaf_elim h with ⟨_, hBlks⟩ | ⟨_, h⟩
    · have hPosB0 : 4104 + incSegFixedU1Len + 2 = 143971 + blkStepFixedU1Len * 0 := by
        unfold incSegFixedU1Len; norm_num
      rw [hPosB0] at hBlks hge
      exact blkChainFixedU1Sched_leaf_imp _ 0 26 (by omega) _ j hge id hBlks
    rcases spliceSchedU1_leaf_elim h with ⟨_, hOutc⟩ | ⟨_, h⟩
    · have hBlks : 4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26 = shdU1OutcBase := by
        unfold incSegFixedU1Len shdU1OutcBase; omega
      rw [hBlks] at hOutc
      exact outcSegFixedU1Sched_leaf_imp _ _ j id hOutc
    obtain ⟨_, h⟩ := spliceSchedU1_skip (by intro h'; split_ifs at h') h
    cases h
  · rintro rfl
    exact shdU1_runFixedSched_leaf_at tag Rp ioIn ioOut embDigest bInRow wDigest bOutRow id.1 id.2

end TreeIndexMapU1

end ZK60.HonestShieldU1
