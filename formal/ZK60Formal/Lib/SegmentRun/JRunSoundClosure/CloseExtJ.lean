/-
Profile J, the extraction term's CLOSE part (the reduction lane's item 1: (e) blocks pinned to `R.blks[k].pub`, the
extractor `E`, (d) collisions): on an accepted run whose input is close (`CloseInJS` at the prover's statement and own
log), `JRelX` holds at a log-reading extractor, deterministically. So the close part costs NOTHING: no collision term
(`k = 0`), and `hExt` is bounded by the far case alone.

* `chooseOr` (classical choice with a default), `chooseOr_spec`, `chooseOr_none`.
* **`PlanesOk`**: the classifier's relation on candidate boundary planes at given token words and verdict (IN-C on plane
  `0`, every block at its PUBLISHED data `R.blks[k].pub` on planes `k`, `k + 1`, OUT-C at the verdict on the last plane).
* **`extPl`** (the extractor): token words and endpoint words `w`, opening data `r`, planes and OUT-C's row chosen
  classically among those satisfying `PlanesOk` (default `0`). It reads only `w`, `b`, `r`: at the deployed instance
  these are read from the prover's LOG and statement (`JEpLinkSU`'s `jEpW`/`jEpR` at `jOpsS`), never from the oracle.
* **`jRelX_extPl`**: `Jrel`, the existence of planes and the input opening to `w` with `r` give `JRelX` at `extPl`.
* Item (e) at J's installed shapes (`S k := shieldShape (jcLyJ k)`, `Lay k := jcLayJ k`): `blockOn_of_cast`,
  **`jcPbJ_blockOn`** (the pin: `BlockOn` at block `k`'s instance data `jcPbJ hR k` is `BlockOn` at `R.blks[k].pub`),
  **`planesOk_of_jcs`** (IN-C's and OUT-C's relations on J's planes, every block's `BSat` and the chaining give
  `PlanesOk` at J's planes `jcsPlane π jcsPix0 (X G)`; premises: the blocks' instance data is `jcPbJ` (`hPb`, `rfl` at
  J's `jcBi4R`) and the IO slots' index reads the native packed index (`hix`)), **`planesOk_of_jrelD`** (from `JRelD`
  at the reduction lane's stage relations `InSat := (jcsInRel ∧ Z) ∨ ¬ Cl`, `OutSat := jcsOutRel` on the close case).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `chooseOr` returns a witness when one exists (at `n = 3`, the predicate
`n = 3`) and the default when none does (failure control: the empty predicate gives the default `7`, not `3`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JExtractX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AsmJ
import ZK60Formal.ProtocolClassifyR13
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CloseExtJ

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.TokenRun ZK60.Sound ZK60.Assembly ZK60.StageX ZK60.Complete ZK60.RunShape
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockShape BlockPublic BlockSat)
open ZK60.Out (OutCSat)
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsPlane jcsInRel jcsOutRel jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JChainD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcPbJ)
open ZK60.Exec.Block.Join.W16U1

/-! ## 1. Classical choice with a default -/

section Choose

/-- A witness of `p` when one exists, else `d`. -/
noncomputable def chooseOr {α : Type} (p : α → Prop) (d : α) : α :=
  @dite α (∃ a, p a) (Classical.propDecidable _) (fun h => h.choose) (fun _ => d)

theorem chooseOr_spec {α : Type} (p : α → Prop) (d : α) (h : ∃ a, p a) : p (chooseOr p d) := by
  unfold chooseOr
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

theorem chooseOr_none {α : Type} (p : α → Prop) (d : α) (h : ¬ ∃ a, p a) : chooseOr p d = d := by
  unfold chooseOr
  split
  · next h' => exact absurd h' h
  · rfl

end Choose

/-! ## 2. The extractor, generic -/

section Ext

variable {S : BlockShape} (R : ClassifyRunPublicP S)

/-- **The classifier's relation on candidate planes** at token words `w` and verdict `b`: IN-C on plane `0`, block `k`
at its published data on planes `k`, `k + 1`, OUT-C at `b` on the last plane's row `xC`. -/
def PlanesOk (w : S.Tok → GF) (b : ℕ) (pl : ℕ → S.Pos → GF) (xC : Fin S.d → GF) : Prop :=
  InSat R.inp w (pl 0)
    ∧ (∀ (k : ℕ) (hk : k < R.blks.length), BlockOn R.blks[k].pub (pl k) (pl (k + 1)))
    ∧ b ≤ 1 ∧ OutCSat R.out xC b ∧ ∀ i, xC i = pl R.blks.length (R.row, i)

/-- **THE EXTRACTOR**: words `w` (as IN-C's token words and the endpoint words), opening data `r`, and planes with
OUT-C's row chosen classically among those satisfying `PlanesOk` at `w`, `b` (default `0`). -/
noncomputable def extPl {Salt : Type} (w : S.Tok → GF) (b : ℕ) (r : Salt) : RunExt S Salt :=
  { planes := (chooseOr (fun pc : (ℕ → S.Pos → GF) × (Fin S.d → GF) => PlanesOk R w b pc.1 pc.2)
      (fun _ _ => 0, fun _ => 0)).1
    tokW := w
    epW := w
    xC := (chooseOr (fun pc : (ℕ → S.Pos → GF) × (Fin S.d → GF) => PlanesOk R w b pc.1 pc.2)
      (fun _ _ => 0, fun _ => 0)).2
    r := r
    r' := r }

/-- **The chosen planes satisfy the relation whenever some do.** -/
theorem extPl_ok {Salt : Type} (w : S.Tok → GF) (b : ℕ) (r : Salt) (h : ∃ pl xC, PlanesOk R w b pl xC) :
    PlanesOk R w b (extPl R w b r).planes (extPl R w b r).xC := by
  obtain ⟨pl, xC, hp⟩ := h
  exact chooseOr_spec (fun pc : (ℕ → S.Pos → GF) × (Fin S.d → GF) => PlanesOk R w b pc.1 pc.2) _ ⟨(pl, xC), hp⟩

/-- **`JRelX` AT THE EXTRACTOR**: `Jrel`, planes satisfying the classifier's relation at `w` and the statement's verdict,
and the input opening to `w` (read canonically) with `r` give `JRelX`. -/
theorem jRelX_extPl {Lq : ℕ} {Coins : Type} (P : Protocol (QB Lq) Dig Coins (classifyModelP R)) (Jrel : Prop)
    (G : QB Lq → Dig) (s : P.Stmt) (w : S.Tok → GF) (r : P.Salt) (hJ : Jrel)
    (hpl : ∃ pl xC, PlanesOk R w (P.ypub s) pl xC) (hep : P.opensIn G s (fun t => canonWord (w t)) r) :
    JRelX R P Jrel G s (extPl R w (P.ypub s) r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := extPl_ok R w (P.ypub s) r hpl
  exact ⟨hJ, h1, fun _ => rfl, h2, ⟨h3, h4, h5⟩, hep⟩

end Ext

/-! ## 3. Item (e) at J's installed shapes: the blocks pinned to `R.blks[k].pub` -/

section Pin

/-- `BlockOn` reads a cast of public data as the data itself. -/
theorem blockOn_of_cast (c1 c2 : BlockCal) (h : c1 = c2) (P : BlockPublic (c1.over shieldS0))
    (X X2 : shieldS0.Pos → GF)
    (hb : BlockOn (cast (congrArg (fun c => BlockPublic (c.over shieldS0)) h) P) X X2) : BlockOn P X X2 := by
  subst h
  exact hb

/-- **THE PIN**: at an installed run, `BlockOn` at block `k`'s instance data `jcPbJ hR k` is `BlockOn` at the run's
published block data `R.blks[k].pub` (`k < 26`). -/
theorem jcPbJ_blockOn {Rp : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26)
    (hk' : k < Rp.blks.length) (X X2 : shieldS0.Pos → GF) (h : BlockOn (jcPbJ hR k) X X2) :
    BlockOn (Rp.blks[k]'hk').pub X X2 := by
  have key : ∀ (j : ℕ) (hj : j < 26) (hj' : j < Rp.blks.length), j = k →
      BlockOn (cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) (shdU1_blk_cal_eq hR j hj))
        (Rp.blks[j]'hj').pub) X X2 → BlockOn (Rp.blks[k]'hk').pub X X2 := by
    intro j hj hj' e hb
    subst e
    exact blockOn_of_cast _ _ (shdU1_blk_cal_eq hR j hj) _ X X2 hb
  have hfin := key (k % 26) (Nat.mod_lt _ (by norm_num))
    (by rw [shdU1_blks_length hR]; exact Nat.mod_lt _ (by norm_num)) (Nat.mod_eq_of_lt hk)
  unfold jcPbJ at h
  with_unfolding_all exact hfin h

/-- `BlockOn` respects equal planes. -/
theorem blockOn_congr {S : BlockShape} (P : BlockPublic S) (A1 A2 B1 B2 : S.Pos → GF) (h1 : A1 = B1) (h2 : A2 = B2)
    (h : BlockOn P A1 A2) : BlockOn P B1 B2 := by
  subst h1
  subst h2
  exact h

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type}

/-- **ITEM (e): THE CLASSIFIER'S RELATION ON J'S PLANES, BLOCKS AT THEIR PUBLISHED DATA**: IN-C's relation at token
words `tokX G`, OUT-C's at verdict `b`, every block's `BSat` and the chaining give `PlanesOk` at J's planes
`jcsPlane π jcsPix0 (X G)`. Premises: the blocks' instance data is the run's (`hPb`), the IO slots' index reads the
native packed index at every block's layout (`hix`). -/
theorem planesOk_of_jcs (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) {Rp : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run Rp) (π : K → GF)
    (ix : CtU1 × CwU1 → ℕ) (bi : (k : ℕ) → BlkInst K L SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (tokX : (QB L → Dig) → shieldS0.Tok → GF) (b : ℕ) (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig)
    (hPb : ∀ k < blocks, (bi k).Pb = jcPbJ hR k)
    (hix : ∀ k < blocks, ∀ q : shieldS0.Pos, ix ((jcLayJ k).dPos q) = jcsPix0 q)
    (hI : jcsInRel Rp π jcsPix0 tokX X G) (hO : jcsOutRel Rp π jcsPix0 b X G)
    (hB : ∀ k < blocks, BSat key domain hs hL (bi k) G)
    (hC : JChainD (S := fun k => shieldShape (jcLyJ k)) (Lay := fun k => jcLayJ k) key domain hs hL π ix bi X G) :
    PlanesOk Rp (tokX G) b (fun k => jcsPlane π jcsPix0 (X G) k)
      (fun i => jcsPlane π jcsPix0 (X G) blocks (Rp.row, i)) := by
  have hlen : Rp.blks.length = blocks := shdU1_blks_length hR
  refine ⟨hI, fun k hk => ?_, hO.1, hO.2, fun i => ?_⟩
  · have hkb : k < blocks := hlen ▸ hk
    have hio : IORel π ix k ((bi k).xtE (bcu key domain hs hL (bi k) G) (brt (bi k) G)) (X G) := hC k hkb
    have e1 : (fun q => ((bi k).xtE (bcu key domain hs hL (bi k) G) (brt (bi k) G)).X ((jcLayJ k).dPos q))
        = jcsPlane π jcsPix0 (X G) k := funext fun q => by
      rw [(hio _).1]
      unfold jcsPlane
      rw [hix k hkb q]
    have e2 : (fun q => ((bi k).xtE (bcu key domain hs hL (bi k) G) (brt (bi k) G)).X2 ((jcLayJ k).dPos q))
        = jcsPlane π jcsPix0 (X G) (k + 1) := funext fun q => by
      rw [(hio _).2]
      unfold jcsPlane
      rw [hix k hkb q]
    have hb0 := hB k hkb
    unfold BSat at hb0
    have h1 := blockOn_of_blockSat _ _ _ _ hb0
    rw [hPb k hkb] at h1
    exact blockOn_congr _ _ _ _ _ e1 e2 (jcPbJ_blockOn hR k hkb hk _ _ h1)
  · rw [hlen]

end Pin

/-! ## 4. From `JRelD` on the close case -/

section FromRel

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type}
variable {Sg : Sig} (U : K) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K)

/-- **ITEM (e) FROM J'S RELATION ON THE CLOSE CASE**: `JRelD` at the stage relations `InSat G := (jcsInRel … ∧ Z G) ∨
¬ Cl G` and `OutSat G := jcsOutRel … b …`, with `Cl G`, gives `Z G` and `PlanesOk` at J's planes. -/
theorem planesOk_of_jrelD {Rp : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run Rp) (π : K → GF)
    (ix : CtU1 × CwU1 → ℕ) (bi : (k : ℕ) → BlkInst K L SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (tokX : (QB L → Dig) → shieldS0.Tok → GF) (b : ℕ) (X : (QB L → Dig) → ℕ → K) (Z Cl : (QB L → Dig) → Prop)
    (G : QB L → Dig)
    (hPb : ∀ k < blocks, (bi k).Pb = jcPbJ hR k)
    (hix : ∀ k < blocks, ∀ q : shieldS0.Pos, ix ((jcLayJ k).dPos q) = jcsPix0 q)
    (hJ : JRelD (S := fun k => shieldShape (jcLyJ k)) (Lay := fun k => jcLayJ k) U key domain hs hL E R B I BT JT l
      segs ev X bi (fun G => (jcsInRel Rp π jcsPix0 tokX X G ∧ Z G) ∨ ¬ Cl G)
      (fun G => jcsOutRel Rp π jcsPix0 b X G) π ix G)
    (hcl : Cl G) :
    Z G ∧ PlanesOk Rp (tokX G) b (fun k => jcsPlane π jcsPix0 (X G) k)
      (fun i => jcsPlane π jcsPix0 (X G) blocks (Rp.row, i)) := by
  obtain ⟨-, hIn, hO, hB, hC⟩ := hJ
  rcases hIn with ⟨hI, hZ⟩ | hn
  · exact ⟨hZ, planesOk_of_jcs key domain hs hL hR π ix bi tokX b X G hPb hix hI hO hB hC⟩
  · exact absurd hcl hn

end FromRel

/-! ## Non-vacuity -/

/-- Premise: the predicate `n = 3` has a witness and the empty predicate has none. Honest: `chooseOr` returns the
witness `3`; control: on the empty predicate it returns the default `7`, which is not `3`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ → Prop
  premises p := (∃ n, p n) ∧ ¬ ∃ _n : ℕ, False
  honestAccepts p := p (chooseOr p 0) ∧ chooseOr (fun _ : ℕ => False) 7 = 7 ∧ (7 : ℕ) ≠ 3

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun n => n = 3, ⟨⟨3, rfl⟩, fun ⟨_, h⟩ => h⟩,
    chooseOr_spec (fun n : ℕ => n = 3) 0 ⟨3, rfl⟩, chooseOr_none _ _ (fun ⟨_, h⟩ => h), by norm_num⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.CloseExtJ
