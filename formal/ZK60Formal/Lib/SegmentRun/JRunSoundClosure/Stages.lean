/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S1 (profile J, `w16b6j-dev-v1`): **the stages' relations FIXED.**

In `jrun_knowledge_m5`, `_c1`, `_c2`, `_oc` the stage premises `hIn` / `hOut` are about FREE predicates `InSat` /
`OutSat`; at `InSat := True` they hold trivially, so those endpoints say nothing about the stages. Coordinator ruling
2026-12-04 19:57:30Z item 2: J's soundness statement must fix them to IN-C's and OUT-C's actual relations. Here
(additively; every earlier endpoint untouched):

* `jcsPlane π pix X k`: J's plane `k` read at a shape's positions (position `q` is the word `X (k·width + pix q)`,
  projected by `π`): the reading the blocks' chaining uses (`IORel`: `pix = ix ∘ Lay.dPos`).
* **`jcsInRel`** (IN-C's relation, W16R2's `InOkP` on J's planes): `InSat Rp.inp tok B_0` with `tok` the input
  endpoint's extracted token words (`tokX`, ruling 2026-12-05 01:32:00Z item (b): W16R2's endpoint extraction read at J's
  input commitment; W16R2's `tokW = epW` is one extractor here) and `B_0` J's plane `0` (the plane IN-C's `B_in`
  claims are about: census site `0`, `siteRow 0 = 0`).
* **`jcsOutRel`** (OUT-C's relation, W16R2's `OutOkP` on J's planes): the statement's public verdict `b ≤ 1` and
  `OutCSat Rp.out (B_26 at row Rp.row) b`, `B_26` J's plane `26 = siteRow 53` (`jcs_outPlane`), the plane OUT-C's
  `B_out` claims are about.
* `JcsJointOk`: the classifier's relation on J's planes (W16R2's `JointOkP` without the endpoint opening `EpOkP`):
  IN-C's relation on `B_0`, every block's `BlockSat` on `(B_k, B_{k+1})`, OUT-C's relation on `B_26`'s row.
  `jcs_bsat_plane`, **`jcs_joint_of`**: with the chaining, the blocks' `BSat` ARE `BlockSat` on J's consecutive
  planes, so the fixed relations compose into `JcsJointOk`; `jcsPlane_agree`: the stages' and the blocks' readings of
  a plane agree wherever the two column maps do.
* **`jrun_knowledge_stages`**: `jrun_knowledge_oc` with `InSat := jcsInRel`, `OutSat := jcsOutRel` (so `hIn`, `hOut`
  are now about the stages' REAL relations and are no longer trivially true), concluding the run's knowledge in the
  classifier's relation form `CensusOK ∧ JcsJointOk ∧ JChain`, at the same error.
* `jcsEv` and **`jcsEv_native`** (copied, with attribution, from GPT 6.2 Astra's independently checked lemma
  `J7DyadicReadFinal.lean`, SHA-256 cb9e66b8c9368e2643913097ee3a0a585ed8a122d426caca5be14db548a4a669, coordination
  2026-12-04 23:28:27Z; ruling 2026-12-05 01:32:00Z item (a)): the concrete data evaluation `ev` of `ioSem`, the
  multilinear extension of the dyadic cube in the native MSB-first order (`rowIdx`), equal to the native sum
  `Σ_i eqW(point, i)·X(offset + i)` (`wide_claim.rs` `Claim::evaluate`). It is what the stage covers (S2, S3) need to
  read the IO claims as values of J's planes; it is not yet substituted into the endpoint (its `ev` stays a parameter).
* The installed column map `jcsPix0` (the native packed index of `shieldDPos0`: 7 token bits then 12 channel bits)
  with `jcsPix0_eq` (`= 4096·t + i`), `jcs_rowIdx_eq_msbIndex`, `jcs_packed_index` and `jcs_outc_row` (OUT-C's IO at
  the public row is the channel row's extension at offset `26·2^19 + 4096·row`), copied with attribution from Astra's
  `J7VerdictRow.lean` (SHA-256 06d8766b4679a549abe5ed5940815d6a2833c2361b0719e6a7b135fa6f856894, coordination
  2026-12-05 01:35:57Z): the reading at which `jcsInRel`/`jcsOutRel` are to be instantiated (`pix0 := jcsPix0`), and
  the IO identity S2 starts from.

**Still open (named; ruling 2026-12-05 01:32:00Z):** `hIn` / `hOut` themselves (S2: OUT-C's cover with `jcsEv`, S3:
IN-C's cover, inheriting W16R2's input-endpoint closeness `CloseIn` as a named premise (item (c)), S4: the stage doom
events' Fiat–Shamir bound on J's transcript, S5: OUT-C's transcript after its head); the endpoint opening `EpOkP`
(item (b), an OPEN conjunct, not part of `jcsInRel`); the verdict bound `s.verdict ≤ 1` (item (d): the statement
construction's check, `vdChk_le`; a named premise of the OUT-C cover until J's verifier model carries it); `tokX`'s
concrete definition (W16R2's endpoint extraction at J's input commitment).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the carrier shape `carrier 1 0` and the zero matrix, an accepting
fixture for each relation (`ncs_in_ok`, `ncs_out_ok`) and a refused one for each (`ncs_in_bad`: the BOS clause fails;
`ncs_out_bad`: the verdict identity fails), so neither relation is `True` or `False`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Adv
import ZK60Formal.ExecMle
import ZK60Formal.B6bFirstTable
import ZK60Formal.SoundZeroCheck
import ZK60Formal.BlockHostQkv
import ZK60Formal.ExecWeightFoldPubs
import ZK60Formal.RunBlkPinsHd
import ZK60Formal.JGeom
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages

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
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw stgVw stgCuts VwLoc)
open scoped ENNReal

/-! ## 1. The data evaluation, concrete (Astra's `J7DyadicReadFinal.lean`, copied with attribution) -/

section Ev

open ZK60.B6b.TowerExec (rowIdx cwB sum_cwB eqW eqW_toK_cwB)

variable {K : Type} [Field K]

/-- The dyadic cube `[offset, offset + 2^k)` of `X` read as a multilinear extension at `ρ`, in the native MSB-first
order (`rowIdx`). (GPT 6.2 Astra, `J7DyadicReadFinal.lean`, `dyadicRead`.) -/
noncomputable def jcsDyRead (X : ℕ → K) (offset k : ℕ) (ρ : ℕ → K) : K :=
  mleAt (fun b => X (offset + rowIdx k b)) (fun j => ρ j)

/-- The native weighted sum over the cube is the multilinear extension. (Astra, `weighted_eq_dyadic`.) -/
theorem jcsDyRead_weighted (X : ℕ → K) (offset k : ℕ) (ρ : ℕ → K) :
    (∑ i ∈ Finset.range (2 ^ k), cwB ρ k i * X (offset + i)) = jcsDyRead X offset k ρ := by
  rw [sum_cwB]
  unfold jcsDyRead mleAt
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (fun e => e * X (offset + rowIdx k b))
  unfold eqPoly
  apply Finset.prod_congr rfl
  intro i _
  cases h : b i <;> simp [ZK60.B6b.bitW, bit, h]

/-- **J's data evaluation `ev`, concrete**, with `ioSem`'s callback type: the dyadic cube at offset `offset` and
log-size `k` evaluated at `point`. (Astra, `ev`.) -/
noncomputable def jcsEv (X : ℕ → K) (offset k : ℕ) (point : List K) : K :=
  jcsDyRead X offset k (fun j => point.getD j 0)

variable [Algebra GF K]

/-- **`jcsEv` is the native evaluation** (`Claim::evaluate`, `wide_claim.rs:353ff`, `eq` at `:259`): at a canonical
point, `Σ_{i < 2^|point|} eqW(point, i)·X(offset + i) = jcsEv X offset |point| point`. (Astra,
`native_weights_eq_ev`.) -/
theorem jcsEv_native (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (X : ℕ → K) (offset : ℕ) (point : List Fp2) (hc : ∀ e ∈ point, e.Canon) :
    (∑ i ∈ Finset.range (2 ^ point.length), (eqW point i).toK U * X (offset + i))
      = jcsEv X offset point.length (point.map (Fp2.toK U)) := by
  have hm (j : ℕ) : (point.map (Fp2.toK U)).getD j 0 = (point.getD j Fp2.zero).toK U := by
    cases h : point[j]? <;> simp [List.getD_eq_getElem?_getD, List.getElem?_map, h, Fp2.toK_zero]
  unfold jcsEv
  simp_rw [hm, eqW_toK_cwB U hU point hc]
  exact jcsDyRead_weighted X offset point.length _

end Ev

/-! ## 1b. The installed plane reading (Astra's `J7VerdictRow.lean`, copied with attribution) -/

section Installed

open ZK60.Exec (msbBits msbIndex msbIndex_msbBits)
open ZK60.B6b.TowerExec (rowIdx)
open ZK60.Exec.Block.Join.R13H.Pub (wp_split)
open ZK60.ProtocolClassify (shieldDPos0)

private theorem jcs_msbIndex_reindex {m n : ℕ} (h : m = n) (x : Fin n → Bool) :
    msbIndex m (fun i => x (Fin.cast h i)) = msbIndex n x := by subst h; rfl

/-- The tower's recursive index and the native execution model's index agree in every dimension. (GPT 6.2 Astra,
`J7VerdictRow.lean`, SHA-256 06d8766b4679a549abe5ed5940815d6a2833c2361b0719e6a7b135fa6f856894, coordination
2026-12-05 01:35:57Z, `rowIdx_eq_msbIndex`.) -/
theorem jcs_rowIdx_eq_msbIndex : ∀ n (b : Fin n → Bool), rowIdx n b = msbIndex n b
  | 0, b => by have := ZK60.Exec.msbIndex_lt 0 b; simp only [rowIdx]; omega
  | n+1, b => by
    let y := fun i : Fin (1+n) => b (Fin.cast (Nat.one_add n) i)
    have h := wp_split 1 n y
    have head : (fun i : Fin 1 => y (Fin.castAdd n i)) = fun _ => b 0 := by
      funext i; exact congrArg b (Fin.ext (by simp))
    have tail : (fun i : Fin n => y (Fin.natAdd 1 i)) = Fin.tail b := by
      funext i; exact congrArg b (Fin.ext (by simp))
    rw [head, tail, jcs_msbIndex_reindex (Nat.one_add n) b] at h
    have first : msbIndex 1 (fun _ => b 0) = (if b 0 then 1 else 0) := by
      cases b 0 <;> decide
    rw [rowIdx, jcs_rowIdx_eq_msbIndex n, h, first]
    cases b 0 <;> simp

/-- A packed row-then-channel index (Astra, `packed_index`). -/
theorem jcs_packed_index {m n : ℕ} (row : Fin m → Bool) (ch : Fin n → Bool) :
    rowIdx (m+n) (Fin.append row ch) = msbIndex m row * 2^n + msbIndex n ch := by
  rw [jcs_rowIdx_eq_msbIndex, wp_split]
  simp

/-- **The installed stages' column map**: position `p` of the carrier shape at the native packed index of its
installed layout `shieldDPos0` (19 bits: 7 token bits, then 12 channel bits, MSB first). -/
def jcsPix0 (p : ZK60.RunShape.Shield.shieldS0.Pos) : ℕ :=
  rowIdx 19 (Fin.append (shieldDPos0 p).1 (shieldDPos0 p).2)

/-- The installed column map is `4096·t + i` (Astra, `shield_position`). -/
theorem jcsPix0_eq (p : ZK60.RunShape.Shield.shieldS0.Pos) : jcsPix0 p = p.1.val * 4096 + p.2.val := by
  have hr : p.1.val < 2^7 := by have h : p.1.val < 128 := p.1.isLt; omega
  have hc : p.2.val < 2^12 := by have h : p.2.val < 3072 := p.2.isLt; omega
  change rowIdx (7+12) (Fin.append (msbBits 7 p.1.val) (msbBits 12 p.2.val)) = _
  rw [jcs_packed_index, msbIndex_msbBits _ _ hr, msbIndex_msbBits _ _ hc]
  rfl

/-- **OUT-C's IO read at the public row**: the multilinear extension of site `53`'s plane at the seven fixed row bits
followed by twelve challenges is the channel row's extension at absolute offset `26·2^19 + 4096·row` (Astra,
`outc_row`). -/
theorem jcs_outc_row {K : Type} [Field K] (X : ℕ → K) (row : Fin 128) (rho : Fin 12 → K) :
    mleAt (fun b => X (ZK60.J.siteRow 53 * ZK60.J.width + rowIdx (7+12) b))
      (Fin.append (fun i => bit (msbBits 7 row.val i)) rho) =
    mleAt (fun ch => X (26 * 524288 + row.val * 4096 + msbIndex 12 ch)) rho := by
  rw [ZK60.Exec.Block.Join.W16.Qkv.mleAt_app', ZK60.Sound.mleAt_bit]
  apply congrArg (fun f : (Fin 12 → Bool) → K => mleAt f rho)
  funext ch
  apply congrArg X
  rw [jcs_packed_index, msbIndex_msbBits _ _ row.isLt, ← Nat.add_assoc]
  rfl

end Installed

/-! ## 2. The stages' relations on J's planes -/

section Rel

variable {K : Type} {L : ℕ}

/-- **J's plane `k` at a shape's positions**: position `q` is J's word `X (k·width + pix q)`, projected by `π`. -/
def jcsPlane {S : ZK60.Block.BlockShape} (π : K → GF) (pix : S.Pos → ℕ) (X : ℕ → K) (k : ℕ) : S.Pos → GF :=
  fun q => π (X (k * width + pix q))

/-- OUT-C's census site (`53`) is J's plane `26 = blocks` (`siteRow`). -/
theorem jcs_outPlane : siteRow (sites - 1) = blocks := rfl

/-- **IN-C's relation on J** (W16R2's `InOkP` on J's planes): `InSat` of the input endpoint's extracted token words
and J's plane `0`. -/
def jcsInRel {S0 : ZK60.Block.BlockShape} (Rp : ZK60.RunShape.ClassifyRunPublicP S0) (π : K → GF)
    (pix : S0.Pos → ℕ) (tokX : (QB L → Dig) → S0.Tok → GF) (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig) : Prop :=
  ZK60.TokenRun.InSat Rp.inp (tokX G) (jcsPlane π pix (X G) 0)

/-- **OUT-C's relation on J** (W16R2's `OutOkP` on J's planes): the public verdict `b ≤ 1` and `OutCSat` of J's
plane `blocks` (`= 26`, OUT-C's `B_out`) at the run's row. -/
def jcsOutRel {S0 : ZK60.Block.BlockShape} (Rp : ZK60.RunShape.ClassifyRunPublicP S0) (π : K → GF)
    (pix : S0.Pos → ℕ) (b : ℕ) (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig) : Prop :=
  b ≤ 1 ∧ ZK60.Out.OutCSat Rp.out (fun i => jcsPlane π pix (X G) blocks (Rp.row, i)) b

end Rel

/-! ## 3. The classifier's relation on J's planes, and the composition -/

section Joint

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The classifier's relation on J's planes** (W16R2's `JointOkP` without `EpOkP`): IN-C's relation on plane `0`,
block `k`'s `BlockSat` on planes `k`, `k + 1` (read through the block's layout `ix ∘ Lay.dPos`) with its extracted
witness, OUT-C's relation on plane `26`'s row. -/
def JcsJointOk (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) {S0 : ZK60.Block.BlockShape} (Rp : ZK60.RunShape.ClassifyRunPublicP S0)
    (π : K → GF) (pix0 : S0.Pos → ℕ) (ix : Ct × Cw → ℕ) (tokX : (QB L → Dig) → S0.Tok → GF) (b : ℕ)
    (bi : ℕ → BlkInst K L SrcC FP S Lay) (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig) : Prop :=
  jcsInRel Rp π pix0 tokX X G
    ∧ (∀ k < blocks, ZK60.Block.BlockSat (bi k).Pb (jcsPlane π (fun q => ix (Lay.dPos q)) (X G) k)
        (jcsPlane π (fun q => ix (Lay.dPos q)) (X G) (k + 1))
        (ZK60.Layout.toWit Lay ((bi k).xtE (bcu key domain hs hL (bi k) G) (brt (bi k) G))))
    ∧ jcsOutRel Rp π pix0 b X G

/-- **With the chaining, block `k`'s `BSat` is `BlockSat` on J's planes `k`, `k + 1`.** -/
theorem jcs_bsat_plane (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (π : K → GF) (ix : Ct × Cw → ℕ) (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig) (hch : JChain key domain hs hL π ix bi X G) (k : ℕ)
    (hk : k < blocks) (hb : BSat key domain hs hL (bi k) G) :
    ZK60.Block.BlockSat (bi k).Pb (jcsPlane π (fun q => ix (Lay.dPos q)) (X G) k)
      (jcsPlane π (fun q => ix (Lay.dPos q)) (X G) (k + 1))
      (ZK60.Layout.toWit Lay ((bi k).xtE (bcu key domain hs hL (bi k) G) (brt (bi k) G))) := by
  have hio : IORel π ix k ((bi k).xtE (bcu key domain hs hL (bi k) G) (brt (bi k) G)) (X G) := hch k hk
  have e1 : (fun q => ((bi k).xtE (bcu key domain hs hL (bi k) G) (brt (bi k) G)).X (Lay.dPos q))
      = jcsPlane π (fun q => ix (Lay.dPos q)) (X G) k := funext fun q => (hio (Lay.dPos q)).1
  have e2 : (fun q => ((bi k).xtE (bcu key domain hs hL (bi k) G) (brt (bi k) G)).X2 (Lay.dPos q))
      = jcsPlane π (fun q => ix (Lay.dPos q)) (X G) (k + 1) := funext fun q => (hio (Lay.dPos q)).2
  unfold BSat at hb
  rw [e1, e2] at hb
  exact hb

/-- **THE FIXED RELATIONS COMPOSE**: IN-C's and OUT-C's relations, every block's `BSat` and the chaining give the
classifier's relation on J's planes. -/
theorem jcs_joint_of (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) {S0 : ZK60.Block.BlockShape} (Rp : ZK60.RunShape.ClassifyRunPublicP S0)
    (π : K → GF) (pix0 : S0.Pos → ℕ) (ix : Ct × Cw → ℕ) (tokX : (QB L → Dig) → S0.Tok → GF) (b : ℕ)
    (bi : ℕ → BlkInst K L SrcC FP S Lay) (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig)
    (hi : jcsInRel Rp π pix0 tokX X G) (ho : jcsOutRel Rp π pix0 b X G)
    (hb : ∀ k < blocks, BSat key domain hs hL (bi k) G) (hch : JChain key domain hs hL π ix bi X G) :
    JcsJointOk key domain hs hL Rp π pix0 ix tokX b bi X G :=
  ⟨hi, fun k hk => jcs_bsat_plane key domain hs hL π ix bi X G hch k hk (hb k hk), ho⟩

/-- **The stages' and the blocks' readings of a plane agree** wherever the column maps agree (`e` maps the carrier's
positions to the block shape's). -/
theorem jcsPlane_agree {S0 : ZK60.Block.BlockShape} (π : K → GF) (pix0 : S0.Pos → ℕ) (ix : Ct × Cw → ℕ)
    (e : S0.Pos → S.Pos) (hpix : ∀ q, pix0 q = ix (Lay.dPos (e q))) (X : ℕ → K) (k : ℕ) (q : S0.Pos) :
    jcsPlane π pix0 X k q = jcsPlane π (fun q => ix (Lay.dPos q)) X k (e q) := by
  unfold jcsPlane
  rw [hpix q]

end Joint

/-! ## 4. Run soundness with the stages' relations fixed -/

section RunStages

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Blk JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS AT J'S INSTALLED INSTANCE WITH THE STAGES' RELATIONS FIXED** (D102 step 7, J7 closure, stage port
S1; ruling 19:57:30Z item 2): `jrun_knowledge_oc` with `InSat := jcsInRel` (IN-C: `InSat` of the input endpoint's
token words `tokX` and J's plane `0`) and `OutSat := jcsOutRel` (OUT-C: the statement's verdict `s.verdict ≤ 1` and
`OutCSat` of J's plane `26` at the run's row), both on J's matrix at the decoded root (`jcXr`). `hIn` and `hOut` are
therefore the stages' knowledge statements about their REAL relations (no longer true at `InSat := True`); they
remain premises here (S2-S5). The conclusion is the classifier's relation on J's planes (`JcsJointOk`, by
`jcs_joint_of`) with the census and the chaining, at `jrun_knowledge_oc`'s error. -/
theorem jrun_knowledge_stages (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64)
    -- the statement's header
    {Hdr : Type} (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW) (s : ZK60.ProtocolClassify.ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    -- J's installed block parameters
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)
    -- the frame decoder's limits and expansion
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    -- the stages: W16R2's IN-C contract at J's IN-C verifier, OUT-C's verifier
    (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (I : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (epRoot : Dig)
    (Vo : OutcV)
    -- the run's components, installed
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk (List SiteJ) JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk (List SiteJ) JointProof))
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = ZK60.ProtocolClassify.clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) stmtD0)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (hEv : ∀ G, (R G).evalClaims = jEvalClaims)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (List SiteJ) JointProof)
    (l : ℕ)
    -- the run adversary: an oracle computation making at most `qa` queries; the segments are its output
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k)
    (hhl : ∀ k, (bi k).hdrLen = (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs).hdrLen
      (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH) k)
    -- block `k`'s prover: the adversary, then a replay `rep k` of the run's operations before block `k` (at most
    -- `qr k` queries), whose output is the run's (D89)
    (rep : ℕ → List (List UInt8) → OC (QB L) Dig JOut) (qr : ℕ → ℕ) (hrepB : ∀ k s, (rep k s).Bounded (qr k))
    (hbiA : ∀ k, (bi k).A = jcProver Adv (rep k))
    (hrep : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l
        (jcSegs Adv) G) k (hk : k < ZK60.J.blocks),
      (rep k (Adv.run G)).run G
        = (((jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb
            hRs).preOps (fun _ => 23) T k ++ jStageOps k (bdig0 k), (T.blk k hk).fr.2), (T.blk k hk).fr.1))
    -- the chaining's common reading of J's planes (`IORel`), and the stages' reading of a plane: column `pix0 q` of
    -- J's matrix row for position `q` of the classifier's carrier shape; the input endpoint's extracted token words
    (π : K → GF) (ix : Ct × Cw → ℕ) (pix0 : ZK60.RunShape.Shield.shieldS0.Pos → ℕ)
    (tokX : (QB L → Dig) → ZK60.RunShape.Shield.shieldS0.Tok → GF)
    (εJf εJl εIn εOut : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    -- J's joint tower: the first rung (D89) and the later rungs
    (W2GoodJ : (QB L → Dig) → Prop)
    (hFirstJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ W2GoodJ G ∧ ¬ WideOK E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G) ≤ εJf)
    (hLaterJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G ∧ ¬ W2GoodJ G) ≤ εJl)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs) G
      ∧ ¬ jcsInRel Rp π pix0 tokX (jcXr xJ absOf Lg E R (jcSegs Adv)) G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs) G
      ∧ ¬ jcsOutRel Rp π pix0 s.verdict (jcXr xJ absOf Lg E R (jcSegs Adv)) G) ≤ εOut)
    (hFirst : ∀ k < ZK60.J.blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < ZK60.J.blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    -- block `k`'s deterministic facts (`JcBlk`) and the IO reading's extraction stability (D89)
    {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (hdec : ∀ k < ZK60.J.blocks, JcDec key domain k (bi k))
    (f : ∀ k, k < ZK60.J.blocks → JcBlk U key domain hs hL (by omega) fams π ix ιL πL κL k (bi k) (qa + qr k))
    (hXs : ∀ k (hk : k < ZK60.J.blocks), ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G →
      (f k hk).Xc (bcu key domain hs hL (bi k) G) (brt (bi k) G) = jcXr xJ absOf Lg E R (jcSegs Adv) G)
    -- block `k`'s claim semantics: its A/H part `csAH k`, its IO part J's matrix as the IO reading `Xc` reads it
    (csAH : ℕ → Cuts3 L → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k (hk : k < ZK60.J.blocks), (bi k).csX = withIO U ev k (csAH k) (f k hk).Xc) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G
          ∧ JcsJointOk key domain hs hL Rp π pix0 ix tokX s.verdict bi (jcXr xJ absOf Lg E R (jcSegs Adv)) G
          ∧ JChain key domain hs hL π ix bi (jcXr xJ absOf Lg E R (jcSegs Adv)) G))
      ≤ (εJf + εJl) + εIn + εOut
        + ∑ k ∈ Finset.range ZK60.J.blocks, (εfirst k + εlater k
          + (if h : k < ZK60.J.blocks then (f k h).eM else 0) + (if h : k < ZK60.J.blocks then (f k h).eSc else 0)
          + (if h : k < ZK60.J.blocks then (f k h).eRel else 0) + (if h : k < ZK60.J.blocks then (f k h).eLk else 0))
        + ∑ k ∈ Finset.range ZK60.J.blocks, (if h : k < ZK60.J.blocks then (f k h).eIO else 0) := by
  have h := jrun_knowledge_oc U hU hK2 key domain hs hL hL20 hL64 hw s hhf tag ioIn ioOut checkOpening Rp srcEval
    tags kOpen nttLog first lim mLim expand maxTower Vi p Gs I cx0 epRoot Vo stmtD0 bdig0 E R hE hRb hRs hRd hEv JT l
    Adv qa hAdv ev xJ absOf Lg epX fams hF hW h24 bi hjp hhl rep qr hrepB hbiA hrep
    (jcsInRel Rp π pix0 tokX (jcXr xJ absOf Lg E R (jcSegs Adv)))
    (jcsOutRel Rp π pix0 s.verdict (jcXr xJ absOf Lg E R (jcSegs Adv))) εJf εJl εIn εOut εfirst εlater W2GoodJ
    hFirstJ hLaterJ hIn hOut hFirst hLater π ix hdec f hXs csAH hcs
  refine le_trans (ZK60.ProtocolClassify.prH_mono ?_) h
  rintro G ⟨hRA, hn⟩
  refine ⟨hRA, fun hc => ?_⟩
  obtain ⟨hcen, hi, ho, hb, hch⟩ := hc
  exact hn ⟨hcen, jcs_joint_of key domain hs hL Rp π pix0 ix tokX s.verdict bi (jcXr xJ absOf Lg E R (jcSegs Adv)) G
    hi ho hb hch, hch⟩

end RunStages

/-! ## 5. Non-vacuity: each relation accepts a fixture and refuses another -/

section NonVac

/-- The fixture's carrier shape: one token, width `0`. -/
abbrev ncsS : ZK60.Block.BlockShape := ZK60.RunShape.carrier 1 0

/-- IN-C's fixture data: vocabulary `2`, BOS `1`, no control ids, no template position. -/
def ncsInP : ZK60.TokenRun.InPublic ncsS := ⟨2, 1, fun _ _ => 0, fun _ => false, fun _ => 0, 0⟩

/-- OUT-C's fixture data at width `0`, threshold `c`. -/
def ncsOutP (c : ℤ) : ZK60.Out.OutCPublic ncsS.d := ⟨fun i => Fin.elim0 i, c, 0, 0, 0, 0, 0⟩

/-- The fixture's run data (no block), threshold `c`. -/
def ncsRp (c : ℤ) : ZK60.RunShape.ClassifyRunPublicP ncsS := ⟨ncsInP, [], ncsOutP c, ⟨0, by decide⟩⟩

/-- The fixture's matrix: zero. -/
def ncsX : (QB 0 → Dig) → ℕ → GF := fun _ _ => 0

/-- A sum over an empty index type is zero. -/
theorem ncs_sum0 {n : ℕ} (h : n = 0) (f : Fin n → GF) : ∑ i, f i = 0 := by
  subst h
  simp

/-- **IN-C accepts**: token `1` (= BOS) at the zero plane. -/
theorem ncs_in_ok (G : QB 0 → Dig) : jcsInRel (ncsRp 0) id (fun _ => 0) (fun _ _ => 1) ncsX G := by
  refine ⟨fun t => ⟨1, by decide, by simp, fun i => Fin.elim0 i, ?_⟩, fun t _ => ?_, fun t ht => ?_⟩
  · simp [ZK60.TokenRun.ctlPos, ZK60.TokenRun.ctl, ncsRp, ncsInP]
  · simp [ncsRp, ncsInP]
  · simp [ncsRp, ncsInP] at ht

/-- **IN-C refuses**: token `0` at position `0` is not BOS. -/
theorem ncs_in_bad (G : QB 0 → Dig) : ¬ jcsInRel (ncsRp 0) id (fun _ => 0) (fun _ _ => 0) ncsX G := by
  intro h
  have h0 := h.bos ⟨0, by decide⟩ rfl
  simp [ncsRp, ncsInP] at h0

/-- **OUT-C accepts**: verdict `0` at threshold `0` on the empty row. -/
theorem ncs_out_ok (G : QB 0 → Dig) : jcsOutRel (ncsRp 0) id (fun _ => 0) 0 ncsX G := by
  refine ⟨by decide, 0, fun _ => 0, ⟨⟨0, 0, 0, ?_, ?_, ?_, ?_⟩, fun i => Fin.elim0 i⟩, 0, ?_, ?_⟩
  · refine ⟨by simp, by simp, ?_⟩
    rw [ncs_sum0 (n := ncsS.d) rfl]
    simp [ncsRp, ncsOutP]
  · exact ⟨0, le_refl _, by norm_num, by simp⟩
  · exact ⟨0, le_refl _, by norm_num, by simp⟩
  · exact ⟨0, le_refl _, by norm_num, by simp⟩
  · exact ⟨fun j => Fin.elim0 j, (ncs_sum0 (n := (ncsRp 0).out.limbs) rfl _).symm, fun j => Fin.elim0 j⟩
  · rw [ncs_sum0 (n := ncsS.d) rfl]
    simp [ncsRp, ncsOutP]

/-- **OUT-C refuses**: verdict `0` at threshold `1` on the empty row (the verdict identity `0 = σ·δ + 1` fails). -/
theorem ncs_out_bad (G : QB 0 → Dig) : ¬ jcsOutRel (ncsRp 1) id (fun _ => 0) 0 ncsX G := by
  rintro ⟨-, D, y, -, δ, ⟨bl, hδ, -⟩, hΔ⟩
  rw [ncs_sum0 (n := ncsS.d) rfl] at hΔ
  rw [ncs_sum0 (n := (ncsRp 1).out.limbs) rfl] at hδ
  subst hδ
  simp [ncsRp, ncsOutP] at hΔ

/-- The component's non-vacuity (gate convention): at the fixture both fixed stage relations hold (IN-C on BOS at the
zero plane, OUT-C's verdict `0` at threshold `0`), and each refuses its failing fixture (a non-BOS first token; the
threshold `1`), so neither relation is trivially true or false. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 0 → Dig
  premises G := jcsInRel (ncsRp 0) id (fun _ => 0) (fun _ _ => 1) ncsX G
  honestAccepts G := jcsOutRel (ncsRp 0) id (fun _ => 0) 0 ncsX G
    ∧ ¬ jcsInRel (ncsRp 0) id (fun _ => 0) (fun _ _ => 0) ncsX G ∧ ¬ jcsOutRel (ncsRp 1) id (fun _ => 0) 0 ncsX G

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, ncs_in_ok _, ncs_out_ok _, ncs_in_bad _, ncs_out_bad _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages
