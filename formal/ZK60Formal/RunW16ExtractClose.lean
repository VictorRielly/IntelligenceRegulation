/-
D63 Item 6, Wave 2A: **W16R2 Shieldstral `export_u1` Merkle extraction, stage/block `A`/`H`/`M` extraction, wire
semantics on accepted runs, boundary closing `B_0..B_26` at `ogW16`, and combined extraction bad event `BadEvW16`**.

This file provides the W16R2 (`Q = 280`, `h = 15`, `mI = 70`, `EvXR ... 280 280 256 15 15 12 26`) twins of
`RunExtractWork`, `RunExtractStage`, `RunExtractBlk`, `RunExtractParts`, `RunWireSem.wr_hsem_acc`, and
`RunCloseB{Blk,Mid,End,Inc,Ends}`, together with the combined bad event `BadEvW16` joining W16R2's `EvXR` with the
verbatim input-endpoint event `exEvIn`:

1. **W16 Merkle extraction work** (`EvXR ... 280 280 256 15 15 12 26`):
   - `rxColsW`, `rxColsW_length`, `rxColsW_path`, `mem_rxColsW`, `rxWorkW`, `rxWorkW_bounded`, `rxWorkW_queries`,
     `rxVxW`, `rxVxW_bounded` (`628,320`), `rxVxW_le` (`628,320 ≤ 3,800,000`);
   - `rx_xokW`, `rx_xmokW`, `rx_q_VxW`, `rx_q_workW`, `rx_q_blkAW`, `rx_q_blkHW`, `rx_q_blkMW`.
2. **W16 Stage + Block `A`/`H`/`M` extraction and accepted-run `hsem`**:
   - `rx_inc_opAGW`, `rx_inc_opHGW`, `rx_inc_MW`, `rx_outc_opAGW`, `rx_outc_opHGW`, `rx_outc_MW`;
   - `rx_blk_opAW`, `rx_blk_opHW`, `rx_blk_MW`;
   - `rx_parts_AHGW`, `rx_parts_MGW`, `wr_hsem_accW`.
3. **W16 Boundary closing `B_0..B_26` at `ogW16`**:
   - `cb_blk_opXW`, `cb_hopX1_midW`, `cb_outc_opXW`, `cb_inc_opXW`, `cb_hopX1_oneW`, `cb_hopX1_lastW`.
4. **Combined W16 + Endpoint bad event**:
   - `BadEvW16`, `badEvW16_le`, `badEvW16_u126`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunW16Hal
import ZK60Formal.RunExtractWork
import ZK60Formal.RunExtractStage
import ZK60Formal.RunExtractBlk
import ZK60Formal.RunExtractParts
import ZK60Formal.RunCloseBBlk
import ZK60Formal.RunCloseBMid
import ZK60Formal.RunCloseBEnd
import ZK60Formal.RunCloseBInc
import ZK60Formal.RunCloseBEnds
import ZK60Formal.RunEpXTest
import ZK60Formal.RunChainAssemble

set_option autoImplicit false

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.Exec.StageV ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.Circuit (gP GF)

/-! ## 1. W16 Merkle extraction work at `Q = 280`, `h = 15` -/

section WorkW

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **An opening's columns as openings of the encoding (W16R2)**: the first `280` opened columns that fit `L` and
whose paths have at most `64` entries. -/
noncomputable def rxColsW (cs : List Block.Column) : List (ℕ × MerkleOpening Dig Dig (ColV L)) :=
  (cs.take 280).filterMap (fun c =>
    haveI := Classical.propDecidable (8 * c.col.length ≤ L ∧ c.path.length ≤ 64)
    if h : 8 * c.col.length ≤ L ∧ c.path.length ≤ 64 then some (c.j, ⟨⟨c.col, h.1⟩, c.salt, c.path⟩) else none)

theorem rxColsW_length (cs : List Block.Column) : (rxColsW L cs).length ≤ 280 :=
  (List.length_filterMap_le _ _).trans (List.length_take_le _ _)

theorem rxColsW_path (cs : List Block.Column) : ∀ jo ∈ rxColsW L cs, jo.2.path.length ≤ 64 := by
  intro jo hjo
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hjo
  by_cases h : 8 * c.col.length ≤ L ∧ c.path.length ≤ 64
  · rw [dite_eq_left h] at hc
    cases hc
    exact h.2
  · rw [dite_eq_right h] at hc
    cases hc

/-- **Column `k` of an opening is listed** when `k < 280`, it fits and its path has at most `64` entries. -/
theorem mem_rxColsW (cs : List Block.Column) (k : ℕ) (hk : k < 280) (hkl : k < cs.length)
    (hfit : 8 * (cs.getD k ⟨0, [], zeroDig, []⟩).col.length ≤ L)
    (hp : (cs.getD k ⟨0, [], zeroDig, []⟩).path.length ≤ 64) :
    ((cs.getD k ⟨0, [], zeroDig, []⟩).j,
      (⟨⟨(cs.getD k ⟨0, [], zeroDig, []⟩).col, hfit⟩, (cs.getD k ⟨0, [], zeroDig, []⟩).salt,
        (cs.getD k ⟨0, [], zeroDig, []⟩).path⟩ : MerkleOpening Dig Dig (ColV L))) ∈ rxColsW L cs := by
  unfold rxColsW
  refine List.mem_filterMap.mpr ⟨cs.getD k ⟨0, [], zeroDig, []⟩, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
    exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  · rw [dite_eq_left ⟨hfit, hp⟩]

/-- **The verifier's Merkle work on a list of openings' columns (W16R2, up to `280` columns per opening).** -/
noncomputable def rxWorkW : List (List Block.Column) → OC (QB L) Dig Unit
  | [] => .ret ()
  | cs :: rest => (rxCheck tag L h64 (rxColsW L cs)).bind (fun _ => rxWorkW rest)

theorem rxWorkW_bounded : ∀ (ls : List (List Block.Column)), (rxWorkW tag L h64 ls).Bounded (ls.length * (280 * 66))
  | [] => trivial
  | cs :: rest => by
    have h1 := (rxCheck_bounded tag L h64 (rxColsW L cs) (rxColsW_path L cs)).mono
      (Nat.mul_le_mul_right 66 (rxColsW_length L cs))
    have hb := h1.bind (fun _ => rxWorkW_bounded rest)
    refine hb.mono (le_of_eq ?_)
    simp only [List.length_cons]
    ring

theorem rxWorkW_queries (G : QB L → Dig) : ∀ (ls : List (List Block.Column)) (cs : List Block.Column), cs ∈ ls →
    ∀ jo ∈ rxColsW L cs, ∀ v ∈ (merkleEncV tag L h64).openQs G jo.1 jo.2, v ∈ OC.queries G (rxWorkW tag L h64 ls)
  | [], _, hcs => by simp at hcs
  | cs' :: rest, cs, hcs => by
    intro jo hjo v hv
    rw [rxWorkW, OC.queries_bind]
    rcases List.mem_cons.mp hcs with rfl | hcs
    · exact List.mem_append_left _ (rxCheck_queries tag L h64 G _ jo hjo v hv)
    · exact List.mem_append_right _ (rxWorkW_queries G rest cs hcs jo hjo v hv)

end WorkW

section OwnW

variable {Hdr : Type}

/-- **THE W16R2 RUN'S OTHER MERKLE WORK** (`EvXR`'s `Vx`): the verifier's checks of every opening `rxOpenings` lists,
checking up to `280` columns per opening. -/
noncomputable def rxVxW (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (incG outcG : Hdr → StageGeom)
    (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom) (Lb : ℕ) (o : ClsStmt Hdr × ClsReceipt) : OC (QB L) Dig Unit :=
  rxWorkW tag L h64 (rxOpenings incG outcG sgeom Lb o)

/-- **`rxVxW` is within `628,320` queries** (`34` openings of at most `280` columns, each at most `66` queries). -/
theorem rxVxW_bounded (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (incG outcG : Hdr → StageGeom)
    (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom) (Lb : ℕ) (o : ClsStmt Hdr × ClsReceipt) :
    (rxVxW tag L h64 incG outcG sgeom Lb o).Bounded 628320 := by
  have h := rxWorkW_bounded tag L h64 (rxOpenings incG outcG sgeom Lb o)
  rw [rxOpenings_length] at h
  exact h

theorem rxVxW_le : (628320 : ℕ) ≤ 3800000 := by norm_num

end OwnW

section ExtW

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}

/-- **AN OPENING'S EXTRACTION FROM `¬ EvXR` AT W16R2 (`280 280 256 15 15 12 26`).** -/
theorem rx_xokW (coreOf : α → ℕ → List Op × Block.Core) (Vx : α → OC (QB L) Dig Unit) (rx : α → List Dig)
    (A : OC (QB L) Dig α) (G : QB L → Dig)
    (hX : ¬ EvXR tag L h64 (chainEncB key domain hs L hL) 280 280 256 15 15 12 26 coreOf Vx rx A G)
    (g : RkGeo) (hdr : List (TItem × Dig)) (zo : Block.OpeningZk) (root : Dig)
    (hroot : root ∈ runRoots 26 coreOf rx (A.run G)) (habs : Block.absAt hdr g.ipos = some root.toList)
    (hfit : 8 * g.rows ≤ L)
    (hq : ∀ k, k < g.Q → k < zo.columns.length → (zo.columns.getD k ⟨0, [], zeroDig, []⟩).path.length = g.h →
      ∀ (hf : 8 * (zo.columns.getD k ⟨0, [], zeroDig, []⟩).col.length ≤ L),
      ∀ v ∈ (merkleEncV tag L h64).openQs G (zo.columns.getD k ⟨0, [], zeroDig, []⟩).j
        ⟨⟨(zo.columns.getD k ⟨0, [], zeroDig, []⟩).col, hf⟩, (zo.columns.getD k ⟨0, [], zeroDig, []⟩).salt,
          (zo.columns.getD k ⟨0, [], zeroDig, []⟩).path⟩,
      v ∈ OC.queries G (A.bind (runV tag L h64 280 280 256 15 15 12 26 coreOf Vx))) :
    RhXOk tag L h64 key domain hs hL g (A.runLog G).2 G hdr zo root := by
  intro k hkQ hkl hpath hver hlen
  rw [rx_toOZ_getD] at hpath hver hlen ⊢
  set c := zo.columns.getD k ⟨0, [], zeroDig, []⟩ with hcdef
  have hpath' : c.path.length = g.h := hpath
  have hver' : verifyPath (liftH G) tag root c.j (saltLeaf (liftH G) tag (colDigest (liftH G) tag c.col) c.salt) c.path
      = true := hver
  have hlen' : c.col.length = g.rows := hlen
  have hf : 8 * c.col.length ≤ L := by rw [hlen']; exact hfit
  have hop := opensV_of_exec tag L h64 G g.h root c.j c.col hf c.salt c.path hpath' hver'
  have hext : (merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL)) root (A.runLog G).2) g.h
      c.j root = some ⟨c.col, hf⟩ := by
    by_contra hne
    exact hX ⟨root, hroot, g.h, c.j, ⟨⟨c.col, hf⟩, c.salt, c.path⟩, hop, hq k hkQ hkl hpath' hf, hne⟩
  show (colX tag L h64 key domain hs hL g.h g.ipos (A.runLog G).2 hdr c.j).map Subtype.val = some c.col
  rw [colX_root tag L h64 key domain hs hL g.h g.ipos (A.runLog G).2 hdr root habs c.j, hext]
  rfl

/-- **`M`'S EXTRACTION FROM `¬ EvXR` AT W16R2 (`280 280 256 15 15 12 26`).** -/
theorem rx_xmokW (coreOf : α → ℕ → List Op × Block.Core) (Vx : α → OC (QB L) Dig Unit) (rx : α → List Dig)
    (A : OC (QB L) Dig α) (G : QB L → Dig)
    (hX : ¬ EvXR tag L h64 (chainEncB key domain hs L hL) 280 280 256 15 15 12 26 coreOf Vx rx A G)
    (S mpos : ℕ) (hdr : List (TItem × Dig)) (tM tA : Tr) (mo : Block.MaskOpening) (root : Dig)
    (fs : List MaskFunctional)
    (hok : MaskOk (liftH G) tag (rootFp 9) (rootFp 12) root S fs (toMO mo) tM tA)
    (hroot : root ∈ runRoots 26 coreOf rx (A.run G)) (habs : Block.absAt hdr mpos = some root.toList)
    (hfit : 8 * (2 * S + 4) ≤ L)
    (hq : ∀ k, k < mQ → k < mo.columns.length → (mo.columns.getD k ⟨0, [], zeroDig, []⟩).path.length = 12 →
      ∀ (hf : 8 * (mo.columns.getD k ⟨0, [], zeroDig, []⟩).col.length ≤ L),
      ∀ v ∈ (merkleEncV tag L h64).openQs G (mo.columns.getD k ⟨0, [], zeroDig, []⟩).j
        ⟨⟨(mo.columns.getD k ⟨0, [], zeroDig, []⟩).col, hf⟩, (mo.columns.getD k ⟨0, [], zeroDig, []⟩).salt,
          (mo.columns.getD k ⟨0, [], zeroDig, []⟩).path⟩,
      v ∈ OC.queries G (A.bind (runV tag L h64 280 280 256 15 15 12 26 coreOf Vx))) :
    RhXMOk tag L h64 key domain hs hL S mpos (A.runLog G).2 G hdr tM mo := by
  intro j hj
  have hT4 := rx_mPre_tr (liftH G) tM S mo
  obtain ⟨-, -, -, idx', hidx', hlen, hcols⟩ := hok
  have hc := challengeIndices_sqDs (liftH G) mQ mDom (runOps (liftH G) tM (stpsOps (mPre S mo))) (by decide)
    (by decide)
  rw [show (mQ + 3) / 4 = 64 from rfl] at hc
  have e2 : some (idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64),
      runOps (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) (List.replicate 64 Op.squeeze))
      = some (idx', tA) := by
    rw [← hc, hT4]
    exact hidx'
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨hidx, -⟩ := e2
  have hil : (idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64)).length = mQ := by
    rw [idxOf_length, sqDs_length]
    rfl
  have hml : (toMO mo).columns.length = mo.columns.length := List.length_map _
  have hjl : (j : ℕ) < mo.columns.length := by
    rw [← hml, hlen, ← hidx, hil]
    exact j.isLt
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hcols j (by rw [hml]; exact hjl)
  rw [rx_toMO_getD] at h1 h2 h3 h4
  set c := mo.columns.getD j ⟨0, [], zeroDig, []⟩ with hcdef
  have h1' : c.j = idx'.getD j 0 := h1
  have h2' : c.col.length = 2 * S + 4 := h2
  have h3' : c.path.length = 12 := h3
  have h4' : verifyPath (liftH G) tag root c.j (saltLeaf (liftH G) tag (colDigest (liftH G) tag c.col) c.salt) c.path
      = true := h4
  have hf : 8 * c.col.length ≤ L := by rw [h2']; exact hfit
  have hop := opensV_of_exec tag L h64 G 12 root c.j c.col hf c.salt c.path h3' h4'
  have hext : (merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL)) root (A.runLog G).2) 12
      c.j root = some ⟨c.col, hf⟩ := by
    by_contra hne
    exact hX ⟨root, hroot, 12, c.j, ⟨⟨c.col, hf⟩, c.salt, c.path⟩, hop, hq j j.isLt hjl h3' hf, hne⟩
  have hjeq : c.j = (idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64)).getD j 0 := by
    rw [h1', ← hidx]
  show ((colX tag L h64 key domain hs hL 12 mpos (A.runLog G).2 hdr
    ((idxOf mDom mQ (sqDs (liftH G) (runOps (liftH G) tM (stpsOps (mPre S mo))) 64)).getD j 0)).map
      Subtype.val).getD [] = c.col
  rw [← hjeq, colX_root tag L h64 key domain hs hL 12 mpos (A.runLog G).2 hdr root habs c.j, hext]
  rfl

/-- Queries of the other Merkle work are the W16R2 run verifier's. -/
theorem rx_q_VxW (coreOf : α → ℕ → List Op × Block.Core) (Vx : α → OC (QB L) Dig Unit) (A : OC (QB L) Dig α)
    (G : QB L → Dig) (v : QB L) (hv : v ∈ OC.queries G (Vx (A.run G))) :
    v ∈ OC.queries G (A.bind (runV tag L h64 280 280 256 15 15 12 26 coreOf Vx)) := by
  rw [OC.queries_bind, List.mem_append]
  refine Or.inr ?_
  show v ∈ OC.queries G ((blocksV tag L h64 280 280 256 15 15 12 coreOf (A.run G) 26).bind (fun _ => Vx (A.run G)))
  rw [OC.queries_bind, List.mem_append]
  exact Or.inr hv

/-- **Every sampled column (`k < 280`) of an opening `rxOpenings` lists is checked by `rxVxW`** (path depth `≤ 64`). -/
theorem rx_q_workW {Hdr : Type} (incG outcG : Hdr → StageGeom) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom) (Lb : ℕ)
    (coreOf : ClsStmt Hdr × ClsReceipt → ℕ → List Op × Block.Core)
    (A : OC (QB L) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB L → Dig) (zo : List Block.Column)
    (hzo : zo ∈ rxOpenings incG outcG sgeom Lb (A.run G)) (d : ℕ) (hd : d ≤ 64) :
    ∀ k, k < 280 → k < zo.length → (zo.getD k ⟨0, [], zeroDig, []⟩).path.length = d →
      ∀ (hf : 8 * (zo.getD k ⟨0, [], zeroDig, []⟩).col.length ≤ L),
      ∀ v ∈ (merkleEncV tag L h64).openQs G (zo.getD k ⟨0, [], zeroDig, []⟩).j
        ⟨⟨(zo.getD k ⟨0, [], zeroDig, []⟩).col, hf⟩, (zo.getD k ⟨0, [], zeroDig, []⟩).salt,
          (zo.getD k ⟨0, [], zeroDig, []⟩).path⟩,
      v ∈ OC.queries G (A.bind (runV tag L h64 280 280 256 15 15 12 26 coreOf
        (rxVxW tag L h64 incG outcG sgeom Lb))) := by
  intro k hk hkl hp hf v hv
  apply rx_q_VxW tag L h64 coreOf _ A G v
  exact rxWorkW_queries tag L h64 G _ zo hzo _ (mem_rxColsW L zo k hk hkl hf (by rw [hp]; exact hd)) v hv

/-- **Block `k`'s `A` columns are checked by block `k`'s W16R2 Merkle work** (`blockV`, `280` columns at depth `15`). -/
theorem rx_q_blkAW (coreOf : α → ℕ → List Op × Block.Core) (Vx : α → OC (QB L) Dig Unit) (A : OC (QB L) Dig α)
    (G : QB L → Dig) (kb : ℕ) (hkb : kb < 26) (zo : Block.OpeningZk) (hzo : (coreOf (A.run G) kb).2.aOpen = zo) :
    ∀ k, k < 280 → k < zo.columns.length → (zo.columns.getD k ⟨0, [], zeroDig, []⟩).path.length = 15 →
      ∀ (hf : 8 * (zo.columns.getD k ⟨0, [], zeroDig, []⟩).col.length ≤ L),
      ∀ v ∈ (merkleEncV tag L h64).openQs G (zo.columns.getD k ⟨0, [], zeroDig, []⟩).j
        ⟨⟨(zo.columns.getD k ⟨0, [], zeroDig, []⟩).col, hf⟩, (zo.columns.getD k ⟨0, [], zeroDig, []⟩).salt,
          (zo.columns.getD k ⟨0, [], zeroDig, []⟩).path⟩,
      v ∈ OC.queries G (A.bind (runV tag L h64 280 280 256 15 15 12 26 coreOf Vx)) := by
  intro k hk hkl hp hf v hv
  apply runV_queries tag L h64 280 280 256 15 15 12 26 coreOf Vx A G kb hkb v
  have h1 := (merkleEncV tag L h64).checkAll_queries G 15 _ _ (mem_colsV L 280 zo.columns k hk hkl hf) hp v hv
  rw [← hzo] at h1
  simp only [blockV, OC.queries_bind, List.mem_append]
  exact Or.inl h1

/-- **Block `k`'s `H` columns are checked by block `k`'s W16R2 Merkle work** (`280` columns at depth `15`). -/
theorem rx_q_blkHW (coreOf : α → ℕ → List Op × Block.Core) (Vx : α → OC (QB L) Dig Unit) (A : OC (QB L) Dig α)
    (G : QB L → Dig) (kb : ℕ) (hkb : kb < 26) (zo : Block.OpeningZk) (hzo : (coreOf (A.run G) kb).2.hOpen = zo) :
    ∀ k, k < 280 → k < zo.columns.length → (zo.columns.getD k ⟨0, [], zeroDig, []⟩).path.length = 15 →
      ∀ (hf : 8 * (zo.columns.getD k ⟨0, [], zeroDig, []⟩).col.length ≤ L),
      ∀ v ∈ (merkleEncV tag L h64).openQs G (zo.columns.getD k ⟨0, [], zeroDig, []⟩).j
        ⟨⟨(zo.columns.getD k ⟨0, [], zeroDig, []⟩).col, hf⟩, (zo.columns.getD k ⟨0, [], zeroDig, []⟩).salt,
          (zo.columns.getD k ⟨0, [], zeroDig, []⟩).path⟩,
      v ∈ OC.queries G (A.bind (runV tag L h64 280 280 256 15 15 12 26 coreOf Vx)) := by
  intro k hk hkl hp hf v hv
  apply runV_queries tag L h64 280 280 256 15 15 12 26 coreOf Vx A G kb hkb v
  have h1 := (merkleEncV tag L h64).checkAll_queries G 15 _ _ (mem_colsV L 280 zo.columns k hk hkl hf) hp v hv
  rw [← hzo] at h1
  simp only [blockV, OC.queries_bind, List.mem_append]
  exact Or.inr (Or.inl h1)

/-- **Block `k`'s `M` columns are checked by block `k`'s W16R2 Merkle work** (`256` columns at depth `12`). -/
theorem rx_q_blkMW (coreOf : α → ℕ → List Op × Block.Core) (Vx : α → OC (QB L) Dig Unit) (A : OC (QB L) Dig α)
    (G : QB L → Dig) (kb : ℕ) (hkb : kb < 26) (mo : Block.MaskOpening)
    (hmo : (coreOf (A.run G) kb).2.maskOpen = mo) :
    ∀ k, k < mQ → k < mo.columns.length → (mo.columns.getD k ⟨0, [], zeroDig, []⟩).path.length = 12 →
      ∀ (hf : 8 * (mo.columns.getD k ⟨0, [], zeroDig, []⟩).col.length ≤ L),
      ∀ v ∈ (merkleEncV tag L h64).openQs G (mo.columns.getD k ⟨0, [], zeroDig, []⟩).j
        ⟨⟨(mo.columns.getD k ⟨0, [], zeroDig, []⟩).col, hf⟩, (mo.columns.getD k ⟨0, [], zeroDig, []⟩).salt,
          (mo.columns.getD k ⟨0, [], zeroDig, []⟩).path⟩,
      v ∈ OC.queries G (A.bind (runV tag L h64 280 280 256 15 15 12 26 coreOf Vx)) := by
  intro k hk hkl hp hf v hv
  apply runV_queries tag L h64 280 280 256 15 15 12 26 coreOf Vx A G kb hkb v
  have h1 := (merkleEncV tag L h64).checkAll_queries G 12 _ _ (mem_colsV L 256 mo.columns k hk hkl hf) hp v hv
  rw [← hmo] at h1
  simp only [blockV, OC.queries_bind, List.mem_append]
  exact Or.inr (Or.inr h1)

end ExtW

/-! ## 2. W16 Stage + Block `A`/`H`/`M` extraction, `rx_parts_*W`, and `wr_hsem_accW` -/

section StagesW

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag)
  {Hdr : Type} {V : RunV Hdr} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **STAGE IN-C'S `A` MEETS `RhOpW` OUTRIGHT** under W16R2's `EvXR` (`g.Ok`, `g.Q ≤ 280`, e.g. `ogStage`). -/
theorem rx_inc_opAGW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (p : RtPart)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (cx0 : IncCtx) (I : RtInc Lq inc incG p)
    (hσ : R.σs[0]? = some (rtIncSeg inc incG cx0 p))
    (W : List (TItem × Dig) → IncV) (hW : W ((R.tr G (s, segs)).take (R.pf.off 0 + p.pre)) = inc s.hdr)
    (g : OGeo) (hg : g.Ok) (hgQ : g.Q ≤ 280) (hA : RkPcsAt U tag g I.pA) (outcG : Hdr → StageGeom)
    (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom) (Lb : ℕ)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * I.pA.rows ≤ Lq) :
    Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt g I.pA.rows (R.pf.off 0 + 5)) I.nA
      (fun hdr => (rkAccInc W (R.pf.off 0 + 5) (R.pf.off 0 + p.pre) hdr).claims.a)
      (R.pf.off 0 + (R.pf.part 0).oA) (R.pf.off 0 + (R.pf.part 0).oBA)
      (R.pf.off 0 + (R.pf.part 0).oA + (I.nA + I.pA.rows)) (A.runLog G).2 G (R.tr G (s, segs))) := by
  obtain ⟨seg, hof, habs, himp⟩ :=
    rs_inc_opAG U tag h64 hs hL R hv G s segs hE 0 p inc incG cx0 I hσ W hW g hg hA (A.runLog G).2
  have hseg : rxInSeg incG (A.run G) = some seg := by rw [hrun]; exact hof
  apply himp
  exact rx_xokW tag Lq h64 key domain hs hL _ _ _ A G hX (rkAt g I.pA.rows (R.pf.off 0 + 5)) _ seg.core.aOpen
    seg.core.aRoot (rx_inRoot_mem incG outcG sgeom Lb _ _ seg hseg).1 habs hfit
    (fun k hk => rx_q_workW tag Lq h64 incG outcG sgeom Lb (rxCoreOf sgeom) A G seg.core.aOpen.columns
      (rx_inCols_mem incG outcG sgeom Lb _ seg hseg).1 g.h (by have := hg.hh; omega) k (lt_of_lt_of_le hk hgQ))

/-- **STAGE IN-C'S `H` MEETS `RhOpW` OUTRIGHT** under W16R2's `EvXR` (`g.Ok`, `g.Q ≤ 280`, e.g. `ogStage`). -/
theorem rx_inc_opHGW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (p : RtPart)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (cx0 : IncCtx) (I : RtInc Lq inc incG p)
    (hσ : R.σs[0]? = some (rtIncSeg inc incG cx0 p))
    (W : List (TItem × Dig) → IncV) (hW : W ((R.tr G (s, segs)).take (R.pf.off 0 + p.pre)) = inc s.hdr)
    (g : OGeo) (hg : g.Ok) (hgQ : g.Q ≤ 280) (hH : RkPcsAt U tag g I.pH) (lsc : Block.ZClaim)
    (hlsc : (inc s.hdr).lay.logupSumClaim = lsc)
    (hPos : ℕ) (hP : hPos = R.pf.off 0 + (5 + (4 + incHeadDraws (inc s.hdr).pub)))
    (outcG : Hdr → StageGeom) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom) (Lb : ℕ)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * I.pH.rows ≤ Lq) :
    Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt g I.pH.rows hPos) I.nH
      (fun hdr => (rkAccInc W (R.pf.off 0 + 5) (R.pf.off 0 + p.pre) hdr).claims.h ++ [lsc])
      (R.pf.off 0 + (R.pf.part 0).oH) (R.pf.off 0 + (R.pf.part 0).oBH)
      (R.pf.off 0 + (R.pf.part 0).oH + (I.nH + I.pH.rows)) (A.runLog G).2 G (R.tr G (s, segs))) := by
  obtain ⟨seg, hof, habs, himp⟩ :=
    rs_inc_opHG U tag h64 hs hL R hv G s segs hE 0 p inc incG cx0 I hσ W hW g hg hH lsc hlsc hPos hP (A.runLog G).2
  have hseg : rxInSeg incG (A.run G) = some seg := by rw [hrun]; exact hof
  apply himp
  exact rx_xokW tag Lq h64 key domain hs hL _ _ _ A G hX (rkAt g I.pH.rows hPos) _ seg.core.hOpen
    seg.core.hRoot (rx_inRoot_mem incG outcG sgeom Lb _ _ seg hseg).2.1 habs hfit
    (fun k hk => rx_q_workW tag Lq h64 incG outcG sgeom Lb (rxCoreOf sgeom) A G seg.core.hOpen.columns
      (rx_inCols_mem incG outcG sgeom Lb _ seg hseg).2.1 g.h (by have := hg.hh; omega) k (lt_of_lt_of_le hk hgQ))

omit [Field K] [Algebra GF K] in
/-- **STAGE IN-C'S `M` MEETS `RhMW` OUTRIGHT** under W16R2's `EvXR`. -/
theorem rx_inc_MW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (p : RtPart)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (cx0 : IncCtx) (I : RtInc Lq inc incG p)
    (hσ : R.σs[0]? = some (rtIncSeg inc incG cx0 p))
    (W : List (TItem × Dig) → IncV) (hW : W ((R.tr G (s, segs)).take (R.pf.off 0 + p.pre)) = inc s.hdr)
    (htag : I.tag = tag) (kM : ℕ) (hkM : (inc s.hdr).lay.nFunctionals = kM)
    (outcG : Hdr → StageGeom) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom) (Lb : ℕ)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * (2 * p.S + 4) ≤ Lq) :
    Nonempty (RhMW tag Lq h64 key domain hs hL (rtW R.pf.sqs) p.S kM (R.pf.off 0 + (5 + 3))
      (fun hdr => (rkAccInc W (R.pf.off 0 + 5) (R.pf.off 0 + p.pre) hdr).fs
        ++ (rkAccInc W (R.pf.off 0 + 5) (R.pf.off 0 + p.pre) hdr).hostFs)
      (R.pf.off 0 + (R.pf.part 0).pre) (A.runLog G).2 G (R.tr G (s, segs))) := by
  obtain ⟨seg, tM, tA, fs, hof, habs, hok, himp⟩ :=
    rs_inc_M tag h64 hs hL R hv G s segs hE 0 p inc incG cx0 I hσ W hW htag kM hkM (A.runLog G).2
  have hseg : rxInSeg incG (A.run G) = some seg := by rw [hrun]; exact hof
  apply himp
  exact rx_xmokW tag Lq h64 key domain hs hL _ _ _ A G hX p.S _ _ tM tA seg.core.maskOpen seg.core.maskRoot
    (fs.map toMF) hok (rx_inRoot_mem incG outcG sgeom Lb _ _ seg hseg).2.2 habs hfit
    (fun k hk => rx_q_workW tag Lq h64 incG outcG sgeom Lb (rxCoreOf sgeom) A G seg.core.maskOpen.columns
      (rx_inCols_mem incG outcG sgeom Lb _ seg hseg).2.2.1 12 (by norm_num) k (by have : k < 256 := hk; omega))

/-- **STAGE OUT-C'S `A` MEETS `RhOpW` OUTRIGHT** under W16R2's `EvXR` (`g.Ok`, `g.Q ≤ 280`, e.g. `ogStage`). -/
theorem rx_outc_opAGW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (Lb : ℕ) (p : RtPart)
    (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom) (O : RtOutc Lq outc outcG p)
    (hσ : R.σs[Lb + 1]? = some (rtOutcSeg outc outcG p))
    (W : List (TItem × Dig) → OutcV)
    (hW : W ((R.tr G (s, segs)).take (R.pf.off (Lb + 1) + p.pre)) = outc s.hdr s.verdict)
    (g : OGeo) (hg : g.Ok) (hgQ : g.Q ≤ 280) (hA : RkPcsAt U tag g O.pA) (incG : Hdr → StageGeom)
    (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * O.pA.rows ≤ Lq) :
    Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt g O.pA.rows (R.pf.off (Lb + 1) + 2)) O.nA
      (fun hdr => (rkAccOutc W (R.pf.off (Lb + 1) + 2) (R.pf.off (Lb + 1) + p.pre) hdr).claims.a)
      (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oA) (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oBA)
      (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oA + (O.nA + O.pA.rows)) (A.runLog G).2 G (R.tr G (s, segs))) := by
  obtain ⟨seg, hof, habs, himp⟩ :=
    rs_outc_opAG U tag h64 hs hL R hv G s segs hE (Lb + 1) p outc outcG O hσ W hW g hg hA (A.runLog G).2
  have hseg : rxOutSeg outcG Lb (A.run G) = some seg := by rw [hrun]; exact hof
  apply himp
  exact rx_xokW tag Lq h64 key domain hs hL _ _ _ A G hX (rkAt g O.pA.rows (R.pf.off (Lb + 1) + 2)) _ seg.core.aOpen
    seg.core.aRoot (rx_outRoot_mem incG outcG sgeom Lb _ _ seg hseg).1 habs hfit
    (fun k hk => rx_q_workW tag Lq h64 incG outcG sgeom Lb (rxCoreOf sgeom) A G seg.core.aOpen.columns
      (rx_outCols_mem incG outcG sgeom Lb _ seg hseg).1 g.h (by have := hg.hh; omega) k (lt_of_lt_of_le hk hgQ))

/-- **STAGE OUT-C'S `H` MEETS `RhOpW` OUTRIGHT** under W16R2's `EvXR` (`g.Ok`, `g.Q ≤ 280`, e.g. `ogStage`). -/
theorem rx_outc_opHGW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (Lb : ℕ) (p : RtPart)
    (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom) (O : RtOutc Lq outc outcG p)
    (hσ : R.σs[Lb + 1]? = some (rtOutcSeg outc outcG p))
    (W : List (TItem × Dig) → OutcV)
    (hW : W ((R.tr G (s, segs)).take (R.pf.off (Lb + 1) + p.pre)) = outc s.hdr s.verdict)
    (g : OGeo) (hg : g.Ok) (hgQ : g.Q ≤ 280) (hH : RkPcsAt U tag g O.pH) (lsc : Block.ZClaim)
    (hlsc : (outc s.hdr s.verdict).lay.logupSumClaim = lsc)
    (incG : Hdr → StageGeom) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * O.pH.rows ≤ Lq) :
    Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs)
      (rkAt g O.pH.rows (R.pf.off (Lb + 1) + (2 + (4 + 2)))) O.nH
      (fun hdr => (rkAccOutc W (R.pf.off (Lb + 1) + 2) (R.pf.off (Lb + 1) + p.pre) hdr).claims.h ++ [lsc])
      (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oH) (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oBH)
      (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oH + (O.nH + O.pH.rows)) (A.runLog G).2 G (R.tr G (s, segs))) := by
  obtain ⟨seg, hof, habs, himp⟩ :=
    rs_outc_opHG U tag h64 hs hL R hv G s segs hE (Lb + 1) p outc outcG O hσ W hW g hg hH lsc hlsc (A.runLog G).2
  have hseg : rxOutSeg outcG Lb (A.run G) = some seg := by rw [hrun]; exact hof
  apply himp
  exact rx_xokW tag Lq h64 key domain hs hL _ _ _ A G hX (rkAt g O.pH.rows (R.pf.off (Lb + 1) + (2 + (4 + 2)))) _
    seg.core.hOpen seg.core.hRoot (rx_outRoot_mem incG outcG sgeom Lb _ _ seg hseg).2.1 habs hfit
    (fun k hk => rx_q_workW tag Lq h64 incG outcG sgeom Lb (rxCoreOf sgeom) A G seg.core.hOpen.columns
      (rx_outCols_mem incG outcG sgeom Lb _ seg hseg).2.1 g.h (by have := hg.hh; omega) k (lt_of_lt_of_le hk hgQ))

omit [Field K] [Algebra GF K] in
/-- **STAGE OUT-C'S `M` MEETS `RhMW` OUTRIGHT** under W16R2's `EvXR`. -/
theorem rx_outc_MW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (Lb : ℕ) (p : RtPart)
    (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom) (O : RtOutc Lq outc outcG p)
    (hσ : R.σs[Lb + 1]? = some (rtOutcSeg outc outcG p))
    (W : List (TItem × Dig) → OutcV)
    (hW : W ((R.tr G (s, segs)).take (R.pf.off (Lb + 1) + p.pre)) = outc s.hdr s.verdict)
    (htag : O.tag = tag) (kM : ℕ) (hkM : (outc s.hdr s.verdict).lay.nFunctionals = kM)
    (incG : Hdr → StageGeom) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * (2 * p.S + 4) ≤ Lq) :
    Nonempty (RhMW tag Lq h64 key domain hs hL (rtW R.pf.sqs) p.S kM (R.pf.off (Lb + 1) + (2 + 3))
      (fun hdr => (rkAccOutc W (R.pf.off (Lb + 1) + 2) (R.pf.off (Lb + 1) + p.pre) hdr).fs
        ++ (rkAccOutc W (R.pf.off (Lb + 1) + 2) (R.pf.off (Lb + 1) + p.pre) hdr).hostFs)
      (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).pre) (A.runLog G).2 G (R.tr G (s, segs))) := by
  obtain ⟨seg, tM, tA, fs, hof, habs, hok, himp⟩ :=
    rs_outc_M tag h64 hs hL R hv G s segs hE (Lb + 1) p outc outcG O hσ W hW htag kM hkM (A.runLog G).2
  have hseg : rxOutSeg outcG Lb (A.run G) = some seg := by rw [hrun]; exact hof
  apply himp
  exact rx_xmokW tag Lq h64 key domain hs hL _ _ _ A G hX p.S _ _ tM tA seg.core.maskOpen seg.core.maskRoot
    (fs.map toMF) hok (rx_outRoot_mem incG outcG sgeom Lb _ _ seg hseg).2.2 habs hfit
    (fun k hk => rx_q_workW tag Lq h64 incG outcG sgeom Lb (rxCoreOf sgeom) A G seg.core.maskOpen.columns
      (rx_outCols_mem incG outcG sgeom Lb _ seg hseg).2.2.1 12 (by norm_num) k (by have : k < 256 := hk; omega))

end StagesW

section BlkW

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag)
  {Hdr : Type} {V : RunV Hdr} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **BLOCK `k`'S `A` MEETS `RhOpW` OUTRIGHT AT `ogW16`** (`Q = 280`, `h = 15`, `mI = 70`), outside W16R2's `EvXR`. -/
theorem rx_blk_opAW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (k : ℕ) (hk : k < 26)
    (bp : RtBlk Lq (Pk k)) (wX gX mX : ℕ)
    (hσi : R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
      (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX)))
    (hgeo : ∀ s, (sgeom s k).g = (Pk k).geom) (hA : RkPcsAt U tag ogW16 bp.pA)
    (incG outcG : Hdr → StageGeom) (Lb : ℕ) (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt))
    (hrun : A.run G = (s, segs))
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * bp.pA.rows ≤ Lq) :
    Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt ogW16 bp.pA.rows (R.pf.off (k + 1) + 5)) bp.nA
      (fun hdr => (rkAccBlk (Pk k) (R.pf.off (k + 1) + 5)
        (R.pf.off (k + 1) + (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX
          mX).pre) hdr).claims.a)
      (R.pf.off (k + 1) + (R.pf.part (k + 1)).oA) (R.pf.off (k + 1) + (R.pf.part (k + 1)).oBA)
      (R.pf.off (k + 1) + (R.pf.part (k + 1)).oA + (bp.nA + bp.pA.rows)) (A.runLog G).2 G (R.tr G (s, segs))) := by
  obtain ⟨sg, hrdi, habs, himp⟩ := rh_blk_opAG_seg U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen R hv G s segs hE (k + 1) k bp wX gX mX hσi hgeo ogW16 ogW16_okW.hQ0 ogW16_okW.hm hA
    (R.pf.off (k + 1) + 5) (A.runLog G).2
  obtain ⟨cA, -, -, cAo, -, -⟩ := rx_blk_coreOf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R G s segs hE
    k _ hσi sg hrdi
  have hmem : sg.core.aRoot ∈ runRoots 26 (rxCoreOf sgeom) (rxRoots incG outcG sgeom Lb) (A.run G) := by
    have h0 := (rx_blkRoot_mem sgeom (rxRoots incG outcG sgeom Lb) (A.run G) k hk).1
    rw [hrun] at h0 ⊢
    rw [cA] at h0
    exact h0
  have hzo : (rxCoreOf sgeom (A.run G) k).2.aOpen = sg.core.aOpen := by rw [hrun]; exact cAo
  exact himp (rx_xokW tag Lq h64 key domain hs hL _ _ _ A G hX (rkAt ogW16 bp.pA.rows (R.pf.off (k + 1) + 5)) _
    sg.core.aOpen sg.core.aRoot hmem habs hfit
    (rx_q_blkAW tag Lq h64 (rxCoreOf sgeom) (rxVxW tag Lq h64 incG outcG sgeom Lb) A G k hk sg.core.aOpen hzo))

/-- **BLOCK `k`'S `H` MEETS `RhOpW` OUTRIGHT AT `ogW16`** (`Q = 280`, `h = 15`, `mI = 70`), outside W16R2's `EvXR`. -/
theorem rx_blk_opHW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (k : ℕ) (hk : k < 26)
    (bp : RtBlk Lq (Pk k)) (wX gX mX : ℕ)
    (hσi : R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
      (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX)))
    (hgeo : ∀ s, (sgeom s k).g = (Pk k).geom) (hH : RkPcsAt U tag ogW16 bp.pH)
    (incG outcG : Hdr → StageGeom) (Lb : ℕ) (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt))
    (hrun : A.run G = (s, segs))
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * bp.pH.rows ≤ Lq) :
    Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt ogW16 bp.pH.rows (R.pf.off (k + 1) + (5 + 7)))
      bp.nH
      (fun hdr => (rkAccBlk (Pk k) (R.pf.off (k + 1) + 5)
        (R.pf.off (k + 1) + (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX
          mX).pre) hdr).claims.h ++ [(Pk k).logupSumClaim])
      (R.pf.off (k + 1) + (R.pf.part (k + 1)).oH) (R.pf.off (k + 1) + (R.pf.part (k + 1)).oBH)
      (R.pf.off (k + 1) + (R.pf.part (k + 1)).oH + (bp.nH + bp.pH.rows)) (A.runLog G).2 G (R.tr G (s, segs))) := by
  obtain ⟨sg, hrdi, habs, himp⟩ := rh_blk_opHG_seg U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen R hv G s segs hE (k + 1) k bp wX gX mX hσi hgeo ogW16 ogW16_okW.hQ0 ogW16_okW.hm hH
    (R.pf.off (k + 1) + (5 + 7)) (A.runLog G).2
  obtain ⟨-, cH, -, -, cHo, -⟩ := rx_blk_coreOf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R G s segs hE
    k _ hσi sg hrdi
  have hmem : sg.core.hRoot ∈ runRoots 26 (rxCoreOf sgeom) (rxRoots incG outcG sgeom Lb) (A.run G) := by
    have h0 := (rx_blkRoot_mem sgeom (rxRoots incG outcG sgeom Lb) (A.run G) k hk).2.1
    rw [hrun] at h0 ⊢
    rw [cH] at h0
    exact h0
  have hzo : (rxCoreOf sgeom (A.run G) k).2.hOpen = sg.core.hOpen := by rw [hrun]; exact cHo
  exact himp (rx_xokW tag Lq h64 key domain hs hL _ _ _ A G hX (rkAt ogW16 bp.pH.rows (R.pf.off (k + 1) + (5 + 7))) _
    sg.core.hOpen sg.core.hRoot hmem habs hfit
    (rx_q_blkHW tag Lq h64 (rxCoreOf sgeom) (rxVxW tag Lq h64 incG outcG sgeom Lb) A G k hk sg.core.hOpen hzo))

omit [Field K] [Algebra GF K] in
/-- **BLOCK `k`'S `M` MEETS `RhMW` OUTRIGHT** outside W16R2's `EvXR` (`280 280 256 15 15 12 26`). -/
theorem rx_blk_MW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (k : ℕ) (hk : k < 26)
    (bp : RtBlk Lq (Pk k)) (wX gX mX : ℕ)
    (hσi : R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
      (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX)))
    (hgeo : ∀ s, (sgeom s k).g = (Pk k).geom) (htag : bp.tag = tag)
    (incG outcG : Hdr → StageGeom) (Lb : ℕ) (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt))
    (hrun : A.run G = (s, segs))
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * (2 * bp.S + 4) ≤ Lq) :
    Nonempty (RhMW tag Lq h64 key domain hs hL (rtW R.pf.sqs) bp.S (Pk k).nFunctionals (R.pf.off (k + 1) + (5 + 3))
      (fun hdr => (rkAccBlk (Pk k) (R.pf.off (k + 1) + 5)
        (R.pf.off (k + 1) + (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX
          mX).pre) hdr).fs
        ++ (rkAccBlk (Pk k) (R.pf.off (k + 1) + 5)
        (R.pf.off (k + 1) + (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX
          mX).pre) hdr).hostFs)
      (R.pf.off (k + 1) + (R.pf.part (k + 1)).pre) (A.runLog G).2 G (R.tr G (s, segs))) := by
  obtain ⟨sg, tM, tA, fs, hrdi, habs, hok, himp⟩ := rh_blk_M_seg tag h64 hs hL Pk sgeom check paths digest bRows bLogN
    bndCheck bndOpen R hv G s segs hE (k + 1) k bp wX gX mX hσi hgeo htag (R.pf.off (k + 1) + (5 + 3)) (A.runLog G).2
  obtain ⟨-, -, cM, -, -, cMo⟩ := rx_blk_coreOf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R G s segs hE
    k _ hσi sg hrdi
  have hmem : sg.core.maskRoot ∈ runRoots 26 (rxCoreOf sgeom) (rxRoots incG outcG sgeom Lb) (A.run G) := by
    have h0 := (rx_blkRoot_mem sgeom (rxRoots incG outcG sgeom Lb) (A.run G) k hk).2.2
    rw [hrun] at h0 ⊢
    rw [cM] at h0
    exact h0
  have hmo : (rxCoreOf sgeom (A.run G) k).2.maskOpen = sg.core.maskOpen := by rw [hrun]; exact cMo
  exact himp (rx_xmokW tag Lq h64 key domain hs hL _ _ _ A G hX bp.S _ _ tM tA sg.core.maskOpen sg.core.maskRoot
    (fs.map toMF) hok hmem habs hfit
    (rx_q_blkMW tag Lq h64 (rxCoreOf sgeom) (rxVxW tag Lq h64 incG outcG sgeom Lb) A G k hk sg.core.maskOpen hmo))

end BlkW

section PartsW

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag)
  {Hdr : Type} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
  (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **EVERY PART'S `A` AND `H` MEET `RhOpW` AT W16R2**: stages at `gS` (`gS.Ok`, `gS.Q ≤ 280`, e.g. `ogStage`),
blocks at `ogW16` (`rxDblkG ogW16`), outside W16R2's `EvXR`. -/
theorem rx_parts_AHGW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (gS : OGeo) (hgS : gS.Ok) (hgSQ : gS.Q ≤ 280)
    (hIA : RkPcsAt U tag gS I.pA) (hIH : RkPcsAt U tag gS I.pH) (hOA : RkPcsAt U tag gS O.pA)
    (hOH : RkPcsAt U tag gS O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (base : ℕ → RkPart K Lq) (ps : ℕ → RkPart K Lq)
    (hps : ps = rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (hacc : acc = rxAcc Win Wout Pk R.pf Lb)
    (lsc : ℕ → Block.ZClaim) (hlsc : lsc = rxLsc lscIn lscOut Pk Lb)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (i : ℕ) (hi : i < R.pf.parts.length) :
    Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (ps i).gA (ps i).nA
        (fun hdr => (acc i hdr).claims.a) (R.pf.off i + (R.pf.part i).oA) (R.pf.off i + (R.pf.part i).oBA)
        (R.pf.off i + (R.pf.part i).oA + ((ps i).nA + (ps i).gA.rows)) (A.runLog G).2 G (R.tr G (A.run G)))
      ∧ Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (ps i).gH (ps i).nH
        (fun hdr => (acc i hdr).claims.h ++ [lsc i]) (R.pf.off i + (R.pf.part i).oH)
        (R.pf.off i + (R.pf.part i).oBH)
        (R.pf.off i + (R.pf.part i).oH + ((ps i).nH + (ps i).gH.rows)) (A.runLog G).2 G (R.tr G (A.run G))) := by
  subst hps hacc hlsc
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  rcases hrun : A.run G with ⟨s, segs⟩
  rw [hrun] at hE hWin hWout
  rcases i with _ | k
  · have hσ0 : R.σs[0]? = some (rtIncSeg inc incG cx0 pin) := by rw [hσ]; rfl
    have hpart : R.pf.part 0 = pin := rx_part_of R 0 _ hσ0
    have hA := rx_inc_opAGW U tag h64 hs hL R hv G s segs hE pin inc incG cx0 I hσ0 Win hWin gS hgS hgSQ hIA outcG
      sgeom Lb A hrun hX hfIA
    have hH := rx_inc_opHGW U tag h64 hs hL R hv G s segs hE pin inc incG cx0 I hσ0 Win hWin gS hgS hgSQ hIH lscIn
      (hlscIn s.hdr) (R.pf.off 0 + (5 + (4 + mIn))) (by rw [hmIn]) outcG sgeom Lb A hrun hX hfIH
    rw [hpart] at hA hH
    show Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt gS I.pA.rows (R.pf.off 0 + 5)) I.nA
        (fun hdr => (rkAccInc Win (R.pf.off 0 + 5) (R.pf.off 0 + (R.pf.part 0).pre) hdr).claims.a)
        (R.pf.off 0 + (R.pf.part 0).oA) (R.pf.off 0 + (R.pf.part 0).oBA)
        (R.pf.off 0 + (R.pf.part 0).oA + (I.nA + I.pA.rows)) (A.runLog G).2 G (R.tr G (s, segs)))
      ∧ Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt gS I.pH.rows (R.pf.off 0 + (5 + (4 + mIn))))
        I.nH (fun hdr => (rkAccInc Win (R.pf.off 0 + 5) (R.pf.off 0 + (R.pf.part 0).pre) hdr).claims.h ++ [lscIn])
        (R.pf.off 0 + (R.pf.part 0).oH) (R.pf.off 0 + (R.pf.part 0).oBH)
        (R.pf.off 0 + (R.pf.part 0).oH + (I.nH + I.pH.rows)) (A.runLog G).2 G (R.tr G (s, segs)))
    rw [hpart]
    exact ⟨hA, hH⟩
  · rw [hL2] at hi
    by_cases hk : k < Lb
    · have hk26 : k < 26 := by omega
      have hσb : R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
          (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows)
            (bp k).pH.m (wXk k) (gXk k) (mXk k))) := by
        rw [hσ]
        exact rx_getBlk _ _ _ _ k hk
      have hpart := rx_part_of R (k + 1) _ hσb
      have hA := rx_blk_opAW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE
        k hk26 (bp k) (wXk k) (gXk k) (mXk k) hσb (hgeo k) (hBA k) incG outcG Lb A hrun hX (hfBA k)
      have hH := rx_blk_opHW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE
        k hk26 (bp k) (wXk k) (gXk k) (mXk k) hσb (hgeo k) (hBH k) incG outcG Lb A hrun hX (hfBH k)
      rw [hpart] at hA hH
      rw [rxPs_blk _ _ _ _ _ k hk, rxAcc_blk _ _ _ _ _ k hk, rxLsc_blk _ _ _ _ k hk, hpart]
      exact ⟨hA, hH⟩
    · have hkL : Lb = k := by omega
      subst hkL
      have hσo : R.σs[Lb + 1]? = some (rtOutcSeg outc outcG pout) := by
        rw [hσ]
        exact rx_getOut _ _ _ _
      have hpart : R.pf.part (Lb + 1) = pout := rx_part_of R (Lb + 1) _ hσo
      have hA := rx_outc_opAGW U tag h64 hs hL R hv G s segs hE Lb pout outc outcG O hσo Wout hWout gS hgS hgSQ hOA
        incG sgeom A hrun hX hfOA
      have hH := rx_outc_opHGW U tag h64 hs hL R hv G s segs hE Lb pout outc outcG O hσo Wout hWout gS hgS hgSQ hOH
        lscOut (hlscOut s.hdr s.verdict) incG sgeom A hrun hX hfOH
      rw [hpart] at hA hH
      rw [rxPs_out, rxAcc_out, rxLsc_out, hpart]
      exact ⟨hA, hH⟩

omit [Field K] [Algebra GF K] in
/-- **EVERY PART'S `M` MEETS `RhMW` AT W16R2**, outside W16R2's `EvXR`. -/
theorem rx_parts_MGW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (htI : I.tag = tag) (htO : O.tag = tag) (htB : ∀ k, (bp k).tag = tag)
    (hfIM : 8 * (2 * pin.S + 4) ≤ Lq) (hfOM : 8 * (2 * pout.S + 4) ≤ Lq) (hfBM : ∀ k, 8 * (2 * (bp k).S + 4) ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV)
    (mIn kIn kOut : ℕ) (hkIn : ∀ hd, (inc hd).lay.nFunctionals = kIn)
    (hkOut : ∀ hd v, (outc hd v).lay.nFunctionals = kOut)
    (base : ℕ → RkPart K Lq) (ps : ℕ → RkPart K Lq) (gS : OGeo) (rIA rIH rOA rOH : ℕ) (rBA rBH : ℕ → ℕ)
    (hps : ps = rxPs base Lb (rxDinG gS R.pf pin.S kIn rIA rIH I.nA I.nH mIn)
      (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (rBA k) (rBH k) (bp k).nA (bp k).nH)
      (rxDoutG gS R.pf Lb pout.S kOut rOA rOH O.nA O.nH))
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (hacc : acc = rxAcc Win Wout Pk R.pf Lb)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (i : ℕ) (hi : i < R.pf.parts.length) :
    Nonempty (RhMW tag Lq h64 key domain hs hL (rtW R.pf.sqs) (ps i).S (ps i).k (ps i).mpos
      (fun hdr => (acc i hdr).fs ++ (acc i hdr).hostFs) (R.pf.off i + (R.pf.part i).pre) (A.runLog G).2 G
      (R.tr G (A.run G))) := by
  subst hps hacc
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  rcases hrun : A.run G with ⟨s, segs⟩
  rw [hrun] at hE hWin hWout
  rcases i with _ | k
  · have hσ0 : R.σs[0]? = some (rtIncSeg inc incG cx0 pin) := by rw [hσ]; rfl
    have hpart : R.pf.part 0 = pin := rx_part_of R 0 _ hσ0
    have hM := rx_inc_MW tag h64 hs hL R hv G s segs hE pin inc incG cx0 I hσ0 Win hWin htI kIn (hkIn s.hdr) outcG
      sgeom Lb A hrun hX hfIM
    rw [hpart] at hM
    show Nonempty (RhMW tag Lq h64 key domain hs hL (rtW R.pf.sqs) pin.S kIn (R.pf.off 0 + (5 + 3))
      (fun hdr => (rkAccInc Win (R.pf.off 0 + 5) (R.pf.off 0 + (R.pf.part 0).pre) hdr).fs
        ++ (rkAccInc Win (R.pf.off 0 + 5) (R.pf.off 0 + (R.pf.part 0).pre) hdr).hostFs)
      (R.pf.off 0 + (R.pf.part 0).pre) (A.runLog G).2 G (R.tr G (s, segs)))
    rw [hpart]
    exact hM
  · rw [hL2] at hi
    by_cases hk : k < Lb
    · have hk26 : k < 26 := by omega
      have hσb : R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
          (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows)
            (bp k).pH.m (wXk k) (gXk k) (mXk k))) := by
        rw [hσ]
        exact rx_getBlk _ _ _ _ k hk
      have hpart := rx_part_of R (k + 1) _ hσb
      have hM := rx_blk_MW tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE k
        hk26 (bp k) (wXk k) (gXk k) (mXk k) hσb (hgeo k) (htB k) incG outcG Lb A hrun hX (hfBM k)
      rw [hpart] at hM
      rw [rxPs_blk _ _ _ _ _ k hk, rxAcc_blk _ _ _ _ _ k hk, hpart]
      exact hM
    · have hkL : Lb = k := by omega
      subst hkL
      have hσo : R.σs[Lb + 1]? = some (rtOutcSeg outc outcG pout) := by
        rw [hσ]
        exact rx_getOut _ _ _ _
      have hpart : R.pf.part (Lb + 1) = pout := rx_part_of R (Lb + 1) _ hσo
      have hM := rx_outc_MW tag h64 hs hL R hv G s segs hE Lb pout outc outcG O hσo Wout hWout htO kOut
        (hkOut s.hdr s.verdict) incG sgeom A hrun hX hfOM
      rw [hpart] at hM
      rw [rxPs_out, rxAcc_out, hpart]
      exact hM

end PartsW

section HsemAccW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag)
  {Hdr : Type} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (hL64 : Lq < 2 ^ 64)
  (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
  (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **THE W16R2 RUN-LEVEL `hsem` ON AN ACCEPTED RUN OUTSIDE W16R2'S EXTRACTION EVENT** (`wr_hsem_acc` at `ValidW` /
`rxDblkG ogW16` / `rxVxW` / `EvXR ... 280 280 256 15 15 12 26`). -/
theorem wr_hsem_accW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (I : RtInc Lq inc incG pin) (O : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hLb : Lb ≤ 26) (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom)
    (gS : OGeo) (hgS : gS.Ok) (hgSQ : gS.Q ≤ 280)
    (hIA : RkPcsAt U tag gS I.pA) (hIH : RkPcsAt U tag gS I.pH) (hOA : RkPcsAt U tag gS O.pA)
    (hOH : RkPcsAt U tag gS O.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (htI : I.tag = tag) (htO : O.tag = tag) (htB : ∀ k, (bp k).tag = tag)
    (hfIA : 8 * I.pA.rows ≤ Lq) (hfIH : 8 * I.pH.rows ≤ Lq) (hfOA : 8 * O.pA.rows ≤ Lq) (hfOH : 8 * O.pH.rows ≤ Lq)
    (hfBA : ∀ k, 8 * (bp k).pA.rows ≤ Lq) (hfBH : ∀ k, 8 * (bp k).pH.rows ≤ Lq)
    (hfIM : 8 * (2 * pin.S + 4) ≤ Lq) (hfOM : 8 * (2 * pout.S + 4) ≤ Lq) (hfBM : ∀ k, 8 * (2 * (bp k).S + 4) ≤ Lq)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (lscIn lscOut : Block.ZClaim)
    (mIn kIn kOut : ℕ) (hlscIn : ∀ hd, (inc hd).lay.logupSumClaim = lscIn)
    (hlscOut : ∀ hd v, (outc hd v).lay.logupSumClaim = lscOut) (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (hkIn : ∀ hd, (inc hd).lay.nFunctionals = kIn) (hkOut : ∀ hd v, (outc hd v).lay.nFunctionals = kOut)
    (base : ℕ → RkPart K Lq) (rdx : List UInt8 → Option Dig) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx R.pf
      (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
        (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
        (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
      (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G)
      (A.run G).1 (A.run G).2 = .ok ())
    (hWin : Win ((R.tr G (A.run G)).take (R.pf.off 0 + pin.pre)) = inc (A.run G).1.hdr)
    (hWout : Wout ((R.tr G (A.run G)).take (R.pf.off (Lb + 1) + pout.pre)) = outc (A.run G).1.hdr (A.run G).1.verdict)
    (hX : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hX1 : ∀ i, 0 < i → i < R.pf.parts.length →
      EbXW U tag Lq h64 key domain hs hL rdx i (rtW R.pf.sqs)
        ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
          (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
          (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) i).gX
        ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
          (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
          (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) i).nX
        (fun hdr => rkPend (rxAcc Win Wout Pk R.pf Lb) i hdr ++ (rxAcc Win Wout Pk R.pf Lb i hdr).claims.inp)
        (R.pf.off i + (R.pf.part i).oX) (R.pf.off i + (R.pf.part i).oBX)
        (R.pf.off i + (R.pf.part i).oX
          + (((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
            (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
            (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) i).nX
          + ((rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
            (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
            (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH)) i).gX.rows))
        (A.runLog G).2 G (R.tr G (A.run G)))
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD).Dm n (A.runLog G).2 (R.tr G (A.run G)))
    (hM : ¬ (rtKMW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD).Dm n (A.runLog G).2 (R.tr G (A.run G))) :
    ∀ k, k < Lb → ∀ (hdr : List Op) (core : Block.Core) (bga : Fp2 × Fp2 × Fp2) (rs : List Block.SlotRec)
      (acc : Block.Acc) (T : List Op),
      Block.SlotsAcc key domain (Pk k) (R.pf.off (k + 1) + 5) G (hdr, core) bga rs acc →
      R.tr G (A.run G) = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Block.allOps (Pk k) (hdr, core) ++ T) →
      Block.ClaimsTrue U (wrCs U (ebData U tag Lq h64 key domain hs hL rdx R.pf
          (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
            (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
            (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
          (rxAcc Win Wout Pk R.pf Lb) (rxLsc lscIn lscOut Pk Lb) eL)
          R.pf (k + 1) (A.runLog G).2 (R.tr G (A.run G))) acc.claims
        ∧ Block.MTrue U (wrMs U tag Lq h64 key domain hs hL
          (rxPs base Lb (rxDinG gS R.pf pin.S kIn I.pA.rows I.pH.rows I.nA I.nH mIn)
            (fun k => rxDblkG ogW16 R.pf k (bp k).S (Pk k).nFunctionals (bp k).pA.rows (bp k).pH.rows (bp k).nA (bp k).nH)
            (rxDoutG gS R.pf Lb pout.S kOut O.pA.rows O.pH.rows O.nA O.nH))
          R.pf (k + 1) (A.runLog G).2 (R.tr G (A.run G))) (acc.fs ++ acc.hostFs) :=
  wr_hsemW U hbij tag h64 hs hL hL64 Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN
    bndCheck bndOpen R hv cx0 pin pout bp wXk gXk mXk hσ rdx _ Win Wout _ eL hD n hn (A.runLog G).2 G
    (R.tr G (A.run G))
    (fun i hi => rx_parts_AHGW (U := U) (gS := gS) (hgS := hgS) (hgSQ := hgSQ) (tag := tag) (h64 := h64) (hs := hs)
      (hL := hL) (Lb := Lb) (preA := preA) (preB := preB) (start := start) (inc := inc) (incG := incG) (outc := outc)
      (outcG := outcG) (Pk := Pk) (sgeom := sgeom) (check := check) (paths := paths) (digest := digest)
      (bRows := bRows) (bLogN := bLogN) (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0)
      (pin := pin) (pout := pout) (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ)
      (hLb := hLb) (hgeo := hgeo) (Win := Win) (Wout := Wout) (mIn := mIn) (kIn := kIn) (kOut := kOut)
      (base := base) (acc := _) (hacc := rfl) (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout)
      (hX := hX) (i := i) (hi := hi) (hIA := hIA) (hIH := hIH) (hOA := hOA) (hOH := hOH) (hBA := hBA) (hBH := hBH)
      (hfIA := hfIA) (hfIH := hfIH) (hfOA := hfOA) (hfOH := hfOH) (hfBA := hfBA) (hfBH := hfBH) (lscIn := lscIn)
      (lscOut := lscOut) (hlscIn := hlscIn) (hlscOut := hlscOut) (hmIn := hmIn) (ps := _) (hps := rfl) (lsc := _)
      (hlsc := rfl))
    (fun i hi0 hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact hX1 (j + 1) hi0 hi)
    (fun i hi => rx_parts_MGW (tag := tag) (gS := gS) (h64 := h64) (hs := hs) (hL := hL) (Lb := Lb) (preA := preA)
      (preB := preB) (start := start) (inc := inc) (incG := incG) (outc := outc) (outcG := outcG) (Pk := Pk)
      (sgeom := sgeom) (check := check) (paths := paths) (digest := digest) (bRows := bRows) (bLogN := bLogN)
      (bndCheck := bndCheck) (bndOpen := bndOpen) (R := R) (hv := hv) (cx0 := cx0) (pin := pin) (pout := pout)
      (I := I) (O := O) (bp := bp) (wXk := wXk) (gXk := gXk) (mXk := mXk) (hσ := hσ) (hLb := hLb) (hgeo := hgeo)
      (Win := Win) (Wout := Wout) (mIn := mIn) (kIn := kIn) (kOut := kOut) (base := base) (acc := _) (hacc := rfl)
      (A := A) (G := G) (hE := hE) (hWin := hWin) (hWout := hWout) (hX := hX) (i := i) (hi := hi) (htI := htI)
      (htO := htO) (htB := htB) (hfIM := hfIM) (hfOM := hfOM) (hfBM := hfBM) (hkIn := hkIn) (hkOut := hkOut)
      (ps := _) (rIA := I.pA.rows) (rIH := I.pH.rows) (rOA := O.pA.rows) (rOH := O.pH.rows)
      (rBA := fun k => (bp k).pA.rows) (rBH := fun k => (bp k).pH.rows) (hps := rfl))
    hA hM

end HsemAccW

/-! ## 3. W16 Boundary closing `B_0..B_26` at `ogW16` -/

section CloseBW

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag)
  {Hdr : Type} {V : RunV Hdr} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **BLOCK `k + 1`'S CLOSING OPENING (`B_{k+1}`) MEETS `RhOpW` OUTRIGHT AT `ogW16`** (`Q = 280`, `h = 15`, `mI = 70`),
outside W16R2's `EvXR`. -/
theorem cb_blk_opXW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (k : ℕ) (hk : k + 1 < 26)
    (bp0 : RtBlk Lq (Pk k)) (bp1 : RtBlk Lq (Pk (k + 1))) (p0 p1 : RtPart)
    (hσ0 : R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k p0))
    (hσ1 : R.σs[k + 1 + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen (k + 1) p1))
    (hgeo0 : ∀ s, (sgeom s k).g = (Pk k).geom) (hgeo1 : ∀ s, (sgeom s (k + 1)).g = (Pk (k + 1)).geom)
    (hS1 : p1.S = bp1.S) (hwA1 : p1.wA = bp1.nA + bp1.pA.rows) (hmA1 : p1.mA = bp1.pA.m)
    (hwH1 : p1.wH = bp1.nH + bp1.pH.rows) (hmH1 : p1.mH = bp1.pH.m)
    (pX : RtPcs (fun (s : ClsStmt Hdr) H root cl o t => bndOpen H s (k + 1) root cl o t))
    (hX : RkPcsAt U tag ogW16 pX)
    (hwX1 : p1.wX = bp0.nOut + bp1.nIn + pX.rows) (hmX1 : p1.mX = pX.m)
    (incG outcG : Hdr → StageGeom) (Lb : ℕ) (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt))
    (hrun : A.run G = (s, segs))
    (hXev : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * pX.rows ≤ Lq) :
    Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt ogW16 pX.rows (R.pf.off (k + 1) + 2))
      (bp0.nOut + bp1.nIn)
      (fun hdr => (rkAccBlk (Pk k) (R.pf.off (k + 1) + 5) (R.pf.off (k + 1) + (R.pf.part (k + 1)).pre) hdr).claims.out
        ++ (rkAccBlk (Pk (k + 1)) (R.pf.off (k + 1 + 1) + 5) (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).pre)
          hdr).claims.inp)
      (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oX) (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oBX)
      (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oX + ((bp0.nOut + bp1.nIn) + pX.rows)) (A.runLog G).2 G
      (R.tr G (s, segs))) := by
  obtain ⟨cr, cr', cr'', t, t', t'', -, ht, h1, -, ht', h2⟩ := cb_two R (liftH G) s segs hE (k + 1) _ _ hσ0 hσ1
  obtain ⟨sg0, root0, ic0, oc0, t₂0, bga0, rs0, acc0, tM0, tA0, tH0, -, -, hshape0, hrdi0, hpi0, hroot0, hbs0,
    -, -, -, -, -, -, -, hcr', hread0⟩ :=
    cb_blk_run_of Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE (k + 1) k p0 hσ0 bp0 hgeo0
      cr cr' t t' ht h1
  obtain ⟨sg1, root1, ic1, oc1, t₂, bga, rs, acc, tM, tA, tH, -, hcanX1, hshape1, hrdi1, hpi1, hroot1, hbs1,
    -, hmv1, hpa1, hph1, hic1, -, hbo1, -, hread1⟩ :=
    cb_blk_run_of Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE (k + 1 + 1) (k + 1) p1 hσ1
      bp1 hgeo1 cr' cr'' t' t'' ht' h2
  subst hcr'
  subst hic1
  obtain ⟨hgood, -⟩ := R.accept (liftH G) s segs hE
  have hpart : R.pf.part (k + 1 + 1) = p1 := rh_part_eq R.pf _ p1 hpi1
  have hpart0 : R.pf.part (k + 1) = p0 := rh_part_eq R.pf _ p0 hpi0
  have hpd : RtPartOk Lq p1
      (rtBlockData (Pk (k + 1)) (k + 1) (digest s (k + 1)) (bRows (k + 1 + 1)) (bLogN (k + 1 + 1)) sg1) :=
    rk_forall₂_getElem? hgood.2.2.2 _ p1 _ hpi1 hrdi1
  have hplen : (rtBlockFrame (k + 1) (digest s (k + 1)) (sg1.bRoot.getD zeroDig) (bRows (k + 1 + 1))
      (bLogN (k + 1 + 1)) ++ (Block.rootOps (Pk (k + 1)) sg1.core ++ Block.fullOps (Pk (k + 1)) 0 sg1.core.slots)).length
        = p1.pre := hpd.1
  have hgA : sg1.core.aOpen.groupVecs.length = p1.gA := hpd.2.2.1
  have hgH : sg1.core.hOpen.groupVecs.length = p1.gH := hpd.2.2.2.1
  have hgX : sg1.inOpen.groupVecs.length = p1.gX := hpd.2.2.2.2.1
  have hgd : sg1.bRoot.getD zeroDig = root1 := by rw [hroot1]; rfl
  have hd1 : ∀ j, j < sg1.core.slots.length → 1 ≤ (Block.slotShape (Pk (k + 1)) j).2.2 :=
    fun j hj => (bp1.hgeomL j (by rw [hshape1.1] at hj; exact hj)).1
  have htM := blockSlots_tr (liftH G) (Pk (k + 1)) sg1.core _ bga rs acc tM hbs1 hd1
  rw [bp1.hPm] at hmv1
  have htA := (rt_mask_tr bp1.tag bp1.S (liftH G) _ _ _ tM tA hmv1).1
  obtain ⟨hcA, hcH, hcI, -⟩ := bp1.hcnt (liftH G) sg1.core _ bga rs acc tM hbs1 hshape1.1
  have htH := (bp1.pA.tr () (liftH G) sg1.core.aRoot acc.claims.a sg1.core.aOpen tA tH hpa1 bp1.nA hcA).1
  have ht₂ := (bp1.pH.tr () (liftH G) sg1.core.hRoot (acc.claims.h ++ [(Pk (k + 1)).logupSumClaim]) sg1.core.hOpen tH t₂
    hph1 bp1.nH hcH).1
  set u := opsStps (rtBlockFrame (k + 1) (digest s (k + 1)) (sg1.bRoot.getD zeroDig) (bRows (k + 1 + 1))
      (bLogN (k + 1 + 1)) ++ (Block.rootOps (Pk (k + 1)) sg1.core ++ Block.fullOps (Pk (k + 1)) 0 sg1.core.slots))
      ++ mStps p1.S sg1.core.maskOpen ++ pcsStps p1.wA p1.mA sg1.core.aOpen ++ pcsStps p1.wH p1.mH sg1.core.hOpen
    with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq R.pf R.rd hv G (s, segs) hgood (k + 1 + 1) p1
    (rtBlockData (Pk (k + 1)) (k + 1) (digest s (k + 1)) (bRows (k + 1 + 1)) (bLogN (k + 1 + 1)) sg1) hpi1 hrdi1 u
    (pcsStps p1.wX p1.mX sg1.inOpen) (by rw [huDef]; simp only [rtPartStps, rtBlockData, List.append_assoc])
  have hul : (stpsOps u).length = p1.oX := by
    rw [huDef, stpsOps_append, stpsOps_append, stpsOps_append, List.length_append, List.length_append,
      List.length_append, stpsOps_opsStps, stpsOps_mStps_length, stpsOps_pcsStps_length, stpsOps_pcsStps_length,
      hplen, hgA, hgH]
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hpre1 : runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
      (stpsOps (rtPre R.pf (R.rd (s, segs)) (k + 1 + 1) ++ u)) = t₂ := by
    rw [ht₂, htH, htA, htM, huDef, hgd, hS1, hwA1, hmA1, hwH1, hmH1]
    simp only [stpsOps_append, stpsOps_opsStps, runOps_append, List.append_assoc]
  have hlen := rh_take_len key domain Lq R.pf R.rd G (s, segs) hgood (k + 1 + 1) u tk
  rw [hul] at td trem hlen
  rw [hpre1] at td tctr
  have hmX70 : p1.mX = 70 := by rw [hmX1]; exact hX.hm U tag ogW16_okW.hm
  rw [hmX70, hwX1] at td tst
  have hpd0 : RtPartOk Lq p0 (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg0) :=
    rk_forall₂_getElem? hgood.2.2.2 _ p0 _ hpi0 hrdi0
  obtain ⟨tk0, -, -, -, -⟩ := rtTr_part key domain Lq R.pf R.rd hv G (s, segs) hgood (k + 1) p0
    (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg0) hpi0 hrdi0
    (opsStps (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg0).pre) _ rfl
  rw [stpsOps_opsStps, hpd0.1, stpsOps_append, stpsOps_opsStps] at tk0
  have hlpre0 : (stpsOps (rtPre R.pf (R.rd (s, segs)) (k + 1))).length = R.pf.off (k + 1) :=
    (rtPre_facts Lq R.pf _ hgood (k + 1)).2.1
  have hpre0 : 5 ≤ p0.pre := by
    rw [← hpd0.1]
    simp only [rtBlockData, List.length_append, rtBlockFrame, List.length_cons, List.length_nil]
    omega
  have hlt0 : k + 1 < R.pf.parts.length := (List.getElem?_eq_some_iff.mp hpi0).1
  have hsucc := RtProf.off_succ R.pf (k + 1) hlt0
  rw [hpart0] at hsucc
  have hle0 : R.pf.off (k + 1) + p0.pre ≤ R.pf.off (k + 1 + 1) + p1.oX := by
    rw [hsucc]
    simp only [RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hle1 : R.pf.off (k + 1 + 1) + p1.pre ≤ R.pf.off (k + 1 + 1) + p1.oX := by
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hgd0 : sg0.bRoot.getD zeroDig = root0 := by rw [hroot0]; rfl
  have habs : Block.absAt ((R.tr G (s, segs)).take (R.pf.off (k + 1 + 1) + p1.oX)) (R.pf.off (k + 1) + 2)
      = some root0.toList := by
    refine rs_absAt_run (R.tr G (s, segs)) (liftH G) _ _ _ (R.pf.off (k + 1)) _ _ 2 labB _ tk0 hlpre0 (by omega)
      (by omega) ?_
    rw [← hgd0]
    rfl
  obtain ⟨sg0', hso0, hdat0⟩ := rx_blk_seg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R G s segs hE
    (k + 1) k p0 hσ0 sg0 hrdi0
  have hb0 := cb_blockData_bRoot (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg0' sg0 hdat0
  have hmem : root0 ∈ runRoots 26 (rxCoreOf sgeom) (rxRoots incG outcG sgeom Lb) (A.run G) := by
    rw [hrun]
    unfold runRoots
    refine List.mem_append_right _ ?_
    unfold rxRoots
    refine List.mem_append_right _ ?_
    rw [List.mem_map]
    refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
    show ((rtSegOf (sgeom s k) (segs.getD (k + 1) [])).bind Block.Segment.bRoot).getD zeroDig = root0
    rw [hso0]
    show sg0'.bRoot.getD zeroDig = root0
    rw [hb0, hgd0]
  obtain ⟨sg1', hso1, hdat1⟩ := rx_blk_seg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R G s segs hE
    (k + 1 + 1) (k + 1) p1 hσ1 sg1 hrdi1
  have hx1 : sg1'.inOpen = sg1.inOpen :=
    (rx_blockData_inj (Pk (k + 1)) (k + 1) (digest s (k + 1)) (bRows (k + 1 + 1)) (bLogN (k + 1 + 1)) sg1' sg1
      hdat1).2.2.2.2.2.2
  have hzo : sg1.inOpen.columns ∈ rxOpenings incG outcG sgeom Lb (A.run G) := by
    rw [hrun]
    unfold rxOpenings
    refine List.mem_append_right _ ?_
    rw [List.mem_map]
    refine ⟨k + 1, List.mem_range.mpr hk, ?_⟩
    show ((rtSegOf (sgeom s (k + 1)) (segs.getD (k + 1 + 1) [])).map (fun sg => sg.inOpen.columns)).getD []
      = sg1.inOpen.columns
    rw [hso1]
    show sg1'.inOpen.columns = sg1.inOpen.columns
    rw [hx1]
  have hx := rx_xokW tag Lq h64 key domain hs hL _ _ _ A G hXev (rkAt ogW16 pX.rows (R.pf.off (k + 1) + 2)) _ sg1.inOpen
    root0 hmem habs hfit
    (rx_q_workW tag Lq h64 incG outcG sgeom Lb (rxCoreOf sgeom) A G sg1.inOpen.columns hzo 15 (by norm_num))
  have hcO := (bp0.hcnt (liftH G) sg0.core _ bga0 rs0 acc0 tM0 hbs0 hshape0.1).2.2.2
  have hok := pX.hok s (liftH G) root0 (acc0.claims.out ++ acc.claims.inp) sg1.inOpen t₂ t'' hbo1
  rw [hX.htag, hX.hpt, hX.hlc'] at hok
  refine ⟨?_⟩
  rw [hpart]
  exact
    { tA := t₂
      tH := t''
      zo := sg1.inOpen
      c := R.pf.sqAt (k + 1 + 1) + stpsSq u
      rs := rtPartsStps (R.pf.parts.drop (k + 1 + 1 + 1)) ((R.rd (s, segs)).2.drop (k + 1 + 1 + 1))
      prm := pX.prm
      ev := pX.ev
      cl := acc0.claims.out ++ acc.claims.inp
      root := root0
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hvpos := rfl
      haB := by
        have hr : (rkAt ogW16 pX.rows (R.pf.off (k + 1) + 2)).rows = pX.rows := rfl
        rw [hgX, hr]
        simp only [RtPart.oBX]
        omega
      hlc := hX.hlc
      hqp := by rw [pX.hqp, hX.hQ]; rfl
      hnQ := by rw [pX.hnQ, hX.hQ]; rfl
      hnn := by rw [pX.hnn, hX.hN]; rfl
      hpow := by rw [pX.hnn]; exact pX.hpow
      hQ0 := ogW16_okW.hQ0
      hm := ogW16_okW.hm
      hspec := hX.hspec
      hok := hok
      hcnt := by rw [List.length_append, hcO, hcI]
      hrd := by
        show (rkAccBlk (Pk k) (R.pf.off (k + 1) + 5) (R.pf.off (k + 1) + (R.pf.part (k + 1)).pre)
            ((R.tr G (s, segs)).take (R.pf.off (k + 1 + 1) + p1.oX))).claims.out
          ++ (rkAccBlk (Pk (k + 1)) (R.pf.off (k + 1 + 1) + 5) (R.pf.off (k + 1 + 1) + p1.pre)
            ((R.tr G (s, segs)).take (R.pf.off (k + 1 + 1) + p1.oX))).claims.inp
          = acc0.claims.out ++ acc.claims.inp
        rw [hpart0, hread0 _ (rk_take_take_le _ _ _ hle0), hread1 _ (rk_take_take_le _ _ _ hle1)]
      hcan := hcanX1
      hcolX := hx }

/-- **THE TOP THEOREM'S `hopX1` AT PARTS `2 … Lb` AT `ogW16`**, in its own form. -/
theorem cb_hopX1_midW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (Lb : ℕ) (hLb : Lb ≤ 26)
    (bp : ∀ k, RtBlk Lq (Pk k)) (pp : ℕ → RtPart)
    (hσb : ∀ k, k < Lb → R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k (pp k)))
    (hgeo : ∀ s k, (sgeom s k).g = (Pk k).geom)
    (hS : ∀ k, (pp k).S = (bp k).S) (hwA : ∀ k, (pp k).wA = (bp k).nA + (bp k).pA.rows)
    (hmA : ∀ k, (pp k).mA = (bp k).pA.m) (hwH : ∀ k, (pp k).wH = (bp k).nH + (bp k).pH.rows)
    (hmH : ∀ k, (pp k).mH = (bp k).pH.m)
    (pXk : ∀ k, RtPcs (fun (s : ClsStmt Hdr) H root cl o t => bndOpen H s k root cl o t))
    (hXk : ∀ k, RkPcsAt U tag ogW16 (pXk k))
    (hwXk : ∀ k, k + 1 < Lb → (pp (k + 1)).wX = (bp k).nOut + (bp (k + 1)).nIn + (pXk (k + 1)).rows)
    (hmXk : ∀ k, k + 1 < Lb → (pp (k + 1)).mX = (pXk (k + 1)).m)
    (hfitXk : ∀ k, 8 * (pXk k).rows ≤ Lq)
    (base : ℕ → RkPart K Lq) (din : RxMAH) (dblk : ℕ → RxMAH) (dout : RxMAH)
    (hgXk : ∀ k, k + 1 < Lb → (base (k + 1 + 1)).gX = rkAt ogW16 (pXk (k + 1)).rows (R.pf.off (k + 1) + 2))
    (hnXk : ∀ k, k + 1 < Lb → (base (k + 1 + 1)).nX = (bp k).nOut + (bp (k + 1)).nIn)
    (Win : List (TItem × Dig) → IncV) (Wout : List (TItem × Dig) → OutcV) (rdx : List UInt8 → Option Dig)
    (incG outcG : Hdr → StageGeom) (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hXev : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G) :
    ∀ k, k + 1 < Lb →
      EbXW U tag Lq h64 key domain hs hL rdx (k + 1 + 1) (rtW R.pf.sqs) ((rxPs base Lb din dblk dout) (k + 1 + 1)).gX
        ((rxPs base Lb din dblk dout) (k + 1 + 1)).nX
        (fun hdr => rkPend (rxAcc Win Wout Pk R.pf Lb) (k + 1 + 1) hdr
          ++ ((rxAcc Win Wout Pk R.pf Lb) (k + 1 + 1) hdr).claims.inp)
        (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oX) (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oBX)
        (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oX + (((rxPs base Lb din dblk dout) (k + 1 + 1)).nX
          + ((rxPs base Lb din dblk dout) (k + 1 + 1)).gX.rows)) (A.runLog G).2 G (R.tr G (s, segs)) := by
  intro k hk
  have hk0 : k < Lb := by omega
  obtain ⟨w⟩ := cb_blk_opXW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE k
    (by omega) (bp k) (bp (k + 1)) (pp k) (pp (k + 1)) (hσb k hk0) (hσb (k + 1) hk) (fun s => hgeo s k)
    (fun s => hgeo s (k + 1)) (hS (k + 1)) (hwA (k + 1)) (hmA (k + 1)) (hwH (k + 1)) (hmH (k + 1)) (pXk (k + 1))
    (hXk (k + 1)) (hwXk k hk) (hmXk k hk) incG outcG Lb A hrun hXev (hfitXk (k + 1))
  have hg : ((rxPs base Lb din dblk dout) (k + 1 + 1)).gX = rkAt ogW16 (pXk (k + 1)).rows (R.pf.off (k + 1) + 2) := by
    rw [rxPs_blk base Lb din dblk dout (k + 1) hk]
    exact hgXk k hk
  have hn : ((rxPs base Lb din dblk dout) (k + 1 + 1)).nX = (bp k).nOut + (bp (k + 1)).nIn := by
    rw [rxPs_blk base Lb din dblk dout (k + 1) hk]
    exact hnXk k hk
  show Nonempty (RhOpW U tag Lq h64 key domain hs hL _ _ _ _ _ _ _ _ _ _)
  rw [hg, hn]
  refine ⟨{ w with hrd := ?_ }⟩
  show (rxAcc Win Wout Pk R.pf Lb (k + 1) _).claims.out ++ (rxAcc Win Wout Pk R.pf Lb (k + 1 + 1) _).claims.inp
    = w.cl
  rw [rxAcc_blk _ _ _ _ _ k hk0, rxAcc_blk _ _ _ _ _ (k + 1) hk]
  exact w.hrd

/-- **STAGE OUT-C'S `B_out` OPENING MEETS `RhOpW` OUTRIGHT AT `ogW16`** (`Q = 280`, `h = 15`, `mI = 70`),
outside W16R2's `EvXR`. -/
theorem cb_outc_opXW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (k : ℕ) (hk : k < 26)
    (bp0 : RtBlk Lq (Pk k)) (p0 p1 : RtPart)
    (hσ0 : R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k p0))
    (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom) (O : RtOutc Lq outc outcG p1)
    (hσ1 : R.σs[k + 1 + 1]? = some (rtOutcSeg outc outcG p1))
    (hgeo0 : ∀ s, (sgeom s k).g = (Pk k).geom)
    (W : List (TItem × Dig) → OutcV)
    (hW : W ((R.tr G (s, segs)).take (R.pf.off (k + 1 + 1) + p1.pre)) = outc s.hdr s.verdict)
    (hX : RkPcsAt U tag ogW16 O.pX) (hwX : p1.wX = bp0.nOut + O.nIn + O.pX.rows)
    (incG : Hdr → StageGeom) (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hXev : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom (k + 1)) (rxRoots incG outcG sgeom (k + 1)) A G)
    (hfit : 8 * O.pX.rows ≤ Lq) :
    Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt ogW16 O.pX.rows (R.pf.off (k + 1) + 2))
      (bp0.nOut + O.nIn)
      (fun hdr => (rkAccBlk (Pk k) (R.pf.off (k + 1) + 5) (R.pf.off (k + 1) + (R.pf.part (k + 1)).pre) hdr).claims.out
        ++ (rkAccOutc W (R.pf.off (k + 1 + 1) + 2) (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).pre)
          hdr).claims.inp)
      (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oX) (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oBX)
      (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oX + ((bp0.nOut + O.nIn) + O.pX.rows)) (A.runLog G).2 G
      (R.tr G (s, segs))) := by
  obtain ⟨cr, cr', cr'', t, t', t'', -, ht, h1, -, ht', h2⟩ := cb_two R (liftH G) s segs hE (k + 1) _ _ hσ0 hσ1
  obtain ⟨sg0, root0, ic0, oc0, t₂0, bga0, rs0, acc0, tM0, tA0, tH0, -, -, hshape0, hrdi0, hpi0, hroot0, hbs0,
    -, -, -, -, -, -, -, hcr', hread0⟩ :=
    cb_blk_run_of Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE (k + 1) k p0 hσ0 bp0 hgeo0
      cr cr' t t' ht h1
  obtain ⟨seg, ch, recs, acc, t4, t5, t6, t7, hof, hcanC, hshape, hcanX, hrdi1, hpi1, hsl, h5, h6, h7, h8, hread1⟩ :=
    cb_outc_run_of R hv G s segs hE (k + 1 + 1) p1 outc outcG hσ1 (O.hgeo s.hdr s.verdict) (O.hgt s.hdr s.verdict)
      (fun j hj => (O.hgeomL s.hdr s.verdict j hj).1) W hW cr' cr'' t' t'' ht' h2
  subst hcr'
  obtain ⟨hgood, -⟩ := R.accept (liftH G) s segs hE
  have hpart : R.pf.part (k + 1 + 1) = p1 := rh_part_eq R.pf _ p1 hpi1
  have hpart0 : R.pf.part (k + 1) = p0 := rh_part_eq R.pf _ p0 hpi0
  have hpd : RtPartOk Lq p1 (rtOutcData (outc s.hdr s.verdict) seg) := rk_forall₂_getElem? hgood.2.2.2 _ p1 _ hpi1 hrdi1
  have hgA : seg.core.aOpen.groupVecs.length = p1.gA := hpd.2.2.1
  have hgH : seg.core.hOpen.groupVecs.length = p1.gH := hpd.2.2.2.1
  have hgX : (seg.closes.headD IncV.ozk0).groupVecs.length = p1.gX := hpd.2.2.2.2.1
  have hd1 : ∀ j, j < seg.core.slots.length → 1 ≤ (Block.slotShape (outc s.hdr s.verdict).bp j).2.2 :=
    fun j hj => (O.hgeomL s.hdr s.verdict j (by rw [← hshape.1]; exact hj)).1
  have ht4 := rt_outcSlots_tr (liftH G) (outc s.hdr s.verdict) seg.core _ ch recs acc t4 hsl hd1
  rw [O.hPm s.hdr s.verdict] at h5
  have ht5 := (rt_mask_tr O.tag p1.S (liftH G) _ _ _ t4 t5 h5).1
  obtain ⟨hcA, hcH, hcI⟩ := O.hcnt s.hdr s.verdict (liftH G) seg.core _ ch recs acc t4 hsl hshape.1
  have ht6 := (O.pA.tr (s.hdr, s.verdict) (liftH G) seg.core.aRoot acc.claims.a seg.core.aOpen t5 t6 h6 O.nA hcA).1
  have ht7 := (O.pH.tr (s.hdr, s.verdict) (liftH G) seg.core.hRoot
    (acc.claims.h ++ [(outc s.hdr s.verdict).lay.logupSumClaim]) seg.core.hOpen t6 t7 h7 O.nH hcH).1
  set u := opsStps (rtOutcData (outc s.hdr s.verdict) seg).pre ++ mStps p1.S seg.core.maskOpen
      ++ pcsStps p1.wA p1.mA seg.core.aOpen ++ pcsStps p1.wH p1.mH seg.core.hOpen with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq R.pf R.rd hv G (s, segs) hgood (k + 1 + 1) p1
    (rtOutcData (outc s.hdr s.verdict) seg) hpi1 hrdi1 u (pcsStps p1.wX p1.mX (seg.closes.headD IncV.ozk0))
    (by rw [huDef]; simp only [rtPartStps, rtOutcData, List.append_assoc])
  have hul : (stpsOps u).length = p1.oX := by
    rw [huDef, stpsOps_append, stpsOps_append, stpsOps_append, List.length_append, List.length_append,
      List.length_append, stpsOps_opsStps, stpsOps_mStps_length, stpsOps_pcsStps_length, stpsOps_pcsStps_length,
      hpd.1, hgA, hgH]
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hwA : p1.wA = O.nA + O.pA.rows := O.hwA.symm
  have hmA : p1.mA = O.pA.m := O.hmA.symm
  have hwH : p1.wH = O.nH + O.pH.rows := O.hwH.symm
  have hmH : p1.mH = O.pH.m := O.hmH.symm
  have hpre1 : runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
      (stpsOps (rtPre R.pf (R.rd (s, segs)) (k + 1 + 1) ++ u)) = t7 := by
    rw [ht7, ht6, ht5, ht4, huDef, hwA, hmA, hwH, hmH]
    simp only [rtOutcData, stpsOps_append, stpsOps_opsStps, runOps_append, List.append_assoc]
  have hlen := rh_take_len key domain Lq R.pf R.rd G (s, segs) hgood (k + 1 + 1) u tk
  rw [hul] at td trem hlen
  rw [hpre1] at td tctr
  have hmX70 : p1.mX = 70 := by rw [← O.hmX]; exact hX.hm U tag ogW16_okW.hm
  rw [hmX70, hwX] at td tst
  have hpd0 : RtPartOk Lq p0 (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg0) :=
    rk_forall₂_getElem? hgood.2.2.2 _ p0 _ hpi0 hrdi0
  obtain ⟨tk0, -, -, -, -⟩ := rtTr_part key domain Lq R.pf R.rd hv G (s, segs) hgood (k + 1) p0
    (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg0) hpi0 hrdi0
    (opsStps (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg0).pre) _ rfl
  rw [stpsOps_opsStps, hpd0.1, stpsOps_append, stpsOps_opsStps] at tk0
  have hlpre0 : (stpsOps (rtPre R.pf (R.rd (s, segs)) (k + 1))).length = R.pf.off (k + 1) :=
    (rtPre_facts Lq R.pf _ hgood (k + 1)).2.1
  have hpre0 : 5 ≤ p0.pre := by
    rw [← hpd0.1]
    simp only [rtBlockData, List.length_append, rtBlockFrame, List.length_cons, List.length_nil]
    omega
  have hlt0 : k + 1 < R.pf.parts.length := (List.getElem?_eq_some_iff.mp hpi0).1
  have hsucc := RtProf.off_succ R.pf (k + 1) hlt0
  rw [hpart0] at hsucc
  have hle0 : R.pf.off (k + 1) + p0.pre ≤ R.pf.off (k + 1 + 1) + p1.oX := by
    rw [hsucc]
    simp only [RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hle1 : R.pf.off (k + 1 + 1) + p1.pre ≤ R.pf.off (k + 1 + 1) + p1.oX := by
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hgd0 : sg0.bRoot.getD zeroDig = root0 := by rw [hroot0]; rfl
  have habs : Block.absAt ((R.tr G (s, segs)).take (R.pf.off (k + 1 + 1) + p1.oX)) (R.pf.off (k + 1) + 2)
      = some root0.toList := by
    refine rs_absAt_run (R.tr G (s, segs)) (liftH G) _ _ _ (R.pf.off (k + 1)) _ _ 2 labB _ tk0 hlpre0 (by omega)
      (by omega) ?_
    rw [← hgd0]
    rfl
  obtain ⟨sg0', hso0, hdat0⟩ := rx_blk_seg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R G s segs hE
    (k + 1) k p0 hσ0 sg0 hrdi0
  have hb0 := cb_blockData_bRoot (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg0' sg0 hdat0
  have hmem : root0 ∈ runRoots 26 (rxCoreOf sgeom) (rxRoots incG outcG sgeom (k + 1)) (A.run G) := by
    rw [hrun]
    unfold runRoots
    refine List.mem_append_right _ ?_
    unfold rxRoots
    refine List.mem_append_right _ ?_
    rw [List.mem_map]
    refine ⟨k, List.mem_range.mpr hk, ?_⟩
    show ((rtSegOf (sgeom s k) (segs.getD (k + 1) [])).bind Block.Segment.bRoot).getD zeroDig = root0
    rw [hso0]
    show sg0'.bRoot.getD zeroDig = root0
    rw [hb0, hgd0]
  have hseg : rxOutSeg outcG (k + 1) (A.run G) = some seg := by
    rw [hrun]
    exact hof
  have hzo := (rx_outCols_mem incG outcG sgeom (k + 1) (A.run G) seg hseg).2.2.2
  have hx := rx_xokW tag Lq h64 key domain hs hL _ _ _ A G hXev (rkAt ogW16 O.pX.rows (R.pf.off (k + 1) + 2)) _
    (seg.closes.headD IncV.ozk0) root0 hmem habs hfit
    (rx_q_workW tag Lq h64 incG outcG sgeom (k + 1) (rxCoreOf sgeom) A G (seg.closes.headD IncV.ozk0).columns hzo 15
      (by norm_num))
  have hcO := (bp0.hcnt (liftH G) sg0.core _ bga0 rs0 acc0 tM0 hbs0 hshape0.1).2.2.2
  have hok := O.pX.hok (s.hdr, s.verdict) (liftH G) root0 (acc0.claims.out ++ acc.claims.inp)
    (seg.closes.headD IncV.ozk0) t7 t'' h8
  rw [hX.htag, hX.hpt, hX.hlc'] at hok
  refine ⟨?_⟩
  rw [hpart]
  exact
    { tA := t7
      tH := t''
      zo := seg.closes.headD IncV.ozk0
      c := R.pf.sqAt (k + 1 + 1) + stpsSq u
      rs := rtPartsStps (R.pf.parts.drop (k + 1 + 1 + 1)) ((R.rd (s, segs)).2.drop (k + 1 + 1 + 1))
      prm := O.pX.prm
      ev := O.pX.ev
      cl := acc0.claims.out ++ acc.claims.inp
      root := root0
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hvpos := rfl
      haB := by
        have hr : (rkAt ogW16 O.pX.rows (R.pf.off (k + 1) + 2)).rows = O.pX.rows := rfl
        rw [hgX, hr]
        simp only [RtPart.oBX]
        omega
      hlc := hX.hlc
      hqp := by rw [O.pX.hqp, hX.hQ]; rfl
      hnQ := by rw [O.pX.hnQ, hX.hQ]; rfl
      hnn := by rw [O.pX.hnn, hX.hN]; rfl
      hpow := by rw [O.pX.hnn]; exact O.pX.hpow
      hQ0 := ogW16_okW.hQ0
      hm := ogW16_okW.hm
      hspec := hX.hspec
      hok := hok
      hcnt := by rw [List.length_append, hcO, hcI]
      hrd := by
        show (rkAccBlk (Pk k) (R.pf.off (k + 1) + 5) (R.pf.off (k + 1) + (R.pf.part (k + 1)).pre)
            ((R.tr G (s, segs)).take (R.pf.off (k + 1 + 1) + p1.oX))).claims.out
          ++ (rkAccOutc W (R.pf.off (k + 1 + 1) + 2) (R.pf.off (k + 1 + 1) + p1.pre)
            ((R.tr G (s, segs)).take (R.pf.off (k + 1 + 1) + p1.oX))).claims.inp
          = acc0.claims.out ++ acc.claims.inp
        rw [hpart0, hread0 _ (rk_take_take_le _ _ _ hle0), hread1 _ (rk_take_take_le _ _ _ hle1)]
      hcan := og_closes_canon seg hcanX
      hcolX := hx }

/-- **BLOCK `0`'S CLOSING OPENING (`B_in`) MEETS `RhOpW` OUTRIGHT AT `ogW16`** (`Q = 280`, `h = 15`, `mI = 70`),
outside W16R2's `EvXR`. -/
theorem cb_inc_opXW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (pin : RtPart)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (cx0 : IncCtx) (I : RtInc Lq inc incG pin)
    (hσ0 : R.σs[0]? = some (rtIncSeg inc incG cx0 pin))
    (W : List (TItem × Dig) → IncV) (hW : W ((R.tr G (s, segs)).take (R.pf.off 0 + pin.pre)) = inc s.hdr)
    (bp1 : RtBlk Lq (Pk 0)) (p1 : RtPart)
    (hσ1 : R.σs[1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen 0 p1))
    (hgeo1 : ∀ s, (sgeom s 0).g = (Pk 0).geom)
    (hS1 : p1.S = bp1.S) (hwA1 : p1.wA = bp1.nA + bp1.pA.rows) (hmA1 : p1.mA = bp1.pA.m)
    (hwH1 : p1.wH = bp1.nH + bp1.pH.rows) (hmH1 : p1.mH = bp1.pH.m)
    (pX : RtPcs (fun (s : ClsStmt Hdr) H root cl o t => bndOpen H s 0 root cl o t))
    (hX : RkPcsAt U tag ogW16 pX)
    (hwX1 : p1.wX = I.nOut + bp1.nIn + pX.rows) (hmX1 : p1.mX = pX.m)
    (outcG : Hdr → StageGeom) (Lb : ℕ) (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hXev : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G)
    (hfit : 8 * pX.rows ≤ Lq) :
    Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt ogW16 pX.rows (R.pf.off 0 + 2))
      (I.nOut + bp1.nIn)
      (fun hdr => (rkAccInc W (R.pf.off 0 + 5) (R.pf.off 0 + (R.pf.part 0).pre) hdr).claims.out
        ++ (rkAccBlk (Pk 0) (R.pf.off 1 + 5) (R.pf.off 1 + (R.pf.part 1).pre) hdr).claims.inp)
      (R.pf.off 1 + (R.pf.part 1).oX) (R.pf.off 1 + (R.pf.part 1).oBX)
      (R.pf.off 1 + (R.pf.part 1).oX + ((I.nOut + bp1.nIn) + pX.rows)) (A.runLog G).2 G (R.tr G (s, segs))) := by
  obtain ⟨cr, cr', cr'', t, t', t'', -, ht, h1, -, ht', h2⟩ := cb_two R (liftH G) s segs hE 0 _ _ hσ0 hσ1
  have ht1 : t' = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (stpsOps (rtPre R.pf (R.rd (s, segs)) 1)) := ht'
  have h21 : segStep (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen 0 p1).v (liftH G) s
      (V.start (liftH G) s).state (segs.getD 1 []) cr' t' = .ok (cr'', t'') := h2
  obtain ⟨seg0, root0, recs0, acc0, t40, hof0, -, hshape0, hrdi0, hpi0, hroot0, hs0, hcr', hread0⟩ :=
    cb_inc_run_of R hv G s segs hE 0 pin inc incG cx0 hσ0 (I.hgeo s.hdr) (I.hgt s.hdr)
      (fun cx k hk => (I.hgeomL s.hdr cx k hk).1) W hW cr cr' t t' ht h1
  obtain ⟨sg1, root1, ic1, oc1, t₂, bga, rs, acc, tM, tA, tH, -, hcanX1, hshape1, hrdi1, hpi1, hroot1, hbs1,
    -, hmv1, hpa1, hph1, hic1, -, hbo1, -, hread1⟩ :=
    cb_blk_run_of Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE 1 0 p1 hσ1 bp1 hgeo1
      cr' cr'' t' t'' ht1 h21
  subst hcr'
  subst hic1
  obtain ⟨hgood, -⟩ := R.accept (liftH G) s segs hE
  have hpart : R.pf.part 1 = p1 := rh_part_eq R.pf _ p1 hpi1
  have hpart0 : R.pf.part 0 = pin := rh_part_eq R.pf _ pin hpi0
  have hpd : RtPartOk Lq p1 (rtBlockData (Pk 0) 0 (digest s 0) (bRows (0 + 1)) (bLogN (0 + 1)) sg1) :=
    rk_forall₂_getElem? hgood.2.2.2 _ p1 _ hpi1 hrdi1
  have hplen : (rtBlockFrame 0 (digest s 0) (sg1.bRoot.getD zeroDig) (bRows (0 + 1)) (bLogN (0 + 1))
      ++ (Block.rootOps (Pk 0) sg1.core ++ Block.fullOps (Pk 0) 0 sg1.core.slots)).length = p1.pre := hpd.1
  have hgA : sg1.core.aOpen.groupVecs.length = p1.gA := hpd.2.2.1
  have hgH : sg1.core.hOpen.groupVecs.length = p1.gH := hpd.2.2.2.1
  have hgX : sg1.inOpen.groupVecs.length = p1.gX := hpd.2.2.2.2.1
  have hgd : sg1.bRoot.getD zeroDig = root1 := by rw [hroot1]; rfl
  have hd1 : ∀ j, j < sg1.core.slots.length → 1 ≤ (Block.slotShape (Pk 0) j).2.2 :=
    fun j hj => (bp1.hgeomL j (by rw [hshape1.1] at hj; exact hj)).1
  have htM := blockSlots_tr (liftH G) (Pk 0) sg1.core _ bga rs acc tM hbs1 hd1
  rw [bp1.hPm] at hmv1
  have htA := (rt_mask_tr bp1.tag bp1.S (liftH G) _ _ _ tM tA hmv1).1
  obtain ⟨hcA, hcH, hcI, -⟩ := bp1.hcnt (liftH G) sg1.core _ bga rs acc tM hbs1 hshape1.1
  have htH := (bp1.pA.tr () (liftH G) sg1.core.aRoot acc.claims.a sg1.core.aOpen tA tH hpa1 bp1.nA hcA).1
  have ht₂ := (bp1.pH.tr () (liftH G) sg1.core.hRoot (acc.claims.h ++ [(Pk 0).logupSumClaim]) sg1.core.hOpen tH t₂
    hph1 bp1.nH hcH).1
  set u := opsStps (rtBlockFrame 0 (digest s 0) (sg1.bRoot.getD zeroDig) (bRows (0 + 1)) (bLogN (0 + 1))
      ++ (Block.rootOps (Pk 0) sg1.core ++ Block.fullOps (Pk 0) 0 sg1.core.slots))
      ++ mStps p1.S sg1.core.maskOpen ++ pcsStps p1.wA p1.mA sg1.core.aOpen ++ pcsStps p1.wH p1.mH sg1.core.hOpen
    with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq R.pf R.rd hv G (s, segs) hgood 1 p1
    (rtBlockData (Pk 0) 0 (digest s 0) (bRows (0 + 1)) (bLogN (0 + 1)) sg1) hpi1 hrdi1 u
    (pcsStps p1.wX p1.mX sg1.inOpen) (by rw [huDef]; simp only [rtPartStps, rtBlockData, List.append_assoc])
  have hul : (stpsOps u).length = p1.oX := by
    rw [huDef, stpsOps_append, stpsOps_append, stpsOps_append, List.length_append, List.length_append,
      List.length_append, stpsOps_opsStps, stpsOps_mStps_length, stpsOps_pcsStps_length, stpsOps_pcsStps_length,
      hplen, hgA, hgH]
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hpre1 : runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
      (stpsOps (rtPre R.pf (R.rd (s, segs)) 1 ++ u)) = t₂ := by
    rw [ht₂, htH, htA, htM, huDef, hgd, hS1, hwA1, hmA1, hwH1, hmH1]
    simp only [stpsOps_append, stpsOps_opsStps, runOps_append, List.append_assoc]
  have hlen := rh_take_len key domain Lq R.pf R.rd G (s, segs) hgood 1 u tk
  rw [hul] at td trem hlen
  rw [hpre1] at td tctr
  have hmX70 : p1.mX = 70 := by rw [hmX1]; exact hX.hm U tag ogW16_okW.hm
  rw [hmX70, hwX1] at td tst
  have hpd0 : RtPartOk Lq pin (rtIncData (inc s.hdr) cx0 seg0) := rk_forall₂_getElem? hgood.2.2.2 _ pin _ hpi0 hrdi0
  have hgd0 : seg0.bRoot.getD zeroDig = root0 := by rw [hroot0]; rfl
  have hpre_eq := rs_incPre_eq (inc s.hdr) cx0 seg0 root0 hgd0
  obtain ⟨tk0, -, -, -, -⟩ := rtTr_part key domain Lq R.pf R.rd hv G (s, segs) hgood 0 pin
    (rtIncData (inc s.hdr) cx0 seg0) hpi0 hrdi0 (opsStps (rtIncData (inc s.hdr) cx0 seg0).pre) _ rfl
  rw [stpsOps_opsStps, hpd0.1, stpsOps_append, stpsOps_opsStps, hpre_eq] at tk0
  have hlpre0 : (stpsOps (rtPre R.pf (R.rd (s, segs)) 0)).length = R.pf.off 0 :=
    (rtPre_facts Lq R.pf _ hgood 0).2.1
  have hpre0 : 5 ≤ pin.pre := by
    rw [← hpd0.1, hpre_eq]
    simp only [List.length_append, rtIncFrame, List.length_cons, List.length_nil]
    omega
  have hlt0 : 0 < R.pf.parts.length := (List.getElem?_eq_some_iff.mp hpi0).1
  have hsucc : R.pf.off 1 = R.pf.off 0 + (R.pf.part 0).len := RtProf.off_succ R.pf 0 hlt0
  rw [hpart0] at hsucc
  have hle0 : R.pf.off 0 + pin.pre ≤ R.pf.off 1 + p1.oX := by
    rw [hsucc]
    simp only [RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hle1 : R.pf.off 1 + p1.pre ≤ R.pf.off 1 + p1.oX := by
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have habs : Block.absAt ((R.tr G (s, segs)).take (R.pf.off 1 + p1.oX)) (R.pf.off 0 + 2) = some root0.toList := by
    refine rs_absAt_run (R.tr G (s, segs)) (liftH G) _ _ _ (R.pf.off 0) _ _ 2 labB _ tk0 hlpre0 (by omega)
      (by omega) ?_
    rfl
  have hmem : root0 ∈ runRoots 26 (rxCoreOf sgeom) (rxRoots incG outcG sgeom Lb) (A.run G) := by
    rw [hrun]
    unfold runRoots
    refine List.mem_append_right _ ?_
    unfold rxRoots
    refine List.mem_append_left _ ?_
    refine List.mem_append_left _ ?_
    refine List.mem_append_left _ ?_
    show root0 ∈ rxStRoots (rtStageOf (incG s.hdr) (segs.getD 0 []))
    rw [hof0]
    show root0 ∈ [seg0.core.aRoot, seg0.core.hRoot, seg0.core.maskRoot, seg0.bRoot.getD zeroDig]
    rw [hgd0]
    simp
  obtain ⟨sg1', hso1, hdat1⟩ := rx_blk_seg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R G s segs hE
    1 0 p1 hσ1 sg1 hrdi1
  have hx1 : sg1'.inOpen = sg1.inOpen :=
    (rx_blockData_inj (Pk 0) 0 (digest s 0) (bRows (0 + 1)) (bLogN (0 + 1)) sg1' sg1 hdat1).2.2.2.2.2.2
  have hzo : sg1.inOpen.columns ∈ rxOpenings incG outcG sgeom Lb (A.run G) := by
    rw [hrun]
    unfold rxOpenings
    refine List.mem_append_right _ ?_
    rw [List.mem_map]
    refine ⟨0, List.mem_range.mpr (by norm_num), ?_⟩
    show ((rtSegOf (sgeom s 0) (segs.getD 1 [])).map (fun sg => sg.inOpen.columns)).getD []
      = sg1.inOpen.columns
    rw [hso1]
    show sg1'.inOpen.columns = sg1.inOpen.columns
    rw [hx1]
  have hx := rx_xokW tag Lq h64 key domain hs hL _ _ _ A G hXev (rkAt ogW16 pX.rows (R.pf.off 0 + 2)) _ sg1.inOpen
    root0 hmem habs hfit
    (rx_q_workW tag Lq h64 incG outcG sgeom Lb (rxCoreOf sgeom) A G sg1.inOpen.columns hzo 15 (by norm_num))
  have hcO := (I.hcnt s.hdr (liftH G) seg0.core _ recs0 acc0 t40 hs0 hshape0.1).2.2.2
  have hok := pX.hok s (liftH G) root0 (acc0.claims.out ++ acc.claims.inp) sg1.inOpen t₂ t'' hbo1
  rw [hX.htag, hX.hpt, hX.hlc'] at hok
  refine ⟨?_⟩
  rw [hpart]
  exact
    { tA := t₂
      tH := t''
      zo := sg1.inOpen
      c := R.pf.sqAt 1 + stpsSq u
      rs := rtPartsStps (R.pf.parts.drop (1 + 1)) ((R.rd (s, segs)).2.drop (1 + 1))
      prm := pX.prm
      ev := pX.ev
      cl := acc0.claims.out ++ acc.claims.inp
      root := root0
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hvpos := rfl
      haB := by
        have hr : (rkAt ogW16 pX.rows (R.pf.off 0 + 2)).rows = pX.rows := rfl
        rw [hgX, hr]
        simp only [RtPart.oBX]
        omega
      hlc := hX.hlc
      hqp := by rw [pX.hqp, hX.hQ]; rfl
      hnQ := by rw [pX.hnQ, hX.hQ]; rfl
      hnn := by rw [pX.hnn, hX.hN]; rfl
      hpow := by rw [pX.hnn]; exact pX.hpow
      hQ0 := ogW16_okW.hQ0
      hm := ogW16_okW.hm
      hspec := hX.hspec
      hok := hok
      hcnt := by rw [List.length_append, hcO, hcI]
      hrd := by
        show (rkAccInc W (R.pf.off 0 + 5) (R.pf.off 0 + (R.pf.part 0).pre)
            ((R.tr G (s, segs)).take (R.pf.off 1 + p1.oX))).claims.out
          ++ (rkAccBlk (Pk 0) (R.pf.off 1 + 5) (R.pf.off 1 + p1.pre)
            ((R.tr G (s, segs)).take (R.pf.off 1 + p1.oX))).claims.inp
          = acc0.claims.out ++ acc.claims.inp
        rw [hpart0, hread0 _ (rk_take_take_le _ _ _ hle0), hread1 _ (rk_take_take_le _ _ _ hle1)]
      hcan := hcanX1
      hcolX := hx }

/-- **THE TOP THEOREM'S `hopX1` AT PART `1` AT `ogW16`** (block `0`'s closing opening, `B_in`), in its own form. -/
theorem cb_hopX1_oneW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (Lb : ℕ) (hLb1 : 0 < Lb)
    (pin : RtPart) (inc : Hdr → IncV) (incG : Hdr → StageGeom) (cx0 : IncCtx) (I : RtInc Lq inc incG pin)
    (hσ0 : R.σs[0]? = some (rtIncSeg inc incG cx0 pin))
    (Win : List (TItem × Dig) → IncV) (hWin : Win ((R.tr G (s, segs)).take (R.pf.off 0 + pin.pre)) = inc s.hdr)
    (bp : ∀ k, RtBlk Lq (Pk k)) (pp : ℕ → RtPart)
    (hσb : ∀ k, k < Lb → R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k (pp k)))
    (hgeo : ∀ s k, (sgeom s k).g = (Pk k).geom)
    (hS : ∀ k, (pp k).S = (bp k).S) (hwA : ∀ k, (pp k).wA = (bp k).nA + (bp k).pA.rows)
    (hmA : ∀ k, (pp k).mA = (bp k).pA.m) (hwH : ∀ k, (pp k).wH = (bp k).nH + (bp k).pH.rows)
    (hmH : ∀ k, (pp k).mH = (bp k).pH.m)
    (pXk : ∀ k, RtPcs (fun (s : ClsStmt Hdr) H root cl o t => bndOpen H s k root cl o t))
    (hXk : ∀ k, RkPcsAt U tag ogW16 (pXk k))
    (hwX0 : (pp 0).wX = I.nOut + (bp 0).nIn + (pXk 0).rows) (hmX0 : (pp 0).mX = (pXk 0).m)
    (hfitXk : ∀ k, 8 * (pXk k).rows ≤ Lq)
    (base : ℕ → RkPart K Lq) (din : RxMAH) (dblk : ℕ → RxMAH) (dout : RxMAH)
    (hgX1 : (base 1).gX = rkAt ogW16 (pXk 0).rows (R.pf.off 0 + 2)) (hnX1 : (base 1).nX = I.nOut + (bp 0).nIn)
    (Wout : List (TItem × Dig) → OutcV) (rdx : List UInt8 → Option Dig)
    (outcG : Hdr → StageGeom) (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hXev : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G) :
    EbXW U tag Lq h64 key domain hs hL rdx 1 (rtW R.pf.sqs) ((rxPs base Lb din dblk dout) 1).gX
      ((rxPs base Lb din dblk dout) 1).nX
      (fun hdr => rkPend (rxAcc Win Wout Pk R.pf Lb) 1 hdr ++ ((rxAcc Win Wout Pk R.pf Lb) 1 hdr).claims.inp)
      (R.pf.off 1 + (R.pf.part 1).oX) (R.pf.off 1 + (R.pf.part 1).oBX)
      (R.pf.off 1 + (R.pf.part 1).oX + (((rxPs base Lb din dblk dout) 1).nX
        + ((rxPs base Lb din dblk dout) 1).gX.rows)) (A.runLog G).2 G (R.tr G (s, segs)) := by
  obtain ⟨w⟩ := cb_inc_opXW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE
    pin inc incG cx0 I hσ0 Win hWin (bp 0) (pp 0) (hσb 0 hLb1) (fun s => hgeo s 0) (hS 0) (hwA 0) (hmA 0) (hwH 0)
    (hmH 0) (pXk 0) (hXk 0) hwX0 hmX0 outcG Lb A hrun hXev (hfitXk 0)
  have hP : rxPs base Lb din dblk dout 1 = rxSet (base 1) (dblk 0) := rxPs_blk _ _ _ _ _ 0 hLb1
  have hg : ((rxPs base Lb din dblk dout) 1).gX = rkAt ogW16 (pXk 0).rows (R.pf.off 0 + 2) := by
    rw [hP]
    exact hgX1
  have hn : ((rxPs base Lb din dblk dout) 1).nX = I.nOut + (bp 0).nIn := by
    rw [hP]
    exact hnX1
  show Nonempty (RhOpW U tag Lq h64 key domain hs hL _ _ _ _ _ _ _ _ _ _)
  rw [hg, hn]
  refine ⟨{ w with hrd := ?_ }⟩
  have hA1 : rxAcc Win Wout Pk R.pf Lb 1 = rkAccBlk (Pk 0) (R.pf.off 1 + 5) (R.pf.off 1 + (R.pf.part 1).pre) :=
    rxAcc_blk _ _ _ _ _ 0 hLb1
  show (rxAcc Win Wout Pk R.pf Lb 0 _).claims.out ++ (rxAcc Win Wout Pk R.pf Lb 1 _).claims.inp = w.cl
  rw [hA1]
  exact w.hrd

/-- **THE TOP THEOREM'S `hopX1` AT PART `Lb + 1` AT `ogW16`** (stage OUT-C's closing opening, `B_out`), in its own
form. -/
theorem cb_hopX1_lastW (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (Lb : ℕ) (hLb1 : 0 < Lb)
    (hLb : Lb ≤ 26) (bp : ∀ k, RtBlk Lq (Pk k)) (pp : ℕ → RtPart)
    (hσb : ∀ k, k < Lb → R.σs[k + 1]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k (pp k)))
    (hgeo : ∀ s k, (sgeom s k).g = (Pk k).geom)
    (pout : RtPart) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom) (Oout : RtOutc Lq outc outcG pout)
    (hσo : R.σs[Lb + 1]? = some (rtOutcSeg outc outcG pout))
    (Wout : List (TItem × Dig) → OutcV)
    (hWout : Wout ((R.tr G (s, segs)).take (R.pf.off (Lb + 1) + pout.pre)) = outc s.hdr s.verdict)
    (hOX : RkPcsAt U tag ogW16 Oout.pX) (hwXo : ∀ k, k + 1 = Lb → pout.wX = (bp k).nOut + Oout.nIn + Oout.pX.rows)
    (hfitXo : 8 * Oout.pX.rows ≤ Lq)
    (base : ℕ → RkPart K Lq) (din : RxMAH) (dblk : ℕ → RxMAH) (dout : RxMAH)
    (hgXo : ∀ k, k + 1 = Lb → (base (k + 1 + 1)).gX = rkAt ogW16 Oout.pX.rows (R.pf.off (k + 1) + 2))
    (hnXo : ∀ k, k + 1 = Lb → (base (k + 1 + 1)).nX = (bp k).nOut + Oout.nIn)
    (Win : List (TItem × Dig) → IncV) (rdx : List UInt8 → Option Dig)
    (incG : Hdr → StageGeom) (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hrun : A.run G = (s, segs))
    (hXev : ¬ EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G) :
    EbXW U tag Lq h64 key domain hs hL rdx (Lb + 1) (rtW R.pf.sqs) ((rxPs base Lb din dblk dout) (Lb + 1)).gX
      ((rxPs base Lb din dblk dout) (Lb + 1)).nX
      (fun hdr => rkPend (rxAcc Win Wout Pk R.pf Lb) (Lb + 1) hdr
        ++ ((rxAcc Win Wout Pk R.pf Lb) (Lb + 1) hdr).claims.inp)
      (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oX) (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oBX)
      (R.pf.off (Lb + 1) + (R.pf.part (Lb + 1)).oX + (((rxPs base Lb din dblk dout) (Lb + 1)).nX
        + ((rxPs base Lb din dblk dout) (Lb + 1)).gX.rows)) (A.runLog G).2 G (R.tr G (s, segs)) := by
  obtain ⟨k, rfl⟩ : ∃ k, Lb = k + 1 := ⟨Lb - 1, by omega⟩
  obtain ⟨w⟩ := cb_outc_opXW U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE k
    (by omega) (bp k) (pp k) pout (hσb k (by omega)) outc outcG Oout hσo (fun s => hgeo s k) Wout hWout hOX
    (hwXo k rfl) incG A hrun hXev hfitXo
  have hP : rxPs base (k + 1) din dblk dout (k + 1 + 1) = rxSet (base (k + 1 + 1)) dout := rxPs_out _ _ _ _ _
  have hg : ((rxPs base (k + 1) din dblk dout) (k + 1 + 1)).gX = rkAt ogW16 Oout.pX.rows (R.pf.off (k + 1) + 2) := by
    rw [hP]
    exact hgXo k rfl
  have hn : ((rxPs base (k + 1) din dblk dout) (k + 1 + 1)).nX = (bp k).nOut + Oout.nIn := by
    rw [hP]
    exact hnXo k rfl
  show Nonempty (RhOpW U tag Lq h64 key domain hs hL _ _ _ _ _ _ _ _ _ _)
  rw [hg, hn]
  refine ⟨{ w with hrd := ?_ }⟩
  have hAk : rxAcc Win Wout Pk R.pf (k + 1) (k + 1)
      = rkAccBlk (Pk k) (R.pf.off (k + 1) + 5) (R.pf.off (k + 1) + (R.pf.part (k + 1)).pre) :=
    rxAcc_blk _ _ _ _ _ k (by omega)
  have hAo : rxAcc Win Wout Pk R.pf (k + 1) (k + 1 + 1)
      = rkAccOutc Wout (R.pf.off (k + 1 + 1) + 2) (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).pre) :=
    rxAcc_out _ _ _ _ _
  show (rxAcc Win Wout Pk R.pf (k + 1) (k + 1) _).claims.out
      ++ (rxAcc Win Wout Pk R.pf (k + 1) (k + 1 + 1) _).claims.inp = w.cl
  rw [hAk, hAo]
  exact w.hrd

end CloseBW

/-! ## 4. Combined W16 + Endpoint bad event (`BadEvW16`) -/

section BadW16

/-- **Combined W16R2 + Endpoint Merkle extraction bad event**: either W16R2's run-level Merkle extraction event
(`280 280 256 15 15 12 26` with `rxVxW`) or the verbatim input-endpoint checked extraction event `exEvIn` occurs. -/
def BadEvW16 (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) {Hdr : Type}
    (incG outcG : Hdr → StageGeom) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom) (Lb : ℕ)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (G : QB Lq → Dig) : Prop :=
  EvXR tag Lq h64 (chainEncB key domain hs Lq hL) 280 280 256 15 15 12 26 (rxCoreOf sgeom)
      (rxVxW tag Lq h64 incG outcG sgeom Lb) (rxRoots incG outcG sgeom Lb) A G
    ∨ exEvIn tag Lq h64 key domain hs hL incG outcG sgeom Lb A G

/-- **Probability bound for `BadEvW16`**: at most `εxRun q + εxRun q` for every `q`-bounded adversary. -/
theorem badEvW16_le (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) {Hdr : Type}
    (incG outcG : Hdr → StageGeom) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom) (Lb : ℕ) (q : ℕ)
    (A : OC (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (hA : A.Bounded q) :
    prH (BadEvW16 tag Lq h64 key domain hs hL incG outcG sgeom Lb A) ≤ εxRun q + εxRun q :=
  (prH_or_le _ _).trans (add_le_add
    (hEx_w16r2 tag Lq h64 (chainEncB key domain hs Lq hL) (rxCoreOf sgeom) (rxVxW tag Lq h64 incG outcG sgeom Lb)
      628320 (rxVxW_bounded tag Lq h64 incG outcG sgeom Lb) rxVxW_le (rxRoots incG outcG sgeom Lb) 35
      (rxRoots_length incG outcG sgeom Lb) rxRoots_le q A hA)
    (exEvIn_le tag Lq h64 key domain hs hL incG outcG sgeom Lb q A hA))

/-- **`u126` form of `εxRun q + εxRun q`**, matching `eb_bud_w16u1`'s extra-event constant
`(2 ^ 16 + 2 ^ 18) + (2 ^ 16 + 2 ^ 18)`. -/
theorem badEvW16_u126 (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) :
    εxRun q + εxRun q ≤ u126 q ((2 ^ 16 + 2 ^ 18) + (2 ^ 16 + 2 ^ 18)) :=
  (add_le_add (εxRun_le q hq) (εxRun_le q hq)).trans_eq (u126_add q _ _)

end BadW16

end ZK60.ProtocolClassify
