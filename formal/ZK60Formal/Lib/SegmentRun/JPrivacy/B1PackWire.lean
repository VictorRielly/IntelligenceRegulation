/-
Route (b1), D110: the block tower wire on honest openings meets every wire premise of `B1FrontDec.decode_reaskOk`.

When the prover's first-rung encoder (`QLFirstW.firstEncodeOC`) succeeds on honest openings of the A and the H trees,
its bytes are the first-rung framing of the two honest compact wires (`B1Pack.firstEncodeR_some`,
`B1Pack.packCandidate_hcW`). The verifier re-run decodes the block tower `QLTowerB.blockBytes b tail`:

* `hcT` (the compact wire after its position header), `hcW_split`, **`payloadExtent_hcT`** (the decoder's payload
  extent is the length of `hcT`);
* **`decodeHeader_hcW`**: the first-rung header decode of the framing returns the W2 root, the fold, the position
  header, the positions and the two `hcT` tails;
* `blockBytes_frame` (the tower magic, the `u32` length, the first rung);
* **`decode_reaskOk_enc`**: `hD` of `B1TOCBlock.honest_towerVerifyT` from the encoder's success, the honest openings and
  the producer's length guard (no wire premise left).

Fixture: the header decode of a one-position framing; failure control: a framing with a wrong magic is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Pack
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTowerB
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockTower

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1PackWire

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns sortedUnique_exact)
open ZK60.Lib.SegmentRun.JHonest.BlockFirstWire (magic payloadExtent)
open ZK60.Lib.SegmentRun.JHonest.TowerWire (rdTake_app rdDig_app rdManyO_enc rdIndex_enc rdFold_enc)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockWire (magic_length foldBytes_length)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockTree (header_length)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockTower (rdU32_le4 towerMagic_length)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockExtent (payloadExtent_eq nodup_eraseDups nodup_selectedAt peMiss_selectedAt
  sum_list_range flatMap_dig_length)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (firstEncodeR)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstEncodeOC firstEncodeOC_run firstDecodeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (blockBytes)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (encodeSuffix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (ReaskOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (payB payB_length hcW frB sibB expPs)
open ZK60.Lib.SegmentRun.JPrivacy.B1FrontDec (decode_reaskOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1Pack (packCandidate_hcW firstEncodeR_some limit_of_packCandidate)
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private sortedUnique missingSiblings packCandidate from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private selectedAt from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
open private geometry plainRecord foldBytes wellSized decodeHeader
  from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

variable {L : ℕ}

/-! ## 1. The compact wire's tail and its extent -/

/-- The honest compact wire after its position header. -/
def hcT (D : Columns) (positions : List ℕ) (enc : List (Array Fp)) (salts : ℕ → Dig) (lv : List (Array Dig)) :
    List UInt8 :=
  (sortedUnique positions).flatMap (payB enc salts) ++ frB lv positions 0 D.depth

theorem hcW_split (D : Columns) (positions : List ℕ) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (lv : List (Array Dig)) :
    hcW D positions enc salts lv = positions.flatMap (le64 ∘ UInt64.ofNat) ++ hcT D positions enc salts lv := rfl

theorem frB_length (lv : List (Array Dig)) (ps : List ℕ) (n : ℕ) :
    (frB lv ps 0 n).length = 32 * ∑ j ∈ Finset.range n, (missingSiblings (selectedAt ps (0 + j))).length := by
  unfold frB
  rw [← List.range_eq_range', List.length_flatMap, ← sum_list_range, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  unfold sibB
  rw [Nat.zero_add]
  have h := flatMap_dig_length ((missingSiblings (selectedAt ps l)).map fun k => (lv.getD l #[])[k]?.getD zeroDig)
  rw [List.flatMap_map, List.length_map] at h
  exact h

theorem flatMap_payB_length (enc : List (Array Fp)) (salts : ℕ → Dig) :
    ∀ sel : List ℕ, (sel.flatMap (payB enc salts)).length = sel.length * (8 * enc.length + 32)
  | [] => by simp
  | i :: is => by
    rw [List.flatMap_cons, List.length_append, payB_length, flatMap_payB_length enc salts is, List.length_cons]
    ring

/-- **The decoder's payload extent is the length of the honest tail.** -/
theorem payloadExtent_hcT (g : Shp) (positions : List ℕ) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (lv : List (Array Dig)) (hrows : enc.length = g.lanes) :
    payloadExtent g positions = (hcT (geometry g) positions enc salts lv).length := by
  have hperm0 : positions.eraseDups.Perm (selectedAt positions 0) := by
    refine (List.perm_ext_iff_of_nodup (nodup_eraseDups _ _ le_rfl) (nodup_selectedAt positions 0)).mpr fun x => ?_
    rw [List.mem_eraseDups]
    show x ∈ positions ↔ x ∈ sortedUnique positions
    rw [(sortedUnique_exact _).2]
  unfold hcT
  rw [payloadExtent_eq, List.length_append, flatMap_payB_length, frB_length, hrows,
    peMiss_selectedAt positions g.codeLog 0 _ hperm0, hperm0.length_eq]
  have h0 : selectedAt positions 0 = sortedUnique positions := rfl
  have hd : (geometry g).depth = g.codeLog := rfl
  simp only [h0, hd, Nat.zero_add]
  ring

/-! ## 2. The first-rung header decode -/

/-- **The first-rung header decode of the framing** returns the W2 root, the fold, the position header, the positions
and the two honest tails. -/
theorem decodeHeader_hcW (Gf : FirstGeo) (hc : Gf.a.checks = Gf.h.checks) (hcl : Gf.a.codeLog ≤ 64)
    (w2 : Dig) (f : FoldP) (hm : canon f.maskSum = true) (hr : ∀ m ∈ f.rounds, canon m.1 = true ∧ canon m.2 = true)
    (hk : f.rounds.length = Gf.k) (ps : List ℕ) (hlen : ps.length = Gf.a.checks)
    (hB : ∀ q ∈ ps, q < Gf.a.domain)
    (encA encH : List (Array Fp)) (saltsA saltsH : ℕ → Dig) (lvA lvH : List (Array Dig))
    (hrA : encA.length = Gf.a.lanes) (hrH : encH.length = Gf.h.lanes) :
    decodeHeader Gf (magic ++ w2.toList ++ foldBytes f ++ hcW (geometry Gf.a) ps encA saltsA lvA ++
        (hcW (geometry Gf.h) ps encH saltsH lvH).drop (Gf.a.checks * 8)) =
      some (w2, f, ps.flatMap (le64 ∘ UInt64.ofNat), ps, hcT (geometry Gf.a) ps encA saltsA lvA,
        hcT (geometry Gf.h) ps encH saltsH lvH) := by
  set hdr := ps.flatMap (le64 ∘ UInt64.ofNat) with hhdr
  set tA := hcT (geometry Gf.a) ps encA saltsA lvA
  set tH := hcT (geometry Gf.h) ps encH saltsH lvH
  have hhl : hdr.length = Gf.a.checks * 8 := by rw [hhdr, header_length, hlen, mul_comm]
  have hdrop : (hcW (geometry Gf.h) ps encH saltsH lvH).drop (Gf.a.checks * 8) = tH := by
    rw [hcW_split, ← hhdr, ← hhl, List.drop_left]
  rw [hdrop, hcW_split, ← hhdr]
  have hbR : magic ++ w2.toList ++ foldBytes f ++ (hdr ++ tA) ++ tH =
      magic ++ (w2.toList ++ (foldBytes f ++ (hdr ++ (tA ++ tH)))) := by
    simp only [List.append_assoc]
  have r1 := rdTake_app magic (w2.toList ++ (foldBytes f ++ (hdr ++ (tA ++ tH))))
  rw [magic_length] at r1
  have r2 := rdDig_app w2 (foldBytes f ++ (hdr ++ (tA ++ tH)))
  have r3 : rdFold Gf.k (foldBytes f ++ (hdr ++ (tA ++ tH))) = some (f, hdr ++ (tA ++ tH)) := by
    have := rdFold_enc f hm hr (hdr ++ (tA ++ tH))
    rw [hk] at this
    exact this
  have r4 := rdTake_app hdr (tA ++ tH)
  rw [hhl] at r4
  have r5 : rdMany (rdIndex Gf.a.cols) Gf.a.checks hdr = some (ps, []) := by
    have := rdManyO_enc (rdIndex Gf.a.cols) (le64 ∘ UInt64.ofNat) (fun q => q < 2 ^ Gf.a.cols.depth)
      (fun x hx r => rdIndex_enc Gf.a.cols x hx hcl r) ps (fun q hq => hB q hq) []
    rw [List.append_nil, hlen] at this
    exact this
  have r6 := rdTake_app tA tH
  rw [← payloadExtent_hcT Gf.a ps encA saltsA lvA hrA] at r6
  have r7 := rdTake_app tH []
  rw [List.append_nil, ← payloadExtent_hcT Gf.h ps encH saltsH lvH hrH] at r7
  have hg0 : (guard (Gf.a.checks = Gf.h.checks) : Option Unit) = some () := by rw [guard, if_pos hc]; rfl
  have hgm : (guard (magic = magic) : Option Unit) = some () := by rw [guard, if_pos rfl]; rfl
  have hgn : (guard (([] : List UInt8) = []) : Option Unit) = some () := by rw [guard, if_pos rfl]; rfl
  unfold decodeHeader
  rw [hbR]
  simp only [Option.bind_eq_bind]
  rw [hg0]
  dsimp only [Option.bind_some]
  rw [r1]
  dsimp only [Option.bind_some]
  rw [hgm]
  dsimp only [Option.bind_some]
  rw [r2]
  dsimp only [Option.bind_some]
  rw [r3]
  dsimp only [Option.bind_some]
  rw [r4]
  dsimp only [Option.bind_some]
  rw [r5]
  dsimp only [Option.bind_some]
  rw [hgn]
  dsimp only [Option.bind_some]
  rw [r6]
  dsimp only [Option.bind_some]
  rw [r7]
  dsimp only [Option.bind_some]
  rw [hgn]
  rfl

/-! ## 3. The tower framing -/

/-- **The block tower's framing**: the magic, the first rung's length, the first rung. -/
theorem blockBytes_frame (b : List UInt8) (hb : b.length < 2 ^ 32) (tail : LaterTail) :
    rdTake 8 (blockBytes b tail) = some (towerMagic, leBytes 4 b.length ++ (b ++ encodeSuffix tail)) ∧
      ZK60.B6b.TowerExec.rdU32 (leBytes 4 b.length ++ (b ++ encodeSuffix tail)) =
        some (b.length, b ++ encodeSuffix tail) ∧
      rdTake b.length (b ++ encodeSuffix tail) = some (b, encodeSuffix tail) := by
  refine ⟨?_, rdU32_le4 b.length hb _, rdTake_app b _⟩
  have h1 := rdTake_app towerMagic (leBytes 4 b.length ++ (b ++ encodeSuffix tail))
  rw [towerMagic_length] at h1
  unfold blockBytes
  rw [List.append_assoc, List.append_assoc]
  exact h1

/-! ## 4. The decode re-run on the encoder's own bytes -/

section Comb

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- The encoder's records of one side, as (position, column) pairs. -/
theorem flatMap_records (cs : List OldCol) (side : OldCol → Col) :
    cs.flatMap (fun o => plainRecord o.pos (side o)) =
      (cs.map fun o => (o.pos, side o)).flatMap (fun x => plainRecord x.1 x.2) := by
  rw [List.flatMap_map]

/-- The opened words of an honest column are canonical when the encoder's size guard passed. -/
theorem canon_of_wellSized (enc : List (Array Fp)) (salts : ℕ → Dig) (s : Shp) (lv : List (Array Dig)) (pos : ℕ)
    (col : Col) (ho : OpenOk enc salts s lv pos col) (hw : wellSized s pos col = true) :
    ∀ row ∈ enc, (vget row pos).Canon := by
  intro row hrow
  unfold wellSized at hw
  rw [Bool.and_eq_true, List.all_eq_true] at hw
  have hmem : vget row pos ∈ col.words := by
    rw [ho.2.1]
    exact List.mem_map_of_mem hrow
  have h := of_decide_eq_true (hw.2 _ hmem)
  exact UInt64.lt_iff_toNat_lt.mp h

theorem sizes_of_wellSized (s : Shp) (pos : ℕ) (col : Col) (hw : wellSized s pos col = true) :
    col.path.length = s.codeLog := by
  unfold wellSized at hw
  rw [Bool.and_eq_true] at hw
  exact (of_decide_eq_true hw.1).2.2

theorem codeLog_le_of_limit (s : Shp) (lim : ℕ)
    (h : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit s.checks s.lanes s.codeLog = .ok lim) :
    s.codeLog ≤ 64 := by
  unfold ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit at h
  split_ifs at h with h1
  omega

/-- **`hD` of the block verifier re-run, on the prover's own bytes**: when the first-rung encoder succeeded on honest
openings of the A and the H tree (and the producer's length guard passed), the re-run's decode of the block tower
re-asks the A tree's leaves and nodes, then the H tree's. -/
theorem decode_reaskOk_enc (G : QB L → Dig) (tags : Role → MTag) (Gf : FirstGeo) (Gm : LaterGeo) (aRoot hRoot : Dig)
    (p : FirstRungP) (b : List UInt8) (henc : (firstEncodeOC lo tags Gf aRoot hRoot p).run G = some b)
    (hb : b.length < 2 ^ 32) (tail : LaterTail)
    (encA encH : List (Array Fp)) (saltsA saltsH : ℕ → Dig) (c : ℕ)
    (hcA : ∀ i < Gf.a.domain, (OC.queries G (leafF lo (tags Gf.a.role) encA saltsA i)).length = c)
    (hcH : ∀ i < Gf.h.domain, (OC.queries G (leafF lo (tags Gf.h.role) encH saltsH i)).length = c) (h64 : 64 ≤ L)
    (offA offH : ℕ) (log : List (QB L))
    (hlogA : ∀ x q, (OC.queries G (treeOC lo (tags Gf.a.role) Gf.a encA saltsA))[x]? = some q →
      log[offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries G (treeOC lo (tags Gf.h.role) Gf.h encH saltsH))[x]? = some q →
      log[offH + x]? = some q)
    (hrA : encA.length = Gf.a.lanes) (hrH : encH.length = Gf.h.lanes)
    (hok : ∀ o ∈ p.cols,
      OpenOk encA saltsA Gf.a ((treeOC lo (tags Gf.a.role) Gf.a encA saltsA).run G) o.pos o.a ∧
        OpenOk encH saltsH Gf.h ((treeOC lo (tags Gf.h.role) Gf.h encH saltsH).run G) o.pos o.h) :
    ReaskOk G (expPs c Gf.a.domain offA ((treeOC lo (tags Gf.a.role) Gf.a encA saltsA).run G) (p.cols.map (·.pos))
          Gf.a.codeLog ++
        expPs c Gf.h.domain offH ((treeOC lo (tags Gf.h.role) Gf.h encH saltsH).run G) (p.cols.map (·.pos))
          Gf.h.codeLog)
      (jcDecTowerOC Gm (firstDecodeOC lo tags Gf aRoot hRoot) (blockBytes b tail)) log := by
  set lvA := (treeOC lo (tags Gf.a.role) Gf.a encA saltsA).run G
  set lvH := (treeOC lo (tags Gf.h.role) Gf.h encH saltsH).run G
  rw [firstEncodeOC_run] at henc
  obtain ⟨g1, g2, g3, a, hh, hpA, hpH, -, hbeq⟩ := firstEncodeR_some lr (liftH G) tags Gf aRoot hRoot p b henc
  obtain ⟨limA, hLimA⟩ := limit_of_packCandidate _ _ _ hpA
  obtain ⟨limH, hLimH⟩ := limit_of_packCandidate _ _ _ hpH
  have hLimA' : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit Gf.a.checks Gf.a.lanes Gf.a.codeLog =
      .ok limA := hLimA
  have hLimH' : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit Gf.h.checks Gf.h.lanes Gf.h.codeLog =
      .ok limH := hLimH
  rw [List.all_eq_true] at g3
  have hws : ∀ o ∈ p.cols, wellSized Gf.a o.pos o.a = true ∧ wellSized Gf.h o.pos o.h = true := fun o ho =>
    Bool.and_eq_true _ _ ▸ g3 o ho
  set ps := p.cols.map (·.pos) with hps
  have hpsA : (p.cols.map fun o => (o.pos, o.a)).map Prod.fst = ps := by rw [List.map_map]; rfl
  have hpsH : (p.cols.map fun o => (o.pos, o.h)).map Prod.fst = ps := by rw [List.map_map]; rfl
  have hcA' := packCandidate_hcW encA saltsA Gf.a lvA limA hLimA' hrA (p.cols.map fun o => (o.pos, o.a))
    (by rw [List.length_map]; exact g1.2.1) fun x hx => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
      exact ⟨(hok o ho).1, sizes_of_wellSized _ _ _ (hws o ho).1⟩
  have hcH' := packCandidate_hcW encH saltsH Gf.h lvH limH hLimH' hrH (p.cols.map fun o => (o.pos, o.h))
    (by rw [List.length_map, g1.2.1, g1.1]) fun x hx => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
      exact ⟨(hok o ho).2, sizes_of_wellSized _ _ _ (hws o ho).2⟩
  rw [← flatMap_records, hpsA, hpA] at hcA'
  rw [← flatMap_records, hpsH, hpH] at hcH'
  cases hcA'
  cases hcH'
  have hm : canon p.fold.maskSum = true := (Bool.and_eq_true _ _ ▸ g2).1
  have hr : ∀ m ∈ p.fold.rounds, canon m.1 = true ∧ canon m.2 = true := by
    intro m hm'
    have h2 := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ g2).2 m hm'
    obtain ⟨x, y⟩ := m
    exact Bool.and_eq_true _ _ ▸ h2
  have hB : ∀ q ∈ ps, q < Gf.a.domain := fun q hq => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
    exact (hok o ho).1.1
  have hBH : ∀ q ∈ ps, q < Gf.h.domain := fun q hq => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
    exact (hok o ho).2.1
  have hlen : ps.length = Gf.a.checks := by rw [hps, List.length_map]; exact g1.2.1
  have hdr := decodeHeader_hcW Gf g1.1 (codeLog_le_of_limit Gf.a limA hLimA') p.w2Root p.fold hm hr g1.2.2 ps hlen hB
    encA encH saltsA saltsH lvA lvH hrA hrH
  rw [← hbeq] at hdr
  obtain ⟨f1, f2, f3⟩ := blockBytes_frame b hb tail
  refine decode_reaskOk lo G tags Gf Gm aRoot hRoot (blockBytes b tail) towerMagic _ b.length _ b _ f1 rfl f2 f3
    p.w2Root p.fold _ ps _ _ hdr encA encH saltsA saltsH c hcA hcH h64 offA offH log hlogA hlogH ps hlen
    (by rw [hlen, g1.1]) hB hBH hrA hrH ?_ ?_ (hcW_split _ _ _ _ _).symm (hcW_split _ _ _ _ _).symm
  · intro i hi row hrow
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    exact canon_of_wellSized encA saltsA Gf.a lvA o.pos o.a (hok o ho).1 (hws o ho).1 row hrow
  · intro i hi row hrow
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    exact canon_of_wellSized encH saltsH Gf.h lvH o.pos o.h (hok o ho).2 (hws o ho).2 row hrow

end Comb

/-! ## 5. Fixture and failure control -/

section NonVac

/-- The empty fold. -/
def b1PkFold : FoldP := ⟨⟨Fp.new 0, Fp.new 0⟩, []⟩

/-- A one-position geometry: A and H of one check over a depth-0 tree. -/
def b1PkGeo : FirstGeo := ⟨⟨.a, 1, 1, 0, 1, 0⟩, ⟨.h, 0, 1, 0, 1, 0⟩, ⟨.w2, 1, 1, 0, 1, 0⟩⟩

/-- **Fixture**: the header decode of the honest framing at one position (depth-0 trees, empty levels) returns the
position header and the two tails; every premise of `decodeHeader_hcW` is met. -/
theorem nv_decode :
    decodeHeader b1PkGeo (magic ++ zeroDig.toList ++ foldBytes b1PkFold ++
        hcW (geometry b1PkGeo.a) [0] [#[Fp.new 1]] (fun _ => zeroDig) [] ++
        (hcW (geometry b1PkGeo.h) [0] [#[Fp.new 1], #[Fp.new 1]] (fun _ => zeroDig) []).drop
          (b1PkGeo.a.checks * 8)) =
      some (zeroDig, b1PkFold, [0].flatMap (le64 ∘ UInt64.ofNat), [0],
        hcT (geometry b1PkGeo.a) [0] [#[Fp.new 1]] (fun _ => zeroDig) [],
        hcT (geometry b1PkGeo.h) [0] [#[Fp.new 1], #[Fp.new 1]] (fun _ => zeroDig) []) :=
  decodeHeader_hcW b1PkGeo rfl (by decide) zeroDig b1PkFold (by decide) (fun _ h => by simp [b1PkFold] at h) (by decide) [0] rfl
    (fun q hq => by rw [List.mem_singleton] at hq; subst hq; decide) _ _ _ _ [] [] rfl rfl

/-- **Failure control**: bytes that do not start with the first-rung magic are refused. -/
theorem nv_decode_fail : decodeHeader b1PkGeo (List.replicate 8 0) = none := by
  decide +kernel

/-- **Non-vacuity**: the honest one-position framing decodes; a wrong magic is refused. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = [0]
  honestAccepts ps := (∃ r, decodeHeader b1PkGeo (magic ++ zeroDig.toList ++ foldBytes b1PkFold ++
        hcW (geometry b1PkGeo.a) ps [#[Fp.new 1]] (fun _ => zeroDig) [] ++
        (hcW (geometry b1PkGeo.h) ps [#[Fp.new 1], #[Fp.new 1]] (fun _ => zeroDig) []).drop
          (b1PkGeo.a.checks * 8)) = some r) ∧ decodeHeader b1PkGeo (List.replicate 8 0) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[0], rfl, ⟨_, nv_decode⟩, nv_decode_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1PackWire

