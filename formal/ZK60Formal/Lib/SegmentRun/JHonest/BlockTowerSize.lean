/-
The installed /2 block tower's byte length is bounded by public shape constants.

The block writer (`BlockWire.encodeInstalledJBlock`) refuses a tower that is empty or longer than
`BlockWire.blockTowerCap = 2^20` bytes. Here the bound is derived from the tower's own reader: every reader of the tower
wire consumes a number of bytes fixed (or bounded) by the geometry, so any byte string the tower verifier accepts is
at most a closed function of the public shapes.

1. `ReadsAtMost rd n`: the reader `rd` consumes at most `n` bytes. Proved for every reader of `B6bTowerExec`'s tower wire
   (`rdTake`, `rdDig`, `rdU64`, `rdU32`, `rdWord`, `rdExt`, `rdMany`, `rdIndex`, `rdBody`, `rdFold`, `rdOpened`,
   `rdLater`, `rdBaseCol`, `rdBase`, `rdTail`).
2. `decodeTower_length_le`: an accepted tower wire is at most `12 + F + tailMax G`, where `F` bounds the first rung's
   accepted bytes; `firstDecode_length_le`: the compact first rung (`BlockFirstWire.decode`) accepts at most
   `firstMax G` bytes (`payloadExtent_le`: the retained payload of `n` positions is at most `payMax`).
3. `towerStep_length`: whenever the installed block verifier's compact step (`towerStep`) accepts a tower, its length is
   positive and at most `towerJMax`; `towerJMax_le_cap`: `towerJMax ≤ 2^20` (evaluated on the closed J shapes).
4. Non-vacuity: a small tower wire is accepted and meets the bound; failure fixture: one trailing byte is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBackend
import ZK60Formal.Lib.SegmentRun.JHonest.BlockWire
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.BlockTowerSize

open ZK60.Exec ZK60.B6b.TowerExec
open private sibling from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

/-! ## 1. Readers consume bounded byte counts -/

/-- The reader `rd` consumes at most `n` bytes. -/
def ReadsAtMost {α : Type} (rd : Rd α) (n : ℕ) : Prop :=
  ∀ b x r, rd b = some (x, r) → b.length ≤ n + r.length

theorem rdTake_eq (n : ℕ) (b x r : List UInt8) (h : rdTake n b = some (x, r)) :
    x.length = n ∧ b.length = n + r.length := by
  unfold rdTake at h
  by_cases hn : n ≤ b.length
  · rw [ite_eq_left hn] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [List.length_take, List.length_drop]
    omega
  · rw [ite_eq_right hn] at h
    cases h

theorem rdTake_at_most (n : ℕ) : ReadsAtMost (rdTake n) n := fun b x r h =>
  (rdTake_eq n b x r h).2.le

theorem rdDig_at_most : ReadsAtMost rdDig 32 := by
  intro b x r h
  unfold rdDig at h
  split at h
  · rename_i d r' hr
    obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.mp h
    have he : r' = r := by simpa using congrArg Prod.snd hy
    subst he
    exact rdTake_at_most 32 b d r' hr
  · cases h

theorem rdU64_at_most : ReadsAtMost rdU64 8 := by
  intro b x r h
  unfold rdU64 at h
  obtain ⟨⟨y, r'⟩, hy, he⟩ := Option.map_eq_some_iff.mp h
  have hr : r' = r := by simpa using congrArg Prod.snd he
  subst hr
  exact rdTake_at_most 8 b y r' hy

theorem rdU32_at_most : ReadsAtMost rdU32 4 := by
  intro b x r h
  unfold rdU32 at h
  obtain ⟨⟨y, r'⟩, hy, he⟩ := Option.map_eq_some_iff.mp h
  have hr : r' = r := by simpa using congrArg Prod.snd he
  subst hr
  exact rdTake_at_most 4 b y r' hy

theorem rdWord_at_most : ReadsAtMost rdWord 8 := by
  intro b x r h
  unfold rdWord at h
  split at h
  · rename_i v r' hv
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact rdU64_at_most b v r' hv
    · cases h
  · cases h

theorem rdExt_at_most : ReadsAtMost rdExt 16 := by
  intro b x r h
  unfold rdExt at h
  split at h
  · rename_i c0 r1 h1
    obtain ⟨⟨c1, r2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
    have hr : r2 = r := by simpa using congrArg Prod.snd he
    subst hr
    have a1 := rdWord_at_most b c0 r1 h1
    have a2 := rdWord_at_most r1 c1 r2 h2
    omega
  · cases h

theorem rdMany_at_most {α : Type} (rd : Rd α) (m : ℕ) (hrd : ReadsAtMost rd m) :
    ∀ n, ReadsAtMost (rdMany rd n) (n * m)
  | 0 => fun b x r h => by
    rw [rdMany] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    omega
  | n + 1 => fun b x r h => by
    rw [rdMany] at h
    split at h
    · rename_i y r1 h1
      obtain ⟨⟨ys, r2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      have hr : r2 = r := by simpa using congrArg Prod.snd he
      subst hr
      have a1 := hrd b y r1 h1
      have a2 := rdMany_at_most rd m hrd n r1 ys r2 h2
      rw [Nat.succ_mul]
      omega
    · cases h

theorem rdMany_len {α : Type} (rd : Rd α) :
    ∀ (n : ℕ) (b : List UInt8) (xs : List α) (r : List UInt8), rdMany rd n b = some (xs, r) → xs.length = n
  | 0, b, xs, r, h => by
    rw [rdMany] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | n + 1, b, xs, r, h => by
    rw [rdMany] at h
    split at h
    · rename_i y r1 _
      obtain ⟨⟨ys, r2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      have hx : y :: ys = xs := by simpa using congrArg Prod.fst he
      rw [← hx, List.length_cons, rdMany_len rd n r1 ys r2 h2]
    · cases h

theorem rdIndex_at_most (g : Cols) : ReadsAtMost (rdIndex g) 8 := by
  intro b x r h
  unfold rdIndex at h
  split at h
  · rename_i v r' hv
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact rdU64_at_most b v r' hv
    · cases h
  · cases h

/-- One authenticated column body: the words, the salt, the path. -/
def bodyMax (g : Cols) : ℕ := g.rows * 8 + 32 + g.depth * 32

theorem rdBody_at_most (g : Cols) : ReadsAtMost (rdBody g) (bodyMax g) := by
  intro b x r h
  unfold rdBody at h
  split at h
  · rename_i w r1 h1
    split at h
    · rename_i s r2 h2
      obtain ⟨⟨p, r3⟩, h3, he⟩ := Option.map_eq_some_iff.mp h
      have hr : r3 = r := by simpa using congrArg Prod.snd he
      subst hr
      have a1 := rdMany_at_most rdWord 8 rdWord_at_most g.rows b w r1 h1
      have a2 := rdDig_at_most r1 s r2 h2
      have a3 := rdMany_at_most rdDig 32 rdDig_at_most g.depth r2 p r3 h3
      unfold bodyMax
      omega
    · cases h
  · cases h

/-- A fold proof: the mask sum and `rounds` pairs. -/
def foldMax (rounds : ℕ) : ℕ := 16 + rounds * 32

theorem rdFold_at_most (rounds : ℕ) : ReadsAtMost (rdFold rounds) (foldMax rounds) := by
  intro b x r h
  unfold rdFold at h
  split at h
  · rename_i m r1 h1
    obtain ⟨⟨rs, r2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
    have hr : r2 = r := by simpa using congrArg Prod.snd he
    subst hr
    have a1 := rdExt_at_most b m r1 h1
    have a2 := rdMany_at_most _ 32 (by
      intro b' x' r' h'
      dsimp only at h'
      split at h'
      · rename_i y r1' h1'
        obtain ⟨⟨z, r2'⟩, h2', he'⟩ := Option.map_eq_some_iff.mp h'
        have hr' : r2' = r' := by simpa using congrArg Prod.snd he'
        subst hr'
        have c1 := rdExt_at_most b' y r1' h1'
        have c2 := rdExt_at_most r1' z r2' h2'
        omega
      · cases h') rounds r1 rs r2 h2
    unfold foldMax
    omega
  · cases h

theorem rdOpened_at_most (g : Cols) : ReadsAtMost (rdOpened g) (8 + bodyMax g) := by
  intro b x r h
  unfold rdOpened at h
  split at h
  · rename_i i r1 h1
    obtain ⟨⟨c, r2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
    have hr : r2 = r := by simpa using congrArg Prod.snd he
    subst hr
    have a1 := rdIndex_at_most g b i r1 h1
    have a2 := rdBody_at_most g r1 c r2 h2
    omega
  · cases h

/-- A later rung: the next root, the fold, `count` opened columns. -/
def laterMax (g : Cols) (rounds : ℕ) : ℕ := 32 + foldMax rounds + g.count * (8 + bodyMax g)

theorem rdLater_at_most (g : Cols) (rounds : ℕ) : ReadsAtMost (rdLater g rounds) (laterMax g rounds) := by
  intro b x r h
  unfold rdLater at h
  split at h
  · rename_i nr r1 h1
    split at h
    · rename_i f r2 h2
      obtain ⟨⟨cs, r3⟩, h3, he⟩ := Option.map_eq_some_iff.mp h
      have hr : r3 = r := by simpa using congrArg Prod.snd he
      subst hr
      have a1 := rdDig_at_most b nr r1 h1
      have a2 := rdFold_at_most rounds r1 f r2 h2
      have a3 := rdMany_at_most (rdOpened g) _ (rdOpened_at_most g) g.count r2 cs r3 h3
      unfold laterMax
      omega
    · cases h
  · cases h

theorem rdBaseCol_at_most (g : Cols) : ReadsAtMost (rdBaseCol g) (8 + 2 * bodyMax g) := by
  intro b x r h
  unfold rdBaseCol at h
  split at h
  · rename_i i r1 h1
    split at h
    · rename_i d r2 h2
      obtain ⟨⟨m, r3⟩, h3, he⟩ := Option.map_eq_some_iff.mp h
      have hr : r3 = r := by simpa using congrArg Prod.snd he
      subst hr
      have a1 := rdIndex_at_most g b i r1 h1
      have a2 := rdBody_at_most g r1 d r2 h2
      have a3 := rdBody_at_most g r2 m r3 h3
      omega
    · cases h
  · cases h

/-- The BASE rung: the mask root and target, the message and pad responses, `count` base columns. -/
def baseMax (g : Cols) (msgWords padWords : ℕ) : ℕ :=
  32 + 16 + msgWords * 16 + padWords * 16 + g.count * (8 + 2 * bodyMax g)

theorem rdBase_at_most (g : Cols) (msgWords padWords : ℕ) :
    ReadsAtMost (rdBase g msgWords padWords) (baseMax g msgWords padWords) := by
  intro b x r h
  unfold rdBase at h
  split at h
  · rename_i mr r1 h1
    split at h
    · rename_i mt r2 h2
      split at h
      · rename_i ms r3 h3
        split at h
        · rename_i ps r4 h4
          obtain ⟨⟨cs, r5⟩, h5, he⟩ := Option.map_eq_some_iff.mp h
          have hr : r5 = r := by simpa using congrArg Prod.snd he
          subst hr
          have a1 := rdDig_at_most b mr r1 h1
          have a2 := rdExt_at_most r1 mt r2 h2
          have a3 := rdMany_at_most rdExt 16 rdExt_at_most msgWords r2 ms r3 h3
          have a4 := rdMany_at_most rdExt 16 rdExt_at_most padWords r3 ps r4 h4
          have a5 := rdMany_at_most (rdBaseCol g) _ (rdBaseCol_at_most g) g.count r4 cs r5 h5
          unfold baseMax
          omega
        · cases h
      · cases h
    · cases h
  · cases h

/-- The later rungs after the first: W2, W3, BASE. -/
def tailMax (G : LaterGeo) : ℕ :=
  laterMax G.w2.cols G.w2.rowVars + laterMax G.w3.cols G.w3.rowVars + baseMax G.w4.cols G.w4.width G.w4.pads

theorem rdTail_at_most (G : LaterGeo) : ReadsAtMost (rdTail G) (tailMax G) := by
  intro b x r h
  unfold rdTail at h
  split at h
  · rename_i s r1 h1
    split at h
    · rename_i t r2 h2
      obtain ⟨⟨bs, r3⟩, h3, he⟩ := Option.map_eq_some_iff.mp h
      have hr : r3 = r := by simpa using congrArg Prod.snd he
      subst hr
      have a1 := rdLater_at_most G.w2.cols G.w2.rowVars b s r1 h1
      have a2 := rdLater_at_most G.w3.cols G.w3.rowVars r1 t r2 h2
      have a3 := rdBase_at_most G.w4.cols G.w4.width G.w4.pads r2 bs r3 h3
      unfold tailMax
      omega
    · cases h
  · cases h

/-! ## 2. The tower wire and its first rung -/

/-- **An accepted tower wire is bounded**: the magic, the first rung's `u32` length and bytes (at most `F`, the first
rung decoder's own bound), the later rungs, nothing left over. Its length is also at least the magic's `8`. -/
theorem decodeTower_length_le {FP : Type} (G : LaterGeo) (fdec : List UInt8 → Option FP) (F : ℕ)
    (hF : ∀ x p, fdec x = some p → x.length ≤ F) (b : List UInt8) (res : FP × LaterTail)
    (h : decodeTower G fdec b = some res) : 8 ≤ b.length ∧ b.length ≤ 12 + F + tailMax G := by
  unfold decodeTower at h
  split at h
  · rename_i m r1 h1
    split at h
    · split at h
      · rename_i n r2 h2
        split at h
        · rename_i first r3 h3
          split at h
          · rename_i fp h4
            split at h
            · rename_i t h5
              have a1 := (rdTake_eq 8 b m r1 h1).2
              have a2 := rdU32_at_most r1 n r2 h2
              obtain ⟨hfl, a3⟩ := rdTake_eq n r2 first r3 h3
              have a4 := hF first fp h4
              have a5 := rdTail_at_most G r3 t [] h5
              simp only [List.length_nil] at a5
              omega
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

private theorem eraseDups_length_le {α : Type} [BEq α] :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have hf := List.length_filter_le (fun b => !b == a) as
    have hrec := eraseDups_length_le n (as.filter fun b => !b == a) (by
      simp only [List.length_cons] at h
      omega)
    omega

/-- The sibling count of the retained payload: each level keeps at most `c` selected positions and adds at most one
missing sibling per selected position. -/
private theorem missing_le (q : List ℕ × ℕ → ℕ → Bool) (c : ℕ) :
    ∀ (L : List ℕ) (acc : List ℕ × ℕ), acc.1.length ≤ c →
      (L.foldl (fun acc _ => ((acc.1.map (· / 2)).eraseDups, acc.2 + (acc.1.filter (q acc)).length)) acc).1.length
          ≤ c ∧
        (L.foldl (fun acc _ => ((acc.1.map (· / 2)).eraseDups, acc.2 + (acc.1.filter (q acc)).length)) acc).2
          ≤ acc.2 + L.length * c
  | [], acc, hc => by
    rw [List.foldl_nil]
    exact ⟨hc, by omega⟩
  | x :: xs, acc, hc => by
    rw [List.foldl_cons]
    have h1 : ((acc.1.map (· / 2)).eraseDups).length ≤ c := by
      have := eraseDups_length_le (acc.1.map (· / 2)).length (acc.1.map (· / 2)) le_rfl
      rw [List.length_map] at this
      omega
    have h2 := List.length_filter_le (q acc) acc.1
    obtain ⟨r1, r2⟩ := missing_le q c xs (((acc.1.map (· / 2)).eraseDups, acc.2 + (acc.1.filter (q acc)).length)) h1
    refine ⟨r1, ?_⟩
    dsimp only at r2
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- The retained payload of `n` positions, at most: each selected column and one sibling digest per level and
selected position. -/
def payMax (s : Shp) (n : ℕ) : ℕ := n * (8 * s.lanes + 32) + s.codeLog * n * 32

theorem payloadExtent_le (g : Shp) (ps : List ℕ) :
    BlockFirstWire.payloadExtent g ps ≤ payMax g ps.length := by
  unfold BlockFirstWire.payloadExtent
  dsimp only
  have hsel := eraseDups_length_le ps.length ps le_rfl
  have hm := (missing_le (fun acc i => !acc.1.contains (sibling i)) ps.length (List.range g.codeLog)
    (ps.eraseDups, 0) hsel).2
  dsimp only at hm
  rw [List.length_range] at hm
  have hk : ps.eraseDups.length * (8 * g.lanes + 32) ≤ ps.length * (8 * g.lanes + 32) :=
    Nat.mul_le_mul_right _ hsel
  have hm' := Nat.mul_le_mul_right 32 hm
  unfold payMax
  rw [Nat.zero_add] at hm'
  omega

/-- The compact first rung, at most: magic, W2 root, fold, index header, the two retained payloads. -/
def firstMax (G : FirstGeo) : ℕ :=
  8 + 32 + foldMax G.k + G.a.checks * 8 + payMax G.a G.a.checks + payMax G.h G.a.checks

private theorem obind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β} (h : (x >>= f) = some y) :
    ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

private theorem guard_some {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_cases hp : p
  · exact hp
  · rw [guard, ite_eq_right hp] at h
    cases h

theorem firstDecode_length_le (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (bytes : List UInt8) (p : FirstRungP)
    (h : BlockFirstWire.decode H tags G aRoot hRoot bytes = some p) : bytes.length ≤ firstMax G := by
  unfold BlockFirstWire.decode at h
  obtain ⟨_, -, h⟩ := obind_some h
  obtain ⟨⟨m, r1⟩, h1, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨_, -, h⟩ := obind_some h
  obtain ⟨⟨w2, r2⟩, h2, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨⟨f, r3⟩, h3, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨⟨header, r4⟩, h4, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨⟨ps, nr⟩, h5, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨_, -, h⟩ := obind_some h
  obtain ⟨⟨pA, r5⟩, h6, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨⟨pH, r6⟩, h7, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨_, hg, -⟩ := obind_some h
  have hr6 : r6 = [] := guard_some hg
  subst hr6
  have a1 := (rdTake_eq 8 bytes m r1 h1).2
  have a2 := rdDig_at_most r1 w2 r2 h2
  have a3 := rdFold_at_most G.k r2 f r3 h3
  have a4 := (rdTake_eq _ r3 header r4 h4).2
  have hps := rdMany_len (rdIndex G.a.cols) G.a.checks header ps nr h5
  have a6 := (rdTake_eq _ r4 pA r5 h6).2
  have a7 := (rdTake_eq _ r5 pH [] h7).2
  have pa := payloadExtent_le G.a ps
  have ph := payloadExtent_le G.h ps
  rw [hps] at pa ph
  simp only [List.length_nil] at a7
  unfold firstMax
  omega

/-! ## 3. The installed block tower -/

/-- What the compact step reads: an accepting `towerStep` decoded its tower wire with the first rung's own decoder. -/
theorem towerStep_decode {SrcC FP : Type} (H : HIn → Dig) (J : ZK60.J.Blk.JParams SrcC FP) (aRoot hRoot : Dig)
    (ac hc : List Block.ZClaim) (bytes : List UInt8) (t e : Tr)
    (h : ZK60.J.Blk.towerStep H J aRoot hRoot ac hc bytes t = some e) :
    ∃ sc res, decodeTower J.cfg.later ((J.first sc).decode aRoot hRoot) bytes = some res := by
  unfold ZK60.J.Blk.towerStep at h
  obtain ⟨⟨hs, bal⟩, -, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨_, -, h⟩ := obind_some h
  obtain ⟨sc, -, h⟩ := obind_some h
  unfold towerVerify at h
  obtain ⟨res, hd, -⟩ := obind_some h
  exact ⟨sc, res, hd⟩

/-- The installed block tower's byte bound: header, compact first rung, later rungs. -/
def towerJMax (key : Dig) (nttLog : ℕ) : ℕ :=
  12 + firstMax (TowerBackend.blockFirstGeometry key nttLog) + tailMax ZK60.J.Blk.laterV2

/-- **An accepted installed block tower is nonempty and bounded by the public shapes.** -/
theorem towerStep_length (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (P : Block.BlockParams)
    (readClaims : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) (aRoot hRoot : Dig)
    (ac hc : List Block.ZClaim) (bytes : List UInt8) (t e : Tr)
    (h : ZK60.J.Blk.towerStep H (TowerBackend.blockVerifier H tags key nttLog P readClaims) aRoot hRoot ac hc bytes t
      = some e) :
    0 < bytes.length ∧ bytes.length ≤ towerJMax key nttLog := by
  obtain ⟨sc, res, hd⟩ := towerStep_decode H _ aRoot hRoot ac hc bytes t e h
  have hb := decodeTower_length_le ZK60.J.Blk.laterV2
    (BlockFirstWire.decode H tags (TowerBackend.blockFirstGeometry key nttLog) aRoot hRoot) _
    (fun x p hx => firstDecode_length_le H tags _ aRoot hRoot x p hx) bytes res hd
  unfold towerJMax
  omega

theorem towerJMax_closed (key : Dig) (nttLog : ℕ) :
    towerJMax key nttLog = 12 + firstMax ⟨ZK60.J.Blk.shpAV2, ZK60.J.Blk.shpHV2, ZK60.J.Blk.laterV2.w2⟩ +
      tailMax ZK60.J.Blk.laterV2 := rfl

/-- **The bound at J is within the writer's cap**: `1,019,628 ≤ 2^20` (closed evaluation). -/
theorem towerJMax_le_cap (key : Dig) (nttLog : ℕ) : towerJMax key nttLog ≤ BlockWire.blockTowerCap := by
  rw [towerJMax_closed]
  decide +kernel

theorem towerJMax_value (key : Dig) (nttLog : ℕ) : towerJMax key nttLog = 1019628 := by
  rw [towerJMax_closed]
  decide +kernel

/-! ## 4. Non-vacuity and failure fixture -/

private def g0 : LaterGeo := ⟨⟨.w2, 1, 0, 0, 0, 0⟩, ⟨.w3, 1, 0, 0, 0, 0⟩, ⟨.w4, 1, 0, 0, 0, 0⟩⟩
private def fdec0 (x : List UInt8) : Option Unit := if x = [] then some () else none
private def wire0 : List UInt8 := towerMagic ++ [0, 0, 0, 0] ++ List.replicate 144 0

theorem fixture_accepts : (decodeTower g0 fdec0 wire0).isSome = true := by decide +kernel

/-- Failure fixture: one trailing byte is refused. -/
theorem fixture_trailing_refused : decodeTower g0 fdec0 (wire0 ++ [0]) = none := by decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises w := (decodeTower g0 fdec0 w).isSome = true
  honestAccepts w := 8 ≤ w.length ∧ w.length ≤ 12 + 0 + tailMax g0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨wire0, fixture_accepts, ?_⟩
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp fixture_accepts
  exact decodeTower_length_le g0 fdec0 0 (fun x u hx => by
    unfold fdec0 at hx
    split at hx
    · rename_i h0
      rw [h0]
      exact le_rfl
    · cases hx) wire0 res hres

end ZK60.Lib.SegmentRun.JHonest.BlockTowerSize
