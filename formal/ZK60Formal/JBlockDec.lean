/-
D63 for profile J (`w16b6j-dev-v1`), lane J6, MILESTONE 3, part 2: **J's block frame decoder**, executable, and the
guarantee `hdec` of `jblock_knowledge` (a canonical core of the shape) PROVED of every frame it accepts.

Read 2026-12-02 at head 67db4a6e8 (paths relative to `ops/zkp-mvp/gpu-metal/`; `pb/` = `hashline/src/private_block/`;
nothing there is changed):
* `pb/wire/joint.rs:7-9` (`MAGIC = b"HLB6JR01"`, `TOTAL = BLOCKS + 2`), `:26-36` (`header`: the stage inside the
  schedule, then the magic, the run binding, `TOTAL`, the index and the start tag, each COMPARED with the verifier's
  own), `:60-69` (`validates`: `validate_slots`; `M`'s `q`, `prox`, column count, each column's index, rows and path
  length; the tower non-empty and at most `MAX_TOWER`), `:71-82` (`limit`: the index in `1..=BLOCKS`, the /2 circuit,
  `RUN_HEADER + 3·32 + slots + mask + MAX_TOWER + 8 + RUN_TRAILER`, at most the wire ceiling), **`:99-111`
  (`BlockFrame::decode`)**: the frame refused above `limit`; `header`; a reader at `RUN_HEADER`; the three roots; the
  slots; `read_mask_and_tower`; the end tag; **`trailing joint classifier block bytes`** refused; `validates`;
* `pb/wire.rs:199-245` (`Reader`: `take`, `fp` REFUSING a word `≥ p`, `fp2`, `fp2_vec`, `column`, `mask`), `:384-395`
  (`validate_slots`), `:407-418` (`read_slots`), `:300-302` (`RUN_HEADER = 88`, `RUN_TRAILER = 32`);
* `pb/wire/compact.rs:8` (`MAX_TOWER = 2^20`), `:14-16` (`opening`), `:39-41` (`mask`: `2·MASK_VEC·16` clear bytes,
  `MASK_CHECKS` columns of `m_rows` rows, depth `MASK_PATH`), `:58-63` (`restore`), **`:88-101`
  (`read_mask_and_tower`)**: `M`'s retained opening restored against `M`'s root, read by `Reader::mask`; the tower's
  `u32` length, refused when zero or above `MAX_TOWER`; the tower's bytes; `M`'s restored bytes refused unless the mask
  reader consumed them EXACTLY;
* `multiproof/src/retained.rs:55-74` (`Opening::decode`: the clear bytes, a `u32` length at most the geometry's
  `native_len`, that many compact bytes, `expand` against the root; the restored bytes are the clear bytes then the
  expanded records).

**What is modelled.** `jDecode` is `BlockFrame::decode` over W16R2's reader (`ExecBlockWire.lean`: `rdBytes`, `rdDig`,
`rdU64`, `rdFp` with its refusal, `rdSlots`, `rdMask`, which are `Reader`'s methods unchanged: `read_slots` and
`Reader::mask` are the SAME functions on J's path). The frontier expansion `expand` (`multiproof/src/lib.rs`) is a
PARAMETER: any function of the compact bytes (and `M`'s root); the guarantee below holds for every `expand`, because the
restored bytes are then read by the canonical mask reader and must be consumed exactly. The refusal strings are the
code's; `header`'s five comparisons are one refusal (the code's `||` chain has one message).

**What is proved** (only `propext`, `Classical.choice`, `Quot.sound`).
* **`jDecode_spec`**: a frame that decodes gives a core (`jCoreOf`: the frame's roots, slots and `M` opening, the
  legacy A/H openings EMPTY, as `BlockFrame::view` hands the verifier) that is canonical (`CoreCanon`) and of the
  geometry's shape (`CoreShape`), when the geometry has no legacy opening (`NoLegacy`: J's `A` and `H` are opened by the
  tower), and its tower is non-empty and at most `MAX_TOWER`; also the frame is the encoding of its roots and slots
  followed by the rest (`jDecode_prefix`).
* **`hdec_of_jDecode`**: `jblock_knowledge`'s `hdec` for every prover whose core is a decoded frame.
* **`jblock_knowledge_md`**: `jblock_knowledge_m` (`JBlockM.lean`) with `hdec` discharged this way.

**The kill line.** The decoder refuses every word `≥ p` (slots and `M`), every count other than the geometry's (slots
by `read_slots`, `M` by `Reader::mask` and `validates`), any byte after the end tag, and any restored `M` byte the mask
reader does not consume. It accepts nothing W16R2's decoder guarantee (`decodeFork_spec`: canonical, of the shape)
would not give, except that the legacy A/H openings are empty (J's verifier requires that, `JBlockVerify.lean`
`legacyEmpty`) and the tower's bytes are free (J5's `towerVerify` reads them). Not met.
-/
import ZK60Formal.JBlockM

set_option autoImplicit false

namespace ZK60.J.Blk

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## The frame -/

/-- **J's block frame** (`wire/joint.rs` `BlockFrame`): the three roots, the slots, `M`'s opening, the tower's bytes. -/
structure JFrame where
  aRoot : Dig
  hRoot : Dig
  maskRoot : Dig
  slots : List SlotProof
  maskOpen : Block.MaskOpening
  tower : List UInt8

/-- The empty legacy opening (`compact::empty`). -/
def emptyOZ : Block.OpeningZk := ⟨[], [], []⟩

/-- **The core J's verifier is handed** (`BlockFrame::view`): the legacy A/H openings empty. -/
def jCoreOf (f : JFrame) : Core := ⟨f.aRoot, f.hRoot, f.maskRoot, f.slots, f.maskOpen, emptyOZ, emptyOZ⟩

/-- `b"HLB6JR01"`. -/
def jMagic : List UInt8 := [72, 76, 66, 54, 74, 82, 48, 49]

/-- `RUN_HEADER` (`wire.rs:300`). -/
def runHeader : ℕ := 8 + 32 + 8 + 8 + 32

/-- `RUN_TRAILER` (`wire.rs:302`). -/
def runTrailer : ℕ := 32

/-- `u32::from_le_bytes(take::<4>())`. -/
def rdU32 : Rd ℕ := Rd.bnd (rdBytes 4) fun b => Rd.ret (leNat b)

/-! ## The decoder -/

/-- `header` (`joint.rs:26-36`): the stage inside the schedule; the magic, the run binding, `TOTAL`, the index and the
start tag, each compared with the verifier's own and never adopted. -/
def rdJHeader (total index : ℕ) (bindg start : Dig) : Rd Unit :=
  Rd.bnd (Rd.guard (total ≤ index) "joint classifier stage outside schedule") fun _ =>
  Rd.bnd (rdBytes 8) fun mg => Rd.bnd rdDig fun b => Rd.bnd rdU64 fun t => Rd.bnd rdU64 fun i => Rd.bnd rdDig fun st =>
  Rd.guard (mg ≠ jMagic ∨ b ≠ bindg ∨ t ≠ UInt64.ofNat total ∨ i ≠ UInt64.ofNat index ∨ st ≠ start)
    "joint classifier frame header disagrees with run and transcript"

/-- `Opening::decode` (`retained.rs:55-74`): the clear bytes, the compact length (at most the geometry's native length
`limit`, itself the code's `native_len`, which may refuse), the compact bytes, then `expand` (a parameter: the frontier's
expansion against the root). The restored bytes are the clear bytes then the expanded records. -/
def rdRestore (clear : ℕ) (limit : Except String ℕ) (expand : List UInt8 → Except String (List UInt8)) :
    Rd (List UInt8) := fun bs =>
  match limit with
  | .error e => .error e
  | .ok lim =>
    Rd.bnd (rdBytes clear) (fun c => Rd.bnd rdU32 fun n =>
      Rd.bnd (Rd.guard (lim < n) "compact opening exceeds geometry") fun _ =>
      Rd.bnd (rdBytes n) fun w => fun rest =>
        match expand w with
        | .ok recs => .ok (c ++ recs, rest)
        | .error e => .error e) bs

/-- `read_mask_and_tower` (`compact.rs:88-101`): `M`'s retained opening restored and read by `Reader::mask`; the
tower's length (refused when zero or above `MAX_TOWER`) and bytes; `M`'s restored bytes consumed exactly. -/
def rdMaskTower (g : Geom) (mLimit : Except String ℕ) (expand : List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) : Rd (Block.MaskOpening × List UInt8) :=
  Rd.bnd (rdRestore (2 * g.maskVec * 16) mLimit expand) fun mb =>
  match rdMask g mb with
  | .error e => Rd.fail e
  | .ok (m, mrest) =>
    Rd.bnd rdU32 fun len => Rd.bnd (Rd.guard (len = 0 ∨ maxTower < len) "compact A/H opening exceeds limit") fun _ =>
    Rd.bnd (rdBytes len) fun tw =>
    Rd.bnd (Rd.guard (mrest ≠ []) "compact opening disagrees with native geometry") fun _ => Rd.ret (m, tw)

/-- `validates` (`joint.rs:60-69`): `validate_slots`, `M`'s counts and columns, the tower's extent. -/
def jValidates (g : Geom) (maxTower : ℕ) (f : JFrame) : Bool :=
  decide (f.slots.length = g.slots.length)
    && (f.slots.zip (g.slots.zip g.terms)).all (fun x => decide (x.1.rounds.length = x.2.1.1 + x.2.1.2.1)
      && x.1.rounds.all (fun r => decide (r.length = x.2.1.2.2 + 1)) && decide (x.1.terms.length = x.2.2))
    && decide (f.maskOpen.q.length = g.maskVec) && decide (f.maskOpen.prox.length = g.maskVec)
    && decide (f.maskOpen.columns.length = g.maskChecks)
    && f.maskOpen.columns.all (fun c => decide (c.j < g.maskDom) && decide (c.col.length = g.mRows)
      && decide (c.path.length = g.maskPath))
    && !f.tower.isEmpty && decide (f.tower.length ≤ maxTower)

/-- `BlockFrame::limit` (`joint.rs:71-82`): the index in `1..=BLOCKS`, the /2 circuit, the frame's ceiling. -/
def jLimit (g : Geom) (blocks index : ℕ) (rev2 : Bool) (maxTower : ℕ) : Except String ℕ :=
  if ¬ (1 ≤ index ∧ index ≤ blocks) ∨ rev2 = false then .error "joint classifier block geometry"
  else if g.ceiling < runHeader + 3 * 32 + g.slotsLen + g.maskLen + maxTower + 8 + runTrailer then
    .error "joint classifier block exceeds wire ceiling"
  else .ok (runHeader + 3 * 32 + g.slotsLen + g.maskLen + maxTower + 8 + runTrailer)

/-- The frame after its extent check: the header, the roots, the slots, `M` and the tower, the end tag. -/
def rdJBody (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ) : Rd (JFrame × Dig) :=
  Rd.bnd (rdJHeader total index bindg start) fun _ =>
  Rd.bnd rdDig fun a => Rd.bnd rdDig fun h => Rd.bnd rdDig fun m =>
  Rd.bnd (rdSlots (g.slots.zip g.terms)) fun slots =>
  Rd.bnd (rdMaskTower g mLimit (expand m) maxTower) fun mt =>
  Rd.bnd rdDig fun e => Rd.ret (⟨a, h, m, slots, mt.1, mt.2⟩, e)

/-- **`BlockFrame::decode`** (`joint.rs:99-111`): refused above `limit`; the body; no trailing byte; `validates`.
Returns the frame and the end tag. -/
def jDecode (g : Geom) (limit : Except String ℕ) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ) (bytes : List UInt8) :
    Except String (JFrame × Dig) :=
  match limit with
  | .error e => .error e
  | .ok lim =>
    if lim < bytes.length then .error "joint classifier block exceeds expected extent"
    else match rdJBody g total index bindg start mLimit expand maxTower bytes with
      | .error e => .error e
      | .ok (r, rest) =>
        if rest ≠ [] then .error "trailing joint classifier block bytes"
        else if jValidates g maxTower r.1 then .ok r else .error "joint compact block opening shape"

/-! ## What a decoded frame guarantees -/

/-- **A geometry with no legacy opening** (J's `A` and `H` are opened by the tower): the legacy dimensions are zero, so
the empty A/H openings `BlockFrame::view` hands the verifier have the geometry's shape. -/
def NoLegacy (g : Geom) : Prop := g.blk.vec = 0 ∧ g.blk.checks = 0 ∧ g.aGroups = 0 ∧ g.hGroups = 0

theorem rdU32_ok {bs rest : List UInt8} {n : ℕ} (h : rdU32 bs = .ok (n, rest)) :
    ∃ b, bs = b ++ rest ∧ b.length = 4 ∧ n = leNat b := by
  obtain ⟨b, m, e1, e2⟩ := Rd.bnd_ok h
  obtain ⟨rfl, rfl⟩ := Rd.ret_ok e2
  obtain ⟨hb, hl⟩ := rdBytes_ok e1
  exact ⟨b, hb, hl, rfl⟩

/-- `M`'s and the tower's reader: the restored `M` bytes are read by the canonical mask reader, consumed exactly; the
tower's bytes are non-empty and at most `MAX_TOWER`. -/
theorem rdMaskTower_ok {g : Geom} {mLimit : Except String ℕ} {expand : List UInt8 → Except String (List UInt8)}
    {maxTower : ℕ} {bs rest : List UInt8} {m : Block.MaskOpening} {tw : List UInt8}
    (h : rdMaskTower g mLimit expand maxTower bs = .ok ((m, tw), rest)) :
    (∃ mb, rdMask g mb = .ok (m, [])) ∧ tw ≠ [] ∧ tw.length ≤ maxTower := by
  obtain ⟨mb, mid, -, e2⟩ := Rd.bnd_ok h
  cases hm : rdMask g mb with
  | error err =>
    rw [hm] at e2
    exact absurd e2 Rd.fail_ok
  | ok p =>
    obtain ⟨m', mrest⟩ := p
    rw [hm] at e2
    obtain ⟨len, m1, e3, e4⟩ := Rd.bnd_ok e2
    obtain ⟨u, m2, e5, e6⟩ := Rd.bnd_ok e4
    obtain ⟨hlen, rfl⟩ := Rd.guard_ok e5
    obtain ⟨tw', m3, e7, e8⟩ := Rd.bnd_ok e6
    obtain ⟨u', m4, e9, e10⟩ := Rd.bnd_ok e8
    obtain ⟨hrest, rfl⟩ := Rd.guard_ok e9
    obtain ⟨hmt, rfl⟩ := Rd.ret_ok e10
    simp only [Prod.mk.injEq] at hmt
    obtain ⟨rfl, rfl⟩ := hmt
    obtain ⟨-, htl⟩ := rdBytes_ok e7
    push Not at hlen hrest
    subst hrest
    refine ⟨⟨mb, hm⟩, ?_, ?_⟩
    · intro h0
      rw [h0] at htl
      exact hlen.1 htl.symm
    · rw [htl]
      exact hlen.2

/-- **A decoded J frame gives a canonical core of the shape** (`jblock_knowledge`'s `hdec`), when the geometry has no
legacy opening; its tower is non-empty and within `MAX_TOWER`. -/
theorem jDecode_spec {g : Geom} (hgt : g.slots.length = g.terms.length) (hnl : NoLegacy g)
    {limit : Except String ℕ} {total index : ℕ} {bindg start : Dig} {mLimit : Except String ℕ}
    {expand : Dig → List UInt8 → Except String (List UInt8)} {maxTower : ℕ} {bytes : List UInt8} {f : JFrame}
    {e : Dig} (h : jDecode g limit total index bindg start mLimit expand maxTower bytes = .ok (f, e)) :
    CoreCanon (jCoreOf f) ∧ CoreShape g (jCoreOf f) ∧ f.tower ≠ [] ∧ f.tower.length ≤ maxTower := by
  unfold jDecode at h
  split at h
  · cases h
  rename_i lim _
  split_ifs at h with hlim
  split at h
  · cases h
  rename_i r rest hbody
  split_ifs at h with hrest hval
  cases h
  obtain ⟨u, m0, -, e2⟩ := Rd.bnd_ok hbody
  obtain ⟨a, m1, -, e4⟩ := Rd.bnd_ok e2
  obtain ⟨hr, m2, -, e6⟩ := Rd.bnd_ok e4
  obtain ⟨mr, m3, -, e8⟩ := Rd.bnd_ok e6
  obtain ⟨ss, m4, e9, e10⟩ := Rd.bnd_ok e8
  obtain ⟨⟨mo, tw⟩, m5, e11, e12⟩ := Rd.bnd_ok e10
  obtain ⟨en, m6, -, e14⟩ := Rd.bnd_ok e12
  obtain ⟨hfe, -⟩ := Rd.ret_ok e14
  simp only [Prod.mk.injEq] at hfe
  obtain ⟨rfl, rfl⟩ := hfe
  obtain ⟨-, hsl, hsc, hsh⟩ := rdSlots_ok _ e9
  obtain ⟨⟨mb, hmb⟩, htw, htwl⟩ := rdMaskTower_ok e11
  obtain ⟨-, hmc, hmq, hmp, hmcs, hmcols⟩ := rdMask_ok hmb
  obtain ⟨hv, hc, hag, hhg⟩ := hnl
  refine ⟨⟨hsc, hmc, ?_, ?_⟩, ⟨?_, ?_, hmq, hmp, hmcs, hmcols, ?_, by simp [jCoreOf, emptyOZ, hag], by simp [jCoreOf, emptyOZ, hhg], ?_, ?_⟩, htw, htwl⟩
  · exact ⟨fun v hv' => by simp [jCoreOf, emptyOZ] at hv', fun x hx => by simp [jCoreOf, emptyOZ] at hx,
      fun c hc' => by simp [jCoreOf, emptyOZ] at hc'⟩
  · exact ⟨fun v hv' => by simp [jCoreOf, emptyOZ] at hv', fun x hx => by simp [jCoreOf, emptyOZ] at hx,
      fun c hc' => by simp [jCoreOf, emptyOZ] at hc'⟩
  · show ss.length = g.slots.length
    rw [hsl, List.length_zip, hgt, min_self]
  · intro i p s t hp hs ht
    have hz : (g.slots.zip g.terms)[i]? = some (s, t) := by simp [List.getElem?_zip_eq_some, hs, ht]
    exact hsh i p (s, t) hp hz
  · intro o ho'
    simp only [jCoreOf, emptyOZ, List.mem_cons, List.not_mem_nil, or_false, or_self] at ho'
    subst ho'
    refine ⟨by rw [hv]; rfl, fun v hv' => by simp at hv', by rw [hc]; rfl, fun c hc' => by simp at hc'⟩
  · intro c hc'
    simp [jCoreOf, emptyOZ] at hc'
  · intro c hc'
    simp [jCoreOf, emptyOZ] at hc'

/-- **`hdec` of `jblock_knowledge`, discharged by the decoder**: for every prover whose output core, on J's
acceptance, is the view of a frame `BlockFrame::decode` accepts (with the binding and the start tag at `G`: the run
passes `position_tag(tr)`, `classify_joint_run.rs:65`; and the tower bytes the frame's), the core is canonical and of
the shape (Antigravity's Audit A, finding 2). -/
theorem hdec_of_jDecode {L : ℕ} {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP)
    (k hdrLen : ℕ) (hgt : J.P.geom.slots.length = J.P.geom.terms.length) (hnl : NoLegacy J.P.geom)
    (A : OC (QB L) Dig JOut) (limit : Except String ℕ) (total index : ℕ) (bindg start : (QB L → Dig) → Dig)
    (mLimit : Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (hfr : ∀ G : QB L → Dig, JBlockAcc key domain J k hdrLen G (A.run G) → ∃ bytes f e,
      jDecode J.P.geom limit total index (bindg G) (start G) mLimit expand maxTower bytes = .ok (f, e)
        ∧ (A.run G).2 = jCoreOf f ∧ (A.run G).1.2 = some f.tower) :
    ∀ G : QB L → Dig, JBlockAcc key domain J k hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2 := by
  intro G hacc
  obtain ⟨bytes, f, e, hd, hc, -⟩ := hfr G hacc
  obtain ⟨h1, h2, -⟩ := jDecode_spec hgt hnl hd
  rw [hc]
  exact ⟨h1, h2⟩

/-! ## One J block's knowledge statement, with `M` and the decoder discharged -/

section Know

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]

/-- **One J block's knowledge statement with `M` and the frame decoder discharged** (D63 lane J6, milestone 3):
`jblock_knowledge_m` with `hdec` from `jDecode_spec` (`hdec_of_jDecode`). Its remaining hypotheses: the first rung
(D89), the later rungs' Fiat–Shamir lift, the IO terminals (run level), `SlotEval`/`hpolyC`/`hdeg`, `hsq` (the run's
header), `hPm`, `hms`, and the instance's per-outcome algebra. -/
theorem jblock_knowledge_md [Fintype K] [DecidableEq K] {SrcC FP : Type} {ι π κ : Type} [Fintype ι] [Fintype π]
    [Fintype κ] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L)
    (J : JParams SrcC FP) (k : ℕ) (pr : JMProf J)
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), J.P.define j hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : ∀ cu rt, SlotEval U J.P (csX cu rt) (msX cu rt) (F cu rt))
    (hdeg : ∀ cu rt j sn, IndDegLE (slotShape J.P j).2.2 (F cu rt j sn)) (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2 ∧ (slotShape J.P j).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (Pb : ZK60.Block.BlockPublic S) (Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf)
    (B : ZK60.Layout.W16Pub S Pb Lay) (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams)
    (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data Ct Cw Cg Cj Cd Cf)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q)
    -- J's frame decoder (`BlockFrame::decode`): on J's acceptance, the prover's core is the view of a frame the
    -- decoder accepts and its tower bytes are the frame's, at a geometry with no legacy opening (the decoder's
    -- parameters: `limit`, the run's `TOTAL`, the index, the binding and the start tag at `G` (the run passes
    -- `position_tag(tr)`, `classify_joint_run.rs:65`), `M`'s native length, the frontier expansion, `MAX_TOWER`)
    (hnl : NoLegacy J.P.geom) (limit : Except String ℕ) (total index : ℕ) (bindg start : (QB L → Dig) → Dig)
    (mLimit : Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (hfr : ∀ G : QB L → Dig, JBlockAcc key domain J k pr.hdrLen G (A.run G) → ∃ bytes f e,
      jDecode J.P.geom limit total index (bindg G) (start G) mLimit expand maxTower bytes = .ok (f, e)
        ∧ (A.run G).2 = jCoreOf f ∧ (A.run G).1.2 = some f.tower)
    -- `M` on J's transcript: the run's header squeeze count, J's `maskVerify` (`protocol.rs:4552`), `M`'s rows fit,
    -- at least one functional, `msX` reads the table extracted at `M`'s root
    (hsq : ∀ G : QB L → Dig, JBlockAcc key domain J k pr.hdrLen G (A.run G) → Link.sqN (A.run G).1.1 = pr.hdrSq)
    (hPm : J.P.maskVerify = maskField pr.tag pr.S) (hrowsM : 8 * (2 * pr.S + 4) ≤ L) (hk : 0 < J.P.nFunctionals)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (Link.colsC pr.tag L (by omega) cu.2.1 rt.2.1) ts)
    (W2Good : (QB L → Dig) → Prop) (εfirst εlater εend : ℝ≥0∞)
    (hFirst : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc
      ∧ W2Good G ∧ ¬ TowerTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc) ≤ εfirst)
    (hLater : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc
      ∧ ¬ W2Good G) ≤ εlater)
    (hEnd : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc
      ∧ ¬ IOTrue U (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc) ≤ εend)
    -- the relations: `nR` layered define schedules (W16R2's per-outcome algebra on J's slot run)
    (nR : ℕ) (DR : ℕ → DefSched K L J.P) (dd NDd : ℕ)
    (hksR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, j < J.P.geom.slots.length)
    (hdgR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, (DR i).dg j ≤ dd)
    (hdegR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, ∀ cu rt h, IndDegLE ((DR i).dg j) ((DR i).Φ cu rt j h))
    (hΦR : ∀ i, i < nR → ∀ cu rt j h, j ∈ (DR i).ks → (∀ x, (DR i).Φ cu rt j h x = 0) → (DR i).Gd cu rt j h)
    (hNDR : ∀ i, i < nR → defND J.P (DR i).ks (DR i).dg ≤ NDd)
    (hvR : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc → ∀ i, i < nR →
      (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DR i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgdR : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc →
      (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      ZK60.Layout.W16Rels S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)))
    -- the lookups: the helpers' `nH` layered define schedules, the bridge and LogUp
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop)
    (nH : ℕ) (DH : ℕ → DefSched K L J.P)
    (hksH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, j < J.P.geom.slots.length)
    (hdgH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, (DH i).dg j ≤ dd)
    (hdegH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, ∀ cu rt h, IndDegLE ((DH i).dg j) ((DH i).Φ cu rt j h))
    (hΦH : ∀ i, i < nH → ∀ cu rt j h, j ∈ (DH i).ks → (∀ x, (DH i).Φ cu rt j h x = 0) → (DH i).Gd cu rt j h)
    (hNDH : ∀ i, i < nH → defND J.P (DH i).ks (DH i).dg ≤ NDd)
    (hvH : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc → ∀ i, i < nH →
      (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DH i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgdH : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (hN : Fintype.card ι + 2 * Fintype.card π < ringChar K)
    (hbr : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc →
      ¬ ZK60.Layout.W16Lookups S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL A G).1 l)
    (hhr : ∀ G bga rs acc, AccTJ U key domain hs hL J k pr.hdrLen F csX msX A G bga rs acc →
      HGd (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL A G).1) (bga.2.2.toK U)
          Hh) :
    prH (fun G : QB L → Dig => JBlockAcc key domain J k pr.hdrLen G (A.run G)
        ∧ ¬ ZK60.Block.BlockSat Pb
          (fun p => (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)).X (Lay.dPos p))
          (fun p => (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)).X2 (Lay.dPos p))
          (ZK60.Layout.toWit Lay (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))))
      ≤ εfirst + εlater + jMEps (K := K) J.P.nFunctionals pr.S q + εend
        + ((((q * dmax + blockND J.P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
            * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + blockLen J.P.draws J.P.geom.slots (pr.hdrLen + 6) + 1) Dig
          + collBound (q + blockLen J.P.draws J.P.geom.slots (pr.hdrLen + 6) + 1 + 1) Dig)
        + (nR : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
            * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + defLen J.P (pr.hdrLen + 6) + 1) Dig + collBound (q + defLen J.P (pr.hdrLen + 6) + 1 + 1) Dig)
        + ((nH : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
            * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + defLen J.P (pr.hdrLen + 6) + 1) Dig + collBound (q + defLen J.P (pr.hdrLen + 6) + 1 + 1) Dig)
          + ((((q * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)
              + 3 * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)) : ℕ) : ℝ≥0∞)
            / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + (pr.hdrLen + 16) + 1) Dig + collBound (q + (pr.hdrLen + 16) + 1 + 1) Dig)) := by
  exact jblock_knowledge_m U hU hK2 key domain hs hL hL64 hL20 J k pr F csX msX hpolyC hEval hdeg dmax hdp hgeom
    hgt Pb Lay B fams hF hW h24 xtE q A hA (hdec_of_jDecode key domain J k pr.hdrLen hgt hnl A limit total index
    bindg start mLimit expand maxTower hfr) hsq hPm hrowsM hk hms W2Good εfirst εlater εend hFirst hLater hEnd nR
    DR dd NDd hksR hdgR hdegR hΦR hNDR hvR hgdR HGd nH DH hksH hdgH hdegH hΦH hNDH hvH hgdH Alk T mlk hN hbr hhr

end Know

end ZK60.J.Blk
