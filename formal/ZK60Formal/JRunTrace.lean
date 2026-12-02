/-
D63 for profile J (`w16b6j-dev-v1`), lane J7, MILESTONE 1, part 1: **the TRACE of an accepted J run** on J1's
acceptance predicate (`JRunAccept.lean`): every intermediate value of `accept` named, the 26 block stages chained, and
J's census in closed form (no gap).

Read 2026-12-02 at head fcdb36316 (paths relative to `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`; nothing
there is changed):
* `token_io/classify_joint_run.rs:16-108` (`joint_run::verify`): segment 0 decoded (`decode_joint_in`, `:35-41`),
  `VerifierRun::begin` (`:42`; `joint_boundary.rs:712-718`, `bind_root` `:146`: J's root absorbed into the run
  transcript BEFORE IN-C draws anything), IN-C (`:43-56`), the 26 blocks (`:59-82`), OUT-C (`:84-105`), `run.finish`
  (`:106`; `joint_boundary.rs:724-727`: the census complete, `into_wide`, `verify_attached` on the SAME stored root,
  `wide/row_fold/native/tower/joint.rs:226`), the final trailer;
* `joint_boundary.rs:515-548` (`ClaimCensus::push`, `push_site_claim`, `into_wide`: every record becomes one claim,
  zipped with its value; nothing is dropped).

**What is proved.**
* `foldlM_range_chain`: a `foldlM` over `List.range n` that accepts is a chain of `n` accepted steps.
* `blockStep_run`: an accepted block stage, decomposed (`BlockRun`): the frame decoded at the run's position tag, the
  stage absorbs, `verify_core_joint`'s components in order, the census records pushed for that block, the tower on the
  frame's two roots, no sequential claim left, the trailer.
* **`accept_trace`**: an accepted run has a `RunTrace`: J's root `root` is decoded from segment 0 and absorbed
  (`bindRoot`) into the transcript that IN-C then reads; the blocks are a chain of `BlockRun`s from IN-C's transcript
  and census; OUT-C reads the last block's transcript; the census is finished; **`jointVerify` is called on that same
  `root`** and on `evalClaims` of the finished census.
* **`RunTrace.census_spec`** (the census at run level, from J4's `censusRun_isSome_iff` and `censusOk_schedule`):
  IN-C pushed exactly one record (its output, site 0), OUT-C exactly one (its input, site 53), and EVERY block `k`
  exactly two, its input then its output, at sites `2k + 1` and `2(k + 1)`; all are entries of the finished census,
  which has 54 entries, entry `j` at site `j`. So no IO terminal of any stage escapes J's tower.
* `chain_rows`: block `k`'s output (site `2(k + 1)`) and block `k + 1`'s input (site `2(k + 1) + 1`) claim the same
  plane `k + 1` of J's matrix; IN-C's output and block 0's input claim plane 0; block 25's output and OUT-C's input
  claim plane 26. This is the chaining: every boundary value is a claim on ONE plane of the matrix under J's root.

The J7 kill line (a run whose blocks or stages do not chain: a boundary value not bound by J's commitment, a census
gap) is NOT met on J1's predicate: the statement above is its negation.
-/
import ZK60Formal.JRunAccept
import ZK60Formal.JCensus

set_option autoImplicit false

namespace ZK60.J

open ZK60.B6b

/-! ## A `foldlM` over a range is a chain -/

/-- **An accepted `foldlM` over `List.range n` is a chain of `n` accepted steps.** -/
theorem foldlM_range_chain {σ : Type} (f : σ → ℕ → Option σ) :
    ∀ (n : ℕ) (s0 s : σ), (List.range n).foldlM f s0 = some s →
      ∃ ch : ℕ → σ, ch 0 = s0 ∧ ch n = s ∧ ∀ k < n, f (ch k) k = some (ch (k + 1))
  | 0, s0, s, h => by
    simp only [List.range_zero, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    exact ⟨fun _ => s0, rfl, h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, s0, s, h => by
    rw [List.range_succ, List.foldlM_append] at h
    cases hn : (List.range n).foldlM f s0 with
    | none => rw [hn] at h; cases h
    | some s' =>
      rw [hn] at h
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil] at h
      cases hf : f s' n with
      | none => rw [hf] at h; cases h
      | some s'' =>
        rw [hf] at h
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨ch, h0, hn', hstep⟩ := foldlM_range_chain f n s0 s' hn
        refine ⟨fun k => if k ≤ n then ch k else s'', by simp [h0], by simp, ?_⟩
        intro k hk
        by_cases hkn : k < n
        · have h1 : k ≤ n := Nat.le_of_lt hkn
          have h2 : k + 1 ≤ n := hkn
          simp only [h1, h2, ↓reduceIte]
          exact hstep k hkn
        · have hkn' : k = n := by omega
          subst hkn'
          simp only [le_refl, ↓reduceIte, Nat.not_succ_le_self]
          rw [hn']
          exact hf

/-- `guard` in `Option` (J1's predicate is written with it). -/
theorem jGuard_some (p : Prop) [Decidable p] (a : Unit) : (guard p : Option Unit) = some a ↔ p := by
  by_cases hp : p <;> simp [hp]

/-! ## One accepted block stage -/

section Block

variable {S : Sig}

/-- **One accepted block stage** (`classify_joint_run.rs:59-82` with `verify_core_joint` inlined, J1's `blockStep`),
every intermediate value named: from the run transcript `tr` and census `c` to `tr'` and `c'`. -/
structure BlockRun (R : RunSteps S) (B : BlockSteps S) (BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof)
    (segs : List S.Bytes) (binding : S.Dig) (k : ℕ) (tr : S.TS) (c : Census) (tr' : S.TS) (c' : Census) where
  blk : S.Blk
  raw : S.Bytes
  fr : S.Frame
  fin : S.Dig
  tA : S.TS
  tC : S.TS
  ch : S.Chal
  tH : S.TS
  tS : S.TS
  recs : List (Lane × TermClaim)
  acc : S.Acc
  tM : S.TS
  proof : S.TowerProof
  sc : S.SrcClaims
  hload : R.load k = some blk
  hstage : R.passed k = false → R.stageOk k blk = true
  hlay : R.layoutOk k = true
  hraw : segs[k + 1]? = some raw
  hdec : R.decodeFrame k raw binding (R.pos tr) = some (fr, fin)
  hrev : B.revision2 k = true
  hpre : B.pre k blk fr = true
  hA : B.absorbA k fr (R.absorbStage k tr) = some tA
  hch : B.challenges (B.absorbM fr tA) = (tC, ch)
  hH : B.absorbH k fr tC = some tH
  hslots : B.slots k blk fr ch tH = some (tS, recs, acc)
  hpush : pushAll c (.block k) recs = some c'
  hmask : B.maskVerify k fr acc tS = some tM
  htd : B.towerDecode k fr = some proof
  hsc : B.sourceClaims k (B.finishClaims k acc).1 (B.finishClaims k acc).2.1 = some sc
  htower : towerVerify BT (B.aRoot fr) (B.hRoot fr) sc proof tM = some tr'
  hleft : (B.finishClaims k acc).2.2.1 = [] ∧ (B.finishClaims k acc).2.2.2 = []
  htrail : R.pos tr' = fin

/-- **An accepted block stage is a `BlockRun`.** -/
theorem blockStep_run (R : RunSteps S) (B : BlockSteps S)
    (BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof) (segs : List S.Bytes) (binding : S.Dig)
    (k : ℕ) (tr : S.TS) (c : Census) (tr' : S.TS) (c' : Census)
    (h : blockStep R B BT segs binding (tr, c) k = some (tr', c')) :
    Nonempty (BlockRun R B BT segs binding k tr c tr' c') := by
  unfold blockStep at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨blk, hblk, h⟩ := h
  have key : ∀ (rest : Option (S.TS × Census)),
      (if (!R.passed k) = true then (guard (R.stageOk k blk = true) : Option Unit).bind (fun _ => rest) else rest) = some (tr', c')
        → (R.passed k = false → R.stageOk k blk = true) ∧ rest = some (tr', c') := by
    intro rest hr
    cases hp : R.passed k
    · simp only [hp, Bool.not_false, ↓reduceIte, Option.bind_eq_some_iff, jGuard_some] at hr
      obtain ⟨_, hs, hr⟩ := hr
      exact ⟨fun _ => hs, hr⟩
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
      exact ⟨fun h => absurd h (by simp), hr⟩
  obtain ⟨hst, h⟩ := key _ h
  simp only [Option.bind_eq_some_iff, jGuard_some, Prod.exists] at h
  obtain ⟨_, hlay, raw, hraw, fr, fin, hdec, _, hrev, _, hpre, tA, hA, tH, hH, tS, recs, acc, hsl, c1, hpush, tM, hm,
    proof, htd, sc, hsc, t9, htw, _, hleft, h⟩ := h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, htrail, rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hleft
  exact ⟨{
    blk := blk, raw := raw, fr := fr, fin := fin, tA := tA, tC := (B.challenges (B.absorbM fr tA)).1,
    ch := (B.challenges (B.absorbM fr tA)).2, tH := tH, tS := tS, recs := recs, acc := acc, tM := tM, proof := proof,
    sc := sc, hload := hblk, hstage := hst, hlay := hlay, hraw := hraw, hdec := hdec, hrev := hrev, hpre := hpre,
    hA := hA, hch := rfl, hH := hH, hslots := hsl, hpush := hpush, hmask := hm, htd := htd, hsc := hsc,
    htower := htw, hleft := hleft, htrail := htrail }⟩

end Block

/-! ## The trace of an accepted run -/

section Run

variable {S : Sig}

/-- **The trace of an accepted J run** (`joint_run::verify`, J1's `accept`): every intermediate value named. -/
structure RunTrace (E : Entry S) (R : RunSteps S) (B : BlockSteps S) (I : StageSteps S)
    (BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof)
    (JT : TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof) (l : ℕ) (segs : List S.Bytes) where
  /-- the transcript after the common entry (`st.transcript()`) -/
  tr0 : S.TS
  raw0 : S.Bytes
  inSeg : S.InSeg
  /-- **J's root**, decoded from segment 0 -/
  root : S.Dig
  end0 : S.Dig
  /-- the transcript after IN-C -/
  tr1 : S.TS
  inRecs : List (Lane × TermClaim)
  pending : List S.SeqClaim
  c0 : Census
  /-- the block chain: `(transcript, census)` entering block `k` -/
  st : ℕ → S.TS × Census
  /-- block `k`'s accepted stage -/
  blk : ∀ k, k < blocks → BlockRun R B BT segs (R.state tr0) k (st k).1 (st k).2 (st (k + 1)).1 (st (k + 1)).2
  rawO : S.Bytes
  outSeg : S.OutSeg
  proof : S.JointProof
  endO : S.Dig
  /-- the transcript after OUT-C -/
  tr2 : S.TS
  outRecs : List (Lane × TermClaim)
  ic : List S.SeqClaim
  cO : Census
  /-- the finished census -/
  c : Census
  wc : S.WideClaims
  trF : S.TS
  hentry : E.rulingsBuilt = true ∧ E.tierOk = true ∧ E.minBits ≤ E.floorBits ∧ E.blockCount = l ∧ E.fitsNtt = true
    ∧ E.tablesOk = true ∧ E.isJoint = true
  htr0 : E.transcript = some tr0
  hl : l = blocks
  hsegs : segs.length = segments
  hb0 : R.boundary0 = true
  hraw0 : segs[0]? = some raw0
  hdecIn : R.decodeIn raw0 (R.state tr0) (R.pos tr0) = some (inSeg, root, end0)
  htowerOk : R.towerOk = true
  hkeyed : R.keyed tr0 = true
  /-- **IN-C reads the transcript in which J's root is already bound** -/
  hinC : I.inC inSeg (R.bindRoot (R.state tr0) root tr0) = some (tr1, inRecs, pending, none)
  hpending : pending = []
  hpushIn : pushAll [] .inC inRecs = some c0
  htrail0 : R.pos tr1 = end0
  hst0 : st 0 = (tr1, c0)
  hwire : R.wireOk = true
  hrawO : segs[outIndex]? = some rawO
  hdecOut : R.decodeOut rawO (R.state tr0) (R.pos (st blocks).1) = some (outSeg, proof, endO)
  hbL : R.boundaryL = true
  houtC : I.outC outSeg (st blocks).1 = some (tr2, outRecs, ic)
  hic : ic = []
  hpushOut : pushAll (st blocks).2 .outC outRecs = some cO
  hfin : censusFinish cO = some c
  heval : R.evalClaims c = some wc
  /-- **J's tower on the SAME root, on the finished census's claims** -/
  hJ : jointVerify JT root wc proof tr2 = some trF
  htrailF : R.pos trF = endO

theorem accept_trace (E : Entry S) (R : RunSteps S) (B : BlockSteps S) (I : StageSteps S)
    (BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof)
    (JT : TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof) (l : ℕ) (segs : List S.Bytes)
    (h : Accepts E R B I BT JT l segs) : Nonempty (RunTrace E R B I BT JT l segs) := by
  unfold Accepts accept at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, jGuard_some] at h
  obtain ⟨_, hr1, _, hr2, _, hr3, _, ⟨hr4, hlen⟩, _, hr5, _, hr6, h⟩ := h
  have key : ∀ (b : Bool) (X : Option PUnit) (rest : Option Unit),
      (if b = true then X.bind (fun _ => rest) else rest) = some () → rest = some () := by
    intro b X rest hr
    cases b
    · simpa using hr
    · simp only [↓reduceIte, Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      exact hr
  have h := key _ _ _ h
  simp only [Option.bind_eq_some_iff, jGuard_some, Prod.exists] at h
  obtain ⟨tr0, htr0, _, hjoint, _, ⟨hsegs, hl⟩, _, hb0, raw0, hraw0, inSeg, root, end0, hdecIn, _, htow, _, hkeyed,
    tr1, inRecs, pending, bR, hinC, c0, hpushIn, _, hpe, _, htrail0, trB, cB, hfold, _, -, _, hwire, rawO, hrawO,
    outSeg, proof, endO, hdecOut, _, hbL, tr2, outRecs, ic, houtC, cO, hpushOut, _, hic, c, hfin, wc, heval, trF, hJ,
    htrailF⟩ := h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hpe hic
  obtain ⟨hpe, rfl⟩ := hpe
  obtain ⟨ch, hch0, hchn, hstep⟩ := foldlM_range_chain _ blocks _ _ hfold
  have hrun : ∀ k, k < blocks → Nonempty (BlockRun R B BT segs (R.state tr0) k (ch k).1 (ch k).2 (ch (k + 1)).1
      (ch (k + 1)).2) := fun k hk =>
    blockStep_run R B BT segs (R.state tr0) k (ch k).1 (ch k).2 (ch (k + 1)).1 (ch (k + 1)).2
      (by rw [Prod.mk.eta, Prod.mk.eta]; exact hstep k hk)
  exact ⟨{
    tr0 := tr0, raw0 := raw0, inSeg := inSeg, root := root, end0 := end0, tr1 := tr1, inRecs := inRecs,
    pending := pending, c0 := c0, st := ch, blk := fun k hk => Classical.choice (hrun k hk), rawO := rawO,
    outSeg := outSeg, proof := proof, endO := endO, tr2 := tr2, outRecs := outRecs, ic := ic, cO := cO, c := c,
    wc := wc, trF := trF, hentry := ⟨hr1, hr2, hr3, hr4, hr5, hr6, hjoint⟩, htr0 := htr0, hl := hl, hsegs := hsegs,
    hb0 := hb0, hraw0 := hraw0, hdecIn := hdecIn, htowerOk := htow, hkeyed := hkeyed, hinC := hinC,
    hpending := hpe, hpushIn := hpushIn, htrail0 := htrail0, hst0 := hch0, hwire := hwire, hrawO := hrawO,
    hdecOut := by rw [hchn]; exact hdecOut, hbL := hbL, houtC := by rw [hchn]; exact houtC, hic := hic,
    hpushOut := by rw [hchn]; exact hpushOut, hfin := hfin, heval := heval, hJ := hJ, htrailF := htrailF }⟩

/-! ## The census of an accepted run -/

section Census

variable {E : Entry S} {R : RunSteps S} {B : BlockSteps S} {I : StageSteps S}
  {BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof}
  {JT : TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof} {l : ℕ} {segs : List S.Bytes}

/-- Block `k`'s census records in a trace (none off the 26 blocks). -/
def RunTrace.recsOf (T : RunTrace E R B I BT JT l segs) (k : ℕ) : List (Lane × TermClaim) :=
  if hk : k < blocks then (T.blk k hk).recs else []

/-- The blocks' pushes, blocks `0, …, n − 1`, in order. -/
def RunTrace.blockPushes (T : RunTrace E R B I BT JT l segs) (n : ℕ) : List (Stage × Lane × TermClaim) :=
  (List.range n).flatMap fun k => (T.recsOf k).map fun r => (.block k, r.1, r.2)

/-- **The run's census pushes in order**: IN-C's, the 26 blocks', OUT-C's. -/
def RunTrace.pushes (T : RunTrace E R B I BT JT l segs) : List (Stage × Lane × TermClaim) :=
  T.inRecs.map (fun r => (.inC, r.1, r.2)) ++ T.blockPushes blocks ++ T.outRecs.map (fun r => (.outC, r.1, r.2))

theorem RunTrace.blockPushes_fold (T : RunTrace E R B I BT JT l segs) :
    ∀ n, n ≤ blocks → (T.blockPushes n).foldlM pushOne T.c0 = some (T.st n).2
  | 0, _ => by simp [RunTrace.blockPushes, T.hst0]
  | n + 1, hn => by
    have ih := T.blockPushes_fold n (Nat.le_of_succ_le hn)
    have hrec : T.recsOf n = (T.blk n hn).recs := by simp [RunTrace.recsOf, show n < blocks from hn]
    have hsplit : T.blockPushes (n + 1) = T.blockPushes n ++ (T.recsOf n).map fun r => (.block n, r.1, r.2) := by
      simp [RunTrace.blockPushes, List.range_succ, List.flatMap_append]
    rw [hsplit, pushAll_append, ih]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hrec, ← pushAll_eq]
    exact (T.blk n hn).hpush

theorem RunTrace.pushes_fold (T : RunTrace E R B I BT JT l segs) : T.pushes.foldlM pushOne [] = some T.cO := by
  unfold RunTrace.pushes
  rw [pushAll_append, pushAll_append, ← pushAll_eq, T.hpushIn]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [T.blockPushes_fold blocks le_rfl]
  simp only [Option.bind_some]
  rw [← pushAll_eq]
  exact T.hpushOut

theorem RunTrace.censusRun_eq (T : RunTrace E R B I BT JT l segs) : censusRun T.pushes = some T.c := by
  unfold censusRun
  rw [T.pushes_fold]
  exact T.hfin

/-- **The run's pushes satisfy J1's census predicate** (J4's `censusRun_isSome_iff`). -/
theorem RunTrace.censusOk (T : RunTrace E R B I BT JT l segs) : CensusOk T.pushes :=
  (censusRun_isSome_iff _).mp (by rw [T.censusRun_eq]; rfl)

/-- **The run's pushes are in the schedule's order** (J4's `censusOk_schedule`). -/
theorem RunTrace.schedule (T : RunTrace E R B I BT JT l segs) :
    T.pushes.map (fun p => (p.1, p.2.1)) = siteSchedule :=
  censusOk_schedule _ T.censusOk

theorem foldlM_pushOne_snd (ps : List (Stage × Lane × TermClaim)) (c c' : Census)
    (h : ps.foldlM pushOne c = some c') : c'.map Prod.snd = c.map Prod.snd ++ ps.map (fun p => p.2.2) := by
  induction ps generalizing c with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | cons p ps ih =>
    rw [List.foldlM_cons] at h
    cases hp : pushOne c p with
    | none => rw [hp] at h; cases h
    | some c1 =>
      rw [hp] at h
      obtain ⟨s, -, -, rfl⟩ := pushOne_eq_some.mp hp
      rw [ih _ h]
      simp

theorem censusFinish_eq {c c' : Census} (h : censusFinish c = some c') : c' = c ∧ c.length = sites := by
  unfold censusFinish at h
  split_ifs at h with hl
  exact ⟨(Option.some.injEq _ _ ▸ h).symm, hl⟩

/-- The finished census: `54` entries, entry `j` at site `j` with the `j`-th pushed record. -/
theorem RunTrace.census_entries (T : RunTrace E R B I BT JT l segs) :
    T.c.length = sites ∧ CensusInv T.c ∧ T.c.map Prod.snd = T.pushes.map (fun p => p.2.2) := by
  obtain ⟨hc, hlen⟩ := censusFinish_eq T.hfin
  rw [hc]
  exact ⟨hlen, foldlM_pushOne_inv _ [] _ censusInv_nil T.pushes_fold,
    by simpa using foldlM_pushOne_snd _ [] _ T.pushes_fold⟩

/-- **Every pushed record is in the finished census at its stage's site.** -/
theorem RunTrace.mem_census (T : RunTrace E R B I BT JT l segs) {st : Stage} {ln : Lane} {t : TermClaim} {s : ℕ}
    (hm : (st, ln, t) ∈ T.pushes) (hs : st.site ln = some s) : (s, t) ∈ T.c := by
  obtain ⟨hlen, hinv, hsnd⟩ := T.census_entries
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hm
  have hlp : T.pushes.length = sites := T.censusOk.1
  have hic : i < T.c.length := by rw [hlen, ← hlp]; exact hi
  have hsch := T.schedule
  have hiS : i < siteSchedule.length := by rw [siteSchedule_length, ← hlp]; exact hi
  have hg : siteSchedule[i] = (st, ln) := by
    have := congrArg (fun L => L[i]?) hsch
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiS, Option.map_some,
      Option.some.injEq] at this
    rw [← this, hpi]
  have hsi : st.site ln = some i := by
    rw [site_eq_some_iff, siteStage_getElem i hiS, hg]
  rw [hs, Option.some.injEq] at hsi
  subst hsi
  have h1 : (T.c[s]).1 = s := (hinv s hic).1.2.1
  have h2 : (T.c[s]).2 = t := by
    have := congrArg (fun L => L[s]?) hsnd
    simp only [List.getElem?_map, List.getElem?_eq_getElem hic, List.getElem?_eq_getElem hi, Option.map_some,
      Option.some.injEq] at this
    rw [this, hpi]
  have hmem := List.getElem_mem hic
  rwa [← Prod.mk.eta (p := T.c[s]), h1, h2] at hmem

/-- The schedule's entries of one stage. -/
theorem siteSchedule_filter_inC : siteSchedule.filter (fun x => decide (x.1 = .inC)) = [(.inC, .output)] := by
  decide

theorem siteSchedule_filter_outC : siteSchedule.filter (fun x => decide (x.1 = .outC)) = [(.outC, .input)] := by
  decide

theorem siteSchedule_filter_block :
    ∀ k < blocks, siteSchedule.filter (fun x => decide (x.1 = .block k)) = [(.block k, .input), (.block k, .output)] := by
  decide

theorem flatMap_range_ite {α : Type} (f : ℕ → List α) (k : ℕ) :
    ∀ n, (List.range n).flatMap (fun j => if j = k then f j else []) = if k < n then f k else []
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_ite f k n]
    by_cases hkn : k < n
    · have h1 : k < n + 1 := Nat.lt_succ_of_lt hkn
      have h2 : n ≠ k := by omega
      simp [hkn, h1, h2]
    · by_cases hk : k = n
      · subst hk
        simp
      · have h1 : ¬ k < n + 1 := by omega
        have h2 : n ≠ k := by omega
        simp [hkn, h1, h2]

theorem map_fst_one {α β : Type} {l : List (α × β)} {x : α} (h : l.map Prod.fst = [x]) : ∃ b, l = [(x, b)] := by
  match l, h with
  | [(a, b)], h => simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h; exact ⟨b, by rw [h]⟩

theorem map_fst_two {α β : Type} {l : List (α × β)} {x y : α} (h : l.map Prod.fst = [x, y]) :
    ∃ b c, l = [(x, b), (y, c)] := by
  match l, h with
  | [(a, b), (a', c)], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact ⟨b, c, by rw [h.1, h.2]⟩

/-- A stage's pushes, read back from the schedule. -/
theorem RunTrace.filter_stage (T : RunTrace E R B I BT JT l segs) (st : Stage) :
    (T.pushes.filter (fun p => decide (p.1 = st))).map (fun p => (p.1, p.2.1))
      = siteSchedule.filter (fun x => decide (x.1 = st)) := by
  rw [← T.schedule, List.filter_map]
  rfl

/-- **The census at run level (no gap).** IN-C pushed exactly its output, OUT-C exactly its input, every block `k`
exactly its input then its output; every one of these records is in the finished census at its site (`0`, `53`,
`2k + 1`, `2(k + 1)`); the finished census has `54` entries, entry `j` at site `j`. -/
theorem RunTrace.census_spec (T : RunTrace E R B I BT JT l segs) :
    T.c.length = sites ∧ CensusInv T.c
      ∧ (∃ t, T.inRecs = [(.output, t)] ∧ (0, t) ∈ T.c)
      ∧ (∃ t, T.outRecs = [(.input, t)] ∧ (sites - 1, t) ∈ T.c)
      ∧ ∀ k (hk : k < blocks), ∃ ti tO, (T.blk k hk).recs = [(.input, ti), (.output, tO)]
          ∧ (2 * k + 1, ti) ∈ T.c ∧ (2 * (k + 1), tO) ∈ T.c := by
  obtain ⟨hlen, hinv, -⟩ := T.census_entries
  refine ⟨hlen, hinv, ?_, ?_, ?_⟩
  · -- IN-C
    have h := T.filter_stage .inC
    rw [siteSchedule_filter_inC] at h
    have hf : T.pushes.filter (fun p => decide (p.1 = .inC)) = T.inRecs.map (fun r => (.inC, r.1, r.2)) := by
      simp [RunTrace.pushes, RunTrace.blockPushes, List.filter_append, List.filter_map, List.filter_flatMap,
        Function.comp_def]
    rw [hf, List.map_map] at h
    have h' : T.inRecs.map Prod.fst = [.output] := by
      have := congrArg (List.map Prod.snd) h
      simpa [Function.comp_def] using this
    obtain ⟨t, ht⟩ := map_fst_one h'
    refine ⟨t, ht, T.mem_census (st := .inC) (ln := .output) ?_ rfl⟩
    simp [RunTrace.pushes, ht]
  · -- OUT-C
    have h := T.filter_stage .outC
    rw [siteSchedule_filter_outC] at h
    have hf : T.pushes.filter (fun p => decide (p.1 = .outC)) = T.outRecs.map (fun r => (.outC, r.1, r.2)) := by
      simp [RunTrace.pushes, RunTrace.blockPushes, List.filter_append, List.filter_map, List.filter_flatMap,
        Function.comp_def]
    rw [hf, List.map_map] at h
    have h' : T.outRecs.map Prod.fst = [.input] := by
      have := congrArg (List.map Prod.snd) h
      simpa [Function.comp_def] using this
    obtain ⟨t, ht⟩ := map_fst_one h'
    refine ⟨t, ht, T.mem_census (st := .outC) (ln := .input) ?_ rfl⟩
    simp [RunTrace.pushes, ht]
  · -- the blocks
    intro k hk
    have h := T.filter_stage (.block k)
    rw [siteSchedule_filter_block k hk] at h
    have hf : T.pushes.filter (fun p => decide (p.1 = .block k)) = (T.recsOf k).map (fun r => (.block k, r.1, r.2)) := by
      simp only [RunTrace.pushes, RunTrace.blockPushes, List.filter_append, List.filter_map, List.filter_flatMap,
        Function.comp_def]
      have hfl := flatMap_range_ite (fun j => (T.recsOf j).map fun r => ((Stage.block j : Stage), r.1, r.2)) k blocks
      simp only [hk, ↓reduceIte] at hfl
      rw [← hfl]
      simp only [Stage.block.injEq, reduceCtorEq, decide_false, List.filter_false, List.append_nil, List.nil_append, List.map_nil]
      congr 1
      funext j
      by_cases hj : j = k
      · subst hj
        simp
      · simp [hj]
    rw [hf, List.map_map] at h
    have h' : (T.recsOf k).map Prod.fst = [.input, .output] := by
      have := congrArg (List.map Prod.snd) h
      simpa [Function.comp_def] using this
    have hrec : T.recsOf k = (T.blk k hk).recs := by simp [RunTrace.recsOf, hk]
    rw [hrec] at h'
    obtain ⟨ti, tO, ht⟩ := map_fst_two h'
    have hmem : ∀ r ∈ (T.blk k hk).recs, ((Stage.block k : Stage), r.1, r.2) ∈ T.pushes := by
      intro r hr
      simp only [RunTrace.pushes, RunTrace.blockPushes, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_map]
      exact Or.inl (Or.inr ⟨k, hk, r, by rw [hrec]; exact hr, rfl⟩)
    refine ⟨ti, tO, ht, T.mem_census (hmem (.input, ti) (by simp [ht])) ?_,
      T.mem_census (hmem (.output, tO) (by simp [ht])) ?_⟩
    · simp [Stage.site, hk]
    · simp [Stage.site, hk]

/-- **The chaining of J's planes.** IN-C's output (site 0) and block 0's input (site 1) claim plane 0; block `k`'s
output (site `2(k + 1)`) and block `k + 1`'s input (site `2(k + 1) + 1`) claim plane `k + 1`; block 25's output
(site 52) and OUT-C's input (site 53) claim plane 26. Each plane has exactly these two sites. -/
theorem chain_rows (k : ℕ) :
    siteRow 0 = 0 ∧ siteRow 1 = 0 ∧ siteRow (2 * (k + 1)) = k + 1 ∧ siteRow (2 * (k + 1) + 1) = k + 1
      ∧ siteRow (2 * k + 1) = k ∧ siteRow (sites - 1) = planes - 1 := by
  unfold siteRow
  refine ⟨rfl, rfl, by omega, by omega, by omega, rfl⟩

end Census

end Run

end ZK60.J
