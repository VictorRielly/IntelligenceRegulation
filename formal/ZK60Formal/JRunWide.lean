/-
D63 for profile J (`w16b6j-dev-v1`), lane J7, MILESTONE 2, part 2: **`hlink` discharged**: J's wide claims
(`ClaimCensus::into_wide` then `Layout::eval_claims`), modelled concretely as J5's `SiteJ` claims (the form J's tower
binds, `B6bTowerExec.lean`), true of J's matrix `X` ⇒ every census record true of `X` (`RecTrue`, `JRunSound.lean`).

Read 2026-12-02 at head 5603d9dc3 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* `hashline/src/private_block/joint_boundary.rs:532-548` (`into_wide`: `next = SITES`, every record present, ONE
  logical part per record at offset `site.row()·WIDTH + slice.offset`, log `slice.log_size`, coefficient `data.coef`,
  the point; the mask coefficient `cm`; the claims zipped with the records' values: nothing dropped, nothing
  reordered);
* `wide/wide_claim.rs:76-82` (`mask_pair`: `message_words + 2·site`, `+ 1`), `:122-142` (`data_claim`), `:147-175`
  (`eval_claims`: the checks, then per site its data claim, kind `Site(ordinal)`, and the two mask terms `term(re, 0,
  cm, None)`, `term(im, 0, cm·U, None)`), `:177-186` (`term`: row `physical / width`, column `physical % width`),
  `:192-231` (`split`: dyadic pieces, `chunk_log = min(width_log, remaining_log, tz(logical), tz(physical))`, the
  coefficient times `eq(prefix, logical >> chunk_log)`, the suffix of the point), `:259-264` (`eq`);
* `wide/row_fold/native/tower/joint.rs:90-131` (J's bind absorbs each site's value and terms: the claims J's tower
  receives are the `SiteJ` list).

**The model.** `splitJ` is `split`'s loop (with fuel `2^log`, which bounds its iterations); `siteOfRec` is one
`eval_claims` claim of one census record; `evalClaimsJ` maps it over the census; `jEvalClaims` adds `eval_claims`'
checks (J4's `WideOk`). The semantics of a term (`termSem`) is the data evaluation `ev` (the same abstract `ev` as
`RecTrue`) for an evaluation term and the cube sum for a sum term; a claim is true (`SiteTrue`) when its value is the
coefficient-weighted sum of its terms.

**What is proved.**
* `splitJ_one`: on an aligned part within one plane (what J4's `SiteClaimOk` enforces) `split` makes exactly ONE term,
  with the whole point and the coefficient times `eq([], 0) = 1`.
* `recTrue_of_siteTrue`, **`censusTrue_of_wideTrue`**: on a census with J4's invariant, every `eval_claims` claim
  true ⇒ every census record true (the census record's data claim on plane `siteRow s` plus `cm·(X[re] + U·X[im])`).
* `jEvalClaims_trace`: on every accepted run trace, `jEvalClaims` refuses nothing and returns `evalClaimsJ` of the
  finished census (J4's `censusRun_wideOk`).
* **`jlink`** (`jopen_bound`'s `hlink`, discharged): on the instance (`R`'s `evalClaims` is `jEvalClaims`), J's wide
  claims true at oracle `G` ⇒ `CensusOK` at `G`.
* `jopen_bound_wide`: the J-opening term as J's first rung (D89) plus its later rungs, `hlink` gone.
* **`jrun_knowledge_m2`**: `jrun_knowledge` on the instance with `hBr` (up to the header) and `hlink` discharged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunBridge
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false

namespace ZK60.J.Run

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role TermJ SiteJ)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. `eval_claims` at J's layout -/

section Model

/-- `Layout::term` (`wide_claim.rs:177-186`) at J's width: row `physical / WIDTH`, column `physical % WIDTH`. -/
def termJ (physical log : ℕ) (coef : Fp2) (point : Option (List Fp2)) : TermJ :=
  ⟨physical / width, physical % width, log, coef, point⟩

/-- `eq(point, index)` (`wide_claim.rs:259-264`): `point[i]` weighs bit `len − 1 − i` of `index`. -/
def eqJ (point : List Fp2) (index : ℕ) : Fp2 :=
  point.zipIdx.foldl (fun acc xi =>
    acc.mul (if (index >>> (point.length - xi.2 - 1)) % 2 = 0 then Fp2.one.sub xi.1 else xi.1)) Fp2.one

/-- `usize::trailing_zeros` (64 on zero). -/
noncomputable def tzW (n : ℕ) : ℕ := if n = 0 then 64 else padicValNat 2 n

/-- `split`'s chunk log (`wide_claim.rs:211-217`): `remaining_log = ⌊log₂(length − logical)⌋`. -/
noncomputable def chunkLogJ (length logical physical : ℕ) : ℕ :=
  min widthLog (min (Nat.log2 (length - logical)) (min (tzW logical) (tzW physical)))

/-- `split`'s loop (`wide_claim.rs:209-230`) from `logical`, with `fuel` iterations at most. -/
noncomputable def splitLoop (offset log : ℕ) (coef : Fp2) (point : List Fp2) : ℕ → ℕ → List TermJ
  | 0, _ => []
  | fuel + 1, logical =>
    if logical < 2 ^ log then
      let physical := offset + logical
      let c := chunkLogJ (2 ^ log) logical physical
      termJ physical c (coef.mul (eqJ (point.take (log - c)) (logical >>> c))) (some (point.drop (log - c)))
        :: splitLoop offset log coef point fuel (logical + 2 ^ c)
    else []

/-- `split` of an evaluation part (`point = Some`; each iteration advances by at least one, so `2^log` bounds it). -/
noncomputable def splitJ (offset log : ℕ) (coef : Fp2) (point : List Fp2) : List TermJ :=
  splitLoop offset log coef point (2 ^ log) 0

theorem eqJ_nil (index : ℕ) : eqJ [] index = Fp2.one := rfl

/-- **On an aligned part within one plane, `split` makes one term**: the whole cube, the whole point, the
coefficient times `eq([], 0)`. -/
theorem splitJ_one (offset log : ℕ) (coef : Fp2) (point : List Fp2) (hal : 2 ^ log ∣ offset)
    (hlog : log ≤ widthLog) :
    splitJ offset log coef point = [termJ offset log (coef.mul Fp2.one) (some point)] := by
  have hpos : 0 < 2 ^ log := Nat.two_pow_pos log
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ log = n + 1 := ⟨2 ^ log - 1, by omega⟩
  have hc : chunkLogJ (2 ^ log) 0 (offset + 0) = log := by
    unfold chunkLogJ
    have h1 : Nat.log2 (2 ^ log - 0) = log := by rw [Nat.sub_zero]; exact Nat.log2_two_pow
    have h2 : tzW 0 = 64 := by simp [tzW]
    have h3 : log ≤ tzW (offset + 0) := by
      unfold tzW
      rw [Nat.add_zero]
      split_ifs with h0
      · have : widthLog = 19 := rfl
        omega
      · exact (padicValNat_dvd_iff_le_of_ne_one (by norm_num) h0).mp hal
    have hw : widthLog = 19 := rfl
    rw [h1, h2]
    omega
  unfold splitJ
  have hlt : (0 : ℕ) < 2 ^ log := hpos
  rw [hn, splitLoop]
  simp only [hlt, ↓reduceIte]
  rw [hc, Nat.sub_self, List.take_zero, List.drop_zero, eqJ_nil, Nat.add_zero, Nat.zero_add]
  congr 1
  cases n with
  | zero => rfl
  | succ m => simp [splitLoop]

/-- **One `eval_claims` claim of one census record** (`into_wide`'s part and `eval_claims`' site): kind
`Site(ordinal)`, the record's value, the data part split at offset `wideOffset`, then `term(re, 0, cm, None)` and
`term(im, 0, cm·U, None)` at the site's mask pair. The census words are read as the code's `Fp2` (`fromW2`). -/
noncomputable def siteOfRec (x : ℕ × TermClaim) : SiteJ :=
  { layoutOk := true, kind := some x.1, value := fromW2 x.2.value,
    terms := splitJ (wideOffset x.1 x.2) x.2.logSize (fromW2 x.2.coef) (x.2.point.map fromW2)
      ++ [termJ (maskPair x.1).1 0 (fromW2 x.2.mask) none, termJ (maskPair x.1).2 0 ((fromW2 x.2.mask).mul fp2U) none] }

/-- **`into_wide`'s claims**: one per record, in census order. -/
noncomputable def evalClaimsJ (c : Census) : List SiteJ := c.map siteOfRec

/-- **`into_wide` with `eval_claims`' checks** (J4's `WideOk`): the claims, or a refusal. -/
noncomputable def jEvalClaims (c : Census) : Option (List SiteJ) := by
  classical
  exact if WideOk c then some (evalClaimsJ c) else none

end Model

/-! ## 2. The claims' semantics, and claims true ⇒ records true -/

section Sem

variable {K : Type} [Field K] [Algebra GF K]

/-- **A term's value on `X`**: an evaluation term is `ev` of its cube at its point; a sum term is the sum of its
cube's `2^log` words (`ClaimKind::Sum`; J's mask terms have `log = 0`). -/
def termSem (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K) (m : TermJ) : K :=
  match m.point with
  | some p => ev X (m.row * width + m.column) m.log (p.map (Fp2.toK U))
  | none => ∑ i ∈ Finset.range (2 ^ m.log), X (m.row * width + m.column + i)

/-- **A J site claim is true of `X`**: its value is the coefficient-weighted sum of its terms. -/
def SiteTrue (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K) (c : SiteJ) : Prop :=
  c.value.toK U = (c.terms.map fun m => m.coef.toK U * termSem U ev X m).sum

/-- Every claim of a list is true of `X`. -/
def WideTrue (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K) (w : List SiteJ) : Prop :=
  ∀ c ∈ w, SiteTrue U ev X c

theorem termJ_pos (physical : ℕ) : physical / width * width + physical % width = physical := Nat.div_add_mod' _ _

/-- **A true `eval_claims` claim of an aligned in-plane record makes the record true.** -/
theorem recTrue_of_siteTrue (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (X : ℕ → K) (x : ℕ × TermClaim) (hal : 2 ^ x.2.logSize ∣ wideOffset x.1 x.2) (hlog : x.2.logSize ≤ widthLog)
    (h : SiteTrue U ev X (siteOfRec x)) : RecTrue U ev X x := by
  unfold SiteTrue siteOfRec at h
  rw [splitJ_one _ _ _ _ hal hlog] at h
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    termSem, termJ, termJ_pos, pow_zero, Finset.range_one, Finset.sum_singleton, Nat.add_zero] at h
  unfold RecTrue
  rw [wk, h, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_one, toK_fp2U]
  have hwk : (wk U : Word2 → K) = fun x => (fromW2 x).toK U := rfl
  rw [hwk]
  simp only [List.map_map, Function.comp_def]
  ring

/-- J4's census invariant gives each record the alignment `split` needs. -/
theorem inv_aligned (c : Census) (hinv : CensusInv c) (x : ℕ × TermClaim) (hx : x ∈ c) :
    2 ^ x.2.logSize ∣ wideOffset x.1 x.2 ∧ x.2.logSize ≤ widthLog := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨hspan, -, halign, -⟩ := (hinv j hj).1
  have hlog : (c[j]).2.logSize ≤ widthLog := (Nat.pow_le_pow_iff_right (by norm_num)).mp hspan
  refine ⟨?_, hlog⟩
  unfold wideOffset
  refine Nat.dvd_add (Dvd.dvd.mul_left ?_ _) (Nat.dvd_of_mod_eq_zero halign)
  exact Nat.pow_dvd_pow 2 hlog

/-- **`hlink` at census level**: on a census with J4's invariant, every claim `into_wide` makes true of `X` ⇒ every
census record true of `X`. -/
theorem censusTrue_of_wideTrue (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (X : ℕ → K) (c : Census) (hinv : CensusInv c) (h : WideTrue U ev X (evalClaimsJ c)) : CensusTrue U ev X c := by
  intro x hx
  obtain ⟨hal, hlog⟩ := inv_aligned c hinv x hx
  exact recTrue_of_siteTrue U hU ev X x hal hlog (h _ (List.mem_map_of_mem hx))

end Sem

/-! ## 3. `hlink` at run level, and the run statement -/

section Link

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Bytes InSeg OutSeg Blk JointProof : Type}

/-- **On every accepted trace `jEvalClaims` refuses nothing and returns `evalClaimsJ` of the finished census.** -/
theorem jEvalClaims_trace {Sg : Sig} {E : Entry Sg} {R : RunSteps Sg} {B : BlockSteps Sg} {I : StageSteps Sg}
    {BT : ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof}
    {JT : ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof} {l : ℕ} {segs : List Sg.Bytes}
    (T : ZK60.J.RunTrace E R B I BT JT l segs) : jEvalClaims T.c = some (evalClaimsJ T.c) := by
  have hw := censusRun_wideOk _ _ T.censusRun_eq
  unfold jEvalClaims
  simp [hw]

/-- J's wide claims of every accepted trace at `G` are true of `X G`. -/
def WideOK (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (List SiteJ) JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (l : ℕ)
    (segs : (QB L → Dig) → List Bytes) (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (G : QB L → Dig) : Prop :=
  ∀ T : JTrace E R I JT J tags cfg first l segs G, WideTrue U ev (X G) T.wc

/-- **`hlink` DISCHARGED** (`jopen_bound`'s `hlink`): on the instance, with `R`'s `evalClaims` J's `into_wide`
(`jEvalClaims`), J's wide claims true at `G` ⇒ every census record of every accepted trace true at `G`. -/
theorem jlink (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (List SiteJ) JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (l : ℕ)
    (segs : (QB L → Dig) → List Bytes) (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (X : (QB L → Dig) → ℕ → K) (hEv : ∀ G, (R G).evalClaims = jEvalClaims) (G : QB L → Dig)
    (hw : WideOK E R I JT J tags cfg first l segs U ev X G) :
    CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l segs U ev
      X G := by
  intro T
  have he := T.heval
  rw [hEv G, jEvalClaims_trace T, Option.some.injEq] at he
  obtain ⟨-, hinv, -⟩ := T.census_entries
  have hwt := hw T
  rw [← he] at hwt
  exact censusTrue_of_wideTrue U hU ev (X G) T.c hinv hwt

/-- **J's opening term with `hlink` discharged**: J's first rung (D89: the W2 event holds yet J's wide claims are
false of `X`) plus its later rungs (the W2 event fails). -/
theorem jopen_bound_wide (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (List SiteJ) JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (l : ℕ)
    (segs : (QB L → Dig) → List Bytes) (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (X : (QB L → Dig) → ℕ → K) (hEv : ∀ G, (R G).evalClaims = jEvalClaims) (W2GoodJ : (QB L → Dig) → Prop)
    (εJf εJl : ℝ≥0∞)
    (hFirstJ : prH (fun G => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ W2GoodJ G ∧ ¬ WideOK E R I JT J tags cfg first l segs U ev X G) ≤ εJf)
    (hLaterJ : prH (fun G => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G ∧ ¬ W2GoodJ G) ≤ εJl) :
    prH (fun G => RunAcc E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
        segs G
      ∧ ¬ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l segs
        U ev X G) ≤ εJf + εJl :=
  jopen_bound _ _ _ W2GoodJ εJf εJl
    (fun G _ hw => jlink E R I JT J tags cfg first l segs U hU ev X hEv G hw) hFirstJ hLaterJ

end Link

section RunM2

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Bytes InSeg OutSeg Blk JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS FOR J, MILESTONE 2.** On the instance (J1's block stage = J6's `jBlockVerify`, one J5 block
tower, `R`'s `evalClaims` = J's `into_wide`): the probability that J's run verifier accepts while the run relation
fails is at most J's FIRST-RUNG term `εJf` (D89), J's later rungs `εJl`, the stage terms `εIn`, `εOut`, and J6's
per-block terms without the IO term. Discharged here: J6's `hEnd` (milestone 1), the run–block bridge `hBr` up to the
block provers' header (`HdrOK`, `jBr_of_hdr`), and `hlink` (`jlink`). Explicit: `HdrOK`, extraction stability
`hcsIO`, the stages `hIn`/`hOut`, the first rungs (`hFirstJ`, each `hFirst k`) and the later rungs' Fiat–Shamir lift
(`hLaterJ`, each `hLater k`).
The conclusion includes the blocks' chaining `JChain` (slots 21 and 22; `jchain_planes`), at the added cost
`Σ_{k<26} εio k` (`hIO`, discharged by `jio_bound_run`, `JRunChain.lean`). -/
theorem jrun_knowledge_m2 (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk (List SiteJ) JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (List SiteJ) JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg ∧ (J k).first = first) (l : ℕ) (segs : (QB L → Dig) → List Bytes)
    (hEv : ∀ G, (R G).evalClaims = jEvalClaims)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay) (hjp : ∀ k, (bi k).jp = J k)
    (hHdr : ∀ G (T : JTrace E R I JT J tags cfg first l segs G) k (hk : k < blocks),
      HdrOK key domain (bi k).hdrLen G ((bi k).A.run G) (R G) k (T.st k).1 (T.blk k hk).fr)
    (hcsIO : ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
        segs G → ∀ k < blocks, ∀ c,
      (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .inp c = ioSem U ev (X G) (2 * k + 1) c
        ∧ (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .out c = ioSem U ev (X G) (2 * (k + 1)) c)
    (InSat OutSat W2GoodJ : (QB L → Dig) → Prop)
    (εJf εJl εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    (hFirstJ : prH (fun G => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ W2GoodJ G ∧ ¬ WideOK E R I JT J tags cfg first l segs U ev X G) ≤ εJf)
    (hLaterJ : prH (fun G => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G ∧ ¬ W2GoodJ G) ≤ εJl)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l segs
        U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l segs
        U ev X G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    (hM : ∀ k < blocks, prH (evM U key domain hs hL k (bi k)) ≤ εM k)
    (hSc : ∀ k < blocks, prH (evSc U key domain hs hL k (bi k)) ≤ εsc k)
    (hRel : ∀ k < blocks, prH (evRel U key domain hs hL k (bi k)) ≤ εrel k)
    (hLk : ∀ k < blocks, prH (evLk U key domain hs hL fams k (bi k)) ≤ εlk k)
    -- the chaining (slots 21 and 22): the blocks' common reading of J's planes, the IO slots' event
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < blocks, prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ evIO U key domain hs hL π ix k (bi k) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
          segs U ev X G ∧ InSat G ∧ OutSat G ∧ (∀ k < blocks, BSat key domain hs hL (bi k) G)
          ∧ JChain key domain hs hL π ix bi X G))
      ≤ (εJf + εJl) + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range blocks, εio k :=
  jrun_knowledge_hdr U hU key domain hs hL E R I JT J tags cfg first hJt l segs ev X fams hF hW h24 bi hjp hHdr hcsIO
    InSat OutSat (εJf + εJl) εIn εOut εfirst εlater εM εsc εrel εlk
    (jopen_bound_wide E R I JT J tags cfg first l segs U hU ev X hEv W2GoodJ εJf εJl hFirstJ hLaterJ)
    hIn hOut hFirst hLater hM hSc hRel hLk π ix εio hIO

end RunM2

end ZK60.J.Run
