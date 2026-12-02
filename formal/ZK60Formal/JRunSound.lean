/-
D63 for profile J (`w16b6j-dev-v1`), lane J7, MILESTONE 1, part 2: **RUN SOUNDNESS for J** (the
`RunStgShieldU1Run` analogue at the level of J's run predicate) with **J6's `hEnd` DISCHARGED at run level**: the 26
blocks' IO terminals are J's census records, all 54 go to ONE opening of J's tower on the root bound in segment 0, so
the 26 per-block IO terms of J6 become ONE J-opening term.

Read 2026-12-02 at head fcdb36316 (paths relative to `ops/zkp-mvp/gpu-metal/`; `pb/` = `hashline/src/private_block/`;
nothing there is changed):
* `pb/argument.rs:2361-2372` (the claims loop: the selected lane's private table is RECORDED by `io.record`, every
  other table's `build_claim` is pushed), `pb/joint_boundary.rs:425-445` (`StageIo::record`: one slice, its
  coefficient times `cd`, the claim point, `cm`, the terminal), `:515-548` (`ClaimCensus::push`, `into_wide`: one
  claim per record, its value zipped), `wide/wide_claim.rs:147-175` (`eval_claims`: the record's data part on the
  plane `site.row()`, plus `cm·X[re] + cm·U·X[im]` at the site's mask pair);
* `pb/protocol.rs:4474-4480`, `:4565` (`verify_core_joint`: no claim on the IO commitments may remain);
* `pb/token_io/classify_joint_run.rs:16-108` and `pb/joint_boundary.rs:706-728` (the run and `VerifierRun`, via
  `JRunTrace.lean`).

**What is proved.**
* `ioSem` is the semantics of a W16R2 IO claim in J: its one data part on J's plane `siteRow s` (under the same data
  evaluation `ev` that J's wide claims use) and its two mask parts on J's mask pair of the site `s`.
  `ioSem_of_record`: if J recorded that terminal (`recordOf`) and the census record is true of J's matrix
  (`RecTrue`, the claim `eval_claims` makes of it), then `ioSem` of W16R2's claim equals the claim's value.
* `jSlotClaims_io`, `jSlotsLoop_io`, **`jAccW_io`**: on J's acceptance, EVERY IO claim of the W16R2 slot run (the
  accumulator of J6's `JAccW`) is the `build_claim` of a terminal that J recorded into the block's census records;
  none is left over (J's own IO claims are empty, `jBlockVerify_ok`).
* **`ioTrue_of_recs`**: so if block `k`'s two census records are true of J's matrix, J6's `IOTrue` holds with the IO
  semantics read from J's planes `k` (input, site `2k + 1`) and `k + 1` (output, site `2(k + 1)`).
* `jblock_cover`: J6's case split, pointwise (J's block accepts and `BlockSat` fails ⇒ one of J6's seven events).
* THE CHAINING (Antigravity's Audit B, finding 1): `IORel`, `BIO` (block `k`'s extracted input and output planes are J's
  planes `k` and `k + 1`, slots 21 and 22), `evIO` (the IO slots' event), `jblock_cover_io` (J6's case split for the
  tie), `JChain`, **`jchain_planes`** (block `k`'s output IS block `k + 1`'s input; block 0's input is J's plane at
  IN-C's output site 0; the last block's output is J's plane at OUT-C's input site 53).
* **`jrun_knowledge`** (the run statement): the probability that J's run verifier ACCEPTS while the run relation fails
  (J's census records false of J's extracted matrix, IN-C's or OUT-C's relation false, some block's `BlockSat` false,
  or the blocks not chained through J's planes, `JChain`) is at most
  `εJ + εIn + εOut + Σ_{k<26} (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k) + Σ_{k<26} εio k`: J6's per-block
  terms WITHOUT `εend` (discharged by `ioTrue_of_recs` and `RunTrace.census_spec`), one J-opening term, two stage
  terms, and the IO slots' terms the chaining adds (`hIO`; `JRunChain.jio_bound_run` bounds each by one define
  schedule's Fiat–Shamir term).
* `withIO`, `withIO_hcsIO`, **`jrun_knowledge_stable`**: with each block's IO semantics built by `withIO` from a
  per-block reading `Xc k` of J's matrix, `hcsIO` reduces to extraction stability (`Xc k` at block `k`'s cuts is the
  run's `X`).
* `jopen_bound`: the J-opening term splits as J6's tower term does, into J's first rung (D89, explicit) and the later
  rungs, through the link from J's wide claims to the census records.

**Hypotheses that remain explicit** (each named in the statement):
* `hBr`, the run–block bridge: on an accepted run, block `k`'s prover output passes J6's `JBlockAcc` after a header
  of `hdrLen k` operations, and the census records `jBlockVerify` returns are the ones J1's `blockStep` pushed. This is
  the concrete run transcript model (W16R2's `RtRun`/`ab_*` layer, `RunBlkU1Spec.lean`); milestone 2.
* `hcsIO`, extraction stability: block `k`'s IO semantics `csX` reads J's matrix extracted at J's root (the same
  matrix at every block). J's root is bound in segment 0, before every block (`RunTrace.hinC`), so the extraction from
  the log cut at block `k`'s roots contains it; the instance proves this as W16R2's `colsMJ_stable` does.
* `hlink` (in `jopen_bound`): J's wide claims true ⇒ every census record true (`eval_claims`, J5's model of
  `wide_claim.rs`; J1 keeps `evalClaims` abstract), and J's tower soundness: the first rung (D89) and the later rungs'
  Fiat–Shamir lift (J2/J5), as in J6.
* the stage terms `hIn`, `hOut`: IN-C's and OUT-C's relations given their IO terminal is true of J's planes 0 and 26.
  Their logic is W16R2's except the IO slot's routing (J1's record); reusing `shdU1_inst_hdin_cl`/`shdU1_inst_hdout`
  needs the concrete run transcript (milestone 2).
* the numeric 97-bit budget is not stated (it depends on the first rung, D89).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunTrace
import ZK60Formal.JBlockSound

set_option autoImplicit false

namespace ZK60.J.Run

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. Words, census records, and the IO claims' semantics in J -/

section Sem

/-- A raw-limb word back to the executable `Fp2`. -/
def fromW2 (x : Word2) : Fp2 := ⟨⟨UInt64.ofNat x.1⟩, ⟨UInt64.ofNat x.2⟩⟩

theorem fromW2_w2 (x : Fp2) : fromW2 (Blk.w2 x) = x := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := x
  simp [fromW2, Blk.w2]

/-- `record`'s coefficient product on raw limbs is the executable product. -/
theorem mulW_w2 (a b : Fp2) : mulW (Blk.w2 a) (Blk.w2 b) = Blk.w2 (Fp2.mul a b) := by
  show Blk.w2 (Fp2.mul (fromW2 (Blk.w2 a)) (fromW2 (Blk.w2 b))) = _
  rw [fromW2_w2, fromW2_w2]

variable {K : Type} [Field K] [Algebra GF K]

/-- A census word as an element of `K`. -/
def wk (U : K) (x : Word2) : K := (fromW2 x).toK U

theorem wk_w2 (U : K) (x : Fp2) : wk U (Blk.w2 x) = x.toK U := by rw [wk, fromW2_w2]

theorem toK_fp2U (U : K) : fp2U.toK U = U := by
  simp [Fp2.toK, fp2U, ZK60.Hiding.fp2, Fp.one, Fp.zero, Fp.toGF]

/-- **A census record is TRUE of J's matrix** `X` (its words as elements of `K`), under the data evaluation `ev`
(`ev X off log point`: the claim on the dyadic cube `[off, off + 2^log)` of the message at `point`, which J's `split`
realizes; abstract here, J2/J5): `value = coef·ev(X, row·WIDTH + column, log, point) + cm·(X[re] + U·X[im])`, the
claim `eval_claims` makes of the record (`wide_claim.rs:147-175`, `joint_boundary.rs:532-548`). -/
def RecTrue (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K) (x : ℕ × TermClaim) : Prop :=
  wk U x.2.value = wk U x.2.coef * ev X (wideOffset x.1 x.2) x.2.logSize (x.2.point.map (wk U))
    + wk U x.2.mask * (X (maskPair x.1).1 + U * X (maskPair x.1).2)

/-- Every record of a census is true of `X`. -/
def CensusTrue (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K) (c : Census) : Prop :=
  ∀ x ∈ c, RecTrue U ev X x

/-- **The semantics of a W16R2 IO claim in J**, at census site `s`: its data part on J's plane `siteRow s` (column
`offset`) and its two mask parts on J's mask pair of the site. J keeps the data part and replaces W16R2's IO mask rows
by the site's pair (`recordOf_some`, `wide_claim.rs:163-170`). A claim of any other form is read as `0`. -/
def ioSem (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K) (s : ℕ) (c : Block.ZClaim) : K :=
  match c.parts with
  | [d, m1, m2] => d.coef.toK U * ev X (siteRow s * width + d.offset) d.logSize (d.point.map (Fp2.toK U))
      + m1.coef.toK U * X (maskPair s).1 + m2.coef.toK U * X (maskPair s).2
  | _ => 0

/-- **A recorded terminal whose census record is true has a true W16R2 IO claim** under `ioSem`. -/
theorem ioSem_of_record (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (X : ℕ → K) (s : ℕ) (P : BlockParams) (p : Priv) (point : List Fp2) (cd cm value : Fp2) (tc : TermClaim)
    (h : recordOf p point cd cm value = some tc) (ht : RecTrue U ev X (s, tc)) :
    ioSem U ev X s (buildClaim P p point cd cm value) = (buildClaim P p point cd cm value).value.toK U := by
  obtain ⟨off, coefficient, hs, -, rfl, -, -⟩ := recordOf_some P p point cd cm value tc h
  unfold RecTrue at ht
  simp only [wideOffset, mulW_w2, wk_w2, List.map_map] at ht
  have hpt : point.map (wk U ∘ Blk.w2) = point.map (Fp2.toK U) := by
    congr 1
    funext x
    exact wk_w2 U x
  rw [hpt, Fp2.toK_mul U hU] at ht
  simp only [buildClaim, hs, ioSem, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_one, toK_fp2U, ht]
  ring

end Sem

/-! ## 2. Every IO claim of the W16R2 slot run is a recorded terminal -/

section IO

/-- **A W16R2 IO claim that J recorded**: the `build_claim` of a private table whose census record (with lane `ln`)
is in `rs`. -/
def RecBy (P : BlockParams) (ln : Lane) (c : Block.ZClaim) (rs : List (Lane × TermClaim)) : Prop :=
  ∃ p point cd cm value tc, c = buildClaim P p point cd cm value ∧ recordOf p point cd cm value = some tc
    ∧ (ln, tc) ∈ rs

theorem RecBy.mono {P : BlockParams} {ln : Lane} {c : Block.ZClaim} {rs rs' : List (Lane × TermClaim)}
    (h : RecBy P ln c rs) (hs : rs ⊆ rs') : RecBy P ln c rs' := by
  obtain ⟨p, point, cd, cm, value, tc, h1, h2, h3⟩ := h
  exact ⟨p, point, cd, cm, value, tc, h1, h2, hs h3⟩

/-- The invariant between W16R2's claims `cW` and J's claims `cJ`: each IO claim of W16R2 is J's, or recorded. -/
def IOInv (P : BlockParams) (cW cJ : Claims4) (rs : List (Lane × TermClaim)) : Prop :=
  (∀ c ∈ cW.inp, c ∈ cJ.inp ∨ RecBy P .input c rs) ∧ (∀ c ∈ cW.out, c ∈ cJ.out ∨ RecBy P .output c rs)

theorem IOInv.mono {P : BlockParams} {cW cJ : Claims4} {rs rs' : List (Lane × TermClaim)} (h : IOInv P cW cJ rs)
    (hs : rs ⊆ rs') : IOInv P cW cJ rs' :=
  ⟨fun c hc => (h.1 c hc).imp id (fun r => r.mono hs), fun c hc => (h.2 c hc).imp id (fun r => r.mono hs)⟩

theorem IOInv.push_both {P : BlockParams} {cW cJ : Claims4} {rs : List (Lane × TermClaim)} (h : IOInv P cW cJ rs)
    (cm : Cm) (z : Block.ZClaim) : IOInv P (cW.push cm z) (cJ.push cm z) rs := by
  cases cm with
  | a => exact h
  | h => exact h
  | inp =>
    refine ⟨fun c hc => ?_, h.2⟩
    simp only [Claims4.push, List.mem_append, List.mem_singleton] at hc ⊢
    rcases hc with hc | rfl
    · exact (h.1 c hc).imp Or.inl id
    · exact Or.inl (Or.inr rfl)
  | out =>
    refine ⟨h.1, fun c hc => ?_⟩
    simp only [Claims4.push, List.mem_append, List.mem_singleton] at hc ⊢
    rcases hc with hc | rfl
    · exact (h.2 c hc).imp Or.inl id
    · exact Or.inl (Or.inr rfl)

theorem IOInv.push_rec {P : BlockParams} {cW cJ : Claims4} {rs : List (Lane × TermClaim)} (h : IOInv P cW cJ rs)
    (p : Priv) (point : List Fp2) (cd cm value : Fp2) (ln : Lane) (tc : TermClaim) (hl : ioLane p.cm = some ln)
    (hr : recordOf p point cd cm value = some tc) :
    IOInv P (cW.push p.cm (buildClaim P p point cd cm value)) cJ (rs ++ [(ln, tc)]) := by
  have hsub : rs ⊆ rs ++ [(ln, tc)] := List.subset_append_left _ _
  have hnew : (ln, tc) ∈ rs ++ [(ln, tc)] := by simp
  have h' := h.mono hsub
  cases hcm : p.cm with
  | a => rw [hcm] at hl; cases hl
  | h => rw [hcm] at hl; cases hl
  | inp =>
    rw [hcm] at hl
    simp only [ioLane, Option.some.injEq] at hl
    subst hl
    refine ⟨fun c hc => ?_, h'.2⟩
    simp only [Claims4.push, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact h'.1 c hc
    · exact Or.inr ⟨p, point, cd, cm, value, tc, rfl, hr, hnew⟩
  | out =>
    rw [hcm] at hl
    simp only [ioLane, Option.some.injEq] at hl
    subst hl
    refine ⟨h'.1, fun c hc => ?_⟩
    simp only [Claims4.push, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact h'.2 c hc
    · exact Or.inr ⟨p, point, cd, cm, value, tc, rfl, hr, hnew⟩

/-- **J's claims loop against W16R2's**: the invariant is kept, with the slot's records appended. -/
theorem jSlotClaims_io (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2)
    (base : List (Lane × TermClaim)) :
    ∀ (tabs : List Tab) (k : ℕ) (cJ cW : Claims4) (rs : List (Lane × TermClaim)) (cl : Claims4)
      (rs' : List (Lane × TermClaim)), jSlotClaims P sel rho es terms tabs k cJ rs = .ok (cl, rs') →
      IOInv P cW cJ (base ++ rs) → IOInv P (slotClaims P rho es terms tabs k cW) cl (base ++ rs')
  | [], k, cJ, cW, rs, cl, rs', h, hi => by
    simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hi
  | .priv p :: ts, k, cJ, cW, rs, cl, rs', h, hi => by
    simp only [jSlotClaims] at h
    simp only [slotClaims]
    rcases sel with _ | ln
    · exact jSlotClaims_io P none rho es terms base ts (k + 1) _ _ rs cl rs' h (hi.push_both _ _)
    · simp only at h
      split_ifs at h with hl
      · split at h
        · rename_i tc hrec
          refine jSlotClaims_io P (some ln) rho es terms base ts (k + 1) cJ _ _ cl rs' h ?_
          rw [← List.append_assoc]
          exact hi.push_rec p _ _ _ _ ln tc hl hrec
        · cases h
      · exact jSlotClaims_io P (some ln) rho es terms base ts (k + 1) _ _ rs cl rs' h (hi.push_both _ _)
  | .eq pt st :: ts, k, cJ, cW, rs, cl, rs', h, hi => by
    simp only [jSlotClaims] at h
    simp only [slotClaims]
    exact jSlotClaims_io P sel rho es terms base ts k cJ cW rs cl rs' h hi
  | .pub v :: ts, k, cJ, cW, rs, cl, rs', h, hi => by
    simp only [jSlotClaims] at h
    simp only [slotClaims]
    exact jSlotClaims_io P sel rho es terms base ts k cJ cW rs cl rs' h hi

variable (H : HIn → Dig)

/-- **J's slot loop against W16R2's**: an accepting J slot loop is an accepting W16R2 slot loop (as
`jSlotsLoop_sim`) whose accumulator keeps the invariant with J's claims and J's census records. -/
theorem jSlotsLoop_io (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (sps : List SlotProof) (recs : List SlotRec) (s : ℕ) (accJ accW : Acc) (ios : List (Lane × TermClaim))
      (t : Tr) (recs' : List SlotRec) (accJ' : Acc) (ios' : List (Lane × TermClaim)) (t' : Tr),
      jSlotsLoop H P k b g a recs s sps accJ ios t = .ok (recs', accJ', ios', t') →
      accJ = { accW with claims := accJ.claims } → IOInv P accW.claims accJ.claims ios →
      ∃ accW', slotsLoop H P b g a recs s sps accW t = .ok (recs', accW', t')
        ∧ IOInv P accW'.claims accJ'.claims ios'
  | [], recs, s, accJ, accW, ios, t, recs', accJ', ios', t', h, _, hio => by
    simp only [jSlotsLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨accW, rfl, hio⟩
  | sp :: sps, recs, s, accJ, accW, ios, t, recs', accJ', ios', t', h, he, hio => by
    simp only [jSlotsLoop] at h
    split at h
    · cases h
    · rename_i r aJ1 new t1 hstep
      obtain ⟨-, a1, df, cl, hs, hdf, hcl, rfl⟩ := jSlotStep_ok H P k s _ sp accJ t r aJ1 new t1 hstep
      rw [he] at hs
      obtain ⟨df', hdf', -, hsW⟩ := slotStep_withClaims H P s _ sp _ t r a1 t1 accW.claims hs
      rw [hdf] at hdf'
      cases hdf'
      have hsW' : slotStep H P s (histOf b g a recs) sp accW t
          = .ok (r, { a1 with claims := slotClaims P r.rho r.es r.terms df.tabs 0 accW.claims }, t1) := hsW
      have hio' := jSlotClaims_io P (selected k s) r.rho r.es r.terms ios df.tabs 0 accJ.claims accW.claims [] cl new
        hcl (by simpa using hio)
      obtain ⟨accW', hW, hio''⟩ := jSlotsLoop_io P k b g a sps (recs ++ [r]) (s + 1)
        { a1 with claims := cl } { a1 with claims := slotClaims P r.rho r.es r.terms df.tabs 0 accW.claims }
        (ios ++ new) t1 recs' accJ' ios' t' h rfl hio'
      refine ⟨accW', ?_, hio''⟩
      simp only [slotsLoop, hsW']
      exact hW

end IO

section AccIO

variable {L : ℕ}

/-- **On J's acceptance, every IO claim of J6's W16R2 slot run is a terminal J recorded** into the block's census
records `ios` (the records `jBlockVerify` returns): the input claims with lane `input`, the output claims with lane
`output`. -/
theorem jAccW_io {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (h : JAccW key domain J k hdrLen G out bga rs acc) :
    ∃ ios t', jBlockVerify (liftH G) J k out.2 out.1.2
        (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1) = some (ios, t')
      ∧ (∀ c ∈ acc.claims.inp, RecBy J.P .input c ios) ∧ (∀ c ∈ acc.claims.out, RecBy J.P .output c ios) := by
  obtain ⟨⟨-, -, ios, t', hv⟩, hbga, t4w, -, -, -, hW, -, -, -⟩ := h
  refine ⟨ios, t', hv, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, recs, accJ, -, t4, -, -, hsl, -, -, -, -, -, -, -, hinp, hout⟩ :=
    jBlockVerify_ok (liftH G) J k out.2 out.1.2 _ ios t' hv
  unfold jBlockSlots at hsl
  dsimp only at hsl
  split at hsl
  · rename_i res hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at hsl
    obtain ⟨-, rfl⟩ := hsl
    obtain ⟨accW', hW', hio⟩ := jSlotsLoop_io (liftH G) J.P k _ _ _ out.2.slots [] 0 {} {} [] _ recs accJ ios t4
      hloop rfl ⟨fun c hc => by simp at hc, fun c hc => by simp at hc⟩
    subst hbga
    rw [hW] at hW'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hW'
    obtain ⟨-, rfl, -⟩ := hW'
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rcases hio.1 c hc with h1 | h1
      · rw [hinp] at h1; cases h1
      · exact h1
    · rcases hio.2 c hc with h1 | h1
      · rw [hout] at h1; cases h1
      · exact h1
  · cases hsl

end AccIO

/-! ## 3. J6's `hEnd` from the census records -/

section End

variable {K : Type} [Field K] [Algebra GF K]

/-- **J6's `IOTrue` from block `k`'s two census records**: if the block's records are exactly its input `ti` and its
output `tO`, both true of J's matrix at their sites `2k + 1` and `2(k + 1)`, and the block's IO semantics is `ioSem` on
those sites, then every IO claim of the W16R2 slot run that J recorded is true. -/
theorem ioTrue_of_recs (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K)
    (P : BlockParams) (k : ℕ) (cs : Cm → Block.ZClaim → K)
    (hcsI : ∀ c, cs .inp c = ioSem U ev X (2 * k + 1) c) (hcsO : ∀ c, cs .out c = ioSem U ev X (2 * (k + 1)) c)
    (ti tO : TermClaim) (hti : RecTrue U ev X (2 * k + 1, ti)) (htO : RecTrue U ev X (2 * (k + 1), tO))
    (acc : Acc) (ios : List (Lane × TermClaim)) (hios : ios = [(.input, ti), (.output, tO)])
    (hin : ∀ c ∈ acc.claims.inp, RecBy P .input c ios) (hout : ∀ c ∈ acc.claims.out, RecBy P .output c ios) :
    IOTrue U cs acc := by
  subst hios
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨p, point, cd, cm, value, tc, rfl, hrec, hmem⟩ := hin c hc
    simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, List.mem_nil_iff, or_false, true_and] at hmem
    subst hmem
    rw [hcsI]
    exact ioSem_of_record U hU ev X _ P p point cd cm value _ hrec hti
  · obtain ⟨p, point, cd, cm, value, tc, rfl, hrec, hmem⟩ := hout c hc
    simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, List.mem_nil_iff, or_false, true_and,
      false_or] at hmem
    subst hmem
    rw [hcsO]
    exact ioSem_of_record U hU ev X _ P p point cd cm value _ hrec htO

end End

/-! ## 4. One block's instance and J6's events -/

section Events

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]

/-- **One block's instance of J6's statement**: J's block parameters, the header length, the block's prover (its
output is the header and the frame), the slot polynomials, the claim and `M` semantics, the block's public statement,
the extraction, and the first rung's W2 event (D89). -/
structure BlkInst (K : Type) [Field K] [Algebra GF K] (L : ℕ) (SrcC FP : Type) (S : ZK60.Block.BlockShape)
    {Ct Cw Cg Cj Cd Cf : Type} (Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf) where
  jp : JParams SrcC FP
  hdrLen : ℕ
  A : OC (QB L) Dig JOut
  F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape jp.P j).1 + (slotShape jp.P j).2.1) → K) → K
  csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K
  msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K
  Pb : ZK60.Block.BlockPublic S
  Bp : ZK60.Layout.W16Pub S Pb Lay
  xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data Ct Cw Cg Cj Cd Cf
  W2Good : (QB L → Dig) → Prop

variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- Block `k`'s J verifier accepts (J6's `JBlockAcc`). -/
def BAcc (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G)

/-- The extraction's cuts for block `k`'s prover. -/
abbrev bcu (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Cuts3 L := cutsOf key domain hs hL bi.A G

/-- The prover's roots for block `k`. -/
abbrev brt (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : RootsO := rootsOf (bi.A.run G).2

/-- Block `k`'s relation: `BlockSat` of the extracted witness (J6's conclusion). -/
def BSat (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ZK60.Block.BlockSat bi.Pb (fun p => (bi.xtE (bcu key domain hs hL bi G) (brt bi G)).X (Lay.dPos p))
    (fun p => (bi.xtE (bcu key domain hs hL bi G) (brt bi G)).X2 (Lay.dPos p))
    (ZK60.Layout.toWit Lay (bi.xtE (bcu key domain hs hL bi G) (brt bi G)))

/-- J6's event `hFirst` (the first rung, D89). -/
def evFirst (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ bi.W2Good G ∧ ¬ TowerTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc

/-- J6's event `hLater` (the later rungs). -/
def evLater (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc ∧ ¬ bi.W2Good G

/-- J6's event `hM`. -/
def evM (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ ¬ MTrue U (bi.msX (bcu key domain hs hL bi G) (brt bi G)) (acc.fs ++ acc.hostFs)

/-- J6's event `hEnd` (the IO terminals): DISCHARGED at run level by `jrun_knowledge`. -/
def evEnd (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ ¬ IOTrue U (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc

/-- J6's event `hSc`. -/
def evSc (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ OpenTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G))
        (bi.msX (bcu key domain hs hL bi G) (brt bi G)) acc
    ∧ ¬ (∀ j r, rs[j]? = some r → r.claimed.toK U
        = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j)))

/-- J6's event `hRel`. -/
def evRel (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ OpenTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G))
        (bi.msX (bcu key domain hs hL bi G) (brt bi G)) acc
    ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
        = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j)))
    ∧ ¬ ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (bcu key domain hs hL bi G) (brt bi G))

/-- J6's event `hLk`. -/
def evLk (fams : List (ℕ × ℕ)) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ OpenTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G))
        (bi.msX (bcu key domain hs hL bi G) (brt bi G)) acc
    ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
        = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j)))
    ∧ ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (bcu key domain hs hL bi G) (brt bi G)) fams

/-- **J6's case split, pointwise**: if block `k`'s J verifier accepts and `BlockSat` fails, one of J6's seven events
holds (`jblock_knowledge_acc`'s proof). -/
theorem jblock_cover (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams)
    (h24 : S.h24 = true) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig)
    (hacc : BAcc key domain k bi G) (hns : ¬ BSat key domain hs hL bi G) :
    evFirst U key domain hs hL k bi G ∨ evLater key domain k bi G ∨ evM U key domain hs hL k bi G
      ∨ evEnd U key domain hs hL k bi G ∨ evSc U key domain hs hL k bi G ∨ evRel U key domain hs hL k bi G
      ∨ evLk U key domain hs hL fams k bi G := by
  obtain ⟨bga, rs, acc, hw⟩ := jAccW_of key domain bi.jp k bi.hdrLen G (bi.A.run G) hacc
  by_cases hw2 : bi.W2Good G
  · by_cases ht : TowerTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc
    · by_cases hm : MTrue U (bi.msX (bcu key domain hs hL bi G) (brt bi G)) (acc.fs ++ acc.hostFs)
      · by_cases hio : IOTrue U (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc
        · have ho := (openTrue_iff U bi.jp.P _ _ acc).mpr ⟨ht, hio, hm⟩
          by_cases hcl : ∀ j r, rs[j]? = some r → r.claimed.toK U
              = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j))
          · by_cases hrel : ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (bcu key domain hs hL bi G) (brt bi G))
            · by_cases hlk : ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp
                  (bi.xtE (bcu key domain hs hL bi G) (brt bi G)) fams
              · exact absurd (ZK60.Layout.blockSat_of_slots bi.Pb Lay bi.Bp _ fams hF hW h24 hrel hlk) hns
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨bga, rs, acc, hw, ho, hcl, hlk⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, ho, hcl, hrel⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, ho, hcl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, hio⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, hm⟩))
    · exact Or.inl ⟨bga, rs, acc, hw, hw2, ht⟩
  · exact Or.inr (Or.inl ⟨bga, rs, acc, hw, hw2⟩)

/-- **Block `k`'s boundary tie to J's matrix** `Xb` (slots 21 and 22, `SC_IO_IN`/`SC_IO_OUT`, `argument.rs:4090-4096`:
the zero-checks `Σ_x eq(τ, x)·(A_X(x) − In(x))` and `Σ_x eq(τ, x)·(A_X2(x) − Out(x))`): at every point `c` of the
block's `D` cube, the extracted input plane `xt.X` is J's plane `k` at the word `ix c`, and the extracted output plane
`xt.X2` is J's plane `k + 1` at the same word, both read through `π`. The planes are those of the census sites
`2k + 1` and `2(k + 1)` (`siteRow`); the word is the same for every block because both endpoints are the table
`Priv { slices: [(0, 1)], log: log D, coords: rho(0..log D) }` (`argument.rs:2634-2638`): offset `0`, one cube
layout (`ix`, the instance's MSB-first index on the common shape). -/
def IORel (π : K → GF) (ix : Ct × Cw → ℕ) (k : ℕ) (xt : ZK60.Layout.W16Data Ct Cw Cg Cj Cd Cf) (Xb : ℕ → K) :
    Prop :=
  ∀ c, xt.X c = π (Xb (k * width + ix c)) ∧ xt.X2 c = π (Xb ((k + 1) * width + ix c))

/-- Block `k`'s boundary tie on its extracted planes at `G`. -/
def BIO (π : K → GF) (ix : Ct × Cw → ℕ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (Xb : ℕ → K)
    (G : QB L → Dig) : Prop :=
  IORel π ix k (bi.xtE (bcu key domain hs hL bi G) (brt bi G)) Xb

/-- **The IO slots' event** (slots 21, 22): block `k`'s J verifier accepts, the claims, `M` and the claimed sums are
true, yet the block's planes are not tied to `Xb` (the zero-checks' Schwartz–Zippel event; `JRunChain.jio_bound`). -/
def evIO (π : K → GF) (ix : Ct × Cw → ℕ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (Xb : ℕ → K)
    (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ OpenTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G))
        (bi.msX (bcu key domain hs hL bi G) (brt bi G)) acc
    ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
        = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j)))
    ∧ ¬ BIO key domain hs hL π ix k bi Xb G

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **J6's case split for the boundary tie, pointwise**: if block `k`'s J verifier accepts and the block's planes are
not tied to `Xb`, one of J6's events `hFirst`, `hLater`, `hM`, `hEnd`, `hSc` or the IO slots' event holds. -/
theorem jblock_cover_io (π : K → GF) (ix : Ct × Cw → ℕ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (Xb : ℕ → K)
    (G : QB L → Dig) (hacc : BAcc key domain k bi G) (hn : ¬ BIO key domain hs hL π ix k bi Xb G) :
    evFirst U key domain hs hL k bi G ∨ evLater key domain k bi G ∨ evM U key domain hs hL k bi G
      ∨ evEnd U key domain hs hL k bi G ∨ evSc U key domain hs hL k bi G
      ∨ evIO U key domain hs hL π ix k bi Xb G := by
  obtain ⟨bga, rs, acc, hw⟩ := jAccW_of key domain bi.jp k bi.hdrLen G (bi.A.run G) hacc
  by_cases hw2 : bi.W2Good G
  · by_cases ht : TowerTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc
    · by_cases hm : MTrue U (bi.msX (bcu key domain hs hL bi G) (brt bi G)) (acc.fs ++ acc.hostFs)
      · by_cases hio : IOTrue U (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc
        · have ho := (openTrue_iff U bi.jp.P _ _ acc).mpr ⟨ht, hio, hm⟩
          by_cases hcl : ∀ j r, rs[j]? = some r → r.claimed.toK U
              = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨bga, rs, acc, hw, ho, hcl, hn⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, ho, hcl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, hio⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, hm⟩))
    · exact Or.inl ⟨bga, rs, acc, hw, hw2, ht⟩
  · exact Or.inr (Or.inl ⟨bga, rs, acc, hw, hw2⟩)

end Events

/-! ## 5. The union bounds for `prH` -/

section Prob

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

theorem jprH_mono {A B : (Q → D) → Prop} (h : ∀ H, A H → B H) : prH A ≤ prH B := by
  unfold prH
  exact MeasureTheory.measure_mono (fun H hH => h H hH)

theorem jprH_or (A B : (Q → D) → Prop) : prH (fun H => A H ∨ B H) ≤ prH A + prH B := by
  unfold prH
  exact MeasureTheory.measure_union_le {H | A H} {H | B H}

theorem jprH_exists (n : ℕ) (A : ℕ → (Q → D) → Prop) :
    prH (fun H => ∃ k < n, A k H) ≤ ∑ k ∈ Finset.range n, prH (A k) := by
  unfold prH
  have hset : {H : Q → D | ∃ k < n, A k H} = ⋃ k ∈ Finset.range n, {H | A k H} := by
    ext H
    simp
  rw [hset]
  exact MeasureTheory.measure_biUnion_finset_le _ _

end Prob

/-! ## 6. Run soundness -/

section Run

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **J's run accepts** at oracle `G`: J1's predicate on the run's components at `G`. -/
def RunAcc {Sg : Sig} (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg)
    (B : (QB L → Dig) → BlockSteps Sg) (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) (G : QB L → Dig) : Prop :=
  Accepts (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)

/-- **J's census is true of J's extracted matrix** `X` at oracle `G`: every record of every accepted trace. -/
def CensusOK {Sg : Sig} (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg)
    (B : (QB L → Dig) → BlockSteps Sg) (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (G : QB L → Dig) : Prop :=
  ∀ T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G), CensusTrue U ev (X G) T.c

/-- **The chaining** at `G`: every block's extracted input and output planes are J's planes `k` and `k + 1` of `X G`
(`BIO`), so consecutive blocks share J's planes (`jchain_planes`). -/
def JChain (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (π : K → GF) (ix : Ct × Cw → ℕ) (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig) : Prop :=
  ∀ k < blocks, BIO key domain hs hL π ix k (bi k) (X G) G

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **What the chaining says** (Antigravity's Audit B, finding 1): block `k`'s output plane IS block `k + 1`'s input
plane, pointwise on the cube; block 0's input is J's plane `siteRow 0`, the plane IN-C's output claim (census site 0,
`Stage.site`) is about; the last block's output is J's plane `siteRow (sites − 1)`, the plane OUT-C's input claim (site
53) is about. -/
theorem jchain_planes (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (π : K → GF) (ix : Ct × Cw → ℕ) (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig) (h : JChain key domain hs hL π ix bi X G) :
    (∀ k, k + 1 < blocks → ∀ c,
      ((bi k).xtE (bcu key domain hs hL (bi k) G) (brt (bi k) G)).X2 c
        = ((bi (k + 1)).xtE (bcu key domain hs hL (bi (k + 1)) G) (brt (bi (k + 1)) G)).X c)
    ∧ Stage.site .inC .output = some 0
    ∧ (∀ c, ((bi 0).xtE (bcu key domain hs hL (bi 0) G) (brt (bi 0) G)).X c = π (X G (siteRow 0 * width + ix c)))
    ∧ Stage.site .outC .input = some (sites - 1)
    ∧ (∀ c, ((bi (blocks - 1)).xtE (bcu key domain hs hL (bi (blocks - 1)) G) (brt (bi (blocks - 1)) G)).X2 c
        = π (X G (siteRow (sites - 1) * width + ix c))) := by
  have hb : (0 : ℕ) < blocks := by decide
  have hrow0 : siteRow 0 = 0 := by decide
  have hrowL : siteRow (sites - 1) = blocks - 1 + 1 := by decide
  refine ⟨fun k hk c => ?_, rfl, fun c => ?_, rfl, fun c => ?_⟩
  · rw [((h k (by omega)) c).2, ((h (k + 1) hk) c).1]
  · rw [hrow0, ((h 0 hb) c).1]
  · rw [hrowL, ((h (blocks - 1) (by omega)) c).2]

/-- **RUN SOUNDNESS FOR J, WITH THE BLOCKS CHAINED** (D63 lane J7; the `RunStgShieldU1Run` analogue on J's predicate,
`ShieldU1BlkIO_D`'s chaining included). For J's run verifier (J1's `accept`, components at the oracle `G`), the
probability that it ACCEPTS while the run relation fails — some census record false of J's extracted matrix `X`,
IN-C's or OUT-C's relation false, some block's `BlockSat` false, or some block's extracted input or output plane not
J's plane `k` or `k + 1` (`JChain`) — is at most the J-opening term, the two stage terms, J6's per-block terms WITHOUT
the IO term, and, added by the chaining, the IO slots' terms `εio k` (slots 21 and 22's zero-checks, `jio_bound`).
J6's `hEnd` is discharged here, because block `k`'s IO terminals are its two census records (`RunTrace.census_spec`),
true when the census is (`ioTrue_of_recs`, `jAccW_io`). The chaining's other cases fall into J6's events already
counted (`jblock_cover_io`). The first rung (D89) enters through each `hFirst k` and the J-opening term
(`jopen_bound`); the later rungs' Fiat–Shamir lift through `hLater k`. -/
theorem jrun_knowledge {Sg : Sig} (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes)
    -- J's matrix as extracted at J's root, and the data evaluation of J's wide claims
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    -- the 26 blocks' instances of J6's statement, with a common layout
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay)
    -- the run–block bridge (milestone 2: the concrete run transcript): on an accepted run, block `k`'s prover output
    -- passes J's block verifier, and the census records it returns are those the run pushed for block `k`
    (hBr : ∀ G (T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)) k (hk : k < blocks),
      BAcc key domain k (bi k) G ∧ ∀ ios t', jBlockVerify (liftH G) (bi k).jp k ((bi k).A.run G).2
        ((bi k).A.run G).1.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) ((bi k).A.run G).1.1)
          = some (ios, t') → ios = (T.blk k hk).recs)
    -- extraction stability: block `k`'s IO semantics reads J's matrix, input at site `2k + 1`, output at `2(k + 1)`
    (hcsIO : ∀ G, RunAcc E R B I BT JT l segs G → ∀ k < blocks, ∀ c,
      (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .inp c = ioSem U ev (X G) (2 * k + 1) c
        ∧ (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .out c = ioSem U ev (X G) (2 * (k + 1)) c)
    -- the stages (W16R2's stage logic; their IO terminal is J's site 0 / site 53)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    -- J's opening (`jopen_bound`: J's first rung (D89) and later rungs, through `eval_claims`)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ ¬ CensusOK E R B I BT JT l segs U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G) ≤ εOut)
    -- J6's per-block events (each discharged by J6's lemmas: `jM_bound`, `jblock_terminal_knowledge_pos`,
    -- `jrel_bound`, `jlk_bound`; the first rung and the later rungs stay explicit)
    (hFirst : ∀ k < blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    (hM : ∀ k < blocks, prH (evM U key domain hs hL k (bi k)) ≤ εM k)
    (hSc : ∀ k < blocks, prH (evSc U key domain hs hL k (bi k)) ≤ εsc k)
    (hRel : ∀ k < blocks, prH (evRel U key domain hs hL k (bi k)) ≤ εrel k)
    (hLk : ∀ k < blocks, prH (evLk U key domain hs hL fams k (bi k)) ≤ εlk k)
    -- the chaining: the blocks' common reading `π`, `ix` of J's planes, and the IO slots' event on an accepted run
    -- (slots 21 and 22; `jio_bound_run` discharges it from the zero-checks' Fiat–Shamir layer)
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < blocks, prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ evIO U key domain hs hL π ix k (bi k) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
        ∧ ¬ (CensusOK E R B I BT JT l segs U ev X G ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k) G) ∧ JChain key domain hs hL π ix bi X G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range blocks, εio k := by
  -- the seven per-block events
  let ev7 : ℕ → (QB L → Dig) → Prop := fun k G =>
    (evFirst U key domain hs hL k (bi k) G ∨ evLater key domain k (bi k) G ∨ evM U key domain hs hL k (bi k) G
      ∨ evSc U key domain hs hL k (bi k) G ∨ evRel U key domain hs hL k (bi k) G
      ∨ evLk U key domain hs hL fams k (bi k) G)
    ∨ (RunAcc E R B I BT JT l segs G ∧ evIO U key domain hs hL π ix k (bi k) (X G) G)
  have h7 : ∀ k < blocks, prH (ev7 k)
      ≤ (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k) + εio k := by
    intro k hk
    refine (jprH_or _ _).trans (add_le_add ?_ (hIO k hk))
    refine (jprH_or _ _).trans ?_
    rw [add_assoc, add_assoc, add_assoc, add_assoc]
    refine add_le_add (hFirst k hk) ((jprH_or _ _).trans (add_le_add (hLater k hk) ?_))
    refine (jprH_or _ _).trans (add_le_add (hM k hk) ?_)
    refine (jprH_or _ _).trans (add_le_add (hSc k hk) ?_)
    exact (jprH_or _ _).trans (add_le_add (hRel k hk) (hLk k hk))
  -- J6's `hEnd` event cannot occur on an accepted run with a true census
  have hnoEnd : ∀ G, RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G →
      ∀ k < blocks, ¬ evEnd U key domain hs hL k (bi k) G := by
    intro G hacc hc k hk h1
    obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
    obtain ⟨-, hios⟩ := hBr G T k hk
    obtain ⟨bga, rs, acc, hw, hnio⟩ := h1
    obtain ⟨ios, t', hv, hin, hout⟩ := jAccW_io key domain (bi k).jp k (bi k).hdrLen G _ bga rs acc hw
    have hrecs := hios ios t' hv
    obtain ⟨-, -, -, -, hblk⟩ := T.census_spec
    obtain ⟨ti, tO, hrk, hmi, hmo⟩ := hblk k hk
    have hcs := hcsIO G hacc k hk
    exact hnio (ioTrue_of_recs U hU ev (X G) (bi k).jp.P k _ (fun c => (hcs c).1) (fun c => (hcs c).2) ti tO
      (hc T _ hmi) (hc T _ hmo) acc ios (hrecs.trans hrk) hin hout)
  -- the pointwise cover
  have hcov : ∀ G : QB L → Dig, (RunAcc E R B I BT JT l segs G
        ∧ ¬ (CensusOK E R B I BT JT l segs U ev X G ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k) G) ∧ JChain key domain hs hL π ix bi X G)) →
      (((RunAcc E R B I BT JT l segs G ∧ ¬ CensusOK E R B I BT JT l segs U ev X G)
        ∨ (RunAcc E R B I BT JT l segs G ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G))
        ∨ (RunAcc E R B I BT JT l segs G ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G))
        ∨ ∃ k < blocks, ev7 k G := by
    rintro G ⟨hacc, hn⟩
    by_cases hc : CensusOK E R B I BT JT l segs U ev X G
    · by_cases hi : InSat G
      · by_cases ho : OutSat G
        · right
          by_cases hbs : ∀ k < blocks, BSat key domain hs hL (bi k) G
          · -- every block satisfied: some block's planes are not J's
            have hex : ∃ k < blocks, ¬ BIO key domain hs hL π ix k (bi k) (X G) G := by
              by_contra hall
              exact hn ⟨hc, hi, ho, hbs, fun k hk => Classical.byContradiction fun h => hall ⟨k, hk, h⟩⟩
            obtain ⟨k, hk, hnb⟩ := hex
            obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
            obtain ⟨hba, -⟩ := hBr G T k hk
            refine ⟨k, hk, ?_⟩
            rcases jblock_cover_io U key domain hs hL π ix k (bi k) (X G) G hba hnb with h1 | h1 | h1 | h1 | h1 | h1
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr (Or.inl h1))
            · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
            · exact absurd h1 (hnoEnd G hacc hc k hk)
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · exact Or.inr ⟨hacc, h1⟩
          · have hex : ∃ k < blocks, ¬ BSat key domain hs hL (bi k) G := by
              by_contra hall
              exact hbs fun k hk => Classical.byContradiction fun h => hall ⟨k, hk, h⟩
            obtain ⟨k, hk, hns⟩ := hex
            obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
            obtain ⟨hba, -⟩ := hBr G T k hk
            refine ⟨k, hk, Or.inl ?_⟩
            rcases jblock_cover U key domain hs hL fams hF hW h24 k (bi k) G hba hns with
              h1 | h1 | h1 | h1 | h1 | h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl h1))
            · exact absurd h1 (hnoEnd G hacc hc k hk)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
        · exact Or.inl (Or.inr ⟨hacc, hc, ho⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hacc, hc, hi⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hacc, hc⟩))
  refine (jprH_mono hcov).trans ((jprH_or _ _).trans ?_)
  rw [add_assoc (εJ + εIn + εOut), ← Finset.sum_add_distrib]
  refine add_le_add ((jprH_or _ _).trans (add_le_add ((jprH_or _ _).trans (add_le_add hJ hIn)) hOut))
    ((jprH_exists blocks ev7).trans ?_)
  exact Finset.sum_le_sum fun k hk => h7 k (Finset.mem_range.mp hk)

/-- **A block's claim semantics with J's IO**: `csAH` on the A and H claims; on the IO claims, `ioSem` on J's matrix
as read from the block's cuts (`Xc`), input at site `2k + 1`, output at site `2(k + 1)`. -/
def withIO (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ) (csAH : Cuts3 L → RootsO → Cm → Block.ZClaim → K)
    (Xc : Cuts3 L → RootsO → ℕ → K) : Cuts3 L → RootsO → Cm → Block.ZClaim → K :=
  fun cu rt cm c => match cm with
    | .inp => ioSem U ev (Xc cu rt) (2 * k + 1) c
    | .out => ioSem U ev (Xc cu rt) (2 * (k + 1)) c
    | cm => csAH cu rt cm c

/-- `withIO` meets `jrun_knowledge`'s `hcsIO` when the block's reading of J's matrix is the run's. -/
theorem withIO_hcsIO (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ)
    (csAH : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (Xc : Cuts3 L → RootsO → ℕ → K) (cu : Cuts3 L) (rt : RootsO)
    (X : ℕ → K) (hX : Xc cu rt = X) (c : Block.ZClaim) :
    withIO U ev k csAH Xc cu rt .inp c = ioSem U ev X (2 * k + 1) c
      ∧ withIO U ev k csAH Xc cu rt .out c = ioSem U ev X (2 * (k + 1)) c := by
  subst hX
  exact ⟨rfl, rfl⟩

/-- **`jrun_knowledge` with `withIO`**: each block's claim semantics is `withIO` of its A/H semantics and its reading
`Xc k` of J's matrix; the only IO hypothesis left is EXTRACTION STABILITY (`hXs`): on an accepted run, the matrix
read at block `k`'s cuts is the run's `X`.
The conclusion includes the blocks' chaining `JChain` (slots 21 and 22; `jchain_planes`), at the added cost
`Σ_{k<26} εio k` (`hIO`, discharged by `jio_bound_run`, `JRunChain.lean`). -/
theorem jrun_knowledge_stable {Sg : Sig} (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (csAH : ℕ → Cuts3 L → RootsO → Cm → Block.ZClaim → K) (Xc : ℕ → Cuts3 L → RootsO → ℕ → K)
    (hcs : ∀ k, (bi k).csX = withIO U ev k (csAH k) (Xc k))
    (hXs : ∀ G, RunAcc E R B I BT JT l segs G → ∀ k < blocks,
      Xc k (bcu key domain hs hL (bi k) G) (brt (bi k) G) = X G)
    (hBr : ∀ G (T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)) k (hk : k < blocks),
      BAcc key domain k (bi k) G ∧ ∀ ios t', jBlockVerify (liftH G) (bi k).jp k ((bi k).A.run G).2
        ((bi k).A.run G).1.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) ((bi k).A.run G).1.1)
          = some (ios, t') → ios = (T.blk k hk).recs)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ ¬ CensusOK E R B I BT JT l segs U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ CensusOK E R B I BT JT l segs U ev X G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    (hM : ∀ k < blocks, prH (evM U key domain hs hL k (bi k)) ≤ εM k)
    (hSc : ∀ k < blocks, prH (evSc U key domain hs hL k (bi k)) ≤ εsc k)
    (hRel : ∀ k < blocks, prH (evRel U key domain hs hL k (bi k)) ≤ εrel k)
    (hLk : ∀ k < blocks, prH (evLk U key domain hs hL fams k (bi k)) ≤ εlk k)
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < blocks, prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
      ∧ evIO U key domain hs hL π ix k (bi k) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R B I BT JT l segs G
        ∧ ¬ (CensusOK E R B I BT JT l segs U ev X G ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k) G) ∧ JChain key domain hs hL π ix bi X G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range blocks, εio k :=
  jrun_knowledge U hU key domain hs hL E R B I BT JT l segs ev X fams hF hW h24 bi hBr
    (fun G hacc k hk c => by
      rw [hcs k]
      exact withIO_hcsIO U ev k (csAH k) (Xc k) _ _ (X G) (hXs G hacc k hk) c)
    InSat OutSat εJ εIn εOut εfirst εlater εM εsc εrel εlk hJ hIn hOut hFirst hLater hM hSc hRel hLk π ix εio hIO

/-- **J's opening term**, split as J6 splits the block tower's: J's first rung (D89, explicit: the W2 event `W2GoodJ`
holds yet J's wide claims are false of `X`) and the later rungs (the W2 event fails), through the link from J's wide
claims to the census records (`eval_claims`, `wide_claim.rs:147-175`; `hlink`). -/
theorem jopen_bound {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    (RunAccQ CensusQ WideTrue W2GoodJ : (Q → D) → Prop) (εJf εJl : ℝ≥0∞)
    (hlink : ∀ G, RunAccQ G → WideTrue G → CensusQ G)
    (hFirstJ : prH (fun G => RunAccQ G ∧ W2GoodJ G ∧ ¬ WideTrue G) ≤ εJf)
    (hLaterJ : prH (fun G => RunAccQ G ∧ ¬ W2GoodJ G) ≤ εJl) :
    prH (fun G => RunAccQ G ∧ ¬ CensusQ G) ≤ εJf + εJl := by
  refine (jprH_mono ?_).trans ((jprH_or _ _).trans (add_le_add hFirstJ hLaterJ))
  rintro G ⟨hacc, hnc⟩
  by_cases hw : W2GoodJ G
  · exact Or.inl ⟨hacc, hw, fun hwt => hnc (hlink G hacc hwt)⟩
  · exact Or.inr ⟨hacc, hw⟩

end Run

end ZK60.J.Run
