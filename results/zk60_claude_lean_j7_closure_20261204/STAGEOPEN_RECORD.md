# J7 opening lane (profile J, `w16b6j-dev-v1`): the stages' own openings

Lane: Claude, sub-lane of J7 soundness, worktree branch `claude/lean-j7-fourcut`, files
`formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/StageOpen/*.lean` (all new), gate labels `j7o-*`.
Ruling: Neon 2026-12-05T04:26:30Z, option (b) by the stage-port lane (named per-stage opening-event bounds
`epsInOpen` / `epsOutOpen`), then option (a), this lane: DISCHARGE them by porting W16R2's two opening arguments to J's
stage roots as direct per-stage bounds at a reading on the stage prover's transcript.

## What has to be proved
The stage-port lane's finding (STAGES_RECORD.md, "FINDING (S4b step 1)") reduces IN-C's and OUT-C's per-outcome facts
`StgDefAtV` / `StgLkAtV` (via W16R2's `ssh_defAtVC` + `ssh_trueAtC_of_split`, which apply on J unchanged) to three
facts about the stage's own openings, all checked by `jIncVerify` / `jOutcVerify` (JRunStage.lean):
* (iii) `StgClaimsAH`: the stage's `A` and `H` claims true of the matrices extracted at its `A`, `H` roots
  (`pcsVerify` at `aRoot` / `hRoot`; the `H` opening carries the LogUp sum claim, `ShdIncSumAt`);
* (v) `StgMAt`: the stage's `M` functionals true of the mask table extracted at its `M` root (`maskVerify`);
* the endpoint half of (iv) `StgClaimsIOS` (IN-C only): the input-endpoint claims true at `epRoot` (`epVerify`).

## Design: W16R2's argument, per stage
W16R2 proves (iii), (v) on its whole run (`ssh_AHAtI`, `ssh_AHAtO`, `ssh_run_M`) from: outside the run's Merkle
extraction event `EvXR`, and no doomed entrant of the kinds `rtKB` (opening second halves), `rtKM` (`M`), `rtKA`
(opening first halves), each a `KindRun` over its run profile `RtProf` (RunTrKinds.lean). J has no such run profile.
The argument is however local to one part of the run, and its pieces split as follows.

Ports AS-IS (generic in the transcript, the parse and the prover):
* Merkle extraction: `EvXB`, `extract_fail_block`, `opened_eq_extracted`, `blockV_queries_A/H/M`
  (ExtractInstW16.lean) are stated for ANY query-bounded prover whose output is `(ops, core)`; a J stage segment's
  `core` is a `Block.Core` with the three roots and openings. So the stage's extraction event is `EvXB` at the stage
  prover mapped to `(ops, seg.core)`: three roots, the stage verifier's own Merkle work.
* Alive-at-end lemmas: `rh_opB_alive` (RunHalOpB.lean) and `rh_M_alive` (RunHalM.lean) hold on ANY transcript whose
  suffix from the window is the opening's / `M`'s steps on a transcript where `PcsOk` / `MaskOk` holds, with the
  extracted columns equal to the opened ones; `opening_split` (OpenKnowChain.lean) gives `opA` alive unless `opB`
  entered doomed (only the layout of the windows is used).
* Good case to semantics: `wr_rkOpen_sem` (no doomed `opA` => every claim true of the decoded extracted matrix) and
  `wr_rkMask_sem` (no doomed `M` => every functional true of the decoded table) (RunWireSem.lean), and `ssh_AHAt`
  (RunStgShieldClaims.lean; `StgClaimsAH` from per-window claim truth plus a reader link `hlink`), `ssh_MAt`
  (RunStgShieldTrue.lean).
* Round-by-round facts and errors: `RtOpen.opA_rbr` / `opA_eps` (`<= 2^-110`), `opB_rbr` / `hεB` (`<= 2^-126`),
  `RtMask` (three rounds `<= 2^-106`), `KindRun.toFirstKind` (stability `hstab` from `hcut`), `FirstKind.prob_le`,
  `lin_of_powForm`.

What changes at J's stage roots:
* The chain: W16R2's kinds live on the run's ONE transcript `rtTr` under the run profile's wide parse `rtRC2`. Here
  each stage is its own one-part profile on the STAGE PROVER's transcript (the stage-port lane's reading: block `0`'s
  prover for IN-C, `opTrace … (preOps T 0 ++ jStageOps 0 …)`; OUT-C's after block 26). A part's schedule (single
  phase, then `M`, then the openings) is W16R2's; J's IN-C closes the input endpoint (`epVerify`, `lc = 8`) as W16R2's
  does; J's OUT-C has NO closing opening (`seg.bRoot = none`, `closes = []`), so OUT-C's part is `M`, `A`, `H` only
  (a two-opening part: `RtPart` asks a third opening, so OUT-C needs its own small layout lemma or a zero-width `X`).
* Acceptance facts: from `jIncVerify_ok` / `jOutcVerify_ok` (J's verifier against W16R2's: the same `maskVerify`,
  `pcsVerify` calls on the same claims) instead of W16R2's `rx_parts_AHG` / `rx_parts_MG`.
* The extracted columns: at the root the stage HEADER absorbs (`colX … ipos (τ.take aO)`), read through `cutAt` at the
  stage root; the stage-port lane's `jcsp_cut_*` lemmas give the cut's stability between `jcLg4 G` and the prover's log.

## The per-stage bound's shape
For a query-bounded stage prover `A` (`q` queries) and its stage reading on its transcript, with `T = q + ℓ + 1`:
```
Pr[ stage accepts ∧ ¬ (StgClaimsAH ∧ StgMAt [∧ endpoint claims, IN-C]) ]
  ≤ Pr[EvXS]                                   -- Merkle, extract_fail_block: collBound T' + (2T'^2 + 4T')/|Dig|,
                                               --   T' = q + nA(dA+2) + nH(dH+2) + nM(dM+2)
  + (q·2^-126 + 2^-126 + collBound T + collBound (T+1))   -- opB of A, H (and the endpoint)
  + (q·2^-106 + 3·2^-106 + collBound T + collBound (T+1)) -- M
  + (q·2^-110 + 2^-110 + collBound T + collBound (T+1))   -- opA of A, H (and the endpoint)
```
(the ordered cover: `opB` alive from acceptance outside `EvXS`; `M` alive likewise; `opA` alive from no doomed `opB`;
then no doomed `opA` / `M` gives the claims / functionals true). Each term is a separate exported lemma; the
composition matches the stage-port lane's `epsInOpen` / `epsOutOpen` premises once its `Stages/OpenEv.lean` lands.

## Plan (pieces, each gated and committed separately)
1. `StageOpen/Ext.lean`: the stage's Merkle extraction event `EvXB` at the stage prover's `(ops, core)`, its bound, the
   opened-equals-extracted corollary, the evaluated bound at J's stage geometry (256 columns, depths 16 / 16 / 12).
2. `StageOpen/Prof.lean`: the stage's one-part layout (IN-C: W16R2's `RtPart`; OUT-C: two openings), the wide parse
   of the stage prover's ops, the kinds `opB`, `M`, `opA` of the stage as `KindRun`s with `np = 1`, their bounds.
3. `StageOpen/Alive.lean`: from `jIncVerify_ok` / `jOutcVerify_ok` outside `EvXS`: `opB`, `M` alive at the end;
   `opA` alive from no doomed `opB`.
4. `StageOpen/Claims.lean`: `StgClaimsAH`, `StgMAt` (and the endpoint claims) at the stage reading outside the events;
   the per-stage union bound; match `epsInOpen` / `epsOutOpen`.

## Session log
### Session 1 (2026-12-05)
Base: main line merged into `claude/lean-j7-fourcut` first (clean merge).
* Piece 1, `1f46100ae` adds `StageOpen/Ext.lean` (namespace `...StageOpen.Ext`) and this record; `82e9bf145` touches
  ONLY the root import line. Gate j7o-g1 on `82e9bf145`: PASSED (advisory skipped), NONVACUITY OK 157 owned typed
  witnesses, AXIOMS OK 888 modules / 36,783 declarations, only standard axioms; output SHA-256
  4a6bbdd6a9e0a606c3abd144dc2c59f50956cf11720221fb676bfadf26150283. Name scan: all 13 new names occur once.
  - `jsoPv` (`_bounded`, `_run`, `_log`): a stage prover (any output, `ops`, `coreOf`) as an `(ops, core)` prover.
  - `JsoEvX`: L22's `EvXB` at it (three roots: the stage's `A`, `H`, `M`).
  - **`jso_xfail_bound`**: `Pr[JsoEvX] ≤ collBound T' + (2T'² + 4T')/|Dig|`, `T' = q + nA(dA+2) + nH(dH+2) + nM(dM+2)`.
  - **`jso_xfail_u126`**: at 256/256/256 columns, depths 16/16/12: `≤ (q+1)(2^16+2^18)/2^126`, `q + 1 ≤ 2^102`.
  - **`jso_opened_eq_A/H/M`**: outside the event every checked opened column IS the extracted one.
  - Fixtures: `jso_x_mis_fix` (mismatch conjunct at an empty log, every column/depth/position/root),
    `jso_term_lt_one` (`(2^64+1)(2^16+2^18)/2^126 < 1`). No new premises.
* FINDING (helps the plan): J's IN-C operations ARE W16R2's part layout: `jRtInst`'s
  `inOps seg = stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1))` (JRunInst.lean). So IN-C is a ONE-PART
  `RtProf` (header: J's header and `bind_root`'s absorbs; part: `jIncPart p`), and W16R2's kinds data `rkData`
  (`rkData_valid`), kinds `rtKB`/`rtKM`/`rtKA`, alive lemmas `rh_opB_alive`/`rh_M_alive`/`rh_KA_al` and
  `wr_rkOpen_sem`/`wr_rkMask_sem` apply to it directly. OUT-C has no `inOps`-style layout in J yet (its prover is
  the stage lane's open item), and no closing opening: it needs a two-opening part.
* Piece 2, `7bae5944f` adds `StageOpen/Kinds.lean` (namespace `...StageOpen.Kinds`); `07b5a9b75` touches ONLY the root
  import line. Gate j7o-g2 on `07b5a9b75`: PASSED (advisory skipped), NONVACUITY OK 158 owned typed witnesses, AXIOMS
  OK 889 modules / 36,794 declarations, only standard axioms; output SHA-256
  5852805847db99b0a4590365d7091e4b28408d539b235890ff347f90a6f79244. Name scan: all 9 new names occur once.
  - **`jso_dmal_le`**: any kind `K` (`KindRun`) on any transcript family, any `q`-query prover:
    `Pr[K.Dm K.np ∧ K.Al K.np] ≤ K.toFirstKind.bnd q` (`KindRun.ev_of_parts`, `FirstKind.prob_le`).
  - **`jso_dmal_u126`**: at `PowForm n j`, `ℓ ≤ 2^21`: `≤ (q+1)(n·2^(126−j) + 2^17)/2^126`, `q + 1 ≤ 2^102`.
  - **`jso_opB_u126`**, **`jso_M_u126`**, **`jso_opA_u126`**: W16R2's `rtKB`, `rtKM`, `rtKA` at ANY valid profile `pf`,
    reader `rd`, kinds data `D` (`D.Valid`), at `n = pf.parts.length`: `opB ≤ (q+1)(1 + 2^17)/2^126`,
    `M ≤ (q+1)(3·2^20 + 2^17)/2^126`, `opA ≤ (q+1)(2^16 + 2^17)/2^126`. No new premises (`hv`, `hD` are the kinds'
    own side conditions, instantiated at J's IN-C in step 3 below).
  - Fixtures: `jso_entD_fix` (`jsoSubF`, a one-round sub-protocol at window `0` with a false state, entered doomed on
    the empty chain for every parse), `jso_kinds_lt_one` (the three bounds at `q = 2^64` below `1`).

## Remaining work order (start here next session)
3. `StageOpen/ProfI.lean`: IN-C's one-part profile `⟨|hdr ++ jBindOps …|, sqN …, [jIncPart p]⟩`, the reader `rd` of the
   stage prover's output (`(hdr ++ jBindOps …, [jIncData Vi cx0 seg])`), `RtGood` from `jInc_ops` (acceptance and
   `JIncShaped`), its `Valid` from W16R2's IN-C part's numeric facts (or named, with a concrete valid instance), and
   the kinds data `rkData … (fun _ => psI) (fun _ => accI) (fun _ => lscI) eL` with `psI` IN-C's `RkPart` (empty slot
   and squeeze lists: those are the stage lane's), `rkData_valid`.
4. `StageOpen/AliveI.lean`: on acceptance outside `JsoEvX` (piece 1's `jso_opened_eq_*` give `rh_opB_alive`'s `hcolX`
   and `rh_M_alive`'s `hcols` once the header's root position `ipos` / `mpos` reads `seg.core`'s roots), `opB` and `M`
   alive (`RtInc`'s openings accept only when `PcsOk` holds: `jInc_ops`'s premise `I`), `opA` from `rh_KA_al`; then
   `aliveOrd_cons` + `exists_dm_al`: a false claim gives `Dm ∧ Al` of one of the three kinds (piece 2's bounds).
5. `StageOpen/ClaimsI.lean`: no doomed `opA` / `M` => `wr_rkOpen_sem` / `wr_rkMask_sem` => `StgClaimsAH`
   (`ssh_AHAt`, `hlink` from `jIncVerify_ok`'s `accW`), `StgMAt`, and the endpoint half of `StgClaimsIOS` (`opX`);
   the IN-C union `Pr[accept ∧ ¬(…)] ≤ jso_xfail_u126 + jso_opB_u126 + jso_M_u126 + jso_opA_u126`.
6. Transfer from the one-part profile's transcript to the stage lane's IN-C prover transcript (`preOps T 0` is
   `hdr ++ jBindOps ++ inOps`, then `jStageOps 0`: a prefix; the claims read only `τ.take a`), and match
   `epsInOpen` of `Stages/OpenEv.lean` when it lands (merge `claude/lean-j7-stages` first).
7. OUT-C: a two-opening part layout (J's OUT-C has no closing opening) and its ops contract (the stage lane's OUT-C
   prover), then 3-6 for OUT-C (`epsOutOpen`).
