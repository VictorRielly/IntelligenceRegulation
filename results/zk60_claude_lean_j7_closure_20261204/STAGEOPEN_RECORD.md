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

### Session 2 (2026-12-05)
Main line already merged (94c11f553 an ancestor). Gates j7o-g3, j7o-g4, j7o-g5 (results in the coordination entries).
* Piece 3, `4301a80c5` adds `StageOpen/ProfI.lean`; `9cd1b792e` root import only. Gate j7o-g3: PASSED, 159 witnesses,
  890 modules / 36,823 declarations; output SHA-256 9d97c40dfe6cc7803288997f2c8b89243fc7f8e3a70e74ec622f235eb68e368e.
  - `jsoPfI hl hq p = <hl, hq, [jIncPart p]>`, `jsoPfI_valid` (Valid from the part's numeric facts).
  - `JsoRdOk`, `jsoRdI`: the profile's reader off ANY output's operations (header `ops.take hl`, part datum chosen).
  - **`jso_rtTr_I`**: if `ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) d) ++ rest` and `RtGood (hdr0, [d])`, the
    profile's transcript IS `opTrace (hdr0 ++ stpsOps (rtPartStps (jIncPart p) d))`; `jso_opTrace_I`: the trace of all
    operations is that transcript ++ the trace of `rest` (the transfer fact for step 6).
  - `jsoPsI`, `jsoAccI`, `jsoDI` (= W16R2's repair-B `ebData`: endpoint under `abRdIn` at header position 1, `ogEp`;
    `A` at `hl+2`, `M` at `hl+5`, `H` at `hl+6+m`, `ogStage`; accumulator `rkAccInc` at the constant `Vi`; no slots or
    squeeze runs), **`jso_DI_valid`** (from `RtInc` + `RkPcsAt` + `hk` on `M`'s counts). Fixtures `jso_pex_valid`,
    `jso_rdok_fix`.
* Piece 4, `31838437e` adds `StageOpen/AliveI.lean`; `71c551e4e` root import only. Gate j7o-g4: PASSED, 160 witnesses,
  891 modules / 36,834 declarations; output SHA-256 9e2125b47621f60352b2afc66098c8dd86ef927f3f1c54785f4207d2df8841f6.
  - **`jso_inc_opA`**, **`jso_inc_opH`** (`RhOpW`, given `RhXOk`), **`jso_inc_M`** (`RhMW` + `MaskOk`, given
    `RhXMOk`), **`jso_inc_opX`** (`RhOpWM abRdIn`, given `RhXOkM` at `epRoot`), all on the profile's transcript at
    `jsoRdI`, from `jIncVerify` accepting on `runOps hdr0` (W16R2's `rs_inc_opAG` / `rs_inc_opHG` / `rs_inc_M` /
    `eb_inc_opXG` re-proved on J; `jso_rtTr_const` lets W16R2's generic `rtTr_part` run at the TRUE datum).
  - Added hypotheses: `hcan` (CoreCanon), `hcanX` (endpoint opening canonical, X only), `hsh` (JIncShaped), `htag`,
    `hkM` (M only). These are exactly the premises of W16R2's `eb_hal_opB` / `eb_hal_M` at `jsoDI`.
* FINDING (extraction): IN-C's stage prover `jcProver Adv (jcRep .. 0)` outputs `JOut` (ops, frame, BLOCK 0's core),
  not IN-C's segment, so no core reader exists for `JsoEvX` at it. Route taken: a replay twin with the same log.
* Piece 5, `d7985bc78` adds `StageOpen/RepI.lean`; `06a1f6de5` root import only. Gate j7o-g5: PASSED, 161 witnesses,
  892 modules, 36846 declarations; output SHA-256 e9b3b29bf25b192be9068c19dc69452badf59e98b020c335a39f682b688b262b. `jsoRepI` (jcRep's queries at `k = 0`, output IN-C's ops and `some T.inSeg`), **`jso_repI_log`**,
  **`jso_pvI_log`** (the twin prover's log = `jcProver Adv (jcRep .. 0)`'s), **`jso_repI_bounded`**
  (`1 + (|hdr| + (2 + inLen))`), **`jso_repI_run`** (on every trace: the run's ops through IN-C and `some T.inSeg`).
* Depths: J's stage `A`/`H` Merkle paths have depth `ogStage.h = 14` (`M`: 12, endpoint: `ogEp.h = 11`); IN-C's
  extraction event must be `JsoEvX` at 14/14/12 (piece 1's evaluated instance is at 16/16/12).

### Session 3 (2026-12-05)
Main line already merged (fetch + merge: up to date). Gates j7o-g6, j7o-g7.
* Piece 4b, `8ae238d08` adds `StageOpen/XI.lean`; `f8d7e6c41` root import only. Gate j7o-g6: PASSED, 162 witnesses,
  893 modules / 36,873 declarations; output SHA-256 ce0fa6d7301d383cef367ef7d88a45a3a3092dc86d6a363919b3486753caec79.
  - **`jso_xok_A`**, **`jso_xok_H`**, **`jso_xmok_of`** / **`jso_xmok`**: at ANY stage prover, outside `JsoEvX`, `RhXOk`
    (A, H) and `RhXMOk` (M, from M's own `MaskOk`) for the core's openings at the prover's log, on any header absorbing
    the root at the geometry's position (W16R2's `rx_xok` / `rx_xmok` on one stage).
  - `jsoVxE`, **`JsoEvXE`** (L51's `EvXM` under `rd`, single root `epRoot`, no blocks, `rxWork` on the endpoint
    opening's columns), **`jso_xfailE_u126`** (`u126 q (2^16 + 2^18)`), **`jso_xokE`** (`RhXOkM rd` outside it).
  - **`jso_xfail14_u126`**: `JsoEvX` at 256/256/256, depths 14/14/12 (J's stage geometry as built).
  - Twin: `jsoCoreI`, `jsoEpI`; **`jso_xfailI_u126`**, **`jso_xfailEI_u126`** at `jcProver Adv (jsoRepI ..)`, budget
    `qa + (1 + (|hdr| + (2 + inLen)))`; **`jso_xokI_A`**, **`jso_xokI_H`**, **`jso_xmokI`**, **`jso_xokEI`**: when the
    twin outputs `some seg`, the four extraction facts hold at the log of `jcProver Adv (jcRep .. 0)`.
  - Fixture `jso_xe_mis_fix` (empty log: the endpoint event's mismatch conjunct holds for every column and reader);
    evaluated bounds `< 1` via `Ext.jso_term_lt_one`.
* Piece 4c, `e5cb7457b` adds `StageOpen/AlvI.lean`; `26975832e` root import only. Gate j7o-g7: PASSED, 163 witnesses,
  894 modules / 36,880 declarations; output SHA-256 6624425d5541b6a59881af18b127efeac4a9f748de251cf94e0d953bfa8d1003. `jso_rdI_good` (the reader's datum is good on an output running the profile), **`jso_alI_B`** (`rtKB` alive:
  `eb_hal_opB` from `jso_inc_opA/H/X`), **`jso_alI_M`** (`rtKM` alive: `eb_hal_M` from `jso_inc_M`), **`jso_alI_A`**
  (`rtKA` alive when `rtKB` has no doomed entrant: `rh_hal_opA`), **`jso_coverI`** (KB doomed+alive, or KM, or KA, or
  neither KM nor KA doomed). The extraction facts enter as CONDITIONAL premises in exactly the form XI delivers them
  (`hxA`/`hxH`: any header absorbing the root at its position; `hxM`: any `MaskOk`; `hxX`: at the profile's header).
* `hcanX` (endpoint opening canonical): still no source found (the stage lane's `jcsr_canon_in` covers the core only).

### Session 4 (2026-12-05)
Main line already merged (origin 94c11f553 an ancestor); `claude/lean-j7-stages` merged at fcfdb4c11 (`051657c4a`,
clean). Gates j7o-g8, j7o-g9.
* Piece 6 (step 5), `f04a408be` adds `StageOpen/ClmI.lean`; `1ecbc704a` root import only. Gate j7o-g8: PASSED, 171
  witnesses, 902 modules / 36,995 declarations; output SHA-256
  f82fcc193423e7114ea0274eb6ee91a50d4549707b1160c8d544582d13ed6a03.
  - **`jso_clmI`**: the stages lane's `JcsOpenInOk` (as stated in `Stages/OpenEv.lean`) at the FULL stage transcript,
    header length `hl + 2`, `ogStage`'s `lc/h/Q/e`, `rA = I.pA.rows`, `rH = I.pH.rows`, `S = p.S`, from IN-C accepting,
    the four extraction facts (XI's form) and no doomed `rtKM` / `rtKA` entrant (the cover's last case). Pieces
    `jso_clmI_AH` (`StgClaimsAH` + the LogUp sum claim), `jso_clmI_M` (`StgMAt`), `jso_clmI_Ep` (`StgClaimsEpS` at
    `endpointClaim`, via `jsoCsvE` and `ssh_iosOfIOC`), `jso_take_full`, `jso_posI`.
  - Added parameter facts: `hm : incHeadDraws Vi.pub = 15`, `hRr : I.pX.rows = 6`.
* Piece 7 (step 6), `3b8859a2a` adds `StageOpen/BndI.lean`; `5a30c8b50` root import only. Gate j7o-g9: PASSED, 172
  witnesses, 903 modules / 37,006 declarations; output SHA-256
  daebfb1b80ac079e6b73fde1629bdf2768fcacab9d585e95a60613c8300e828b.
  - **`jso_bndI`**: the stages lane's `JcsOpenBndIn`, exactly as stated in `Stages/OpenEv.lean`, at
    `A := jcProver Adv (jcRep … 0)`, `ops := fun o : JOut => o.1.1`, hdrLen `|hdr| + 4`, `ogStage`'s `lc/h/Q/e`,
    `rA = I.pA.rows`, `rH = I.pH.rows`, `S = p.S`, with `εInOpen := jsoEpsIn q`, for every `q ≥ qa + (1 + (|hdr| +
    (2 + inLen)))` with `q + 1 ≤ 2^102`:
    `jsoEpsIn q = u126 q (2^16+2^18) [XI, twin's three roots] + u126 q (2^16+2^18) [XI, twin's endpoint]`
    `+ u126 q (1·2^0 + 2^17) [opB] + u126 q (3·2^20 + 2^17) [M] + u126 q (1·2^16 + 2^17) [opA]`
    (`jsoEpsIn_eq`: `= u126 q 4,259,841`; `jsoEpsIn_lt_one` at `q = 2^64`).
  - Named premises: `hep : epRoot = s.inRoot`, `hRr : I.pX.rows = 6`, `hm`, `hcanT` (the stages lane's), **`hcanXT`
    (endpoint opening canonical, OPEN)**, fits `hfIA/hfIH/hfX/hfM`, profile numerics `hsqs/hsq/hlen/hk/hK`
    (`jsoPfI_valid`, `jso_DI_valid` instantiated inside: no structure hypothesis assumed).
* FINDING (step 7, OUT-C): the stages lane's OUT-C prover `jcsRepO` outputs only OUT-C's frame, head and slots
  (RunPvO header: "OUT-C's own operations are output, not asked"; no `M`, `A`, `H` opening operations). W16R2's
  argument needs the opening sub-protocols' rounds on the prover's transcript (the kinds' windows), so it does not run
  at `jcProver Adv (jcsRepO …)` as is. Route: (a) an OUT-C replay twin (this lane, like `RepI`) that also runs OUT-C's
  `M`, `A`, `H` openings (the two-opening part), with its log an extension of `jcsRepO`'s; (b) a two-opening profile
  (no closing opening: `RtPart` with `wX = gX = mX = 0` if `pcsStps 0 0` is empty on an empty opening, else a
  two-opening `rtPartStps` twin); (c) W16R2's OUT-C acceptance facts (`rs_outc_*`) re-proved on `jOutcVerify`; (d) the
  cover and claims as for IN-C; (e) transfer `JcsOpenOutOk` from the twin's log/transcript to `jcsRepO`'s: the
  extracted matrices read `cutO` at the roots, which the shared prefix absorbs (`cutAt_append`, the stages lane's
  `jcsp_cut_*` pattern), and the readings `StgRd` at `jcsRepO`'s transcript are readings at the twin's (prefix).

### Session 5 (2026-12-05)
`claude/lean-j7-stages` merged at 6c0d0b2e5 (`0f2784cf9`, clean; origin/perf/zk-batch-optimizations already contained).
Gates j7o-g10, j7o-g11. Neon 05:54:00Z: route (a)-(e) APPROVED, inside this lane's files, at `fH` from the start.
* Piece 7H (Neon's addition, first), `90f835d98` adds `StageOpen/BndIH.lean`: **`jso_bndIH`**, `jso_bndI` at the H-tower
  (first rung `fH (liftH G)` in the traces, `hcanT`, `hcanXT`, the tower; `JcBlkRepH`; `jcRep_runH`); same q range and
  bound `jsoEpsIn q`; `jso_bndI` unchanged.
* Piece O1, `6c8984a34` adds `StageOpen/Kinds2.lean`. FINDING (layout): every `RtProf` part has an `X` window
  (`RtProf.Valid.pos` forces positive squeeze runs; `pcsStps` is never empty), so no zero-width closing opening exists.
  J's OUT-C is read as a part whose `X` window holds an unchecked opening, and the opening kinds take only `A`, `H`:
  `jsoOps2 pf D i := (rtOps pf D i).take 2`; `jsoKA2`, `jsoKB2`; **`jso_opB2_u126`** (`u126 q (1 + 2^17)`),
  **`jso_opA2_u126`** (`u126 q (2^16 + 2^17)`); `jso_KB2_al`, **`jso_hal_opB2`** (at `rkData`, from `A`'s and `H`'s
  `RhOpW` only), `jso_KA2_al`, **`jso_hal_opA2`**, **`jso_ndA2`**. `rtKM` is used unchanged (one `M` per part).
* `22dd8471c` root imports (BndIH, Kinds2). Gate j7o-g10: PASSED, 200 witnesses, 931 modules / 37,512 declarations;
  output SHA-256 43149eed8e489501262e5aba0e89384f27f750ba78ac6eaf10bfd02054e9dbde.
* Piece O2, `43b533254` adds `StageOpen/RepO.lean`: `jsoOpenO p seg` (OUT-C's `M`, `A`, `H` and the layout's `X` window
  holding `seg.closes.headD IncV.ozk0`), **`jso_rtOutc_ops`** (`stpsOps (rtPartStps p (rtOutcData Vo seg))` = frame ++
  head ++ slots ++ `jsoOpenO p seg`), `jsoRepO` (`jcsRepO`'s queries; output `(ops through the blocks ++ stpsOps
  (rtPartStps p (rtOutcData Vo seg)), some seg)`), **`jso_repO_log`** / **`jso_pvO_log`** (log = `jcsRepO`'s),
  `jso_repO_bounded` (`jcsRepO`'s budget), **`jso_repO_run`** (on every H-tower trace: `(Rt.preOps mS T 26 ++ stpsOps
  (rtPartStps p (rtOutcData Vo T.outSeg)), some T.outSeg)`), **`jso_repO_ext`** (twin ops = `jcsRepO`'s ++ `jsoOpenO`).
* Piece O2b, `e13374ff1` adds `StageOpen/TrO.lean`: `jso_opTrace_inj` (a trace determines its operations),
  `jso_rd_ext` (readings survive appended operations within `L`), `jso_absAt_ext`, **`jso_openOk_ext`** /
  **`jso_outOk_ext`** (`JcsOpenOk` / `JcsOpenOutOk` at the trace of `ops ++ extra` give them at the trace of `ops`).
  With `jso_pvO_log` (same log) this is step (e): the event at `jcProver Adv (jcsRepO …)` lies in the event at the twin,
  given the fit of `jsoOpenO p T.outSeg` (to come from O3's `RtPartOk`).
* `780e110d4` root imports (RepO, TrO). Gate j7o-g11: PASSED, 202 witnesses, 933 modules / 37,545 declarations;
  output SHA-256 42ca90b0d4f24158e72f5d4a9e97e033d2d307eeb75640701c8ac19f2adfaf66.
* Piece 7X, `8b53d1d0b` adds `StageOpen/CanX.lean`: **`hcanXT` DISCHARGED**. `jso_rdCloses_canon` (every opening
  `rdCloses` accepts is `HidingCanon`, from `rdHiding_ok`), `jso_decodeStage_closes` (every close of an accepted
  `decodeStage` segment), **`jso_canonX_in`** (on every trace whose IN-C decoder is `jDecIn`, `∀ z ∈ T.inSeg.1.closes,
  HidingCanon z`; generic in the first rung, so it serves `jso_bndI` and `jso_bndIH`; decoder equation `hRi` as the
  stage lane's `jcsr_canon_in`). `bc5611475` root import. Gate j7o-g12: PASSED, 203 witnesses, 934 modules / 37,552
  declarations; output SHA-256 223b955c1ac5953789e4aca5e1482a622b3dd5711a16953863db4e10695c89f1.

### Session 6 (2026-12-05)
origin/perf/zk-batch-optimizations merged at `f09db0b89` (clean). Gates j7o-g13, j7o-g14. OUT-C DONE (O3-O5).
* Piece O3, `1aa754c96` adds `StageOpen/ProfO.lean` and `StageOpen/AliveO.lean`; `c746b8c5d` root imports only. Gate
  j7o-g13: PASSED, 208 witnesses, 939 modules / 37,651 declarations; output SHA-256
  a64f404dbec34e0f78d1ca3ba89723ce1c671a72277703f016165cb567435c01.
  - `JsoPcsA`/`JsoPcsH` (W16R2's `RtPcs` at J OUT-C's `A`/`H` verifier, index `Unit`); `jsoPO` (OUT-C's part for ProfI's
    profile: single phase stored as `14 + shapeLen`, so `jIncPart` gives `11 + shapeLen`, `jso_pO_pre`; `2 + shapeSq`
    squeezes; widths `nA + pA.rows`, `nH + pH.rows`; the unchecked closing window of `A`'s width with `gX = 0`);
    **`jso_outc_partOk`** (`RtPartOk` of `rtOutcData Vo seg` on every accepted `jOutcVerify`); `jsoPsO`/`jsoAccO`/`jsoDO`
    (`rkData`, reader `rkAccOutc` at the constant `Vo`), **`jso_DO_valid`**.
  - **`jso_outc_opA`**, **`jso_outc_opH`**, **`jso_outc_M`** (W16R2's `rs_outc_*` on J's `jOutcVerify`, at ProfI's profile,
    generic part `p` with `hwA`/`hmA'`/`hwH`/`hmH'`).
* Piece O4, `164745a90` adds `StageOpen/ClmO.lean`: **`jso_coverO`** (ordered cover over `[jsoKB2, rtKM, jsoKA2]`),
  `jso_clmO_AH` (`ssh_AHAt` with `ssh_outc_link`), `jso_clmO_M` (`ssh_MAt`), **`jso_clmO`** (`JcsOpenOutOk` at `hl + 2`).
* Piece O5, `a5c570601` adds `StageOpen/BndO.lean`: **`jso_bndO`** = `JcsOpenBndOut` exactly as stated in
  `Stages/OpenEv.lean` at `A := jcProver Adv (jcsRepO … 26)`, `ops := fun o : List Op => o`, hdrLen
  `|hdr| + 2 + inLen + jBlksLen (jBlkLen J mS cntA cntH) 26 + 2`, `ogStage`'s `lc/h/Q/e`, `rA = pA.rows`, `rH = pH.rows`,
  mask count `S`, at the H-tower (`fH (liftH G)`, `JcBlkRepH`), for every `q` at least `jcsRepO`'s budget
  `qa + (1 + (|hdr| + ((2 + inLen) + Σ_{j<26} qb j)))` with `q + 1 ≤ 2^102`:
  `εOutOpen = jsoEpsOut q = u126 q (2^16+2^18) [XI at the twin] + u126 q (1·2^0+2^17) [jsoKB2] + u126 q (3·2^20+2^17)
  [rtKM] + u126 q (1·2^16+2^17) [jsoKA2] = u126 q 3,932,161` (`jsoEpsOut_eq`; `jsoEpsOut_lt_one` at `q = 2^64`).
  Named premises: OUT-C's contract (`pA`, `pH`, `hIA`, `hIH`, `hcnt`, `hPm`, `hkM`), the slot geometry (`hgt`, `hgeomO`,
  `hgeomLO`), fits (`hfIA`, `hfIH`, `hfM`), profile numerics (`hsqs`, `hsq`, `hlen`, `hk`), the block-level premises of
  `jst_ops`/`jpre_length` (`mtag`, `hPmB`, `hgeom`, `hdecS`, `cntA`, `cntH`, `hdefA`, `hdefH`), the replay's
  (as `jcsc_outc_bound`'s), and on the traces `hfitT`, `hcanT`, `hshT` (the stage lane's), `hgT` (decoded `A`/`H` group
  counts, `CoreShape` conjuncts of `jcspo_dec_shape`) and `hsqT` (`sqN (Rt.preOps mS T 26) = sq0`).
* `6beca132d` root imports (ClmO, BndO). Gate j7o-g14: PASSED, 210 witnesses, 941 modules / 37,663 declarations; output
  SHA-256 278781e894e1db5eaf559eed1ca1ebaa57a0f29ca9f5ed1bae24fcf26b317525.
* Piece O5b, `95921a9af` adds `StageOpen/SqO.lean` (`751c0ad30` root import only; gate j7o-g15: PASSED, 211 witnesses,
  942 modules / 37,669 declarations; output SHA-256 10e859c4e712d92bdec6f7ba91632cd6fb9e4a7cc0bb7eece6f6d5a466d2a499), **`jso_preSq`**/**`jso_preSq26`**: `hsqT` from the closure lane's count
  contracts (`hin`: IN-C's operations have `inSq` squeezes on decoded segments; `hc`: every decoded frame's block
  computation has `cS` squeezes, `HdrRep.jcRep_hsq`'s forms) through `JcBlkRepH`: `sq0 = sqN hdr + inSq + 26·cS`.

## Remaining work order (start here next session)
Both named opening premises are DISCHARGED: `JcsOpenBndIn` by `BndI.jso_bndI` / `BndIH.jso_bndIH` (`εInOpen = jsoEpsIn q =
u126 q 4,259,841`), `JcsOpenBndOut` by `BndO.jso_bndO` (`εOutOpen = jsoEpsOut q = u126 q 3,932,161`), `q` a parameter.
The stage lane instantiates `jso_bndO` in `ComposeO.jcsc_outc_bound`'s `hopen` (`rA = pA.rows`, `rH = pH.rows`), with
`hsqT` from `SqO.jso_preSq26` and `hgT` from `RunPvO.jcspo_dec_shape`'s `CoreShape`.
Open: (i) ruling (B) (run-level Fiat-Shamir, closure lane's design note 06:19:20Z) asks this lane for "jso_bndIH's chain
core" once Neon OKs the design: the PRE-LIFT window data of the opening kinds (doomed predicate, per-round errors) for IN-C
and OUT-C; not started. (ii) Optional: a single `JcsOpenBnd` corollary at J's installed instance (`jcspo_canon_out`,
`jcInst_blkSq`), if the stage lane wants it here.

## Superseded work order (session 4)
5. DONE (piece 6). `StageOpen/ClmI.lean`, IN-C's claims (template: W16R2's `ssh_run_AHI` / `ssh_AHAtI`, RunStgShieldInAHRun.lean):
   (a) from `¬ KA.Dm` (`wr_ndA … 0`, `rtOps` list: `A` first, `H` second, `X` third) and the `RhOpW` witnesses of
   `jso_inc_opA/H` (their `hpl`, `hpre`, `hcnt`, `hrd`): `wr_rkOpen_sem`, then `simp only [wrOSem, rkOpen, UxW_eq_cut]`
   gives every `A` claim and every `H` claim AND the LogUp sum claim (the last of `H`'s list) true as `claimSem … (UxC
   … (cutO … (absAt (τP.take aO) pos) lg) …)` at `pos = hl + 2` / `hl + (2 + (4 + m))`; (b) `StgClaimsAH` by `ssh_AHAt`
   at the FULL stage transcript `τ = opTrace … (ops o) = τP ++ trace rest` (`ProfI.jso_opTrace_I`; `τ.take a = τP.take a`
   for `a ≤ |τP|`), `hdrLen = hl + 2`, `Racc := jsoAccI Vi hl p 0`, `hlink` as in `ssh_AHAtI`'s `hkey` with
   `ssh_inc_link_ah` (its `he` from `RtInc.hpre`: `12 + m + shapeLen = p.pre`, and `(jIncPart p).pre = p.pre - 3`, so
   `e = (hl + 2) + (7 + m) + shapeLen`); (c) `StgMAt` likewise from `wr_ndM` + `wr_rkMask_sem` + `ssh_MAt`; (d) the lsc
   conjunct of `JcsOpenOk` at `stgCsv … .h`; (e) `StgClaimsEpS` from the endpoint opening (X, `wr_rkOpen_sem` at the
   third `rtOps` entry under `ebOpen`/`colXM`) and `endpointClaim = claimSem U 6 8 256 (epUxV ..)`.
6. DONE (piece 7, `jso_bndI`). Merge `claude/lean-j7-stages` (latest head; 4ea4e3113 at session 3) and discharge `JcsOpenBndIn` at
   `A := jcProver Adv (jcRep .. 0)`, `ops := fun o => o.1.1`, hdrLen `|hdr| + 4` (= `hl + 2`, `hl = |hdr| + 2`):
   on each `G` in the event, the run's trace gives `hops`/`hg` (`ProfI.jso_opTrace_I` direction), the twin's output
   `some T.inSeg` (`RepI.jso_repI_run`), `habs` for the endpoint (`epRoot = s.inRoot`, header op 1 is `expected-IO`:
   the stage lane's `jcsp_hdr_mem`, `ab_rdIn_at1` pattern); then event ⊆ `JsoEvX`(twin) ∪ `JsoEvXE`(twin) ∪ KB(Dm∧Al) ∪
   KM(Dm∧Al) ∪ KA(Dm∧Al) at the stage prover (`jso_coverI` + step 5), `εInOpen := 2·u126 q (2^16+2^18) + opB + M + opA`
   (`XI.jso_xfailI_u126`, `XI.jso_xfailEI_u126`, `Kinds.jso_opB/M/opA_u126` at `pf = jsoPfI`, `D = jsoDI`).
7. NEXT (see the session-4 FINDING above for the route (a)-(e)). OUT-C: prover `jcProver Adv (jcsRepO .. 26)`, `ops := id` (stage lane's `RunPvO`); a two-opening part (no closing
   opening): own one-part layout (`RtPart` asks a third opening; a zero-width third opening or a two-opening
   `rtPartStps` twin), then 3-6 for OUT-C (no endpoint, no twin needed if `jcsRepO`'s output carries OUT-C's segment).

## Superseded work order (session 2)
4b. `StageOpen/XI.lean`: at the twin prover `jcProver Adv (jsoRepI ..)` with `coreOf x := (x.2.map (·.1.core))` (some
   default where none) and `ops := Prod.fst`: (i) `JsoEvX` at 256/256/256 columns, depths 14/14/12 and its u126 bound
   (`jso_xfail_bound` + `xfail_le_u126_102`); (ii) `RhXOk` for `A`, `H` outside it (`jso_opened_eq_A/H`, `colX_root`
   at `absAt (tau.take aO) ipos = root`, W16R2's `rx_xok` pattern; the twin's log = the stage prover's by
   `jso_pvI_log`, its core = `T.inSeg`'s by `jso_repI_run`); (iii) `RhXMOk` for `M` (W16R2's `rx_xmok` pattern on
   `EvXB`); (iv) the endpoint: `EvXM abRdIn` with roots `fun _ => [epRoot]` (constant) and the endpoint's columns in the
   extra verifier `Vx` (depth 11, `checkAll`), its bound `extract_fail_xm_u126`, and `RhXOkM` from `ab_xok_in` with
   `habs : (absAt hdr 1).bind abRdIn = some epRoot` (the stage lane's `jcsp_hdr_mem` / `jcsp_pre_inRoot` give the
   header's expected-IO absorb at op 1; needs `epRoot = s.inRoot`).
4c. Alive: `eb_hal_opB`, `eb_hal_M` at `jsoDI` from pieces 4 and 4b; `opA` alive from no doomed `opB`
   (`rh_KA_al`); the ordered cover `aliveOrd_cons` + `exists_dm_al` over `[rtKB, rtKM, rtKA]`.
5. `wr_ndA`, `wr_rkOpen_sem`, `wr_rkMask_sem` at part 0 -> `StgClaimsAH` (`ssh_AHAt`, `hlink` from `ssh_inc_link_ah`
   adapted to J's frame: `rsAccInc` at `hl + 2`), `StgMAt` (`ssh_MAt`), the H opening's LogUp sum claim (the third
   conjunct of the amended `JcsOpenOk`: it is the last claim of `H`'s list, so it follows from the same `wr_rkOpen_sem`),
   and `StgClaimsEpS` from the endpoint opening's semantics (`endpointClaim = claimSem U 6 8 256 (epUxV ..)`, relate
   `ebUxW`/`colXM` at header position 1 to `epUxV`).
6. Merge `claude/lean-j7-stages` (9cbf9d408 or later); the readings `StgRd` at hdrLen `|hdr| + 4` read the profile's
   transcript prefix (`jso_opTrace_I`); discharge `JcsOpenBndIn` at `A := jcProver Adv (jcRep .. 0)`,
   `ops := fun o => o.1.1`, `epsInOpen := xfail + xm + opB + M + opA` (each u126).
7. OUT-C: a two-opening part (no closing opening): own one-part layout (RtPart asks a third opening; use the stage
   lane's `jcsRepO` output and a zero-width third opening or a new two-opening `rtPartStps` twin), then 3-6 for OUT-C.
