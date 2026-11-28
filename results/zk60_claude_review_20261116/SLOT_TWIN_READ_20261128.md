# Independent reading: ExecBlockVerifySplit.lean (the split evaluation carried up to the slot, the loop and blockSlots)

File read: scratchpad lean_slot/ExecBlockVerifySplit.lean, 213 lines, SHA-256 9f4efe10f0665ea8cf7c60a71655058d827dfd785f06b53d75a18cfeb8c6d2cc (matches the brief). Findings only; nothing repaired. Three Lean compiles of four allowed, each through the guard (labels claude-slot-read-1, -2, -3). Compile 1 failed on a name clash of MY scratch lines with an existing tree name (rdFp2), not the file; its axiom lines were printed before the error. Compile 2 (exit 0) is the axiom and evaluation run. Compile 3 (exit 1) is the clash test of finding 1.

## Verdicts

1. Twins against originals: **stands** (exactly the claimed lines differ; same rho, same selector as the Rust).
2. Canonicity lemmas: **stands** (unconditional: any degree, any round count, any transcript; premise satisfiable).
3. Agreement theorems: **stands with a limit** (no hypothesis, exact on refusals and accepted results; the refusal text is forgotten, and one helper name collides with an existing theorem, finding 1).
4. Content: **stands with a limit** (acceptance shown by conditional completeness theorems, a recorded real-block run without public tables, and my own small evaluation; no concrete BlockParams built).
5. What the file does not do: **stands with a limit** (blockVerify and everything above it, the stage-level verifier and the record checkers still call the originals; about 63 theorems name the originals).
6. Axiom check: **stands** (sets below; zero sorry/axiom/native_decide/unsafe/opaque/implemented_by/set_option).

## Item 1: the differing lines (script diff_twins.py, and by eye)

- slotStep (ExecBlockVerify.lean 327-354) vs slotStepSplit (file 98-125), 28 lines each: line 327/98 (the name) and 350/121 (`tabVals` -> `tabValsSplit`, same arguments `(oneMinusProd es) rho sp.terms df.tabs 0`). Nothing else.
- slotsLoop (360-366) vs slotsLoopSplit (145-151), 7 lines each: 360/145 (name), 364/149 (`slotStep` -> `slotStepSplit`), 366/151 (recursive call). Nothing else.
- blockSlots (378-387) vs blockSlotsSplit (178-187), 10 lines each: 378/178 (name), 385/185 (`slotsLoop` -> `slotsLoopSplit`). Nothing else.
- After name normalisation the script finds zero differences. Both files are in namespace ZK60.Exec.Block with no `open` (ExecBlockVerify.lean 39; file 60), so names resolve alike.
- rho and selector: twin line 119 `rho := rhoFull.take n`, line 120 `es := rhoFull.drop n`, line 121 passes `oneMinusProd es` and `rho`, identical to 348-350. Rust: argument.rs 2256 `rho_full` from `sumcheck::verify`, 2257 `rho = rho_full[..n]`, 2258 `es = rho_full[n..]`, 2259 `sel` = fold of `(1 - e)` from ONE (= `oneMinusProd`, ExecBlockVerify.lean 240), 2262 `SplitEq::new(&rho)` on that same rho, 2268 used in the Pub arm only. `tabValSplit` (ExecMleSplit.lean 268) builds `SplitEq.new rho` per table; the Rust builds one per slot when a Pub table exists; same value (a function of rho alone).

## Findings, most serious first

1. **Name clash: `ZK60.Exec.Block.scCheck_ok` already exists.** The file declares it at line 87 (explicit arguments). ExecBlockFS.lean 144 declares the same full name (implicit arguments), and ExecBlockFS is imported by the library root (ZK60Formal.lean 86). The coordinator's compile passed only because the file imports ExecMleSplit and ExecBlockVerify (lines 16-17), not ExecBlockFS. Compile 3 (the file's text with `import ZK60Formal.ExecBlockFS` added) gave "`ZK60.Exec.Block.scCheck_ok` has already been declared" at the file's line 87, then an elaboration error at line 142 (the call `scCheck_ok _ _ _ _ hfr` meets the implicit version), and the three agreement theorems then printed `sorryAx`. So the file cannot be added to the root import as it stands. What settles it: rename the helper or use ExecBlockFS's, then rebuild the whole tree with the file in the root.
2. **The verifier model still runs the originals.** blockVerify calls `blockSlots` (ExecBlockVerify.lean 395); forkVerify calls blockVerify (419). The file gives no `blockVerifySplit` or theorem at blockVerify level; the step from blockSlotsSplit_mapError to blockVerify is the same mapError_bind_left pattern but is not written. Other callers of the originals: stSlotsLoop (StageVerifyExecLay.lean 261), stageSlots (StageFS.lean 76, 90), slotWalk (RunStgCheck.lean 129; StageVerifyExecCheck.lean 135), checker programs (ExecBlockCheck.lean 296; CheckR13Block.lean 211; CoverW16MCheck.lean 75). Full-form table evaluation at stage level: StageCheckDefs.lean 156 (`evalMleExt`) and the record checker CheckR13Slots.lean 312.
3. **Refusal text is forgotten, by design.** All three theorems (file 129-131, 154-157, 190-191) compare `mapError (fun _ => ())`. Exact on the verdict: `Except Unit` equality means both refuse, or both accept with equal (record, accumulator, transcript) for slotStep, equal (records, acc, tr) for the loop, equal ((b,g,a), ...) for blockSlots. Identifying refusals at different steps does not matter for "same verifier" (the accept set and the outputs are what a caller can use), and by construction it cannot happen here: every step before line 121 and every continuation after it are the same terms, so a refusal differs only inside tabValsSplit, where the only differing text is the Pub-arm panic ("SplitEq::eval_ext length" vs "eval_mle_ext length", ExecMleSplit.lean 270 vs ExecBlockVerify.lean 253). That arm looks unreachable inside slotStep (slotDefChecks requires Pub length 2^n, ExecBlockVerify.lean 296; an accepted rhoFull has n+e words, so rho has n): argued, not proved. Not stated as a theorem; nothing in the claim depends on it.
4. **Helper lemmas are what their names say, no stronger.** mapError_bind_congr (64-69): agreement of the continuations on every `a` with `x = ok a` gives agreement of the binds, for any error map g; error case is `rfl`. mapError_bind_left (71-85): same continuation, two first actions that agree up to forgetting the error, give agreeing binds; it requires the same f, so it cannot carry a difference after the step. scCheck_ok (87-91): scCheck only renames an error, so ok out means ok in with the same pair (ExecBlockVerify.lean 322-324). None claims more than its proof shows.
5. **The environment switch is not modelled, and need not be for values.** `a26_mle_on()` (argument.rs 1840-1843) is on unless HL_A26_MLE is "0". The original models the off setting, the twin the on setting (default), and the theorems make them equal up to refusal text. The file header (line 4) says "on by default": correct.
6. **The canonicity premise was not needed on my inputs.** With a non-canonical rho word (c0 = p + 1) tabVals and tabValsSplit still agreed (compile 2). This does not weaken the file; it only means my evaluation does not show the premise is necessary.

## Item 2 in plain words

- scLoop_canon (27-45): for any degree, round list, round index, running claim, starting challenge list chs, transcript: if every word of chs is canonical and the loop returns ok (fin, rs), every word of rs is canonical. Proof: on acceptance rs is chs followed by one draw per round (ExecSumcheck.lean 130-131: absorb the round under `sc-round`, then `challengeFp2`); each draw is `challengeFp2Of` of a squeeze (ExecTranscript.lean 126), canonical by canon_challengeFp2Of (ExecSumcheck.lean 170: both halves `reduce128`, canonical by ExecField.lean 341).
- scVerify_canon (49-54): any claim, degree, round count, rounds, transcript: if scVerify returns ok (fin, rs), all of rs is canonical. Unconditional: no degree bound (it covers d = 0, which the earlier read left open; at d = 0 a non-empty round list refuses through the s[1] panic arm, ExecSumcheck.lean 132, so rs = []). scVerify starts the loop with chs = [] (138).
- The list is slotStep's rhoFull: in the proof (file 142) scVerify_canon is applied with rs := fr.2 and the hypothesis from scCheck_ok on hfr, where fr is what line 116 binds and line 118 names rhoFull; membership in `rhoFull.take n` is carried by List.mem_of_mem_take.
- Rust: zkp-core/src/sumcheck.rs 159-161 absorbs `sc-round` and pushes `tr.challenge_fp2()`; transcript.rs 139-143 makes each half `Fp::from_u128` of 16 squeezed bytes; field.rs 41-42 `from_u128` is `reduce128` (103-116), which ends in `Fp::new` (27-28, one conditional subtraction of a value below 2^64 < 2p): canonical. The masker note (transcript.rs 144-146) does not change r.
- Satisfiable: scLoop_ok_iff (ExecSumcheck.lean 197, needs 1 <= degree) characterises acceptance; and compile 2 evaluated an accepting 3-round degree-1 run (below).

## Item 4: what I evaluated (compile 2, BLAKE3 transcript, domain "test")

- scVerify (claim, degree 1, 3 rounds) on rounds built so that s(0)+s(1) is the running claim: ok, 3 challenges, all canonical. Refused: one changed round value ("round 0: s(0) + s(1) != claim"); wrong round count ("expected 2 rounds, got 3"); degree 0 with one round (the panic arm).
- In slotStep's setting with n = 2, e = 1 from that run (rho = take 2, sel = oneMinusProd of drop 2) and tables [Pub of 4, Eq of 1 word at start 1, Pub of 4]: tabVals and tabValsSplit both ok, word-for-word equal. A Pub table of 3 words: both refuse, with the two different texts.
- Existing acceptance evidence: slotStep_of_prove (HonestClassifyBlock.lean 205; needs a non-refusing honest slot prover, 1 <= d < p, SlotSum), slotsLoop_of_prove (291), blockVerify_of_prove (429; plus pre-checks, path depths, SlotsSum, the three openings' completeness), blockVerify_of_tables_r13 (HonestRunBlock.lean 92; R13 profile). slotStep_ok and blockSlots_eq (ExecBlockFS.lean 166, 204) are consequences of acceptance, not witnesses. Recorded run: results/zk60_lean_l9_20261107/l9check_full.log line 27, "ExecBlockCheck: 273 checks, 0 failed", blockSlots and forkVerify on a real W16R2 block; its stand-in `define` gives only private tables (ExecBlockCheck.lean 178-181), so the Pub arm was not exercised there. I did not re-run it.
- Not done: a concrete BlockParams through slotStep and slotStepSplit (out of reach in the budget; the stand-in above is the closest, and it is not importable, it defines `main`).

## Item 5: counts

Script count_uses.py: 63 theorem or lemma declarations across 26 files mention slotStep, slotsLoop or blockSlots by name (an upper bound: a docstring after a declaration is counted with it, e.g. ex_ite_ok, ExecBlockFS.lean 152, is a false positive). Examples: slotStep_ok (ExecBlockFS.lean 166), blockSlots_eq (ExecBlockFS.lean 204), slotsLoop_ok (ExecBlockFS.lean 238), slotStep_read (BlockInstRead.lean 150), slotStep_of_prove (HonestClassifyBlock.lean 205). 13 theorems name blockVerify. A switch of the model to the twins would have to carry these, or route them through the three agreement theorems.

## Item 6: axioms (compile 2, as printed) and text search

scLoop_canon, scVerify_canon: [propext, Quot.sound]. slotStepSplit_mapError, slotsLoopSplit_mapError, blockSlotsSplit_mapError: [propext, Classical.choice, Quot.sound]. mapError_bind_congr: no axioms. mapError_bind_left, scCheck_ok: [propext]. Text counts: sorry 0, axiom 0 (as a word; `#print axioms` lines 208-212 aside), native_decide 0, unsafe 0, opaque 0, implemented_by 0, set_option 0, admit 0; `decide` 2 (lines 112, 123, copied from the original). Hypothesis names: only `h` (and the argument `hist`); none named like a conclusion.

## Not covered

- Whether the Pub-arm panic is unreachable inside slotStep: argued (finding 3), not proved; a lemma from slotDefChecks and the round count would settle it.
- Whether the rest of the tree builds with the file in the root once finding 1 is resolved: not determined; a full tree build would settle it.
- A concrete BlockParams run of slotStepSplit against slotStep: not done.
- The Rust run_slot outside 2249-2277 and the prover arm: not read.

## Coordinator's note (2026-11-28), after the read

Finding 1 is right and is fixed. The helper is renamed `scCheck_ok_same`; the merged file differs from the file read
in exactly two lines (87, the declaration; 142, its one use) and has SHA-256
826e7949a9f7c5fc233454aa40e7ae77b0704071df4a38fe316c6188b2aa3cbf. Checked after the rename: the file compiles with
`import ZK60Formal.ExecBlockFS` added (the reader's clash test), the five theorems print the same axiom sets, the whole
tree builds with the file in the root (4048 jobs, no error), and a scan of the 35 declarations of the two new files
against every declaration of the tree finds no full name declared twice.

One thing the finding shows about my own gate: a whole-tree build with the unrenamed file in the root had also
succeeded. This toolchain did not report the duplicate name when the root imported both modules, so a successful
build does not rule a name clash out. A name scan is part of the gate from now on.
