# AGY7 read, scope D: the top theorems, what they assume and what they are about

2026-11-29 UTC, second reader, findings only. Branch agy/lean-w16r2-shield-honest at 3618e81dd; main tree at head. Guarded
compiles: 27d1a65772b3 (#print; a misnamed last line failed, the rest printed), 9571da5c565e (exit 0, joint instance).
## Verdicts
1. Hypotheses vs the conditional theorem: **stands with a limit** (F1, F2, F4). 2. ProductionReadyL: **stands with a
limit** (the approved structure; a Lean model, ROM, ideal coins; F1-F3, F6). 3. Structures: **stands**. 4. Honest
prover: **stands with a limit** (Lean function, no link to Rust in Lean). 5. Non-vacuity: **stands with a limit**
(COMPILED joint instance; no admissible input exhibited). 6. Split theorem: **stands**.
## Findings, most serious first
- **F1 (Medium, carried, not new: L69_READ_20261126.md M1).** The policy floor is a self-report. The final theorems
  reuse ShdHdr, shdPreA, shdHonestHdr verbatim (main HonestShieldHooks.lean:48-61, 69-79, 105-120): `wholeRunBits`,
  `tierOk`, `nttOk` are header fields the honest header writes. `hfloor : policy.minWholeRunBits ≤ wholeRunBits`
  (the branch's HonestShieldU1ZKProgInst.lean:109, 153) constrains a number the caller picks (`wholeRunBits :=
  minWholeRunBits` always meets it). Rust computes all three from the statement (classify_run.rs:880-887). Soundness
  does not use these refusals; the status page should not say the D27 floor is modelled.
- **F2 (Medium, carried, not new: L69 M2).** The verifier's boundary hook is still `shdP_bndCheckPure` in both final
  theorems (ProgInst.lean:121, 165) and the witness type (Hooks.lean:657): the modelled verifier makes no challenge
  refusals at B_0..25. The prover-side guard (Hooks.lean:143-154, 264-284) is the L69-1 fix carried to W16R2; hsegBlk
  is proved through it (359-444). The current Rust check was not re-read by me.
- **F3 (Medium, scope of the claim).** The theorem holds for EVERY `Rp` whose 26 calibrations equal the typed list
  `shieldExportU1` (main RunShapeShieldU1.lean:48, 187-188) and whose public data meet `Valid`; weights are not pinned.
  That the installed export is such an `Rp` is outside Lean (the author cites a validator on an unmerged branch,
  RECOVERY_COORDINATION.md:8866; not read by me). No Lean statement exhibits an admissible input for any such `Rp`
  (the `Nonempty {x // admissible x}` uses are case splits, CountInst.lean:1536, 1585): completeness and ZK are
  proved, but no instance with an accepted run is shown.
- **F4 (Low, not found in earlier reports).** The header fit is discharged by typing. The conditional theorem asks
  `hhdrFit : ∀ hd : Hdr, ...` (main RunShieldU1OpenShell.lean:465-466); the final takes `Hdr := ShdHdr Lq`, whose
  values each carry `wFit` (HonestShieldHooks.lean:50), via `fun hd => hd.wFit` (Hooks.lean:113). The soundness
  adversary can only emit headers that fit `Lq`: a restriction of the statement space, not a proved refusal. Rust's
  bound on header words: not determined (its statement parser would settle it). No proved part is weakened.
- **F5 (Low, wording; as L69 L5).** Docstrings say "unconditional ... ZERO open W_zk or hook premises" (ProgInst.lean:
  6-8, 97-103, 143-147); 19 binders remain, each a setting condition or free parameter (item 1).
- **F6 (Low, author-stated, confirmed).** Ideal coins (`π := id`, ProgInst.lean:46), uniform oracle (Statements.lean:
  151-156), OS-RNG bridge kept out (Top.lean:7-9), the Lean prover a model of the Rust one (Top.lean:12-16).

## Item 1: hypotheses (ProgInst.lean:104-112)
- `hsep : KeySep tag key` (main HonestShieldZKVis.lean:495-501: col/leaf/node keys pairwise distinct and distinct from
  the transcript key): a setting condition. The profile is keyed (shape.rs:2380-2393); the four keys are
  `blake3::derive_key` under four contexts (hashtag.rs:92-98), distinctness tested in Rust (hashtag.rs:203-232), not
  proved in Lean. Used only by the ZK witness (ProgInst.lean:76, 135).
- Free: `Lq`/`hL20`/`hL64` (oracle input bound), `policy`, `reg`, `regBlkDig`, `w`, `wholeRunBits`, and `refused` (the
  statement emitted with an empty receipt on refusal, ProtocolClassify.lean:614-620). `hwFit`: trivial for short words
  (F4). `hfloor`: F1. `hReg : ShieldU1RunReg` (Hooks.lean:49-56: calibration pin plus `V = 131072`, built into
  `shieldIn`), `hweights`, `hinPub`, `houtPub`: setting conditions established outside Lean (F3).
- Chain: final → `_hooks_zk` (Hooks.lean:642-731) → `shdU1_openShell_res` (Top.lean:1002-1076) →
  `sshU1_productionReadyL_epP_openShell_zg` (main RunShieldU1OpenShell.lean:461-547), of which the named conditional
  theorem (631-704) is the `refErr` instance, same conclusion. Discharged: hsegIn/Blk/Out by
  `shdU1_honestRunP_zk_hsegIn/Blk/Out` (Hooks.lean:326, 359, 447; used 700-715); hcover by `_hcover` (534-635; used
  724-730) with `site := shdU1_runSite` (693-696); hk, hδ by `shdU1_refuse_hk/hδ` (716-723); hzk by `shdU1_O_zk_ideal`
  of `W_zk := shdU1_zkProgWitness` (731; ProgInst.lean:135-141) with `hzkB := shdU1RunErrRes_hzk` (ZKBase.lean:289-291);
  hpol by `shdPreA_honest`/`shdPreB_honest` (Hooks.lean:698-699); hhdrFit by `hd.wFit`; hV131072 by `hReg.2`.
- Same protocol object (printed type): `classifyProtocolUExecP` with `Hdr := ShdHdr Lq`, hooks shdPreA/shdPreB/
  shdCheck0/shdU1_segPaths/shdDigest/shdP_bndCheckPure/`checkField shdU1_blkOpenGeom`, rows 34/32/32/34 (not checked
  against Rust), `P := shdU1_honestRunP_zk …`, `Coins := ShdU1Coins`.

## Item 2: ProductionReadyL
It is the approved structure itself (main Statements.lean:351-358; D63 amended by D76, doc :165-173) at the approved
targets (286-289: εc = 2^-40; εs = εb = q·2^-100 + 2^-100; εzk = q·2^-128 + R·2^-120), with Λ = `classifyLeakP Rp`
(RunShapeLeak.lean:35-36), proved equal to the approved `classifyLeak` at equal shapes (44-48). Plainly: for any run
data pinned to the 26 W16R2 calibrations with valid public data, (a) the constraints hold iff the output is the model's
verdict; (b) for every admissible input the Lean honest prover's receipt is accepted by the Lean verifier, carries the
verdict and opens to the input with probability ≥ 1 - 2^-40 over a uniform oracle and coins (Statements.lean:169-176);
(c) knowledge soundness and binding at q·2^-100 + 2^-100; (d) a simulator seeing only verdict and Λ matches within εzk
for q, R ≤ 2^64; (e) semantic hiding. Nothing about the Rust binary (doc:190 verifier rule "proposed"; doc:192 T2 "is
about the Lean honest prover"). Weights: a unit type, carried in `Rp` (RunShape.lean:284-293).

## Item 3: structures and choice
Printed: ShdU1ZKCountWitness (24 fields), ShdU1ZKProgWitness (8 more) (HonestShieldU1ZK.lean:61-114, 119-144),
ShdU1RunVisSpec (ZKBase.lean:459-466), KeySep, ShdPolicy, ShdRegTables, ShdHdr, ShieldU1RunReg, ClsHdrW, ClsStmt,
ProductionReadyL. All witness fields are filled in `shdU1_zkCountWitness` (CountInst.lean:1513-1613) and
`shdU1_zkProgWitness_of_count` from lemmas; only hsep, hReg, hweights, hinPub, houtPub, hwFit flow in, and `hdig` is
proved (ProgInst.lean:140-141). Field types quantify over every admissible x, so no internal choice can weaken them.
Choice: `Classical.choice hne` and `default` pick a base input and coins for the schedule (CountInst.lean:1537-1538);
`Classical.choose` in the simulator's `vp` (1470-1477), `hvis_ok` proved (1478-1487); the empty branch sets `G := True`
(1594), harmless. The four main files use no choice/`default`/`Inhabited` for a witness (scan: comments, binders only).
Axioms `[propext, Classical.choice, Quot.sound]` for both finals and 17 lemmas under them, among them `_hooks_zk`, `shdU1_zkProgWitness`,
`shdU1_zkCountWitness`, `_hcover`, `_hsegIn/Blk/Out`, `shdU1_O_zk_ideal`, `sshU1_…_openShell_zg`, `…PSplit_eq`.

## Item 4: the honest prover
`shdU1_honestRunP_zk` (Hooks.lean:264-284) is `shdU1_honestRunP` (Top.lean:225-246) with B_k-guarded blocks: a
noncomputable Lean function of oracle, input, public data and coins; its tables come from the model's own evaluation
and need an admissibility proof (empty fallback otherwise, Top.lean:209-217). `prove` outputs `(refused, [])` on an
inadmissible input or any segment error and sets the verdict from `classifySpecP` (ProtocolClassify.lean:614-620;
RunShapeProtocol.lean:76-77). Segment completeness is "prover segment succeeds ⇒ verifier accepts"
(527-532); refusals are charged to the cover sites, so an always-refusing prover would fail hcover.

## Item 5: non-vacuity
COMPILED (run 9571da5c565e): both finals apply at once to `tag = ⟨some 0³², some 1³², some 2³²⟩`, `key = none`,
`Lq = 2^20`, empty header words, floor and bits 0, `Rp` = `shieldIn` input with `shieldU1ZeroBlocks` (zero weights,
main RunShapeShieldU1.lean:227-244), any `reg`/`regBlkDig`/`refused`; three standard axioms. Completeness has content
(≥ 1 - 2^-40 acceptance per admissible input), but no admissible input is shown here or at the export (F3); a Lean
proof of `∃ x b, classifySpecP Rp x = some b` for one pinned `Rp` would settle it.
## Item 6: the split theorem
Hypotheses 148-156 are textually identical to 104-112; the conclusion differs only in `classifyProtocolUExecPSplit` and
`d12aBlockProfSplit` (diff 157-175 vs 113-131), built on `classifyRunVSplit`/`blockVerifySplit` (main ExecRunSplit.lean:
35-50, 644-649), same prover term; proof by `classifyProtocolUExecPSplit_eq` (652-662) and `_segAgree` (452-457).
## Not covered
Cover sites beyond axioms; the chain below `_zg`; the view decomposition; schedule constants; Rust rows 34/32, the
current Rust B_0..25 check and header-word bound; the unmerged validator branch.
