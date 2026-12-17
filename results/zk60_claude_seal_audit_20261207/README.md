# Cross-model audit of the "profile J v1 sealed" claim (2026-12-07)

Claude audited the work Gemini 4 Neon completed alone after 2026-12-05 13:10 UTC: batches 47–49, `444acea32..cfe94f85d` on
`perf/zk-batch-optimizations` = `main`, 112 commits, 69 files, +39,105 lines. Victor asked for the review on 2026-12-07.
Three independent read-only reviewers looked at the Lean (seal premises; the J7 soundness constant; J8 completeness and
privacy). Claude re-ran the mechanical checks and confirmed the central claims by reading the cited lines.
Line numbers refer to tree `874c6abdd` (`formal/ZK60Formal/Lib/SegmentRun/...`).

## What holds

- **Mechanical gate, re-run independently** (`zk_review-874c6abdd.out`, SHA-256
  `527e8e8dd046d9aa9cf8ddeeab426d904fda0c7012a993cd526e6dbf34d05587`): PASSED. 4,678 jobs; 1,297 source modules with no
  placeholders; 1,214 modules / 45,299 declarations with only `propext` / `Classical.choice` / `Quot.sound`; 483 non-vacuity
  witnesses; no warnings.
- **No lane work lost.** Every Claude lane branch (closure, stages, tower, fourcut, J8) is fully contained in the main
  line. J100 (`claude/lean-j7-fp4`, 33 commits) stays unmerged and paused, as the board says.
- **Pre-push scan of the pushed range**: three "business word" hits, all explained. They are generic transport-security and
  key-exchange advice in `ZK60_POST_QUANTUM_REVIEW.md`. The lines were already public; the scrub commit only removed
  references to a private repository. Nothing private was found.
- **Proved outright**: `circuit` (against the spec-level relation `classifyArithP`), `binding` (`jDeployed_binding`), the
  leakage bound, J8's budget arithmetic, the 194-tree counts, `jFullSalted_hpi`, and the faithful verifier form
  (`verifyReceiptH` at `entryAt`, matching the Rust classifier verifier's `st.transcript()`).
- **Useful assembly**: the tower windows are restricted per block (`CBSegL.ctInW_wdCT_disj`), so the 26x tower charge is
  avoided; the `hB_pfx` route for `Bv` is used; ConstJ's budget arithmetic is in place.

## What does not hold: the D63 statements are NOT proved for deployed J

`JPrivacy/JDeployedSeal.lean`'s `jDeployed_sealed_d105` has the shape of `ProductionReadyL`, but it is a **conditional
assembly**. Soundness, completeness and zero knowledge each enter as premises that carry the conclusion, and none of the
structures supplying them is constructed anywhere in the tree: `JDeployedConfig`, `JDeployedSealedAligned`,
`JDeployedStmtRelParams`, `J7FixedStmtVerifyData`, `JDeployedInterleavedDagData`, `JDeployedDagFSWitness`. The file's
`nonVacuity` checks only numeric constants and negative controls; it never builds a premise.

1. **Soundness error bound is 2^-94, not D105's 2^-95.** `εJ_d105 q = q*2^-100 + 2^-94`
   (`J7DeployedSoundness.lean:83-84`): the run bound's 2^-95 plus a census premise `hCenLe : εCen <= 2^-95` (`:600`,
   `:764-777`). D105 allows a 2^-95 constant term. The reviewers estimate that tight constants would give about 2^-95.30
   (first-joint part about 2^-98.59 rather than its 2^-95 cap), but only if the later-joint terms are evaluated at J. That
   has not been done.
2. **Soundness premises are assumed, not proved.**
   - `J7FixedStmtVerifyData` (`J7DeployedSoundness.lean:461-684`) bundles every J-specific fact as a field and is never
     built. It includes: `hround` and `he` (the per-round bounds), `hstab`, `hdis`, `hwin`, `hpfx`, `hposN`, `hrep`,
     `hBr`, `hcsIO`, all twelve covers, `hcovL`, `hCen` with a free `εCen`, `hCenLe`, `hSide`, `hRw`, `hRbud`, `hTwF`
     and `hTwL`.
   - The lanes' discharge lemmas (`CBKindJ` covers, `hcFirst_jB`, `hcLater_jB`, `hpfx_of_runHd_rb`, `RunFSLog.ctInW_cov`,
     ...) exist but are not applied in the deployed chain.
   - ConstJ's conditions are not met at J. (i) Per-kind caps: in the right form, but `he` / `hround` are premises.
     (ii) The 2^20 allowances enter through the premise `hRbud`. (iii) `hSide` is a premise. (iv) The LogUp size
     `37774697` is a literal, not derived from J's shape.
   - `hStmtReduce` (`JDeployedSeal.lean:350-362`) assumes a lossless reduction from an adversary that chooses the
     statement to a fixed-statement one. It requires `qa <= 2^64` while `q` ranges up to 2^100, so for adversaries with
     more than 2^64 queries it looks unsatisfiable. It carries the soundness content.
   - `hExtractSound` assumes the extraction half: the relation implies an admissible input that opens correctly.
3. **Completeness (J8) is vacuous as stated.** The 2^-40 non-refusal bound rests on `hal : JDeployedSealedAligned`. Its
   field `hSqueezeUnif` (`JHonest/InstalledCover28Sealed.lean:236-254`) lets the bad set `B` depend on the oracle `G`:
   - Choosing `B G cs x := {liftH G (squeezeIn tr)}` with `K = 1` makes the event certain once the site's transcript
     exists, which `hal.hSampleDet` guarantees.
   - The premise then demands probability 1 <= 2^-256, so `hal` is unsatisfiable and the seal is vacuous. (Paper
     argument; read and confirmed by Claude at the cited lines. Not machine-checked.)
   - `hal.hSampleDet` also assumes per-stage producer success, including `attachVerified`, which runs the joint verifier.
     That contradicts the ruling that completeness must not assume acceptance.
   - The oracle-free variant at `:138-143` does not have the flaw.
4. **Zero knowledge / semantic hiding** come from the premise `W : JDeployedInterleavedDagData`. Its fields are
   unproved: the prover's FS model, the L1 and L2 hiding data, the output decomposition `hdecomp_some`, and
   `J194DagModelSpec`, which its own docstring marks "Not yet instantiated" (`J194TreeMerkleGraphBridge.lean:793`).
5. **Configuration is unpinned.** Every `JDeployedConfig` field (`P0`, `R0`, `baseEntry`, `domain`, `key`, `hw`) is a
   free parameter, so nothing ties it to the deployed constants. The Rust verifier's floor-bits policy, table binding,
   counts and `is_joint` branch (`classify_run.rs:971-1016`) are not modelled.
6. **The D63 wrapper** `jDeployed_productionReadyL_sealed` takes `KnowledgeSound ... εsTarget` as a raw premise. The
   tree's own gap theorem (`J7DeployedSoundness.lean:105`) shows profile J over Fp2 cannot supply it.

## What "sealed" would take

1. Restate `hSqueezeUnif` with `B` independent of `G`, prove the freshness bound, and prove per-stage totality
   (`CommitTotal` / `PackTotal` / `FoldTotal` / `TowerTotal` / `RunReadyInv` already cover parts of it) instead of
   assuming it.
2. Construct `J7FixedStmtVerifyData` at J from the lanes' gated discharge lemmas; derive the LogUp sizes; prove the
   allowances and `hSide`.
3. Wire the census bound onto the deployed path with tight constants (target: total constant <= 2^-95).
4. Replace `hStmtReduce` with a proved reduction carrying an explicit loss term, or restate soundness for a fixed
   statement.
5. Prove `hExtractSound`.
6. Construct `JDeployedInterleavedDagData` (including `J194DagModelSpec`) at J.
7. Pin `JDeployedConfig` to the deployed constants.

Until then, the honest status is: profile J's D63 statements are assembled conditionally, and are not proved. The
"SEALED & FROZEN" label (board, Lean docstrings, commit messages) should be withdrawn.
