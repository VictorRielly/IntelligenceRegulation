# Independent read of the run-level split-evaluation file, 2026-11-29

File read: the scratch file, 817 lines, SHA-256 272ebcfe...933d (matches the one named). Read whole. One compile (guarded, exit 0, no warning or error; the file's own `#print axioms` lines printed). Read-only; nothing repaired.

## Verdicts
1. Twins against originals: STANDS (every difference is a call to another twin; one line-wrap).
2. Statements: STANDS WITH A LIMIT (all congruence premises are met for the installed profile; "agree" means equal results, so a pair that both refuse everywhere would also agree, and nothing here shows acceptance is possible).
3. shdU1_runVSplit_ok_iff: STANDS (no hypothesis, same arguments on both sides). It is not used by the transfer proof.
4. Transfer theorem: STANDS WITH A LIMIT (identical hypothesis list; it is the original theorem re-stated through an equation of protocols; all premises still name the original run verifier).
5. Axioms and names: STANDS (propext, Classical.choice, Quot.sound only; no clash).
6. About the code: STANDS WITH A LIMIT (the Rust split form exists as described, default on, and the model's Split table evaluation matches its structure; the limits are in the list at the end).

## Item 1 table (twin line in the file; original; result of a difflib compare after deleting "Split")
| twin | original | differing lines |
| d12aBlockProfSplit (35) | d12aBlockProf, ProtocolClassifyR13.lean:53 | none; the core calls blockVerifySplit instead of blockVerify |
| StageFS.stageSlotsSplit (95) | stageSlots, StageFS.lean:73 | none; slotsLoopSplit for slotsLoop |
| IncV.slotsSplit (144) | IncV.slots, StageVerifyExec.lean:284 | only a line break; stSlotsLoopSplit for stSlotsLoop |
| IncV.verifySplit (149) | IncV.verify, :292 | none; V.slotsSplit for V.slots. All 15 steps, checks and refusals present, same order |
| OutcV.verifySplit (206) | OutcV.verify, :360 | none; StageFS.stageSlotsSplit for stageSlots. All steps present |
| incStageVSplit (251) | incStageV, :536 | none; .verifySplit for .verify |
| outcStageVSplit (257) | outcStageV, :543 | none; .verifySplit |
| classifyRunVSplit (264) | classifyRunV, :550 | none; the two stages are the Split ones, the block profile is a parameter as in the original |
| shdU1_blockProfSplit (508) | shdU1_blockProf, RunBlkU1Spec.lean:1082 | none; d12aBlockProfSplit for d12aBlockProf, same eight arguments, same order |
| shdU1_runVSplit (518) | shdU1_runV, :1091 | none; classifyRunVSplit and shdU1_blockProfSplit; the same 17 parameters in the same order and the same stage arguments (26, clsStart, shdP_incV, rcIncGeom 28, shdU1_outcV, rcOutcGeom 28) |
The twins are only as good as the earlier twins they call (blockVerifySplit, slotsLoopSplit, stSlotsLoopSplit, with their _mapError theorems in ExecBlockVerifySplit.lean and ExecBlockVerifySplitTop.lean); I read their statements (no hypothesis) and not their proofs.

## Findings, most serious first
F1 (corrected; item 6; file 1-20, 507-532, 679-683). My first reading used an older copy of the prover (hashline/src/private_block/argument.rs, 930 lines, which has no split form); that finding was wrong. The built prover is ops/zkp-mvp/gpu-metal/hashline/src/private_block/argument.rs. There, a26_mle_on (line 1840) reads HL_A26_MLE, default on (only the value 0 turns it off), cached once per process. run_slot (1845) calls run_slot_with; in its verify branch (2262-2268) the slot builds one SplitEq::new(rho) when the switch is on and the slot has a public table, and each Tab::Pub is evaluated by split.eval_ext(v), else by eval_mle_ext(v, rho). Eq and private tables are unchanged. The comment cites a zkp-core test that the two give the same values. So the model's Split functions match the default path in structure; the equality of the values is the earlier Split-evaluation files' work, and the switch is process-wide, not per statement.
F2 (item 4; file 689-743, 756-772). The transfer theorem's hypotheses are the original's, line for line (diff: only the name differs). hsegIn, hsegBlk, hsegOut, hcover and hzk all still mention shdU1_runV (the full form) and classifyProtocolP over it. Nothing is weakened logically, since the proof first rewrites the split protocol to the original by classifyProtocolUExecPSplit_eq (premise: the block segments agree, discharged by d12aBlockProfSplit_segAgree) and then applies the original theorem. But no premise is stated on the twin, so a reader gets the split result only through that equation. The conclusion's verifier is the twin: classifyProtocolUExecPSplit (644) -> classifyProtocolUP with classifyRunVSplit (649) -> verify = okB (classifyVerifyE V ...) at 95 of RunShapeProtocol. The honest prover reads the verifier only through its L and start (runProve_congr, 608), so it is the same on both sides.
F3 (item 4; 756-769). The transfer theorem does not use shdU1_runVSplit or shdU1_runVSplit_ok_iff; it spells out classifyRunVSplit with d12aBlockProfSplit (shdU1_Pk0 ...). The two are equal by unfolding, but no theorem in the file states that, so the "installed profile's twin run verifier" and the transferred theorem are linked only by reading.
F4 (item 2; 328-330). SegAgree is equality of the results of two segment parts with the refusal text erased, on all arguments. It is not trivial, but the file proves no statement that the verdicts are ever "accept", so ok_iff is compatible with both sides refusing; completeness stays a premise of the transfer (hsegIn/hsegBlk/hsegOut/hcover).
F5 (item 2). Hypotheses of the congruence lemmas: segStep_mapError_congr and runSegs_mapError_congr need the parts to agree (SegAgree / Forall2); inSeg_/outSeg_ need a verifier that agrees at all arguments; blockSeg_ needs a core that agrees at all arguments; parts_segAgree and classifyVerifyE_mapError_congr need equal L, preA, preB, start. At the installed profile all are met: L, preA, preB, start by rfl (475-476), the stages by incStageVSplit_mapError / outcStageVSplit_mapError (no hypothesis), the blocks by d12aBlockProfSplit_segAgree (no hypothesis). Only classifyRunVSplit_mapError/_ok_iff and classifyProtocolUExecPSplit_eq keep hblk as a premise; they are used with it discharged. SegAgree does not compare the segment's trailer text (error text only).
F6 (items 1-2, no finding). No twin lacks a check, branch or argument its original has. Theorems with no hypothesis: all of d12aBlockProfSplit_*, stageSlotsSplit_*, IncV.slotsSplit_*, IncV.verifySplit_*, OutcV.verifySplit_*, incStageVSplit_*, outcStageVSplit_*, shdU1_blockProfSplit_*, shdU1_runVSplit_*, d12aBlockProfSplit_segAgree.

## Item 3, quoted (trimmed)
theorem shdU1_runVSplit_ok_iff (key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow) (H) (s) (segs) :
  classifyVerifyE (shdU1_runVSplit tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk check0 paths digest bndCheck) H s segs = .ok ()
  <-> classifyVerifyE (shdU1_runV <the same 17 arguments>) H s segs = .ok ()
Only variables, no premise. The two sides take the same arguments in the same order (checked in the text at 585-588).

## Item 5
Compile: exit 0, no warning, no error. Axioms: 40 theorems printed. d12aBlockProfSplit_eq, incStageVSplit_eq, outcStageVSplit_eq: propext, Quot.sound. mapError_bind_both, okB_eq_of_mapError_unit, inSeg_/blockSeg_/outSeg_mapError_congr: propext only. segAgree_forall2_map, segAgree_forall2_append, parts_segAgree: none. segStep_/runSegs_/classifyVerifyE_mapError_congr: propext, Quot.sound. All others, the transfer theorem included: propext, Classical.choice, Quot.sound. Counts in the text: sorry 0, axiom 0, native_decide 0, unsafe 0, opaque 0, implemented_by 0, set_option 1 (autoImplicit false, line 25). Names: 52 declarations (12 defs, 40 theorems) with namespaces tracked; none is declared under the same full name in any file of formal/ZK60Formal; none of the new bare names appears elsewhere in the tree either.

## Item 6: what would still have to hold
- That the code's split form (ops/zkp-mvp/gpu-metal, 2262-2268) computes what the model's Split functions compute: rests on the earlier Split-evaluation files and a zkp-core test; I read the Rust, not those proofs. Also that the binary that is shipped is built from this tree with the switch not set to 0.
- The file under read twins only the table evaluation. It does not itself carry the sparse opening check or the embedding fold (covered by the separate merged files ExecOpeningSparse.lean and ExecEmbFoldLimb.lean); its stage twins keep checkOpening, pcsVerify, maskVerify, epVerify, bCheck, bVerify, bndOpen as the originals.
- Both defaults at once: the model's twin covers only table evaluation; HL_A26_KEPT and the other defaults the code reads are not modelled here.
- The attention run_slot (private_attention) exists separately in the code; whether any stage in the installed profile uses it is not read here.
- The transferred theorem needs the original's premises (completeness, cover, zero knowledge) to be met; this file adds none.

## Not covered
Proofs of the earlier twins (slotStepSplit, blockSlotsSplit, tabValsSplit); the Rust other than run_slot and a search for the switch; shdP_incV, shdU1_outcV and the model definitions as such; a second compile (one was enough: the file prints its own axioms); other branches' declarations.
