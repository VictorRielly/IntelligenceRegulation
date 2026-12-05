# J8 continuation (profile J, `w16b6j-dev-v1`): honest producer and wire readback

Branch `sol/lean-j8`. Main line merged first (root-import conflict: both sides kept).

## State on arrival

- `JHonest/EndpointWireReadback.lean` (gated, PASS WITH NOTES). Open notes N1-N5 from the cross-model review.
- The public names of the installed verifier's private components already exist on the main line:
  `JRunSoundClosure/RunPub.lean` (closure lane) defines `runStepsPub`, `stageStepsPub`, `wireBlockTowerPub`,
  `wireJointTowerPub`, `verifyReceipt_pub` and the `rfl` field lemmas `runStepsPub_state`, `_pos`, `_decodeIn`,
  `_bindRoot`, `_absorbStage`, `_decodeFrame`, `_decodeOut` (plus `_evalClaims`, `_load`, `_passed`, `_stageOk`,
  `_layoutOk`, `_boundary`, `_flags`). Item 1 of this lane is therefore already met; J8 does not add a second copy
  (a duplicate would give two names for one term). J8 files import `RunPub` where they need the installed record.

## FINDING 10 (`verifyReceiptH` / `entryAt`) and J8

J8's statements are completeness / readback statements at a FIXED oracle `H`. The closure lane's
`WireVerifyH.verifyReceiptH_entryAt` shows that at a fixed `H`, `verifyReceipt H V` with
`V.entry = entryAt … H` IS `verifyReceiptH H V (entryAt …)`. So every J8 theorem concluding on `verifyReceipt H V`
(or on the run record's fields, which ignore the entry: `iR_withEntry` etc.) transfers with no restatement. The only
J8 object reading the entry is the release path `WireVerify.shieldReceipt` (starts the honest trace at
`R.entry.transcript`); instantiated with `R.entry := entryAt … P.H` it starts at the deployed `st.transcript()`.
No twin file is needed now; `EmittedRunAccept` will be stated at a fixed oracle and its corollary at
`verifyReceiptH` written once `WireVerifyH` is on the main line.

## Plan (in order)

1. (met by `RunPub`, see above)
2. New file `JHonest/EndpointWireReadbackI.lean` (no gated file changed):
   - N4: installed adapters `runStepsPub_decodeIn_of_ok`, `runStepsPub_decodeOut_of_ok`.
   - N2 + N4: `emitJOut_readbackI`, the OUT-C readback at the installed joint geometry with `hJointDec` dropped
     (derived from the attached tower check via `decodeJoint_of_jointVerifyX`), concluding on `decodeJointOut`
     (`.ok`, with the decoded attachment) and, at the record, on `(runStepsPub H V).decodeOut`.
   - N3: block-tower mask widths at the installed /2 geometry (`blockFirstGeometry`): H's paired first fold
     (`uWords` of the union row cube), H's own cube, W2, W3, W4 (vacuous); corollaries `commitH_total`,
     `commit_after_switch_block_w2/_w3/_w4`, and the joint source `commitJointSource_total`.
   - N1: FINDING (below), not code.
3. `EmittedRunAccept`, then the refusal cover.

## Log

(filled in per gated piece)
