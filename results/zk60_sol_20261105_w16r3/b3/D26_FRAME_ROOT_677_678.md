# D26 frame root setup and predecessor ownership

The rooted frame runner now starts the slot verifier from the decoded roots
and the live native setup transcript. It binds the statement's stage index
and digest, then the new B root when present, A and M. It draws the stage's
setup words and only then binds H. IN draws beta, gamma and alpha followed by
the embedding fold coordinates, a block draws the first three, and OUT draws
gamma and alpha. Lean proves the byte and state correspondence with the
executable transcript model under the stated word and counter bounds.
[Lean proof](D26FrameRoot677.lean) · [Formal certificate](D26_FRAME_ROOT_677.json)

Both slot runners consume the same typed proofs decoded from that frame's
wire bytes. The prior B root travels with its outgoing claims and mint
index. A block or OUT can close only the immediate predecessor, using those
claims before the current incoming claims. It cannot substitute the B root
that the current block is minting. The A, H and M checks use the frame roots,
and OUT checks the output and sealed input openings against their separate
statement roots. The sealed opening keeps the prior tokens claim first and
the selector claim second.

Only a successful typed body whose reconstructed bytes and live trailer
match the frame can advance the carry. The whole-run theorem chains this
result from IN through OUT on a common wire, under reached slot and opening
transport. On refusal it exposes no staged receipt. The opening-derived
release trace has the same frame-commit projection, so rejected bytes or
trailer discard that frame's sample list.

The replay rebuilds the 405 live setup absorb addresses and 113 setup draws
on all 34 retained frames. It binds 135 frame roots to all 137 authenticated
opening owners, including 33 predecessor B openings plus the two external
endpoints. Controls reject using the current B in place of the predecessor,
omitting that owner, changing the public stage digest, or swapping endpoint
owners. It uses pinned source and previous checked proofs on these bytes,
without fresh PCS or matrix reexecution.
[Replay certificate](D26_FRAME_ROOT_678.json)

This joins the reached paired verifier interface to the native root and
receipt boundaries. It still takes the admitted layout, private slot
transport, and opening evidence as inputs. It does not yet generate paired
bodies for arbitrary admitted native receipts or prove the deployed release
path. The next join should thread the checked sample tape across the whole
rooted run and bind it to authenticated mint and query histories before
closing the native-to-deployed refinement.
[Prior decoder and trailer](D26_NATIVE_FRAME_675_676.md) ·
[Ideal release](D26PublicRelease629.lean)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_frame_root677.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_frame_root678.py
```
