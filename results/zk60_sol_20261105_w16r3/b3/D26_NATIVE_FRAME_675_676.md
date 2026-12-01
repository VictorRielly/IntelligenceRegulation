# D26 sealed frame decoder and live trailer

The sealed D26 wire model now decodes typed frame bodies from the verifier's
own geometry. It checks the counted byte length, the block-only profile cap,
and the exact 88-byte header. The typed readers recover the optional B root,
the A/H/M roots, canonical slot and opening words, and scheduled columns and
paths. A successful decode accounts for every byte, including the 32-byte
trailer. Sealed IN opens A and H, a block adds its two-claim boundary opening,
and OUT adds that boundary, the output endpoint and the sealed input opening.
[Lean proof](D26NativeFrame675.lean) · [Formal certificate](D26_NATIVE_FRAME_675.json)

The start and end tags each encode two reduced extension-field draws from a
clone. Lean proves that the executable tag operation, within the stated
counter bound, returns the original live transcript unchanged. The trailer
must match a fresh clone of the verifier's checked post-body state, including
the deferred sealed opening at OUT. The next frame reads the live state,
not the clone's post-state or untrusted wire bytes. At an accepted seam,
the prior trailer is exactly the next header's start tag.

The run projection checks the frame count up front and passes the live
transcript, pending claim state, and staged bytes between frames. Matching
body checks are required only at the payloads and states reached along the
actual run. A refusal exposes no staged frames. The earlier opening-derived
release trace now has a judge that checks the decoded body against the
carried wire chunks and checks the live trailer. This judge publishes no
sample list if the wire or trailer disagrees.

The retained replay independently counts the envelope and checks the clone
inputs and outputs around every typed body. It checks all 34 frames and 33
seams, with 136 discarded clone squeezes distinguished from the live counter.
Every seam repeats the same two keyed squeeze inputs and replies without
advancing the live state. Eight framing controls refuse altered magic,
binding, count, index, start, trailer, truncation or an extra byte.
[Replay certificate](D26_NATIVE_FRAME_676.json)

The proof takes the admitted statement geometry and reached body-transport
premises as inputs. The replay reads pinned transcripts and bytes and does
not rerun the native prover, matrix operations or PCS arithmetic. This does
not prove equivalence to compiled Rust or deployment. The next join is to
construct the two reached body runners from native root setup and slot
definitions, then tie the agreed wire and actual sampled requests to
authenticated mint/query histories and the deployed release path.
[Prior frame carry and release](D26_FRAME_CARRY_673_674.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_frame675.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_frame676.py
```
