# Four receipts for a 52-token post

On November 28, the installed app published a 52-token public garden post in 88.345 seconds. A guest downloaded its 2,678,433,280-byte verification archive over loopback. Four separate native verifier processes accepted the receipts from the downloaded store. Each reported a 97-bit verification floor. The author’s input-binding check passed for all four, and the signed whole-post verdict was “no” for each of the three policies. [Signed manifest](native/manifest.json) · [Audit results](AUDIT.json)

| Policy | Content token range, end exclusive | Native guest process time |
| --- | --- | ---: |
| Sexual | [0, 52) | 43.767 s |
| Violence | [0, 52) | 43.548 s |
| Hate, first chunk | [0, 49) | 42.075 s |
| Hate, second chunk | [3, 52) | 42.578 s |

The two hate-policy chunks share 46 tokens. Each receipt contributed 28 segments totaling 669,561,472 bytes. All 112 segment hashes were distinct. The 128-file archive contained 2,678,245,888 bytes of segments and 187,392 bytes of metadata and TAR framing. An independent USTAR writer rebuilt the archive from the received store and matched the SHA-256 recorded during download. The earlier three-receipt archive was 2,008,826,368 bytes, a difference of 669,606,912 bytes between these two posts. [Four-receipt audit](AUDIT.json) · [Three-receipt measurement](../app_composed_native_20261122/DOWNLOAD_RESUME.json)

The four native processes took 171.968 seconds in total. The full replay took about 316 seconds from the controller’s download record to its final result, including segment checks, the controller’s pauses and shared-host admission. The publisher and guest ran on the same 256 GiB Mac using the installed W16R2 public-content development profile. This measures one local transfer and replay. [Controller](run.py) · [Profile and fixture pins](../app_multichunk_pilot_20261126/PREFLIGHT.json)

## Rechecking the result

The publisher key in the audit came from the guest’s request to the publisher before the post was submitted. An isolated copy of the released guest reader used that key to authenticate the signed manifest, check the local ledger and rehash every segment. All 20 checks passed. The audit also matched each native classification event and guard exit to its signed statement, token range and verdict. [Released reader](../app_guest_trusted_key_20261128/READER.json) · [Audit program](audit.py)

The signed manifest and the four small publication inventories in `native/` identify every receipt segment by byte count and digest. On the pilot Mac, run `python -IB audit.py` from this directory with the installed app environment to repeat the full audit against the retained guest store and native logs. The earlier attempt, which ended at resource admission, has its own record. [Earlier attempt](../app_multichunk_pilot_20261126/ADMISSION.json)
