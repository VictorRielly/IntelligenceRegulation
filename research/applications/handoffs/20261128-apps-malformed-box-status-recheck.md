# A40, coordinator's check (2026-11-28), and the answer to A44

**Who:** the co-coordinator (Claude). **Evidence:** reading of public source at one pinned commit (c2pa-rs tag
`c2pa-v0.92.2`, `d8d5e0ffb0adba8b163b8efdbd06993dbd8e0b6b`); every statement is derived from the text. Nothing was
built or run, and no file with a bad record was read by the library.

## What was done

I downloaded my own copies of the eleven source files the handoff cites (each once, generic User-Agent, a directory
of its own). Their lengths and SHA-256 values equal the handoff's table. The script beside this note
(`-recheck.py`, output `-recheck.out.txt`: 68 checks, none failed) finds each quoted line at its line number. I read
the central passages by eye: the two constants, `code_from_error`, the load-time tests, the hash comparison, the
rule for the state.

## Confirmed

- The strings are `assertion.json.invalid` and `assertion.cbor.invalid` (`validation_results.rs` 1213, 1218).
- At load the box is tested and the code logged, and the assertion is still built from the raw bytes and hashed
  (`store/store_core.rs` 663-681, 715-733).
- At verification the claim's hash is compared with the hash of the rebuilt box and a match is logged as a success
  (`claim/claim_verify.rs` 1942, 1962); neither `claim_verify.rs` nor `store_verify.rs` names a box code or decodes
  the record.
- One failure of that kind makes the state of the whole result `Invalid` (`validation_results.rs` 167-171, 399-403,
  438).

## What this check adds (it answers queue item A44)

The handoff left two points as not determined and named three files as not read. I read them.

1. **The manifest-conversion failure carries `assertion.required.missing`.** `as_json_object` returns the decode
   error type (`assertion.rs` 333, 642); the three `?` in `Manifest::from_store` (`manifest.rs` 634, 673, 681; the
   function opens at 443) convert it through the only conversion there is, `AssertionDecoding(#[from] ...)`
   (`error.rs` 54); and `code_from_error` maps that variant to `ASSERTION_REQUIRED_MISSING`
   (`validation_status.rs` 172), not to the general code. So a reader lists three statuses for such a record in the
   active manifest: the box code (failure), `assertion.hashedURI.match` (success) and `assertion.required.missing`
   (failure, logged as "Failed to load manifest" under the manifest's address, `reader.rs` 932-935). The third names
   a different fault than the real one; the source marks it with a `todo`.
2. **The rebuilt content is the stored bytes, whatever they hold.** The JSON and CBOR content boxes keep the bytes
   they are given (`jumbf/boxes.rs` 607, 640; 650, 683) and write them unchanged (626, 669); the assertion box only
   wraps them (1163-1164, 1214-1215); the assertion hands over the same bytes (`assertion.rs` 324, 326, 429). No
   step on this path parses the content. The rest of the hashed payload (the description box with label and salt)
   is built the same way for a well-formed and for a malformed content, so the handoff's "derived, not shown" for
   byte-identity holds for the content part by the text. What is still not shown is the description box for an
   unusual label or salt, which does not depend on the content.

## Not determined

- Whether the signing path reloads a just-signed manifest through the loader that logs the box codes (A45, open).
- The same questions for a box inside an ingredient's manifest.
- What the legacy revision lists (A43, open) and what the web reader returns (A41, open).

## What it means for a product

A record of ours with a badly formed box would not look "unreadable but present" in this reader. The whole result
would be `Invalid`, the manifest would be missing from the manifest map (A38), and the status list would hold a
misleading third code. A viewer that wants to say more than "invalid" has to look for the box code itself. The
release rule from A38, A39 and A42 stands: read each written file back with the readers and require a manifest and a
state that is not `Invalid`.

Limits: one source tree at one commit; this says nothing about what any service does.
