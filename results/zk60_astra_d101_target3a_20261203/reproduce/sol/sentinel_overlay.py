#!/usr/bin/env python3
"""Generate the Target 3a sentinel Rust file for a separately staged build."""

import argparse
from hashlib import sha256
import json
from pathlib import Path


def overlay(source: str) -> str:
    def swap(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError(f"expected one copy of {old.splitlines()[0]!r}")
        source = source.replace(old, new)

    swap(
        "    const TG_SIZE: u64 = 256;",
        """    // D101 Target 3a sentinel build only. Deliberately give the spare
    // region nonzero prior contents before the unmodified download path.
    const DOWNLOAD_SENTINEL_WORD: u64 = 0xb9e8_51c2_79ab_946d;
    const DOWNLOAD_SENTINEL_DIGEST: Digest = [0xa5; 32];

    fn poison_reserved<T: Copy>(dst: &mut Vec<T>, len: usize, sentinel: T) {
        assert!(dst.is_empty() && dst.capacity() >= len);
        dst.resize(len, sentinel);
        std::hint::black_box(dst.as_slice());
        dst.clear();
    }

    const TG_SIZE: u64 = 256;""",
    )
    swap(
        """            if append_output {
                append_reserved(&mut lvl, src_slice, PAR_COPY_MIN_DIGESTS, PAR_COPY_CHUNK_DIGESTS);
            } else {""",
        """            if append_output {
                poison_reserved(&mut lvl, count, DOWNLOAD_SENTINEL_DIGEST);
                append_reserved(&mut lvl, src_slice, PAR_COPY_MIN_DIGESTS, PAR_COPY_CHUNK_DIGESTS);
                assert_eq!(lvl.len(), count);
                assert!(lvl.par_iter().all(|digest| *digest != DOWNLOAD_SENTINEL_DIGEST),
                    "D101 3a unwritten Merkle digest at level length {count}");
            } else {""",
    )
    swap(
        """            if !append_output {
                encoded.resize(total_words, Fp::ZERO);
            }""",
        """            let field_sentinel = Fp::new(DOWNLOAD_SENTINEL_WORD);
            if !append_output {
                encoded.resize(total_words, Fp::ZERO);
            } else {
                poison_reserved(&mut encoded, total_words, field_sentinel);
            }""",
    )
    swap(
        """            let tree = download_merkle_tree(&merkle_buf, input.code_log, append_output)?;""",
        """            let tree = download_merkle_tree(&merkle_buf, input.code_log, append_output)?;
            if append_output {
                assert_eq!(encoded.len(), total_words);
                assert!(encoded.par_iter().all(|word| *word != field_sentinel),
                    "D101 3a unwritten encoded field word");
                assert_eq!(tree.levels.iter().map(Vec::len).sum::<usize>(), 2 * domain - 1);
                eprintln!(concat!("D101_T3A_SENTINEL PASS log={} width={} pads={} base_rows={} ",
                    "extra_rows={} extra_prefix={} physical_rows={} encoded_words={} ",
                    "merkle_digests={} legacy_short_rows={}"),
                    input.code_log, input.width, input.pads_per_row, input.base_rows, input.extra_rows,
                    input.extra_prefix, rows, total_words, 2 * domain - 1, rows % chunk_rows);
            }""",
    )
    return source


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--expect-sha256", required=True)
    args = parser.parse_args()
    raw = args.source.read_bytes()
    source_sha = sha256(raw).hexdigest()
    if source_sha != args.expect_sha256:
        parser.error(f"source digest mismatch: {source_sha}")
    patched = overlay(raw.decode()).encode()
    # The caller installs the output in a disposable sentinel-only arm.
    with args.output.open("xb") as file:
        file.write(patched)
    print(json.dumps({"source_sha256": source_sha, "sentinel_sha256": sha256(patched).hexdigest()}))


if __name__ == "__main__":
    main()
