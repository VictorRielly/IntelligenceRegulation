#!/bin/sh
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
test_dir=$(mktemp -d "${TMPDIR:-/tmp}/zk60-b6b-wide.XXXXXXXX")
trap 'rm -rf "$test_dir"' EXIT
rustc --edition=2021 --test -D warnings --crate-name zk60_b6b_wide_claim \
    "$here/wide_claim.rs" -o "$test_dir/wide_claim_tests"
"$test_dir/wide_claim_tests" --test-threads=1
