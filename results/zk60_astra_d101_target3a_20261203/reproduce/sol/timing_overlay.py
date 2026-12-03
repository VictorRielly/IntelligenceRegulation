#!/usr/bin/env python3
"""Instrument the 3a reference/candidate host-output scopes in scratch Rust."""

import argparse
from hashlib import sha256
import json
from pathlib import Path


TRACE = """    #[derive(Default)]
    struct HostOutputTrace {
        enabled: bool,
        encoded_prefill_ns: u128,
        encoded_copy_ns: u128,
        merkle_prefill_ns: u128,
        merkle_copy_ns: u128,
        encoded_zero_words: usize,
        merkle_zero_digests: usize,
        session_wait_ns: u128,
        session_hold_ns: u128,
    }

    impl HostOutputTrace {
        fn stamp(&self) -> Option<Instant> {
            self.enabled.then(Instant::now)
        }

        fn elapsed(t: Option<Instant>) -> u128 {
            t.map_or(0, |t| t.elapsed().as_nanos())
        }

        fn report(&self, input: &OracleCommitInput<'_>, rows: usize, domain: usize) {
            if self.enabled {
                eprintln!(concat!(
                    "D101_T3A_HOST rows={} domain={} base_rows={} extra_rows={} extra_prefix={} width={} pads={}",
                    " t3a_src_encoded_prefill_ns={} t3a_src_encoded_copy_ns={}",
                    " t3a_src_merkle_prefill_ns={} t3a_src_merkle_copy_ns={}",
                    " t3a_src_encoded_zero_words={} t3a_src_merkle_zero_digests={}",
                    " t3a_src_session_wait_ns={} t3a_src_session_hold_ns={}"
                ), rows, domain, input.base_rows, input.extra_rows, input.extra_prefix, input.width,
                    input.pads_per_row, self.encoded_prefill_ns, self.encoded_copy_ns,
                    self.merkle_prefill_ns, self.merkle_copy_ns, self.encoded_zero_words,
                    self.merkle_zero_digests, self.session_wait_ns, self.session_hold_ns);
            }
        }
    }

"""


def overlay(source: str, candidate: bool) -> str:
    def swap(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError(f"expected one copy of {old.splitlines()[0]!r}")
        source = source.replace(old, new)

    old_sig = (
        '''    fn download_merkle_tree(
        merkle_buf: &Buffer, code_log: u32, append_output: bool,
    ) -> Result<MerkleTree, WideCommitError> {'''
        if candidate
        else '    fn download_merkle_tree(merkle_buf: &Buffer, code_log: u32) -> Result<MerkleTree, WideCommitError> {'
    )
    extra = ', append_output: bool' if candidate else ''
    swap(old_sig, TRACE + f'''    fn download_merkle_tree(
        merkle_buf: &Buffer, code_log: u32{extra}, trace: &mut HostOutputTrace,
    ) -> Result<MerkleTree, WideCommitError> {{''')
    merkle_resize = ('                ' if candidate else '            ') + 'lvl.resize(count, [0u8; 32]);'
    indent = '                ' if candidate else '            '
    swap(merkle_resize, '\n'.join(indent + s for s in (
        'let stamp = trace.stamp();',
        'lvl.resize(count, [0u8; 32]);',
        'trace.merkle_prefill_ns += HostOutputTrace::elapsed(stamp);',
        'trace.merkle_zero_digests += count;',
    )))
    if candidate:
        swap('                append_reserved(&mut lvl, src_slice, PAR_COPY_MIN_DIGESTS, PAR_COPY_CHUNK_DIGESTS);',
            '''                let stamp = trace.stamp();
                append_reserved(&mut lvl, src_slice, PAR_COPY_MIN_DIGESTS, PAR_COPY_CHUNK_DIGESTS);
                trace.merkle_copy_ns += HostOutputTrace::elapsed(stamp);''')
        swap('                if count < PAR_COPY_MIN_DIGESTS {\n                    lvl.copy_from_slice(src_slice);',
            '''                let stamp = trace.stamp();
                if count < PAR_COPY_MIN_DIGESTS {
                    lvl.copy_from_slice(src_slice);''')
        swap('''                        .for_each(|(d, s)| d.copy_from_slice(s));
                }
            }
            levels.push(lvl);''',
            '''                        .for_each(|(d, s)| d.copy_from_slice(s));
                }
                trace.merkle_copy_ns += HostOutputTrace::elapsed(stamp);
            }
            levels.push(lvl);''')
    else:
        swap('            if count < PAR_COPY_MIN_DIGESTS {\n                lvl.copy_from_slice(src_slice);',
            '''            let stamp = trace.stamp();
            if count < PAR_COPY_MIN_DIGESTS {
                lvl.copy_from_slice(src_slice);''')
        swap('            levels.push(lvl);',
             '            trace.merkle_copy_ns += HostOutputTrace::elapsed(stamp);\n            levels.push(lvl);')

    swap('            let mut encoded = Vec::new();', '''            let mut trace = HostOutputTrace {
                enabled: input.code_log == 21 && input.width == (1 << 20) && input.pads_per_row == 275
                    && matches!((input.base_rows, input.extra_rows, input.extra_prefix), (36, 0, 0) | (40, 2, 15))
                    && self.fault.is_none(),
                ..HostOutputTrace::default()
            };
            let mut encoded = Vec::new();''')
    indent = '                ' if candidate else '            '
    swap(indent + 'encoded.resize(total_words, Fp::ZERO);', '\n'.join(indent + s for s in (
        'let stamp = trace.stamp();',
        'encoded.resize(total_words, Fp::ZERO);',
        'trace.encoded_prefill_ns += HostOutputTrace::elapsed(stamp);',
        'trace.encoded_zero_words += total_words;',
    )))
    swap('            let session = acquire_wide_ntt_session(need_bytes, ntt)',
         '            let stamp = trace.stamp();\n            let session = acquire_wide_ntt_session(need_bytes, ntt)')
    swap('            let flag_buf = alloc_shared_buf(&session.device, 4)', '''            trace.session_wait_ns = HostOutputTrace::elapsed(stamp);
            let hold_stamp = trace.stamp();
            let flag_buf = alloc_shared_buf(&session.device, 4)''')
    if candidate:
        swap('                    append_reserved(&mut encoded, src, PAR_COPY_MIN_WORDS, PAR_DOWNLOAD_CHUNK_WORDS);', '''                    let stamp = trace.stamp();
                    append_reserved(&mut encoded, src, PAR_COPY_MIN_WORDS, PAR_DOWNLOAD_CHUNK_WORDS);
                    trace.encoded_copy_ns += HostOutputTrace::elapsed(stamp);''')
        swap('                        encoded.resize(dst_end, Fp::ZERO);', '''                        let stamp = trace.stamp();
                        encoded.resize(dst_end, Fp::ZERO);
                        trace.encoded_prefill_ns += HostOutputTrace::elapsed(stamp);
                        trace.encoded_zero_words += dst_end - dst_start;''')
        swap('                    download_fp_slice(enc_buf, &mut encoded[dst_start..dst_end]);', '''                    let stamp = trace.stamp();
                    download_fp_slice(enc_buf, &mut encoded[dst_start..dst_end]);
                    trace.encoded_copy_ns += HostOutputTrace::elapsed(stamp);''')
    else:
        swap('                download_fp_slice(enc_buf, dst_slice);', '''                let stamp = trace.stamp();
                download_fp_slice(enc_buf, dst_slice);
                trace.encoded_copy_ns += HostOutputTrace::elapsed(stamp);''')
    extra = ', append_output' if candidate else ''
    swap(f'            let tree = download_merkle_tree(&merkle_buf, input.code_log{extra})?;',
         f'            let tree = download_merkle_tree(&merkle_buf, input.code_log{extra}, &mut trace)?;')
    swap('            drop(session);', '''            drop(session);
            trace.session_hold_ns = HostOutputTrace::elapsed(hold_stamp);
            trace.report(input, rows, domain);''')
    return source


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('variant', choices=('parent', 'candidate'))
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--expect-sha256', required=True)
    args = parser.parse_args()
    raw = args.source.read_bytes()
    source_sha = sha256(raw).hexdigest()
    if source_sha != args.expect_sha256:
        parser.error(f'source digest mismatch: {source_sha}')
    patched = overlay(raw.decode(), args.variant == 'candidate').encode()
    with args.output.open('xb') as file:
        file.write(patched)
    print(json.dumps(dict(variant=args.variant, source_sha256=source_sha,
                          observer_sha256=sha256(patched).hexdigest())))


if __name__ == '__main__':
    main()
