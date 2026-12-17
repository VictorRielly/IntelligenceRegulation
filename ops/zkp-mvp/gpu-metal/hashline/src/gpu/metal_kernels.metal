// [ZK60-METAL M0/M1, 2026-10-31] hashline's commitment encode-and-hash on the
// Apple GPU (Metal Shading Language, compiled at run time from this source).
//
// DIFFERENTIAL DISCIPLINE (the same as the CUDA kernels): every kernel computes
// the canonical Goldilocks representative of the same mathematical quantity the
// CPU computes (zkp-core field.rs / ntt.rs / pcs.rs / pcs/encode_buffer.rs), and
// BLAKE3 is a function, so the leaves are byte-identical to the CPU's. The CPU
// stays the oracle; tests/zk60_metal_commit.rs compares every output.

#include <metal_stdlib>
using namespace metal;

// ---------------------------------------------------------------- Goldilocks
// p = 2^64 - 2^32 + 1; EPS = 2^64 mod p = 2^32 - 1. Canonical values (< p)
// everywhere, exactly as zkp-core's Fp.
constant ulong GL_P = 0xFFFFFFFF00000001UL;
constant ulong GL_EPS = 0xFFFFFFFFUL;

inline ulong gl_canon(ulong v) { return v >= GL_P ? v - GL_P : v; }

// Fp::add: overflowing add, + EPS on carry, then Fp::new
inline ulong gl_add(ulong a, ulong b) {
    ulong r = a + b;
    if (r < a) { r += GL_EPS; }
    return gl_canon(r);
}

// Fp::sub: overflowing sub, - EPS on borrow (no final reduction needed)
inline ulong gl_sub(ulong a, ulong b) {
    ulong r = a - b;
    if (a < b) { r -= GL_EPS; }
    return r;
}

// the full 128-bit product as (lo, hi) from 32-bit limbs (exact)
inline void mul_64x64(ulong a, ulong b, thread ulong &lo, thread ulong &hi) {
    ulong a0 = a & 0xFFFFFFFFUL, a1 = a >> 32;
    ulong b0 = b & 0xFFFFFFFFUL, b1 = b >> 32;
    ulong p00 = a0 * b0;
    ulong p01 = a0 * b1;
    ulong p10 = a1 * b0;
    ulong p11 = a1 * b1;
    ulong mid = (p00 >> 32) + (p01 & 0xFFFFFFFFUL) + (p10 & 0xFFFFFFFFUL);
    lo = (p00 & 0xFFFFFFFFUL) | (mid << 32);
    hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
}

// field.rs reduce128, line for line
inline ulong gl_reduce128(ulong x_lo, ulong x_hi) {
    ulong x_hi_hi = x_hi >> 32;
    ulong x_hi_lo = x_hi & GL_EPS;
    ulong t0 = x_lo - x_hi_hi;
    if (x_lo < x_hi_hi) { t0 -= GL_EPS; }
    ulong t1 = x_hi_lo * GL_EPS;
    ulong res = t0 + t1;
    if (res < t0) { res += GL_EPS; }
    return gl_canon(res);
}

inline ulong gl_mul(ulong a, ulong b) {
    ulong lo, hi;
    mul_64x64(a, b, lo, hi);
    return gl_reduce128(lo, hi);
}

inline ulong rev_bits(ulong i, uint log_n) {
    // reverse the low log_n bits of i (log_n <= 32 here)
    uint lo = uint(i & 0xFFFFFFFFUL);
    uint r = reverse_bits(lo);
    return log_n == 0 ? 0 : ulong(r >> (32 - log_n));
}

// ------------------------------------------------------------- field probe
struct ProbeArgs { ulong count; };

// out[3i..3i+3] = (a+b, a-b, a*b) for the M0 unit equality against field.rs
kernel void k_gl_probe(device const ulong *a [[buffer(0)]],
                       device const ulong *b [[buffer(1)]],
                       device ulong *out [[buffer(2)]],
                       constant ProbeArgs &args [[buffer(3)]],
                       uint gid [[thread_position_in_grid]]) {
    if (ulong(gid) >= args.count) { return; }
    ulong x = a[gid], y = b[gid];
    out[3 * gid + 0] = gl_add(x, y);
    out[3 * gid + 1] = gl_sub(x, y);
    out[3 * gid + 2] = gl_mul(x, y);
}

// -------------------------------------------------------------------- NTT
// The CPU's transform (ntt.rs): bit-reversal permutation, then radix-2
// Cooley-Tukey stages len = 2, 4, ..., n with w = tw[k * (max_n / len)].
// Rows are independent; row r occupies [r * n, (r + 1) * n).

struct CopyRevArgs { ulong rows; uint log_n; uint pad0; };

// dst[r*n + rev(i)] = src[r*n + i]   (out of place)
kernel void k_bitrev_copy(device const ulong *src [[buffer(0)]],
                          device ulong *dst [[buffer(1)]],
                          constant CopyRevArgs &args [[buffer(2)]],
                          uint2 gid [[thread_position_in_grid]]) {
    ulong n = 1UL << args.log_n;
    ulong i = ulong(gid.x);
    ulong r = ulong(gid.y);
    if (i >= n || r >= args.rows) { return; }
    dst[r * n + rev_bits(i, args.log_n)] = src[r * n + i];
}

struct StageArgs { ulong rows; uint log_n; uint log_len; ulong stride; };

// one butterfly per thread: gid.x in [0, n/2), gid.y = row
kernel void k_ntt_stage(device ulong *a [[buffer(0)]],
                        device const ulong *tw [[buffer(1)]],
                        constant StageArgs &args [[buffer(2)]],
                        uint2 gid [[thread_position_in_grid]]) {
    ulong half_n = 1UL << (args.log_n - 1);
    ulong b = ulong(gid.x);
    ulong r = ulong(gid.y);
    if (b >= half_n || r >= args.rows) { return; }
    ulong half_len = 1UL << (args.log_len - 1);
    ulong grp = b >> (args.log_len - 1);
    ulong k = b & (half_len - 1);
    ulong base = r * (half_n << 1) + (grp << args.log_len) + k;
    ulong w = tw[k * args.stride];
    ulong u = a[base];
    ulong v = gl_mul(a[base + half_len], w);
    a[base] = gl_add(u, v);
    a[base + half_len] = gl_sub(u, v);
}

struct ScaleArgs { ulong rows; uint log_n; uint pad0; ulong s; };

// a[r*n + i] *= s  (the inverse transform's 1/n), gid.x = i, gid.y = row
kernel void k_scale(device ulong *a [[buffer(0)]],
                    constant ScaleArgs &args [[buffer(1)]],
                    uint2 gid [[thread_position_in_grid]]) {
    ulong n = 1UL << args.log_n;
    ulong i = ulong(gid.x);
    ulong r = ulong(gid.y);
    if (i >= n || r >= args.rows) { return; }
    a[r * n + i] = gl_mul(a[r * n + i], args.s);
}

// ------------------------------------------------------- row initializers
// Both write the forward transform's input straight into bit-reversed
// position, so the forward NTT needs no separate permutation pass.

struct InitArgs { ulong rows; uint log_n; uint log_nn; ulong q; };

// plain (ntt.rs rs_encode): out[i] = coeffs[i] for i < n, 0 above
kernel void k_init_plain_bitrev(device const ulong *coeffs [[buffer(0)]],
                                device ulong *enc [[buffer(1)]],
                                constant InitArgs &args [[buffer(2)]],
                                uint2 gid [[thread_position_in_grid]]) {
    ulong n = 1UL << args.log_n;
    ulong nn = 1UL << args.log_nn;
    ulong i = ulong(gid.x);
    ulong r = ulong(gid.y);
    if (i >= nn || r >= args.rows) { return; }
    ulong x = i < n ? coeffs[r * n + i] : 0UL;
    enc[r * nn + rev_bits(i, args.log_nn)] = x;
}

// hiding (pcs/encode_buffer.rs initialize_row, including its q > n branch):
//   i <  n:      (coeffs[i] - (i < q ? pad[i] : 0)) * pows[i]
//   n <= i < n+q: (n + j < q ? pad[j] - pad[n + j] : pad[j]) * pows[i],  j = i - n
//   above:        0
kernel void k_init_zk_bitrev(device const ulong *coeffs [[buffer(0)]],
                             device const ulong *pads [[buffer(1)]],
                             device const ulong *pows [[buffer(2)]],
                             device ulong *enc [[buffer(3)]],
                             constant InitArgs &args [[buffer(4)]],
                             uint2 gid [[thread_position_in_grid]]) {
    ulong n = 1UL << args.log_n;
    ulong nn = 1UL << args.log_nn;
    ulong q = args.q;
    ulong i = ulong(gid.x);
    ulong r = ulong(gid.y);
    if (i >= nn || r >= args.rows) { return; }
    device const ulong *pad = pads + r * q;
    ulong x;
    if (i < n) {
        ulong c = coeffs[r * n + i];
        x = gl_mul(i < q ? gl_sub(c, pad[i]) : c, pows[i]);
    } else if (i < n + q) {
        ulong j = i - n;
        ulong v = (n + j < q) ? gl_sub(pad[j], pad[n + j]) : pad[j];
        x = gl_mul(v, pows[i]);
    } else {
        x = 0UL;
    }
    enc[r * nn + rev_bits(i, args.log_nn)] = x;
}

// ------------------------------------------------- fused NTT (M2, two passes)
// The same transform as k_bitrev_copy + k_ntt_stage (ntt.rs), in two memory
// passes instead of log_n + 1:
//   HEAD: one threadgroup per TILE-long block of the bit-reversed working
//         array: GATHER its inputs (input(rev(g))), run stages 1..min(log_n, 11)
//         in threadgroup memory, write the block back contiguously.
//   TAIL: stages 12..log_n. Those butterflies only connect indices that differ
//         in bits 11..log_n-1, so a group is 2^G elements at stride 2^11
//         (G = log_n - 11); a threadgroup holds C = TILE / 2^G consecutive
//         groups (coalesced loads), runs the G stages, writes back.
// The input of HEAD is one of: a natural-order copy (mode 0, the inverse
// transform of the data), the plain RS-encoder row (mode 1) or the hiding row
// of encode_buffer.rs (mode 2), so the row initialization is fused too.
// The optional `scale` multiplies every output (the inverse's 1/n) in the
// kernel that writes the final values. Same twiddles, same butterflies, same
// order of stages: the values are the CPU's.

#define TILE_LOG 11u
#define TILE (1u << TILE_LOG)

// [A27] x * 2^e mod p for e < 192, by shifts and reductions only (2^64 = 2^32 - 1 and
// 2^96 = -1 mod p): the canonical word gl_mul(x, 2^e mod p) returns. Every 64th root of
// unity is a power of 2 here (2 has order 192, so 8 generates the 64th roots), so a
// stage-s <= 6 twiddle, a 2^s-th root, is 2^e for an e the host finds (head_pow2_buffers).
inline ulong a27_gl_neg(ulong a) { return a == 0UL ? 0UL : GL_P - a; }
inline ulong gl_mul_pow2(ulong x, uint e) {
    uint neg = e >= 96u ? 1u : 0u;
    uint e2 = neg != 0u ? e - 96u : e;
    uint top = e2 >= 64u ? 1u : 0u;
    uint e3 = top != 0u ? e2 - 64u : e2;
    ulong y = gl_reduce128(x << e3, e3 == 0u ? 0UL : x >> (64u - e3));
    ulong z = top != 0u ? gl_reduce128(0UL, y) : y;
    return neg != 0u ? a27_gl_neg(z) : z;
}

struct HeadArgs { ulong rows; uint log_n; uint log_src; uint mode; uint max_log; ulong q; ulong scale; uint apply_scale; uint use_hw; uint pow2; uint r4; };

// [A27] one head butterfly's product: x times stage s's twiddle k (the power-of-2 form for
// s <= pow2, the compact table's word with use_hw, the full table's otherwise)
inline ulong head_twiddle_mul(uint s, uint k, ulong x, constant HeadArgs &args, device const ulong *hw, device const uint *hx, device const ulong *tw) {
    if (s <= args.pow2) {
        return gl_mul_pow2(x, hx[k << (6u - s)]);
    }
    ulong w = args.use_hw != 0u ? hw[ulong(k) << (TILE_LOG - s)] : tw[ulong(k) * (1UL << (args.max_log - s))];
    return gl_mul(x, w);
}

inline ulong head_input(uint mode, device const ulong *src, device const ulong *pads, device const ulong *pows,
                        ulong r, ulong i, uint log_n, uint log_src, ulong q) {
    if (mode == 0u) {
        return src[(r << log_n) + i];
    }
    ulong ns = 1UL << log_src;
    if (mode == 1u) {
        return i < ns ? src[(r << log_src) + i] : 0UL;
    }
    // mode 2: encode_buffer.rs initialize_row
    device const ulong *pad = pads + r * q;
    if (i < ns) {
        ulong c = src[(r << log_src) + i];
        return gl_mul(i < q ? gl_sub(c, pad[i]) : c, pows[i]);
    } else if (i < ns + q) {
        ulong j = i - ns;
        ulong v = (ns + j < q) ? gl_sub(pad[j], pad[ns + j]) : pad[j];
        return gl_mul(v, pows[i]);
    }
    return 0UL;
}

// [A28] a template: `k_ntt_head` is the PRUNE = false instance (A27's kernel, the same code), and
// `k_ntt_head_pruned` the PRUNE = true one (HL_A28_PRUNE, chosen by the host), so neither pays for the other
template <bool PRUNE>
kernel void k_ntt_head_t(device const ulong *src [[buffer(0)]],
                         device const ulong *pads [[buffer(1)]],
                         device const ulong *pows [[buffer(2)]],
                         device ulong *dst [[buffer(3)]],
                         device const ulong *tw [[buffer(4)]],
                         constant HeadArgs &args [[buffer(5)]],
                         device const ulong *hw [[buffer(6)]],
                         device const uint *hx [[buffer(7)]],
                         uint2 tid2 [[thread_position_in_threadgroup]],
                         uint2 nth2 [[threads_per_threadgroup]],
                         uint2 tg [[threadgroup_position_in_grid]]) {
    // all three as uint2 (MSL: thread attributes must share one vector width);
    // the threadgroups are one-dimensional
    uint tid = tid2.x;
    uint nth = nth2.x;
    threadgroup ulong sh[TILE];
    uint L = min(args.log_n, TILE_LOG);
    uint tile = 1u << L;
    ulong r = ulong(tg.y);
    ulong base = ulong(tg.x) << L;
    uint s0 = 1;
    if (PRUNE) {
        // [A28] HL_A28_PRUNE (the host picks this instance only for a plain or hiding row whose nonzero words all
        // lie below 2^(log_n - 1), with r4 on and L >= 2): the working array is zero at every position
        // whose bit 0 is set, so the first radix-4 pass (stages 1 and 2: stage 1's twiddle 1 on both
        // pairs, stage 2's at k = 0 and k + h = 1) reads only the words at 4b and 4b + 2. Its products of
        // the zero words are zero and its sums with them are the other word itself (canonical), so these
        // are the four words the pass writes: the same field elements, the zero work omitted.
        for (uint b = tid; b < (tile >> 2); b += nth) {
            ulong g = base + 4UL * ulong(b);
            ulong a = head_input(args.mode, src, pads, pows, r, rev_bits(g, args.log_n), args.log_n, args.log_src, args.q);
            ulong c = head_input(args.mode, src, pads, pows, r, rev_bits(g + 2UL, args.log_n), args.log_n, args.log_src, args.q);
            ulong t3 = head_twiddle_mul(2u, 0u, c, args, hw, hx, tw);
            ulong t4 = head_twiddle_mul(2u, 1u, c, args, hw, hx, tw);
            uint i0 = 4u * b;
            sh[i0] = gl_add(a, t3);
            sh[i0 + 2u] = gl_sub(a, t3);
            sh[i0 + 1u] = gl_add(a, t4);
            sh[i0 + 3u] = gl_sub(a, t4);
        }
        s0 = 3;
    } else {
        for (uint k = tid; k < tile; k += nth) {
            ulong g = base + ulong(k);
            sh[k] = head_input(args.mode, src, pads, pows, r, rev_bits(g, args.log_n), args.log_n, args.log_src, args.q);
        }
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    // [A27] r4: stages s and s + 1 in one pass (radix 4 in registers): each item holds the four
    // elements i0, i0 + h, i0 + 2h, i0 + 3h (h = 2^(s - 1)) and applies exactly the two radix-2
    // butterflies each stage applies to them, with the same twiddles (stage s: k for both pairs;
    // stage s + 1: k and k + h), so the same words, with half the barriers and threadgroup round trips
    if (args.r4 != 0u) {
        for (; s0 + 1 <= L; s0 += 2) {
            uint h = 1u << (s0 - 1);
            for (uint b = tid; b < (tile >> 2); b += nth) {
                uint grp = b >> (s0 - 1);
                uint k = b & (h - 1);
                uint i0 = (grp << (s0 + 1)) + k;
                ulong a = sh[i0], bb = sh[i0 + h], c = sh[i0 + 2u * h], d = sh[i0 + 3u * h];
                ulong t1 = head_twiddle_mul(s0, k, bb, args, hw, hx, tw);
                ulong a1 = gl_add(a, t1), b1 = gl_sub(a, t1);
                ulong t2 = head_twiddle_mul(s0, k, d, args, hw, hx, tw);
                ulong c1 = gl_add(c, t2), d1 = gl_sub(c, t2);
                ulong t3 = head_twiddle_mul(s0 + 1u, k, c1, args, hw, hx, tw);
                ulong t4 = head_twiddle_mul(s0 + 1u, k + h, d1, args, hw, hx, tw);
                sh[i0] = gl_add(a1, t3);
                sh[i0 + 2u * h] = gl_sub(a1, t3);
                sh[i0 + h] = gl_add(b1, t4);
                sh[i0 + 3u * h] = gl_sub(b1, t4);
            }
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
    }
    for (uint s = s0; s <= L; s++) {
        uint half_len = 1u << (s - 1);
        ulong stride = 1UL << (args.max_log - s);
        for (uint b = tid; b < (tile >> 1); b += nth) {
            uint grp = b >> (s - 1);
            uint k = b & (half_len - 1);
            uint i0 = (grp << s) + k;
            ulong u = sh[i0];
            ulong v;
            if (s <= args.pow2) {
                // [A27] stage s <= 6: hw[k << (11 - s)] = 2^hx[k << (6 - s)] (pow2 is 0 unless
                // the compact table is in use and every such twiddle is a power of 2)
                v = gl_mul_pow2(sh[i0 + half_len], hx[k << (6u - s)]);
            } else {
                // [M12] the same word from the compact table: tw[k << (max_log - s)]
                // = hw[k << (11 - s)], 8 KB of consecutive words
                ulong w = args.use_hw != 0u ? hw[ulong(k) << (TILE_LOG - s)] : tw[ulong(k) * stride];
                v = gl_mul(sh[i0 + half_len], w);
            }
            sh[i0] = gl_add(u, v);
            sh[i0 + half_len] = gl_sub(u, v);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    device ulong *row = dst + (r << args.log_n) + base;
    for (uint k = tid; k < tile; k += nth) {
        ulong x = sh[k];
        row[k] = args.apply_scale != 0u ? gl_mul(x, args.scale) : x;
    }
}
template [[host_name("k_ntt_head")]] kernel void k_ntt_head_t<false>(device const ulong *src [[buffer(0)]], device const ulong *pads [[buffer(1)]],
    device const ulong *pows [[buffer(2)]], device ulong *dst [[buffer(3)]], device const ulong *tw [[buffer(4)]], constant HeadArgs &args [[buffer(5)]],
    device const ulong *hw [[buffer(6)]], device const uint *hx [[buffer(7)]], uint2 tid2 [[thread_position_in_threadgroup]],
    uint2 nth2 [[threads_per_threadgroup]], uint2 tg [[threadgroup_position_in_grid]]);
template [[host_name("k_ntt_head_pruned")]] kernel void k_ntt_head_t<true>(device const ulong *src [[buffer(0)]], device const ulong *pads [[buffer(1)]],
    device const ulong *pows [[buffer(2)]], device ulong *dst [[buffer(3)]], device const ulong *tw [[buffer(4)]], constant HeadArgs &args [[buffer(5)]],
    device const ulong *hw [[buffer(6)]], device const uint *hx [[buffer(7)]], uint2 tid2 [[thread_position_in_threadgroup]],
    uint2 nth2 [[threads_per_threadgroup]], uint2 tg [[threadgroup_position_in_grid]]);

struct TailArgs { ulong rows; uint log_n; uint max_log; ulong scale; uint apply_scale; uint r4; };

kernel void k_ntt_tail(device ulong *a [[buffer(0)]],
                       device const ulong *tw [[buffer(1)]],
                       constant TailArgs &args [[buffer(2)]],
                       uint2 tid2 [[thread_position_in_threadgroup]],
                       uint2 nth2 [[threads_per_threadgroup]],
                       uint2 tg [[threadgroup_position_in_grid]]) {
    // all three as uint2 (MSL: thread attributes must share one vector width);
    // the threadgroups are one-dimensional
    uint tid = tid2.x;
    uint nth = nth2.x;
    threadgroup ulong sh[TILE];
    uint G = args.log_n - TILE_LOG;          // 1..11
    uint C = TILE >> G;                      // consecutive groups per threadgroup
    ulong low0 = ulong(tg.x) * ulong(C);
    device ulong *row = a + (ulong(tg.y) << args.log_n);
    for (uint t = tid; t < TILE; t += nth) {
        uint c = t % C;
        uint h = t / C;
        sh[h * C + c] = row[low0 + ulong(c) + (ulong(h) << TILE_LOG)];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    // [A27] r4: stages s and s + 1 in one pass, as in the head: the four rows h0, h0 + H, h0 + 2H,
    // h0 + 3H (H = 2^(s - 12)) of column c, stage s's twiddle at kh for both pairs, stage s + 1's at kh
    // and kh + H: exactly the radix-2 butterflies, the same words
    uint s0 = TILE_LOG + 1;
    if (args.r4 != 0u) {
        for (; s0 + 1 <= args.log_n; s0 += 2) {
            uint hs = s0 - TILE_LOG - 1;
            uint H = 1u << hs;
            ulong st0 = 1UL << (args.max_log - s0);
            ulong st1 = 1UL << (args.max_log - s0 - 1);
            for (uint b = tid; b < (TILE >> 2); b += nth) {
                uint c = b % C;
                uint hb = b / C;
                uint grp = hb >> hs;
                uint kh = hb & (H - 1);
                uint h0 = (grp << (hs + 2)) + kh;
                ulong kk = low0 + ulong(c) + (ulong(kh) << TILE_LOG);
                ulong w0 = tw[kk * st0];
                ulong w1 = tw[kk * st1];
                ulong w2 = tw[(kk + (ulong(H) << TILE_LOG)) * st1];
                ulong x0 = sh[h0 * C + c], x1 = sh[(h0 + H) * C + c], x2 = sh[(h0 + 2u * H) * C + c], x3 = sh[(h0 + 3u * H) * C + c];
                ulong t = gl_mul(x1, w0);
                ulong y0 = gl_add(x0, t), y1 = gl_sub(x0, t);
                t = gl_mul(x3, w0);
                ulong y2 = gl_add(x2, t), y3 = gl_sub(x2, t);
                t = gl_mul(y2, w1);
                sh[h0 * C + c] = gl_add(y0, t);
                sh[(h0 + 2u * H) * C + c] = gl_sub(y0, t);
                t = gl_mul(y3, w2);
                sh[(h0 + H) * C + c] = gl_add(y1, t);
                sh[(h0 + 3u * H) * C + c] = gl_sub(y1, t);
            }
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
    }
    for (uint s = s0; s <= args.log_n; s++) {
        uint hs = s - TILE_LOG - 1;
        uint half_h = 1u << hs;
        ulong stride = 1UL << (args.max_log - s);
        for (uint b = tid; b < (TILE >> 1); b += nth) {
            uint c = b % C;
            uint hb = b / C;
            uint grp = hb >> hs;
            uint kh = hb & (half_h - 1);
            uint h0 = (grp << (hs + 1)) + kh;
            uint h1 = h0 + half_h;
            ulong k = low0 + ulong(c) + (ulong(kh) << TILE_LOG);
            ulong w = tw[k * stride];
            ulong u = sh[h0 * C + c];
            ulong v = gl_mul(sh[h1 * C + c], w);
            sh[h0 * C + c] = gl_add(u, v);
            sh[h1 * C + c] = gl_sub(u, v);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    for (uint t = tid; t < TILE; t += nth) {
        uint c = t % C;
        uint h = t / C;
        ulong x = sh[h * C + c];
        row[low0 + ulong(c) + (ulong(h) << TILE_LOG)] = args.apply_scale != 0u ? gl_mul(x, args.scale) : x;
    }
}

// --------------------------------- [OPT-NEXT-1] fused DIF-INTT -> DIT-FWD RS
// Zero-gather coset RS encoder for log_n in {12, 13, 14}, inv_rate in {2, 4},
// q <= n (HL_METAL_FUSED_RS=1, default off).
//   Pass 1 (k_inv_dif_top_{1,2,3}): top S_top = log_n - 11 Gentleman-Sande DIF
//     inverse stages in registers, 100% coalesced reads of d and writes of t.
//   Pass 2 (k_inv_fwd_fused_r{1,2}): 1 TG (512 threads, sh[2048] = 16 KB) per
//     (row, DIF tile b): coalesced load of tile b + bottom 11 DIF stages + *inv_n
//     yields sh[m] = c[rev_{log_n}(b*2048 + m)]; exact bit-reversal alignment
//     rev_{log_n + r}(2^r * p + u) = rev_r(u) * n + rev_{log_n}(p) feeds the 2^r
//     contiguous forward DIT tiles 2^r * b + h (h = 0..2^r-1) in registers with
//     ZERO global gathers, applying MODE_PLAIN / MODE_ZK (pad + coset pows) +
//     forward DIT stages 1..11, and writing contiguous 2048-word tiles to e.
//   Pass 3 & 4 (unchanged): k_ntt_tail (stages 12..log_nn) + encode_hash.

struct DifTopArgs { ulong rows; uint log_n; uint max_log; };

inline void dif_bf(thread ulong &a, thread ulong &b, ulong w) {
    ulong u = a, y = b;
    a = gl_add(u, y);
    b = gl_mul(gl_sub(u, y), w);
}

// Pass 1 for log_n = 12 (S_top = 1, T = 2: DIF stage 12)
kernel void k_inv_dif_top_1(device const ulong *src [[buffer(0)]],
                            device ulong *dst [[buffer(1)]],
                            device const ulong *tw_i [[buffer(2)]],
                            constant DifTopArgs &args [[buffer(3)]],
                            uint2 gid [[thread_position_in_grid]]) {
    uint low = gid.x;
    ulong r = ulong(gid.y);
    if (low >= TILE || r >= args.rows) { return; }
    ulong off = r << 12u;
    device const ulong *in_row = src + off;
    device ulong *out_row = dst + off;
    ulong lo = ulong(low);
    ulong v0 = in_row[lo];
    ulong v1 = in_row[2048UL + lo];
    dif_bf(v0, v1, tw_i[lo << (args.max_log - 12u)]);
    out_row[lo] = v0;
    out_row[2048UL + lo] = v1;
}

// Pass 1 for log_n = 13 (S_top = 2, T = 4: DIF stages 13, 12)
kernel void k_inv_dif_top_2(device const ulong *src [[buffer(0)]],
                            device ulong *dst [[buffer(1)]],
                            device const ulong *tw_i [[buffer(2)]],
                            constant DifTopArgs &args [[buffer(3)]],
                            uint2 gid [[thread_position_in_grid]]) {
    uint low = gid.x;
    ulong r = ulong(gid.y);
    if (low >= TILE || r >= args.rows) { return; }
    ulong off = r << 13u;
    device const ulong *in_row = src + off;
    device ulong *out_row = dst + off;
    ulong lo = ulong(low);
    ulong v0 = in_row[lo];
    ulong v1 = in_row[2048UL + lo];
    ulong v2 = in_row[4096UL + lo];
    ulong v3 = in_row[6144UL + lo];
    uint sh13 = args.max_log - 13u;
    dif_bf(v0, v2, tw_i[lo << sh13]);
    dif_bf(v1, v3, tw_i[(2048UL + lo) << sh13]);
    ulong w12 = tw_i[lo << (args.max_log - 12u)];
    dif_bf(v0, v1, w12);
    dif_bf(v2, v3, w12);
    out_row[lo] = v0;
    out_row[2048UL + lo] = v1;
    out_row[4096UL + lo] = v2;
    out_row[6144UL + lo] = v3;
}

// Pass 1 for log_n = 14 (S_top = 3, T = 8: DIF stages 14, 13, 12)
kernel void k_inv_dif_top_3(device const ulong *src [[buffer(0)]],
                            device ulong *dst [[buffer(1)]],
                            device const ulong *tw_i [[buffer(2)]],
                            constant DifTopArgs &args [[buffer(3)]],
                            uint2 gid [[thread_position_in_grid]]) {
    uint low = gid.x;
    ulong r = ulong(gid.y);
    if (low >= TILE || r >= args.rows) { return; }
    ulong off = r << 14u;
    device const ulong *in_row = src + off;
    device ulong *out_row = dst + off;
    ulong lo = ulong(low);
    ulong v0 = in_row[lo];
    ulong v1 = in_row[2048UL + lo];
    ulong v2 = in_row[4096UL + lo];
    ulong v3 = in_row[6144UL + lo];
    ulong v4 = in_row[8192UL + lo];
    ulong v5 = in_row[10240UL + lo];
    ulong v6 = in_row[12288UL + lo];
    ulong v7 = in_row[14336UL + lo];
    uint sh14 = args.max_log - 14u;
    dif_bf(v0, v4, tw_i[lo << sh14]);
    dif_bf(v1, v5, tw_i[(2048UL + lo) << sh14]);
    dif_bf(v2, v6, tw_i[(4096UL + lo) << sh14]);
    dif_bf(v3, v7, tw_i[(6144UL + lo) << sh14]);
    uint sh13 = args.max_log - 13u;
    ulong w13_0 = tw_i[lo << sh13];
    ulong w13_1 = tw_i[(2048UL + lo) << sh13];
    dif_bf(v0, v2, w13_0);
    dif_bf(v4, v6, w13_0);
    dif_bf(v1, v3, w13_1);
    dif_bf(v5, v7, w13_1);
    ulong w12 = tw_i[lo << (args.max_log - 12u)];
    dif_bf(v0, v1, w12);
    dif_bf(v2, v3, w12);
    dif_bf(v4, v5, w12);
    dif_bf(v6, v7, w12);
    out_row[lo] = v0;
    out_row[2048UL + lo] = v1;
    out_row[4096UL + lo] = v2;
    out_row[6144UL + lo] = v3;
    out_row[8192UL + lo] = v4;
    out_row[10240UL + lo] = v5;
    out_row[12288UL + lo] = v6;
    out_row[14336UL + lo] = v7;
}

struct FusedRsArgs {
    ulong rows;
    uint log_n;
    uint log_nn;
    uint mode;
    uint max_log;
    ulong q;
    ulong inv_n;
    uint use_hw;
    uint pow2;
};

inline ulong fused_tw_mul(uint s, uint k, ulong x, uint max_log, uint use_hw, uint pow2,
                          device const ulong *hw, device const uint *hx, device const ulong *tw) {
    if (s <= pow2) {
        return gl_mul_pow2(x, hx[k << (6u - s)]);
    }
    ulong w = use_hw != 0u ? hw[ulong(k) << (TILE_LOG - s)] : tw[ulong(k) << (max_log - s)];
    return gl_mul(x, w);
}

template <bool RATE4>
kernel void k_inv_fwd_fused_t(device const ulong *t [[buffer(0)]],
                              device const ulong *pads [[buffer(1)]],
                              device const ulong *pows [[buffer(2)]],
                              device ulong *e [[buffer(3)]],
                              device const ulong *tw_i [[buffer(4)]],
                              device const ulong *tw_f [[buffer(5)]],
                              device const ulong *hw_i [[buffer(6)]],
                              device const ulong *hw_f [[buffer(7)]],
                              device const uint *hx_i [[buffer(8)]],
                              device const uint *hx_f [[buffer(9)]],
                              constant FusedRsArgs &args [[buffer(10)]],
                              uint2 tid2 [[thread_position_in_threadgroup]],
                              uint2 tg [[threadgroup_position_in_grid]]) {
    // Host dispatches exact 512-thread threadgroups, grid = (1 << (log_n - 11), rows, 1).
    uint tid = tid2.x;
    ulong r = ulong(tg.y);
    ulong b_tile = ulong(tg.x);
    ulong n = 1UL << args.log_n;
    uint rate_log = RATE4 ? 2u : 1u;
    uint n_sub = RATE4 ? 4u : 2u;
    threadgroup ulong sh[TILE];

    // 1. Coalesced load of DIF tile b_tile fused with DIF Stage 11 (half_len = 1024; pow2 <= 6 < 11).
    device const ulong *tile_in = t + (r << args.log_n) + (b_tile << TILE_LOG);
    uint sh11 = args.max_log - TILE_LOG;
    for (uint k = tid; k < 1024u; k += 512u) {
        ulong u = tile_in[k];
        ulong v = tile_in[k + 1024u];
        ulong w11_i = args.use_hw != 0u ? hw_i[k] : tw_i[ulong(k) << sh11];
        sh[k] = gl_add(u, v);
        sh[k + 1024u] = gl_mul(gl_sub(u, v), w11_i);
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    // 2. DIF inverse stages (10,9), (8,7), (6,5), (4,3) in radix-4 pairs (1 quad per thread).
    for (uint s = 9u; s >= 3u; s -= 2u) {
        uint hh = 1u << (s - 1u);
        uint grp = tid >> (s - 1u);
        uint k = tid & (hh - 1u);
        uint i0 = (grp << (s + 1u)) + k;
        ulong x0 = sh[i0], x1 = sh[i0 + hh], x2 = sh[i0 + 2u * hh], x3 = sh[i0 + 3u * hh];
        ulong y0 = gl_add(x0, x2);
        ulong y2 = fused_tw_mul(s + 1u, k, gl_sub(x0, x2), args.max_log, args.use_hw, args.pow2, hw_i, hx_i, tw_i);
        ulong y1 = gl_add(x1, x3);
        ulong y3 = fused_tw_mul(s + 1u, k + hh, gl_sub(x1, x3), args.max_log, args.use_hw, args.pow2, hw_i, hx_i, tw_i);
        ulong d01 = gl_sub(y0, y1);
        ulong d23 = gl_sub(y2, y3);
        ulong z1, z3;
        if (s <= args.pow2) {
            uint e_s = hx_i[k << (6u - s)];
            z1 = gl_mul_pow2(d01, e_s);
            z3 = gl_mul_pow2(d23, e_s);
        } else {
            ulong w_s = args.use_hw != 0u ? hw_i[ulong(k) << (TILE_LOG - s)] : tw_i[ulong(k) << (args.max_log - s)];
            z1 = gl_mul(d01, w_s);
            z3 = gl_mul(d23, w_s);
        }
        sh[i0] = gl_add(y0, y1);
        sh[i0 + hh] = z1;
        sh[i0 + 2u * hh] = gl_add(y2, y3);
        sh[i0 + 3u * hh] = z3;
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }

    // 3. DIF inverse stages (2, 1) + 1/n scaling -> sh[m] = c[rev_{log_n}(b_tile*2048 + m)].
    {
        uint i0 = 4u * tid;
        ulong x0 = sh[i0], x1 = sh[i0 + 1u], x2 = sh[i0 + 2u], x3 = sh[i0 + 3u];
        ulong y0 = gl_add(x0, x2);
        ulong y2 = gl_sub(x0, x2);
        ulong y1 = gl_add(x1, x3);
        ulong y3 = fused_tw_mul(2u, 1u, gl_sub(x1, x3), args.max_log, args.use_hw, args.pow2, hw_i, hx_i, tw_i);
        sh[i0] = gl_mul(gl_add(y0, y1), args.inv_n);
        sh[i0 + 1u] = gl_mul(gl_sub(y0, y1), args.inv_n);
        sh[i0 + 2u] = gl_mul(gl_add(y2, y3), args.inv_n);
        sh[i0 + 3u] = gl_mul(gl_sub(y2, y3), args.inv_n);
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    // 4. Stash the 2048 coefficients in registers across all 512 threads so every thread
    //    is active on every forward sub-tile h = 0..n_sub-1.
    ulong reg0, reg1, reg2, reg3;
    if (!RATE4) {
        reg0 = sh[2u * tid];
        reg1 = sh[2u * tid + 1u];
        reg2 = sh[1024u + 2u * tid];
        reg3 = sh[1024u + 2u * tid + 1u];
    } else {
        reg0 = sh[tid];
        reg1 = sh[512u + tid];
        reg2 = sh[1024u + tid];
        reg3 = sh[1536u + tid];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    // 5. Expand each sub-tile h into forward DIT tile (b_tile * n_sub + h), run forward
    //    DIT stages 1..11, and write contiguously to e.
    device const ulong *pad = pads + r * args.q;
    ulong p_base = b_tile << TILE_LOG;
    bool use_pow2_s2 = (2u <= args.pow2);
    uint e_s2_f = use_pow2_s2 ? hx_f[16u] : 0u;
    ulong w_s2_f = use_pow2_s2 ? 0UL : (args.use_hw != 0u ? hw_f[512u] : tw_f[1UL << (args.max_log - 2u)]);

    for (uint h = 0u; h < n_sub; h++) {
        uint i0 = 4u * tid;
        if (!RATE4) {
            ulong ca = (h == 0u) ? reg0 : reg2;
            ulong cb = (h == 0u) ? reg1 : reg3;
            ulong a1, b1, c1, d1;
            if (args.mode == 1u) {
                a1 = ca; b1 = ca;
                c1 = cb; d1 = cb;
            } else {
                ulong p0 = p_base + (ulong(h) << 10u) + ulong(2u * tid);
                ulong idx0 = rev_bits(p0, args.log_n);
                ulong idx1 = idx0 + (n >> 1u); // rev_bits(p0 + 1, log_n), since p0 is even
                if (idx0 < args.q) {
                    ulong pa = pad[idx0];
                    ulong x0 = gl_mul(gl_sub(ca, pa), pows[idx0]);
                    ulong x1 = gl_mul(pa, pows[n + idx0]);
                    a1 = gl_add(x0, x1);
                    b1 = gl_sub(x0, x1);
                } else {
                    ulong x0 = gl_mul(ca, pows[idx0]);
                    a1 = x0;
                    b1 = x0;
                }
                if (idx1 < args.q) {
                    ulong pb = pad[idx1];
                    ulong x2 = gl_mul(gl_sub(cb, pb), pows[idx1]);
                    ulong x3 = gl_mul(pb, pows[n + idx1]);
                    c1 = gl_add(x2, x3);
                    d1 = gl_sub(x2, x3);
                } else {
                    ulong x2 = gl_mul(cb, pows[idx1]);
                    c1 = x2;
                    d1 = x2;
                }
            }
            ulong t4 = use_pow2_s2 ? gl_mul_pow2(d1, e_s2_f) : gl_mul(d1, w_s2_f);
            sh[i0] = gl_add(a1, c1);
            sh[i0 + 2u] = gl_sub(a1, c1);
            sh[i0 + 1u] = gl_add(b1, t4);
            sh[i0 + 3u] = gl_sub(b1, t4);
        } else {
            ulong ca = (h == 0u) ? reg0 : ((h == 1u) ? reg1 : ((h == 2u) ? reg2 : reg3));
            if (args.mode == 1u) {
                sh[i0] = ca;
                sh[i0 + 1u] = ca;
                sh[i0 + 2u] = ca;
                sh[i0 + 3u] = ca;
            } else {
                ulong p0 = p_base + (ulong(h) << 9u) + ulong(tid);
                ulong idx0 = rev_bits(p0, args.log_n);
                if (idx0 < args.q) {
                    ulong pa = pad[idx0];
                    ulong a = gl_mul(gl_sub(ca, pa), pows[idx0]);
                    ulong cc = gl_mul(pa, pows[n + idx0]);
                    ulong t4 = use_pow2_s2 ? gl_mul_pow2(cc, e_s2_f) : gl_mul(cc, w_s2_f);
                    sh[i0] = gl_add(a, cc);
                    sh[i0 + 2u] = gl_sub(a, cc);
                    sh[i0 + 1u] = gl_add(a, t4);
                    sh[i0 + 3u] = gl_sub(a, t4);
                } else {
                    ulong a = gl_mul(ca, pows[idx0]);
                    sh[i0] = a;
                    sh[i0 + 1u] = a;
                    sh[i0 + 2u] = a;
                    sh[i0 + 3u] = a;
                }
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        // Forward DIT stages (3,4), (5,6), (7,8), (9,10) in radix-4 pairs.
        for (uint s0 = 3u; s0 <= 9u; s0 += 2u) {
            uint hh = 1u << (s0 - 1u);
            uint grp = tid >> (s0 - 1u);
            uint k = tid & (hh - 1u);
            uint j0 = (grp << (s0 + 1u)) + k;
            ulong a = sh[j0], bb = sh[j0 + hh], cc = sh[j0 + 2u * hh], dd = sh[j0 + 3u * hh];
            ulong t1, t2;
            if (s0 <= args.pow2) {
                uint e0 = hx_f[k << (6u - s0)];
                t1 = gl_mul_pow2(bb, e0);
                t2 = gl_mul_pow2(dd, e0);
            } else {
                ulong w0 = args.use_hw != 0u ? hw_f[ulong(k) << (TILE_LOG - s0)] : tw_f[ulong(k) << (args.max_log - s0)];
                t1 = gl_mul(bb, w0);
                t2 = gl_mul(dd, w0);
            }
            ulong a1 = gl_add(a, t1), b1 = gl_sub(a, t1);
            ulong c1 = gl_add(cc, t2), d1 = gl_sub(cc, t2);
            ulong t3 = fused_tw_mul(s0 + 1u, k, c1, args.max_log, args.use_hw, args.pow2, hw_f, hx_f, tw_f);
            ulong t4 = fused_tw_mul(s0 + 1u, k + hh, d1, args.max_log, args.use_hw, args.pow2, hw_f, hx_f, tw_f);
            sh[j0] = gl_add(a1, t3);
            sh[j0 + 2u * hh] = gl_sub(a1, t3);
            sh[j0 + hh] = gl_add(b1, t4);
            sh[j0 + 3u * hh] = gl_sub(b1, t4);
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }

        // Forward DIT stage 11 fused with coalesced write to e (pow2 <= 6 < 11).
        ulong out_tile = (b_tile << rate_log) + ulong(h);
        device ulong *tile_out = e + (r << args.log_nn) + (out_tile << TILE_LOG);
        for (uint k = tid; k < 1024u; k += 512u) {
            ulong u = sh[k];
            ulong w11_f = args.use_hw != 0u ? hw_f[k] : tw_f[ulong(k) << sh11];
            ulong v = gl_mul(sh[k + 1024u], w11_f);
            tile_out[k] = gl_add(u, v);
            tile_out[k + 1024u] = gl_sub(u, v);
        }
        if (h + 1u < n_sub) {
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
    }
}

template [[host_name("k_inv_fwd_fused_r1")]] kernel void k_inv_fwd_fused_t<false>(
    device const ulong *t [[buffer(0)]], device const ulong *pads [[buffer(1)]], device const ulong *pows [[buffer(2)]],
    device ulong *e [[buffer(3)]], device const ulong *tw_i [[buffer(4)]], device const ulong *tw_f [[buffer(5)]],
    device const ulong *hw_i [[buffer(6)]], device const ulong *hw_f [[buffer(7)]], device const uint *hx_i [[buffer(8)]],
    device const uint *hx_f [[buffer(9)]], constant FusedRsArgs &args [[buffer(10)]],
    uint2 tid2 [[thread_position_in_threadgroup]], uint2 tg [[threadgroup_position_in_grid]]);
template [[host_name("k_inv_fwd_fused_r2")]] kernel void k_inv_fwd_fused_t<true>(
    device const ulong *t [[buffer(0)]], device const ulong *pads [[buffer(1)]], device const ulong *pows [[buffer(2)]],
    device ulong *e [[buffer(3)]], device const ulong *tw_i [[buffer(4)]], device const ulong *tw_f [[buffer(5)]],
    device const ulong *hw_i [[buffer(6)]], device const ulong *hw_f [[buffer(7)]], device const uint *hx_i [[buffer(8)]],
    device const uint *hx_f [[buffer(9)]], constant FusedRsArgs &args [[buffer(10)]],
    uint2 tid2 [[thread_position_in_threadgroup]], uint2 tg [[threadgroup_position_in_grid]]);

// --------------------------------------------------------------- row folds
// out[g][j] = sum_i rho_g[i] * src[i * nn + j * ir]  over Fp2 (rho in Fp2,
// src in Fp): zkp-core pcs.rs fold_rows_host. Fp2 values are (c0, c1) pairs of
// canonical u64; mul_base multiplies both coordinates. One thread per column j,
// up to 8 rho vectors at a time; zero entries are skipped exactly as the host
// skips them (field addition is exact, so the order is immaterial).

struct FoldArgs { ulong rows; ulong n; ulong nn; ulong ir; uint k; uint pad0; };

kernel void k_fold_rows(device const ulong *src [[buffer(0)]],
                        device const ulong *rho [[buffer(1)]],
                        device ulong *out [[buffer(2)]],
                        constant FoldArgs &args [[buffer(3)]],
                        uint gid [[thread_position_in_grid]]) {
    ulong j = ulong(gid);
    if (j >= args.n) { return; }
    uint k = args.k;
    ulong a0[8], a1[8];
    for (uint g = 0; g < 8; g++) { a0[g] = 0UL; a1[g] = 0UL; }
    for (ulong i = 0; i < args.rows; i++) {
        ulong v = src[i * args.nn + j * args.ir];
        if (v == 0UL) { continue; }
        for (uint g = 0; g < k; g++) {
            ulong o = (ulong(g) * args.rows + i) * 2UL;
            a0[g] = gl_add(a0[g], gl_mul(rho[o], v));
            a1[g] = gl_add(a1[g], gl_mul(rho[o + 1], v));
        }
    }
    for (uint g = 0; g < k; g++) {
        ulong o = (ulong(g) * args.n + j) * 2UL;
        out[o] = a0[g];
        out[o + 1] = a1[g];
    }
}

// The same fold with the rows split into blocks (gid.y = row block), so there
// are n x blocks threads instead of n; partial sums go to
// part[((b * k + g) * n + j) * 2 ...], then k_fold_reduce adds the blocks.
struct FoldPartArgs { ulong rows; ulong n; ulong nn; ulong ir; ulong rows_per_block; uint k; uint blocks; };

kernel void k_fold_partial(device const ulong *src [[buffer(0)]],
                           device const ulong *rho [[buffer(1)]],
                           device ulong *part [[buffer(2)]],
                           constant FoldPartArgs &args [[buffer(3)]],
                           uint2 gid [[thread_position_in_grid]]) {
    ulong j = ulong(gid.x);
    uint b = gid.y;
    if (j >= args.n || b >= args.blocks) { return; }
    uint k = args.k;
    ulong a0[8], a1[8];
    for (uint g = 0; g < 8; g++) { a0[g] = 0UL; a1[g] = 0UL; }
    ulong i0 = ulong(b) * args.rows_per_block;
    ulong i1 = min(args.rows, i0 + args.rows_per_block);
    for (ulong i = i0; i < i1; i++) {
        ulong v = src[i * args.nn + j * args.ir];
        if (v == 0UL) { continue; }
        for (uint g = 0; g < k; g++) {
            ulong o = (ulong(g) * args.rows + i) * 2UL;
            a0[g] = gl_add(a0[g], gl_mul(rho[o], v));
            a1[g] = gl_add(a1[g], gl_mul(rho[o + 1], v));
        }
    }
    for (uint g = 0; g < k; g++) {
        ulong o = ((ulong(b) * k + g) * args.n + j) * 2UL;
        part[o] = a0[g];
        part[o + 1] = a1[g];
    }
}

kernel void k_fold_reduce(device const ulong *part [[buffer(0)]],
                          device ulong *out [[buffer(1)]],
                          constant FoldPartArgs &args [[buffer(2)]],
                          uint2 gid [[thread_position_in_grid]]) {
    ulong j = ulong(gid.x);
    uint g = gid.y;
    if (j >= args.n || g >= args.k) { return; }
    ulong s0 = 0UL, s1 = 0UL;
    for (uint b = 0; b < args.blocks; b++) {
        ulong o = ((ulong(b) * args.k + g) * args.n + j) * 2UL;
        s0 = gl_add(s0, part[o]);
        s1 = gl_add(s1, part[o + 1]);
    }
    ulong o = (ulong(g) * args.n + j) * 2UL;
    out[o] = s0;
    out[o + 1] = s1;
}

// [Opt 1] 1-CB row-sparse opening fold over [data | pads] for up to 64 rho
// vectors at once. Threadgroup size is 32x1x1 (one SIMD-group, zero barriers):
// dynamic threadgroup memory holds SoA accumulators acc[(g << 6) + lid] (c0)
// and acc[(g << 6) + 32 + lid] (c1). Every operation uses canonical Goldilocks
// arithmetic (gl_mul / gl_add), so outputs are bit-identical to the host fold.
struct SparseFoldArgs {
    ulong n;       // offset 0
    ulong nn;      // offset 8  (self.n for hiding; self.nn for plain)
    ulong ir;      // offset 16 (1 for hiding; self.ir for plain)
    ulong q;       // offset 24 (pad columns; 0 if no pads)
    uint k;        // offset 32
    uint blocks;   // offset 36
};

kernel void k_fold_sparse_partial(
    device const ulong *data [[buffer(0)]],
    device const ulong *pads [[buffer(1)]],
    device const uint *row_idx [[buffer(2)]],
    device const uint *row_starts [[buffer(3)]],
    device const ulong2 *term_r [[buffer(4)]],
    device const uint *term_g [[buffer(5)]],
    device const uint *blk_starts [[buffer(6)]],
    device ulong2 *part [[buffer(7)]],
    constant SparseFoldArgs &args [[buffer(8)]],
    threadgroup ulong *acc [[threadgroup(0)]],
    uint2 tid2 [[thread_position_in_threadgroup]],
    uint2 tg [[threadgroup_position_in_grid]]) {
    uint lid = tid2.x;
    ulong total_cols = args.n + args.q;
    ulong j = ulong(tg.x) * 32UL + ulong(lid);
    uint b = tg.y;
    if (j >= total_cols || b >= args.blocks) { return; }

    uint k = args.k;
    for (uint g = 0; g < k; g++) {
        uint off = (g << 6) + lid;
        acc[off]       = 0UL;
        acc[off + 32u] = 0UL;
    }

    bool in_data = (j < args.n);
    device const ulong *col_base = in_data ? (data + j * args.ir) : (pads + (j - args.n));
    ulong col_stride = in_data ? args.nn : args.q;

    uint r0 = blk_starts[b];
    uint r1 = blk_starts[b + 1u];
    for (uint r = r0; r < r1; r++) {
        ulong row = ulong(row_idx[r]);
        ulong v = col_base[row * col_stride];
        if (v == 0UL) { continue; }
        uint t0 = row_starts[r];
        uint t1 = row_starts[r + 1u];
        for (uint t = t0; t < t1; t++) {
            ulong2 rw = term_r[t];
            uint off = (term_g[t] << 6) + lid;
            acc[off]       = gl_add(acc[off],       gl_mul(rw.x, v));
            acc[off + 32u] = gl_add(acc[off + 32u], gl_mul(rw.y, v));
        }
    }

    ulong base_blk = ulong(b) * ulong(k) * total_cols;
    for (uint g = 0; g < k; g++) {
        uint off = (g << 6) + lid;
        part[base_blk + ulong(g) * total_cols + j] = ulong2(acc[off], acc[off + 32u]);
    }
}

kernel void k_fold_sparse_reduce(
    device const ulong2 *part [[buffer(0)]],
    device ulong2 *out [[buffer(1)]],
    constant SparseFoldArgs &args [[buffer(2)]],
    uint2 gid [[thread_position_in_grid]]) {
    ulong total_cols = args.n + args.q;
    ulong j = ulong(gid.x);
    uint g = gid.y;
    if (j >= total_cols || g >= args.k) { return; }
    ulong s0 = 0UL, s1 = 0UL;
    ulong stride = ulong(args.k) * total_cols;
    ulong base = ulong(g) * total_cols + j;
    for (uint b = 0; b < args.blocks; b++) {
        ulong2 p = part[ulong(b) * stride + base];
        s0 = gl_add(s0, p.x);
        s1 = gl_add(s1, p.y);
    }
    out[base] = ulong2(s0, s1);
}

// [Opt 1, reg8] Sorted G_CHUNK = 8 register-only sparse opening fold (0 B
// threadgroup memory). Each chunk handles ck <= 8 rho vectors mapped to
// original output vector indices g_map[0..ck], keeping 8 Goldilocks Fp2
// accumulators in pure scalar registers via a uniform switch (zero warp
// divergence, zero TG memory, no k <= 64 cap). When blocks == 1, partial
// writes directly to out[g_map[lg] * total_cols + j] (0 partials, 0 reduce);
// when blocks > 1, partial writes to its disjoint slice in part and reduce
// sums across blocks into out[g_map[lg] * total_cols + j].
struct SparseFoldReg8Args {
    ulong n;          // offset 0
    ulong nn;         // offset 8  (self.n for hiding; self.nn for plain)
    ulong ir;         // offset 16 (1 for hiding; self.ir for plain)
    ulong q;          // offset 24 (pad columns; 0 if no pads)
    uint ck;          // offset 32 (active vectors in this chunk, 1..=8)
    uint blocks;      // offset 36 (row blocks for this chunk, >= 1)
    uint g_map[8];    // offset 40..72 (original output vector indices)
};

kernel void k_fold_sparse_reg8_partial(
    device const ulong *data [[buffer(0)]],
    device const ulong *pads [[buffer(1)]],
    device const uint *row_idx [[buffer(2)]],
    device const uint *row_starts [[buffer(3)]],
    device const ulong2 *term_r [[buffer(4)]],
    device const uchar *term_lg [[buffer(5)]],
    device const uint *blk_starts [[buffer(6)]],
    device ulong2 *dst [[buffer(7)]],
    constant SparseFoldReg8Args &args [[buffer(8)]],
    uint2 gid [[thread_position_in_grid]]) {
    ulong total_cols = args.n + args.q;
    ulong j = ulong(gid.x);
    uint b = gid.y;
    if (j >= total_cols || b >= args.blocks) { return; }

    ulong a0_0 = 0UL, a1_0 = 0UL;
    ulong a0_1 = 0UL, a1_1 = 0UL;
    ulong a0_2 = 0UL, a1_2 = 0UL;
    ulong a0_3 = 0UL, a1_3 = 0UL;
    ulong a0_4 = 0UL, a1_4 = 0UL;
    ulong a0_5 = 0UL, a1_5 = 0UL;
    ulong a0_6 = 0UL, a1_6 = 0UL;
    ulong a0_7 = 0UL, a1_7 = 0UL;

    bool in_data = (j < args.n);
    device const ulong *col_base = in_data ? (data + j * args.ir) : (pads + (j - args.n));
    ulong col_stride = in_data ? args.nn : args.q;

    uint r0 = blk_starts[b];
    uint r1 = blk_starts[b + 1u];
    for (uint r = r0; r < r1; r++) {
        ulong row = ulong(row_idx[r]);
        ulong v = col_base[row * col_stride];
        if (v == 0UL) { continue; }
        uint t0 = row_starts[r];
        uint t1 = row_starts[r + 1u];
        for (uint t = t0; t < t1; t++) {
            ulong2 rw = term_r[t];
            ulong p0 = gl_mul(rw.x, v);
            ulong p1 = gl_mul(rw.y, v);
            switch (uint(term_lg[t])) {
                case 0u: a0_0 = gl_add(a0_0, p0); a1_0 = gl_add(a1_0, p1); break;
                case 1u: a0_1 = gl_add(a0_1, p0); a1_1 = gl_add(a1_1, p1); break;
                case 2u: a0_2 = gl_add(a0_2, p0); a1_2 = gl_add(a1_2, p1); break;
                case 3u: a0_3 = gl_add(a0_3, p0); a1_3 = gl_add(a1_3, p1); break;
                case 4u: a0_4 = gl_add(a0_4, p0); a1_4 = gl_add(a1_4, p1); break;
                case 5u: a0_5 = gl_add(a0_5, p0); a1_5 = gl_add(a1_5, p1); break;
                case 6u: a0_6 = gl_add(a0_6, p0); a1_6 = gl_add(a1_6, p1); break;
                default: a0_7 = gl_add(a0_7, p0); a1_7 = gl_add(a1_7, p1); break;
            }
        }
    }

    uint ck = args.ck;
    if (args.blocks == 1u) {
        if (ck > 0u) { dst[ulong(args.g_map[0]) * total_cols + j] = ulong2(a0_0, a1_0); }
        if (ck > 1u) { dst[ulong(args.g_map[1]) * total_cols + j] = ulong2(a0_1, a1_1); }
        if (ck > 2u) { dst[ulong(args.g_map[2]) * total_cols + j] = ulong2(a0_2, a1_2); }
        if (ck > 3u) { dst[ulong(args.g_map[3]) * total_cols + j] = ulong2(a0_3, a1_3); }
        if (ck > 4u) { dst[ulong(args.g_map[4]) * total_cols + j] = ulong2(a0_4, a1_4); }
        if (ck > 5u) { dst[ulong(args.g_map[5]) * total_cols + j] = ulong2(a0_5, a1_5); }
        if (ck > 6u) { dst[ulong(args.g_map[6]) * total_cols + j] = ulong2(a0_6, a1_6); }
        if (ck > 7u) { dst[ulong(args.g_map[7]) * total_cols + j] = ulong2(a0_7, a1_7); }
    } else {
        ulong base_blk = ulong(b) * ulong(ck) * total_cols + j;
        if (ck > 0u) { dst[base_blk + 0UL * total_cols] = ulong2(a0_0, a1_0); }
        if (ck > 1u) { dst[base_blk + 1UL * total_cols] = ulong2(a0_1, a1_1); }
        if (ck > 2u) { dst[base_blk + 2UL * total_cols] = ulong2(a0_2, a1_2); }
        if (ck > 3u) { dst[base_blk + 3UL * total_cols] = ulong2(a0_3, a1_3); }
        if (ck > 4u) { dst[base_blk + 4UL * total_cols] = ulong2(a0_4, a1_4); }
        if (ck > 5u) { dst[base_blk + 5UL * total_cols] = ulong2(a0_5, a1_5); }
        if (ck > 6u) { dst[base_blk + 6UL * total_cols] = ulong2(a0_6, a1_6); }
        if (ck > 7u) { dst[base_blk + 7UL * total_cols] = ulong2(a0_7, a1_7); }
    }
}

kernel void k_fold_sparse_reg8_reduce(
    device const ulong2 *part [[buffer(0)]],
    device ulong2 *out [[buffer(1)]],
    constant SparseFoldReg8Args &args [[buffer(2)]],
    uint2 gid [[thread_position_in_grid]]) {
    ulong total_cols = args.n + args.q;
    ulong j = ulong(gid.x);
    uint lg = gid.y;
    if (j >= total_cols || lg >= args.ck || lg >= 8u) { return; }
    ulong s0 = 0UL, s1 = 0UL;
    ulong stride = ulong(args.ck) * total_cols;
    ulong base = ulong(lg) * total_cols + j;
    for (uint b = 0; b < args.blocks; b++) {
        ulong2 p = part[ulong(b) * stride + base];
        s0 = gl_add(s0, p.x);
        s1 = gl_add(s1, p.y);
    }
    out[ulong(args.g_map[lg]) * total_cols + j] = ulong2(s0, s1);
}

// ------------------------------------------------- sumcheck table fold (M3)
// tab[t][i] = lo + r * (hi - lo) for i < half, every table t (zkp-core
// sumcheck/rounds.rs ClosureRounds::fold); tables are Fp2 (c0, c1) pairs, table
// t at [t * cap, t * cap + len).
inline ulong gl_neg(ulong a) { return a == 0UL ? 0UL : GL_P - a; }

struct FoldTabArgs { ulong nhalf; ulong cap; ulong k; ulong r0; ulong r1; };

kernel void k_fold_tables(device ulong *tabs [[buffer(0)]],
                          constant FoldTabArgs &args [[buffer(1)]],
                          uint2 gid [[thread_position_in_grid]]) {
    ulong i = ulong(gid.x);
    ulong t = ulong(gid.y);
    if (i >= args.nhalf || t >= args.k) { return; }
    ulong lo_i = (t * args.cap + i) * 2UL;
    ulong hi_i = (t * args.cap + i + args.nhalf) * 2UL;
    ulong l0 = tabs[lo_i], l1 = tabs[lo_i + 1];
    ulong d0 = gl_sub(tabs[hi_i], l0), d1 = gl_sub(tabs[hi_i + 1], l1);
    // r * d over Fp2 (u^2 = 7), as Fp2::mul
    ulong ac = gl_mul(args.r0, d0), bd = gl_mul(args.r1, d1);
    ulong ad = gl_mul(args.r0, d1), bc = gl_mul(args.r1, d0);
    ulong m0 = gl_add(ac, gl_mul(bd, 7UL));
    ulong m1 = gl_add(ad, bc);
    tabs[lo_i] = gl_add(l0, m0);
    tabs[lo_i + 1] = gl_add(l1, m1);
}

// [A27] the same fold with r * d as THREE base products (Karatsuba: the cross term as
// (r0 + r1)(d0 + d1) - ac - bd, and 7 bd by doublings) instead of five, and as TWO
// when the step's imaginary part is zero (every pair of a base-field table at its
// first fold): (r0 + r1 u) d0 = r0 d0 + r1 d0 u. Every operation returns the
// canonical word, so each output is the word k_fold_tables writes.
inline ulong a27_mul7(ulong x) { ulong x2 = gl_add(x, x); ulong x4 = gl_add(x2, x2); return gl_sub(gl_add(x4, x4), x); }
inline void a27_fold_pair(device ulong *tabs, ulong lo_i, ulong hi_i, ulong r0, ulong r1) {
    ulong l0 = tabs[lo_i], l1 = tabs[lo_i + 1];
    ulong d0 = gl_sub(tabs[hi_i], l0), d1 = gl_sub(tabs[hi_i + 1], l1);
    ulong m0, m1;
    if (d1 == 0UL) {
        m0 = gl_mul(r0, d0);
        m1 = gl_mul(r1, d0);
    } else {
        ulong ac = gl_mul(r0, d0), bd = gl_mul(r1, d1);
        ulong cross = gl_mul(gl_add(r0, r1), gl_add(d0, d1));
        m0 = gl_add(ac, a27_mul7(bd));
        m1 = gl_sub(gl_sub(cross, ac), bd);
    }
    tabs[lo_i] = gl_add(l0, m0);
    tabs[lo_i + 1] = gl_add(l1, m1);
}

kernel void k_fold_tables3(device ulong *tabs [[buffer(0)]],
                           constant FoldTabArgs &args [[buffer(1)]],
                           uint2 gid [[thread_position_in_grid]]) {
    ulong i = ulong(gid.x);
    ulong t = ulong(gid.y);
    if (i >= args.nhalf || t >= args.k) { return; }
    a27_fold_pair(tabs, (t * args.cap + i) * 2UL, (t * args.cap + i + args.nhalf) * 2UL, args.r0, args.r1);
}

// --------------------------------------------------------- column gather
// out[c * rows + i] = enc[i * nn + idx[c]]  (the opened columns, contiguous)
struct GatherArgs { ulong rows; ulong nn; ulong nidx; };

kernel void k_gather_cols(device const ulong *enc [[buffer(0)]],
                          device const ulong *idx [[buffer(1)]],
                          device ulong *out [[buffer(2)]],
                          constant GatherArgs &args [[buffer(3)]],
                          uint2 gid [[thread_position_in_grid]]) {
    ulong c = ulong(gid.x);
    ulong i = ulong(gid.y);
    if (c >= args.nidx || i >= args.rows) { return; }
    out[c * args.rows + i] = enc[i * args.nn + idx[c]];
}

// ------------------------------------------------------------------ BLAKE3
// One thread hashes one column: the little-endian bytes of
// enc[0*nn + j], enc[1*nn + j], ..., enc[(rows-1)*nn + j] (pcs.rs
// hash_columns / hash_columns_keyed). The full BLAKE3 tree: 1024-byte chunks,
// 64-byte blocks, the chaining-value stack of the reference implementation,
// ROOT on the final compression, KEYED_HASH with the key as the IV.

constant uint B3_IV[8] = {0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
                          0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u};
constant uint B3_PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
constant uint CHUNK_START = 1u, CHUNK_END = 2u, PARENT = 4u, ROOT = 8u, KEYED_HASH = 16u;

inline uint rotr32(uint x, uint n) { return (x >> n) | (x << (32u - n)); }

inline void b3_g(thread uint *s, uint a, uint b, uint c, uint d, uint mx, uint my) {
    s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16u);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12u);
    s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8u);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7u);
}

// the compression function; returns the first 8 words of the output
// (state[i] ^ state[i + 8]), which is both the chaining value and the
// first 32 output bytes of a ROOT compression with output counter 0
inline void b3_compress(thread const uint *cv, thread const uint *block, ulong counter,
                        uint block_len, uint flags, thread uint *out8) {
    uint s[16];
    for (uint i = 0; i < 8; i++) { s[i] = cv[i]; }
    s[8] = B3_IV[0]; s[9] = B3_IV[1]; s[10] = B3_IV[2]; s[11] = B3_IV[3];
    s[12] = uint(counter & 0xFFFFFFFFUL); s[13] = uint(counter >> 32);
    s[14] = block_len; s[15] = flags;
    uint m[16];
    for (uint i = 0; i < 16; i++) { m[i] = block[i]; }
    for (uint round = 0; round < 7; round++) {
        b3_g(s, 0, 4, 8, 12, m[0], m[1]);
        b3_g(s, 1, 5, 9, 13, m[2], m[3]);
        b3_g(s, 2, 6, 10, 14, m[4], m[5]);
        b3_g(s, 3, 7, 11, 15, m[6], m[7]);
        b3_g(s, 0, 5, 10, 15, m[8], m[9]);
        b3_g(s, 1, 6, 11, 12, m[10], m[11]);
        b3_g(s, 2, 7, 8, 13, m[12], m[13]);
        b3_g(s, 3, 4, 9, 14, m[14], m[15]);
        if (round < 6) {
            uint t[16];
            for (uint i = 0; i < 16; i++) { t[i] = m[B3_PERM[i]]; }
            for (uint i = 0; i < 16; i++) { m[i] = t[i]; }
        }
    }
    for (uint i = 0; i < 8; i++) { out8[i] = s[i] ^ s[i + 8]; }
}

// the 16 message words of block `blk` of chunk `chunk` of column j
inline void b3_load_block(device const ulong *enc, ulong rows, ulong nn, ulong j,
                          ulong chunk, uint blk, thread uint *w) {
    // element index of the block's first byte: (chunk * 1024 + blk * 64) / 8
    ulong e0 = chunk * 128UL + ulong(blk) * 8UL;
    for (uint t = 0; t < 8; t++) {
        ulong e = e0 + ulong(t);
        ulong v = e < rows ? enc[e * nn + j] : 0UL;
        w[2 * t] = uint(v & 0xFFFFFFFFUL);
        w[2 * t + 1] = uint(v >> 32);
    }
}

struct HashArgs { ulong rows; ulong nn; uint keyed; uint pad0; uint key[8]; };

#define B3_STACK 40

kernel void k_hash_cols(device const ulong *enc [[buffer(0)]],
                        device uint *leaves [[buffer(1)]],
                        constant HashArgs &args [[buffer(2)]],
                        uint gid [[thread_position_in_grid]]) {
    ulong j = ulong(gid);
    if (j >= args.nn) { return; }
    ulong rows = args.rows;
    ulong nn = args.nn;
    uint kw[8];
    uint base_flags = args.keyed != 0 ? KEYED_HASH : 0u;
    for (uint i = 0; i < 8; i++) { kw[i] = args.keyed != 0 ? args.key[i] : B3_IV[i]; }

    ulong total = rows * 8UL;                       // bytes in the column
    ulong n_chunks = (total + 1023UL) / 1024UL;     // >= 1 (rows >= 1)
    uint stack[B3_STACK * 8];
    uint sp = 0;
    uint block[16];
    uint cv[8];

    // every chunk but the last: its chaining value, merged into the stack
    for (ulong c = 0; c + 1 < n_chunks; c++) {
        for (uint i = 0; i < 8; i++) { cv[i] = kw[i]; }
        for (uint blk = 0; blk < 16; blk++) {      // a non-final chunk is full
            b3_load_block(enc, rows, nn, j, c, blk, block);
            uint fl = base_flags | (blk == 0 ? CHUNK_START : 0u) | (blk == 15 ? CHUNK_END : 0u);
            uint nxt[8];
            b3_compress(cv, block, c, 64u, fl, nxt);
            for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
        }
        ulong total_chunks = c + 1;
        while ((total_chunks & 1UL) == 0UL) {      // add_chunk_chaining_value
            sp -= 1;
            uint pb[16];
            for (uint i = 0; i < 8; i++) { pb[i] = stack[sp * 8 + i]; pb[8 + i] = cv[i]; }
            uint nxt[8];
            b3_compress(kw, pb, 0UL, 64u, base_flags | PARENT, nxt);
            for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
            total_chunks >>= 1;
        }
        for (uint i = 0; i < 8; i++) { stack[sp * 8 + i] = cv[i]; }
        sp += 1;
    }

    // the last chunk: compress all but its final block; keep the final block
    // as the pending "output" (input cv, block, counter, len, flags)
    ulong c = n_chunks - 1;
    ulong chunk_bytes = total - c * 1024UL;         // 1..1024
    uint n_blocks = uint((chunk_bytes + 63UL) / 64UL);
    for (uint i = 0; i < 8; i++) { cv[i] = kw[i]; }
    for (uint blk = 0; blk + 1 < n_blocks; blk++) {
        b3_load_block(enc, rows, nn, j, c, blk, block);
        uint fl = base_flags | (blk == 0 ? CHUNK_START : 0u);
        uint nxt[8];
        b3_compress(cv, block, c, 64u, fl, nxt);
        for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
    }
    uint last = n_blocks - 1;
    b3_load_block(enc, rows, nn, j, c, last, block);
    uint out_cv[8];
    for (uint i = 0; i < 8; i++) { out_cv[i] = cv[i]; }
    uint out_block[16];
    for (uint i = 0; i < 16; i++) { out_block[i] = block[i]; }
    ulong out_counter = c;
    uint out_len = uint(chunk_bytes - ulong(last) * 64UL);
    uint out_flags = base_flags | (last == 0 ? CHUNK_START : 0u) | CHUNK_END;

    // fold the stack from the top: output = parent(stack[i], cv(output))
    while (sp > 0) {
        uint ocv[8];
        b3_compress(out_cv, out_block, out_counter, out_len, out_flags, ocv);
        sp -= 1;
        for (uint i = 0; i < 8; i++) { out_block[i] = stack[sp * 8 + i]; out_block[8 + i] = ocv[i]; }
        for (uint i = 0; i < 8; i++) { out_cv[i] = kw[i]; }
        out_counter = 0UL;
        out_len = 64u;
        out_flags = base_flags | PARENT;
    }

    // the root: the pending output compressed with ROOT, output counter 0
    uint root[8];
    b3_compress(out_cv, out_block, 0UL, out_len, out_flags | ROOT, root);
    for (uint i = 0; i < 8; i++) { leaves[j * 8 + i] = root[i]; }
}

// [A28] HL_A28_HASH: the same leaves in two passes. k_hash_chunk: one thread per (column, 1024-byte
// chunk), the chunk's chaining value (k_hash_cols' per-chunk compressions, flags and counters), into
// cvs[(chunk * nn + j) * 8 ..]; a one-chunk column's thread compresses its last block with ROOT and
// writes the leaf itself. k_hash_merge: one thread per column of more than one chunk, the chaining-value
// stack of k_hash_cols over the stored values (a chunk's CV is what k_hash_cols' pending output of its
// last chunk compresses to), the last parent with ROOT. BLAKE3 is a function: the same 32 bytes.
kernel void k_hash_chunk(device const ulong *enc [[buffer(0)]],
                         device uint *cvs [[buffer(1)]],
                         device uint *leaves [[buffer(2)]],
                         constant HashArgs &args [[buffer(3)]],
                         uint2 gid [[thread_position_in_grid]]) {
    ulong j = ulong(gid.x);
    ulong c = ulong(gid.y);
    ulong rows = args.rows, nn = args.nn;
    if (j >= nn) { return; }
    ulong total = rows * 8UL;
    ulong n_chunks = (total + 1023UL) / 1024UL;
    if (c >= n_chunks) { return; }
    uint kw[8];
    uint base_flags = args.keyed != 0 ? KEYED_HASH : 0u;
    for (uint i = 0; i < 8; i++) { kw[i] = args.keyed != 0 ? args.key[i] : B3_IV[i]; }
    ulong chunk_bytes = min(1024UL, total - c * 1024UL);
    uint n_blocks = uint((chunk_bytes + 63UL) / 64UL);
    uint cv[8];
    for (uint i = 0; i < 8; i++) { cv[i] = kw[i]; }
    uint block[16];
    for (uint blk = 0; blk < n_blocks; blk++) {
        b3_load_block(enc, rows, nn, j, c, blk, block);
        bool last = blk + 1 == n_blocks;
        uint len = last ? uint(chunk_bytes - ulong(blk) * 64UL) : 64u;
        uint fl = base_flags | (blk == 0 ? CHUNK_START : 0u) | (last ? CHUNK_END : 0u) | ((last && n_chunks == 1) ? ROOT : 0u);
        uint nxt[8];
        b3_compress(cv, block, c, len, fl, nxt);
        for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
    }
    if (n_chunks == 1) {
        for (uint i = 0; i < 8; i++) { leaves[j * 8 + i] = cv[i]; }
    } else {
        for (uint i = 0; i < 8; i++) { cvs[(c * nn + j) * 8 + i] = cv[i]; }
    }
}

kernel void k_hash_merge(device const uint *cvs [[buffer(0)]],
                         device uint *leaves [[buffer(1)]],
                         constant HashArgs &args [[buffer(2)]],
                         uint gid [[thread_position_in_grid]]) {
    ulong j = ulong(gid);
    ulong rows = args.rows, nn = args.nn;
    if (j >= nn) { return; }
    ulong n_chunks = (rows * 8UL + 1023UL) / 1024UL;
    if (n_chunks <= 1) { return; }
    uint kw[8];
    uint base_flags = args.keyed != 0 ? KEYED_HASH : 0u;
    for (uint i = 0; i < 8; i++) { kw[i] = args.keyed != 0 ? args.key[i] : B3_IV[i]; }
    uint stack[B3_STACK * 8];
    uint sp = 0;
    uint cv[8];
    // every chunk but the last, merged into the stack (k_hash_cols' add_chunk_chaining_value)
    for (ulong c = 0; c + 1 < n_chunks; c++) {
        for (uint i = 0; i < 8; i++) { cv[i] = cvs[(c * nn + j) * 8 + i]; }
        ulong total_chunks = c + 1;
        while ((total_chunks & 1UL) == 0UL) {
            sp -= 1;
            uint pb[16];
            for (uint i = 0; i < 8; i++) { pb[i] = stack[sp * 8 + i]; pb[8 + i] = cv[i]; }
            uint nxt[8];
            b3_compress(kw, pb, 0UL, 64u, base_flags | PARENT, nxt);
            for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
            total_chunks >>= 1;
        }
        for (uint i = 0; i < 8; i++) { stack[sp * 8 + i] = cv[i]; }
        sp += 1;
    }
    // the stack folded from the top over the last chunk's chaining value; the final parent is the root
    uint right[8];
    for (uint i = 0; i < 8; i++) { right[i] = cvs[((n_chunks - 1) * nn + j) * 8 + i]; }
    while (sp > 0) {
        sp -= 1;
        uint pb[16];
        for (uint i = 0; i < 8; i++) { pb[i] = stack[sp * 8 + i]; pb[8 + i] = right[i]; }
        uint nxt[8];
        b3_compress(kw, pb, 0UL, 64u, base_flags | PARENT | (sp == 0 ? ROOT : 0u), nxt);
        for (uint i = 0; i < 8; i++) { right[i] = nxt[i]; }
    }
    for (uint i = 0; i < 8; i++) { leaves[j * 8 + i] = right[i]; }
}

// ------------------------------------------- [D109] single-query salted column leaves
// Profile J v2: leaf[j] = BLAKE3_keyed(K_leaf, salt[j][32] || col_bytes(col j)).
// Since salt is 32 bytes (4 u64 slots = half a 64-byte BLAKE3 block), every 8-byte
// slot s = chunk * 128 + blk * 8 + t maps cleanly to salts[j] for s < 4 and
// enc[(s - 4) * nn + j] for 4 <= s < 4 + rows.
inline void b3_load_block_salted(device const ulong *enc, device const uint *salts,
                                 ulong rows, ulong nn, ulong j,
                                 ulong chunk, uint blk, thread uint *w) {
    ulong s0 = chunk * 128UL + ulong(blk) * 8UL;
    for (uint t = 0; t < 8; t++) {
        ulong s = s0 + ulong(t);
        if (s < 4UL) {
            uint idx = uint(s);
            w[2 * t]     = salts[j * 8UL + 2u * idx];
            w[2 * t + 1] = salts[j * 8UL + 2u * idx + 1u];
        } else {
            ulong e = s - 4UL;
            ulong v = e < rows ? enc[e * nn + j] : 0UL;
            w[2 * t]     = uint(v & 0xFFFFFFFFUL);
            w[2 * t + 1] = uint(v >> 32);
        }
    }
}

kernel void k_hash_cols_salted(device const ulong *enc [[buffer(0)]],
                               device const uint *salts [[buffer(1)]],
                               device uint *leaves [[buffer(2)]],
                               constant HashArgs &args [[buffer(3)]],
                               uint gid [[thread_position_in_grid]]) {
    ulong j = ulong(gid);
    if (j >= args.nn) { return; }
    ulong rows = args.rows;
    ulong nn = args.nn;
    uint kw[8];
    uint base_flags = args.keyed != 0 ? KEYED_HASH : 0u;
    for (uint i = 0; i < 8; i++) { kw[i] = args.keyed != 0 ? args.key[i] : B3_IV[i]; }

    ulong total = 32UL + rows * 8UL;                // salt (32 B) || column bytes
    ulong n_chunks = (total + 1023UL) / 1024UL;     // >= 1
    uint stack[B3_STACK * 8];
    uint sp = 0;
    uint block[16];
    uint cv[8];

    for (ulong c = 0; c + 1 < n_chunks; c++) {
        for (uint i = 0; i < 8; i++) { cv[i] = kw[i]; }
        for (uint blk = 0; blk < 16; blk++) {
            b3_load_block_salted(enc, salts, rows, nn, j, c, blk, block);
            uint fl = base_flags | (blk == 0 ? CHUNK_START : 0u) | (blk == 15 ? CHUNK_END : 0u);
            uint nxt[8];
            b3_compress(cv, block, c, 64u, fl, nxt);
            for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
        }
        ulong total_chunks = c + 1;
        while ((total_chunks & 1UL) == 0UL) {
            sp -= 1;
            uint pb[16];
            for (uint i = 0; i < 8; i++) { pb[i] = stack[sp * 8 + i]; pb[8 + i] = cv[i]; }
            uint nxt[8];
            b3_compress(kw, pb, 0UL, 64u, base_flags | PARENT, nxt);
            for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
            total_chunks >>= 1;
        }
        for (uint i = 0; i < 8; i++) { stack[sp * 8 + i] = cv[i]; }
        sp += 1;
    }

    ulong c = n_chunks - 1;
    ulong chunk_bytes = total - c * 1024UL;
    uint n_blocks = uint((chunk_bytes + 63UL) / 64UL);
    for (uint i = 0; i < 8; i++) { cv[i] = kw[i]; }
    for (uint blk = 0; blk + 1 < n_blocks; blk++) {
        b3_load_block_salted(enc, salts, rows, nn, j, c, blk, block);
        uint fl = base_flags | (blk == 0 ? CHUNK_START : 0u);
        uint nxt[8];
        b3_compress(cv, block, c, 64u, fl, nxt);
        for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
    }
    uint last = n_blocks - 1;
    b3_load_block_salted(enc, salts, rows, nn, j, c, last, block);
    uint out_cv[8];
    for (uint i = 0; i < 8; i++) { out_cv[i] = cv[i]; }
    uint out_block[16];
    for (uint i = 0; i < 16; i++) { out_block[i] = block[i]; }
    ulong out_counter = c;
    uint out_len = uint(chunk_bytes - ulong(last) * 64UL);
    uint out_flags = base_flags | (last == 0 ? CHUNK_START : 0u) | CHUNK_END;

    while (sp > 0) {
        uint ocv[8];
        b3_compress(out_cv, out_block, out_counter, out_len, out_flags, ocv);
        sp -= 1;
        for (uint i = 0; i < 8; i++) { out_block[i] = stack[sp * 8 + i]; out_block[8 + i] = ocv[i]; }
        for (uint i = 0; i < 8; i++) { out_cv[i] = kw[i]; }
        out_counter = 0UL;
        out_len = 64u;
        out_flags = base_flags | PARENT;
    }

    uint root[8];
    b3_compress(out_cv, out_block, 0UL, out_len, out_flags | ROOT, root);
    for (uint i = 0; i < 8; i++) { leaves[j * 8 + i] = root[i]; }
}

kernel void k_hash_chunk_salted(device const ulong *enc [[buffer(0)]],
                                device const uint *salts [[buffer(1)]],
                                device uint *cvs [[buffer(2)]],
                                device uint *leaves [[buffer(3)]],
                                constant HashArgs &args [[buffer(4)]],
                                uint2 gid [[thread_position_in_grid]]) {
    ulong j = ulong(gid.x);
    ulong c = ulong(gid.y);
    ulong rows = args.rows, nn = args.nn;
    if (j >= nn) { return; }
    ulong total = 32UL + rows * 8UL;
    ulong n_chunks = (total + 1023UL) / 1024UL;
    if (c >= n_chunks) { return; }
    uint kw[8];
    uint base_flags = args.keyed != 0 ? KEYED_HASH : 0u;
    for (uint i = 0; i < 8; i++) { kw[i] = args.keyed != 0 ? args.key[i] : B3_IV[i]; }
    ulong chunk_bytes = min(1024UL, total - c * 1024UL);
    uint n_blocks = uint((chunk_bytes + 63UL) / 64UL);
    uint cv[8];
    for (uint i = 0; i < 8; i++) { cv[i] = kw[i]; }
    uint block[16];
    for (uint blk = 0; blk < n_blocks; blk++) {
        b3_load_block_salted(enc, salts, rows, nn, j, c, blk, block);
        bool last = blk + 1 == n_blocks;
        uint len = last ? uint(chunk_bytes - ulong(blk) * 64UL) : 64u;
        uint fl = base_flags | (blk == 0 ? CHUNK_START : 0u) | (last ? CHUNK_END : 0u) | ((last && n_chunks == 1) ? ROOT : 0u);
        uint nxt[8];
        b3_compress(cv, block, c, len, fl, nxt);
        for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
    }
    if (n_chunks == 1) {
        for (uint i = 0; i < 8; i++) { leaves[j * 8 + i] = cv[i]; }
    } else {
        for (uint i = 0; i < 8; i++) { cvs[(c * nn + j) * 8 + i] = cv[i]; }
    }
}

kernel void k_hash_merge_salted(device const uint *cvs [[buffer(0)]],
                                device uint *leaves [[buffer(1)]],
                                constant HashArgs &args [[buffer(2)]],
                                uint gid [[thread_position_in_grid]]) {
    ulong j = ulong(gid);
    ulong rows = args.rows, nn = args.nn;
    if (j >= nn) { return; }
    ulong n_chunks = (32UL + rows * 8UL + 1023UL) / 1024UL;
    if (n_chunks <= 1) { return; }
    uint kw[8];
    uint base_flags = args.keyed != 0 ? KEYED_HASH : 0u;
    for (uint i = 0; i < 8; i++) { kw[i] = args.keyed != 0 ? args.key[i] : B3_IV[i]; }
    uint stack[B3_STACK * 8];
    uint sp = 0;
    uint cv[8];
    for (ulong c = 0; c + 1 < n_chunks; c++) {
        for (uint i = 0; i < 8; i++) { cv[i] = cvs[(c * nn + j) * 8 + i]; }
        ulong total_chunks = c + 1;
        while ((total_chunks & 1UL) == 0UL) {
            sp -= 1;
            uint pb[16];
            for (uint i = 0; i < 8; i++) { pb[i] = stack[sp * 8 + i]; pb[8 + i] = cv[i]; }
            uint nxt[8];
            b3_compress(kw, pb, 0UL, 64u, base_flags | PARENT, nxt);
            for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
            total_chunks >>= 1;
        }
        for (uint i = 0; i < 8; i++) { stack[sp * 8 + i] = cv[i]; }
        sp += 1;
    }
    uint right[8];
    for (uint i = 0; i < 8; i++) { right[i] = cvs[((n_chunks - 1) * nn + j) * 8 + i]; }
    while (sp > 0) {
        sp -= 1;
        uint pb[16];
        for (uint i = 0; i < 8; i++) { pb[i] = stack[sp * 8 + i]; pb[8 + i] = right[i]; }
        uint nxt[8];
        b3_compress(kw, pb, 0UL, 64u, base_flags | PARENT | (sp == 0 ? ROOT : 0u), nxt);
        for (uint i = 0; i < 8; i++) { right[i] = nxt[i]; }
    }
    for (uint i = 0; i < 8; i++) { leaves[j * 8 + i] = right[i]; }
}

// ------------------------------------------- M6: the Fiat-Shamir step on the device
// zkp-core `transcript.rs` on one thread, byte for byte.
// - The message is at most one BLAKE3 chunk (1024 bytes): every block is
//   compressed with chunk counter 0, CHUNK_START on the first block, and
//   CHUNK_END | ROOT on the last; the key replaces the IV under KEYED_HASH.
// - absorb: BLAKE3(state || le64(|label|) || label || le64(|data|) || data)
// - squeeze: out = BLAKE3(state || "squeeze" || le64(counter)), and the state becomes out
// - challenge: Fp2(reduce(out[0..16]), reduce(out[16..32])), `Fp::from_u128`
inline void b3_hash_short(thread const uchar *msg, uint len, uint keyed, thread const uint *key, thread uint *out8) {
    uint cv[8];
    uint base = keyed != 0u ? KEYED_HASH : 0u;
    for (uint i = 0; i < 8; i++) { cv[i] = keyed != 0u ? key[i] : B3_IV[i]; }
    uint nblocks = len == 0u ? 1u : (len + 63u) / 64u;
    for (uint b = 0; b < nblocks; b++) {
        uint block[16];
        for (uint i = 0; i < 16; i++) { block[i] = 0u; }
        uint blen = len == 0u ? 0u : min(64u, len - 64u * b);
        for (uint i = 0; i < blen; i++) { block[i / 4u] |= uint(msg[64u * b + i]) << (8u * (i % 4u)); }
        uint fl = base | (b == 0u ? CHUNK_START : 0u) | (b == nblocks - 1u ? (CHUNK_END | ROOT) : 0u);
        uint nxt[8];
        b3_compress(cv, block, 0UL, blen, fl, nxt);
        for (uint i = 0; i < 8; i++) { cv[i] = nxt[i]; }
    }
    for (uint i = 0; i < 8; i++) { out8[i] = cv[i]; }
}

inline void put_le64(thread uchar *dst, ulong v) {
    for (uint i = 0; i < 8; i++) { dst[i] = uchar((v >> (8u * i)) & 0xFFUL); }
}

// absorb(b"sc-round", Fp2 values): `n` Fp2 words (c0, c1 interleaved) into `state` (8 words)
inline void fs_absorb_round(thread uint *state, thread const ulong *vals, uint n, uint keyed, thread const uint *key) {
    uchar msg[32 + 8 + 8 + 8 + 16 * 8];
    uint at = 0;
    for (uint i = 0; i < 8; i++) { for (uint b = 0; b < 4; b++) { msg[at++] = uchar((state[i] >> (8u * b)) & 0xFFu); } }
    put_le64(msg + at, 8UL); at += 8;
    uchar label[8] = {115, 99, 45, 114, 111, 117, 110, 100}; // "sc-round"
    for (uint i = 0; i < 8; i++) { msg[at++] = label[i]; }
    put_le64(msg + at, ulong(16u * n)); at += 8;
    for (uint i = 0; i < 2u * n; i++) { put_le64(msg + at, vals[i]); at += 8; }
    b3_hash_short(msg, at, keyed, key, state);
}

// squeeze + challenge_fp2: the new state, and the challenge (c0, c1)
inline void fs_challenge(thread uint *state, ulong counter, uint keyed, thread const uint *key, thread ulong *r) {
    uchar msg[32 + 7 + 8];
    uint at = 0;
    for (uint i = 0; i < 8; i++) { for (uint b = 0; b < 4; b++) { msg[at++] = uchar((state[i] >> (8u * b)) & 0xFFu); } }
    uchar sq[7] = {115, 113, 117, 101, 101, 122, 101}; // "squeeze"
    for (uint i = 0; i < 7; i++) { msg[at++] = sq[i]; }
    put_le64(msg + at, counter); at += 8;
    b3_hash_short(msg, at, keyed, key, state);
    r[0] = gl_reduce128(ulong(state[0]) | (ulong(state[1]) << 32), ulong(state[2]) | (ulong(state[3]) << 32));
    r[1] = gl_reduce128(ulong(state[4]) | (ulong(state[5]) << 32), ulong(state[6]) | (ulong(state[7]) << 32));
}

// TEST KERNEL: one round's absorb + challenge, as `Transcript::absorb_fp2(b"sc-round", ..)` then
// `challenge_fp2()`. io: [0..8) state words in and out, [8] counter, [9] keyed, [10..18) key words,
// [18] n, then 2n value words; out: [0..8) the new state, [8], [9] the challenge
struct FsTestArgs { uint n; uint keyed; ulong counter; };
kernel void k_fs_test(device const uint *st_in [[buffer(0)]],
                      device const uint *key_in [[buffer(1)]],
                      device const ulong *vals_in [[buffer(2)]],
                      device ulong *out [[buffer(3)]],
                      constant FsTestArgs &a [[buffer(4)]],
                      uint2 gid [[thread_position_in_grid]]) {
    if (gid.x != 0u) { return; }
    uint state[8], key[8];
    for (uint i = 0; i < 8; i++) { state[i] = st_in[i]; key[i] = key_in[i]; }
    ulong vals[16];
    for (uint i = 0; i < 2u * a.n && i < 16u; i++) { vals[i] = vals_in[i]; }
    fs_absorb_round(state, vals, a.n, a.keyed, key);
    ulong r[2];
    fs_challenge(state, a.counter, a.keyed, key, r);
    for (uint i = 0; i < 8; i++) { out[i] = ulong(state[i]); }
    out[8] = r[0];
    out[9] = r[1];
}

// ------------------------------------------- M6: a sumcheck round's transcript step on the device
// One round of zkp-core `prove_rounds` under the CFS masker, after the round kernel wrote its
// partials: reduce the partials to the unmasked round s(0..=D) (s(1) from the claim when the
// round recovers it), mask it (`CfsMasker::mask_round`: s + c g_j), absorb it as `sc-round`,
// squeeze the challenge r, and update the running terms (the claim s(r), sum_{i<j} u_i(r_i),
// prod_{i<j} r_i). The fold kernel below then reads r from `out`. The host replays every round
// through the real transcript afterwards and refuses the attempt on any difference.
//  fs:  [0..8) state words, [8..16) key words, [16] counter, [17] keyed, [18] recover_one,
//       [19..21) the unmasked claim, [21..23) sum_{i<j} u_i(r_i), [23..25) prod_{i<j} r_i
//  mk:  [0..2) c, [2..4) a', [4..4+d1) interpolation weights (base words), then per round j
//       2 (2 + d1 + D) words: 2^(n-1-j), a_0 + sum_{i>j} u_i(1)/2, u_j(0..=D), a_{j,1..=D}
//  out: per round j, 2 (2 d1 + 1) words: s(0..=D), the masked message, r
struct fq2 { ulong c0; ulong c1; };
inline fq2 q2(ulong a, ulong b) { fq2 r; r.c0 = a; r.c1 = b; return r; }
inline fq2 q2_add(fq2 a, fq2 b) { return q2(gl_add(a.c0, b.c0), gl_add(a.c1, b.c1)); }
inline fq2 q2_sub(fq2 a, fq2 b) { return q2(gl_sub(a.c0, b.c0), gl_sub(a.c1, b.c1)); }
// Fp2::mul (u^2 = 7), schoolbook: the same field element as any other form
inline fq2 q2_mul(fq2 a, fq2 b) {
    ulong ac = gl_mul(a.c0, b.c0), bd = gl_mul(a.c1, b.c1);
    ulong ad = gl_mul(a.c0, b.c1), bc = gl_mul(a.c1, b.c0);
    return q2(gl_add(ac, gl_mul(bd, 7UL)), gl_add(ad, bc));
}
inline fq2 q2_mulb(fq2 a, ulong b) { return q2(gl_mul(a.c0, b), gl_mul(a.c1, b)); }
inline fq2 q2_at(device const ulong *p, ulong w) { return q2(p[w], p[w + 1]); }

// [A27] `de` (the evaluated degree, d1 - 1 when every point is evaluated): the points
// above it are not read and follow exactly from s(0..=de), s(1) recovered first, by the
// Lagrange weights in `xw` (row e - de - 1, column i: sum_i xw * s(i)).
struct FsStepArgs { uint nthreads; uint d1; uint j; uint eval_one; uint tgw; uint de; };

kernel void k_sc_fs_step(device const ulong *part [[buffer(0)]],
                         device ulong *fs [[buffer(1)]],
                         device const ulong *mk [[buffer(2)]],
                         device ulong *out [[buffer(3)]],
                         constant FsStepArgs &a [[buffer(4)]],
                         device const ulong *xw [[buffer(5)]],
                         uint t [[thread_position_in_threadgroup]]) {
    threadgroup ulong red[2 * 256];
    threadgroup ulong tot[16];
    uint d1 = a.d1;
    // the partial sums, point by point: a strided sum per thread, then a tree
    // (field addition is exact, so the grouping changes no value)
    for (uint d = 0; d < d1; d++) {
        fq2 acc = q2(0UL, 0UL);
        if ((d != 1u || a.eval_one != 0u) && d <= a.de) {
            for (uint g = t; g < a.nthreads; g += a.tgw) { acc = q2_add(acc, q2_at(part, (ulong(g) * ulong(d1) + ulong(d)) * 2UL)); }
        }
        red[2u * t] = acc.c0;
        red[2u * t + 1u] = acc.c1;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for (uint s = a.tgw / 2u; s > 0u; s >>= 1) {
            if (t < s) {
                red[2u * t] = gl_add(red[2u * t], red[2u * (t + s)]);
                red[2u * t + 1u] = gl_add(red[2u * t + 1u], red[2u * (t + s) + 1u]);
            }
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
        if (t == 0u) { tot[2u * d] = red[0]; tot[2u * d + 1u] = red[1]; }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (t != 0u) { return; }
    uint D = d1 - 1u;
    fq2 s[8];
    for (uint d = 0; d < d1; d++) { s[d] = q2(tot[2u * d], tot[2u * d + 1u]); }
    fq2 claim = q2(fs[19], fs[20]);
    if (a.eval_one == 0u) { s[1] = q2_sub(claim, s[0]); }
    for (uint e = a.de + 1u; e < d1; e++) {
        fq2 x = q2(0UL, 0UL);
        for (uint i = 0; i <= a.de; i++) { x = q2_add(x, q2_mulb(s[i], xw[ulong(e - a.de - 1u) * ulong(a.de + 1u) + ulong(i)])); }
        s[e] = x;
    }
    // the CFS mask's round message g_j(x) = 2^(n-1-j) (base + u_j(x)) + a' prod x
    ulong rec = 4UL + ulong(d1) + ulong(a.j) * 2UL * ulong(2u + d1 + D);
    fq2 c = q2_at(mk, 0UL), ap = q2_at(mk, 2UL);
    fq2 scale = q2_at(mk, rec), stat = q2_at(mk, rec + 2UL);
    fq2 pre = q2(fs[21], fs[22]), prod = q2(fs[23], fs[24]);
    fq2 base = q2_add(stat, pre);
    fq2 app = q2_mul(ap, prod);
    ulong vals[16];
    for (uint x = 0; x < d1; x++) {
        fq2 g = q2_add(q2_mul(scale, q2_add(base, q2_at(mk, rec + 4UL + 2UL * ulong(x)))), q2_mulb(app, ulong(x)));
        fq2 m = q2_add(s[x], q2_mul(c, g));
        vals[2u * x] = m.c0;
        vals[2u * x + 1u] = m.c1;
    }
    uint st[8], key[8];
    for (uint i = 0; i < 8; i++) { st[i] = uint(fs[i]); key[i] = uint(fs[8u + i]); }
    uint keyed = uint(fs[17]);
    fs_absorb_round(st, vals, d1, keyed, key);
    ulong rr[2];
    fs_challenge(st, fs[16], keyed, key, rr);
    fq2 r = q2(rr[0], rr[1]);
    // the running terms of the next round: u_j(r), the product, the claim s(r)
    fq2 uj = q2(0UL, 0UL), xp = q2(1UL, 0UL);
    for (uint e = 0; e < D; e++) {
        xp = q2_mul(xp, r);
        uj = q2_add(uj, q2_mul(q2_at(mk, rec + 4UL + 2UL * ulong(d1) + 2UL * ulong(e)), xp));
    }
    pre = q2_add(pre, uj);
    prod = q2_mul(prod, r);
    if (fs[18] != 0UL) {
        // zkp-core `mle::interpolate_eval` at r over the points 0..=D
        fq2 acc = q2(0UL, 0UL);
        for (uint i = 0; i < d1; i++) {
            fq2 num = q2(1UL, 0UL);
            for (uint m = 0; m < d1; m++) {
                if (m != i) { num = q2_mul(num, q2(gl_sub(r.c0, ulong(m)), r.c1)); }
            }
            acc = q2_add(acc, q2_mulb(q2_mul(s[i], num), mk[4u + i]));
        }
        claim = acc;
    }
    for (uint i = 0; i < 8; i++) { fs[i] = ulong(st[i]); }
    fs[16] = fs[16] + 1UL;
    fs[19] = claim.c0; fs[20] = claim.c1;
    fs[21] = pre.c0; fs[22] = pre.c1;
    fs[23] = prod.c0; fs[24] = prod.c1;
    ulong o = ulong(a.j) * 2UL * ulong(2u * d1 + 1u);
    for (uint d = 0; d < d1; d++) {
        out[o + 2UL * ulong(d)] = s[d].c0;
        out[o + 2UL * ulong(d) + 1UL] = s[d].c1;
        out[o + 2UL * ulong(d1 + d)] = vals[2u * d];
        out[o + 2UL * ulong(d1 + d) + 1UL] = vals[2u * d + 1u];
    }
    out[o + 4UL * ulong(d1)] = r.c0;
    out[o + 4UL * ulong(d1) + 1UL] = r.c1;
}

// k_fold_tables with the challenge read from device memory (`out` at word `roff`)
struct FoldDevArgs { ulong nhalf; ulong cap; ulong k; ulong roff; };

kernel void k_fold_tables_dev(device ulong *tabs [[buffer(0)]],
                              constant FoldDevArgs &args [[buffer(1)]],
                              device const ulong *rbuf [[buffer(2)]],
                              uint2 gid [[thread_position_in_grid]]) {
    ulong i = ulong(gid.x);
    ulong t = ulong(gid.y);
    if (i >= args.nhalf || t >= args.k) { return; }
    ulong r0 = rbuf[args.roff], r1 = rbuf[args.roff + 1UL];
    ulong lo_i = (t * args.cap + i) * 2UL;
    ulong hi_i = (t * args.cap + i + args.nhalf) * 2UL;
    ulong l0 = tabs[lo_i], l1 = tabs[lo_i + 1];
    ulong d0 = gl_sub(tabs[hi_i], l0), d1 = gl_sub(tabs[hi_i + 1], l1);
    ulong ac = gl_mul(r0, d0), bd = gl_mul(r1, d1);
    ulong ad = gl_mul(r0, d1), bc = gl_mul(r1, d0);
    ulong m0 = gl_add(ac, gl_mul(bd, 7UL));
    ulong m1 = gl_add(ad, bc);
    tabs[lo_i] = gl_add(l0, m0);
    tabs[lo_i + 1] = gl_add(l1, m1);
}

// [A27] k_fold_tables_dev with k_fold_tables3's products (a27_fold_pair): the same words
kernel void k_fold_tables_dev3(device ulong *tabs [[buffer(0)]],
                               constant FoldDevArgs &args [[buffer(1)]],
                               device const ulong *rbuf [[buffer(2)]],
                               uint2 gid [[thread_position_in_grid]]) {
    ulong i = ulong(gid.x);
    ulong t = ulong(gid.y);
    if (i >= args.nhalf || t >= args.k) { return; }
    a27_fold_pair(tabs, (t * args.cap + i) * 2UL, (t * args.cap + i + args.nhalf) * 2UL, rbuf[args.roff], rbuf[args.roff + 1UL]);
}

// [M6] the first stage of a large round's partial-sum reduction, across the whole GPU: thread w
// sums the partials w, w + width, ... of each point into part2[w]; the transcript step then
// reduces `width` entries instead of `nthreads` in one threadgroup. Point 1 is skipped (written
// as zero) when the round recovers s(1) from the claim. Field addition is exact: same sums.
// [A27] points above `de` (the evaluated degree) are not evaluated: skipped like point 1.
struct PartRedArgs { uint nthreads; uint d1; uint width; uint eval_one; uint de; };

kernel void k_sc_part_reduce(device const ulong *part [[buffer(0)]],
                             device ulong *part2 [[buffer(1)]],
                             constant PartRedArgs &a [[buffer(2)]],
                             uint w [[thread_position_in_grid]]) {
    if (w >= a.width) { return; }
    for (uint d = 0; d < a.d1; d++) {
        ulong s0 = 0UL, s1 = 0UL;
        if ((d != 1u || a.eval_one != 0u) && d <= a.de) {
            for (uint g = w; g < a.nthreads; g += a.width) {
                ulong o = (ulong(g) * ulong(a.d1) + ulong(d)) * 2UL;
                s0 = gl_add(s0, part[o]);
                s1 = gl_add(s1, part[o + 1UL]);
            }
        }
        ulong o2 = (ulong(w) * ulong(a.d1) + ulong(d)) * 2UL;
        part2[o2] = s0;
        part2[o2 + 1UL] = s1;
    }
}

// ------------------------------------------- [K9] fast sumcheck dependent chain (`HL_METAL_SC_CHAIN_FAST=1`)
// 1) Design C1 (`k_fold_tables_dev3_xy`): folds both `tabs` (k tables) and `xtabs` (m tables) in one
//    dispatch by the device challenge at `rbuf[roff..roff+1]`, using `a27_fold_pair` (same canonical words).
struct FoldDevXYArgs { ulong nhalf; ulong cap; ulong k; ulong m; ulong roff; };

kernel void k_fold_tables_dev3_xy(device ulong *tabs [[buffer(0)]],
                                  device ulong *xtabs [[buffer(1)]],
                                  constant FoldDevXYArgs &args [[buffer(2)]],
                                  device const ulong *rbuf [[buffer(3)]],
                                  uint2 gid [[thread_position_in_grid]]) {
    ulong i = ulong(gid.x);
    ulong t = ulong(gid.y);
    if (i >= args.nhalf || t >= args.k + args.m) { return; }
    ulong r0 = rbuf[args.roff], r1 = rbuf[args.roff + 1UL];
    if (t < args.k) {
        a27_fold_pair(tabs, (t * args.cap + i) * 2UL, (t * args.cap + i + args.nhalf) * 2UL, r0, r1);
    } else {
        ulong x = t - args.k;
        a27_fold_pair(xtabs, (x * args.cap + i) * 2UL, (x * args.cap + i + args.nhalf) * 2UL, r0, r1);
    }
}

// 2) Design B3 (`k_sc_fs_step_v3`): reads SoA SIMD-reduced partials `part[(d * nthreads + g) * 2]`,
//    reduces all active points in parallel (1 threadgroup barrier total, 0 when nthreads == 1),
//    computes CFS mask and Lagrange interpolation across SIMD group 0 lanes in parallel, and runs
//    pure-scalar-register BLAKE3 (`b3_compress_reg`, zero thread-local arrays) with strictly scoped
//    phases via 272 B `threadgroup ulong sm[34]`. Supports every d1 in 2..=8 (`FS_MAX_POINTS`).
inline fq2 sc_simd_sum_fq2(fq2 v) {
    for (ushort d = 16; d > 0; d >>= 1) {
        uint lo0 = simd_shuffle_down(uint(v.c0), d);
        uint hi0 = simd_shuffle_down(uint(v.c0 >> 32), d);
        uint lo1 = simd_shuffle_down(uint(v.c1), d);
        uint hi1 = simd_shuffle_down(uint(v.c1 >> 32), d);
        v.c0 = gl_add(v.c0, ulong(lo0) | (ulong(hi0) << 32));
        v.c1 = gl_add(v.c1, ulong(lo1) | (ulong(hi1) << 32));
    }
    return v;
}

inline fq2 sc_q2_mul_k(fq2 a, fq2 b) {
    ulong ac = gl_mul(a.c0, b.c0);
    ulong bd = gl_mul(a.c1, b.c1);
    ulong cross = gl_mul(gl_add(a.c0, a.c1), gl_add(b.c0, b.c1));
    return q2(gl_add(ac, a27_mul7(bd)), gl_sub(gl_sub(cross, ac), bd));
}

#define SC_B3G(a, b, c, d, mx, my) do { \
    a = a + b + (mx); d = rotr32(d ^ a, 16u); \
    c = c + d;        b = rotr32(b ^ c, 12u); \
    a = a + b + (my); d = rotr32(d ^ a, 8u);  \
    c = c + d;        b = rotr32(b ^ c, 7u);  \
} while (0)

#define SC_B3R(s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15, \
               m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15) do { \
    SC_B3G(s0,s4,s8, s12, m0, m1);  SC_B3G(s1,s5,s9, s13, m2, m3);  \
    SC_B3G(s2,s6,s10,s14, m4, m5);  SC_B3G(s3,s7,s11,s15, m6, m7);  \
    SC_B3G(s0,s5,s10,s15, m8, m9);  SC_B3G(s1,s6,s11,s12, m10,m11); \
    SC_B3G(s2,s7,s8, s13, m12,m13); SC_B3G(s3,s4,s9, s14, m14,m15); \
} while (0)

struct ScB3U8 { uint v0, v1, v2, v3, v4, v5, v6, v7; };

inline ScB3U8 sc_b3_compress_reg(ScB3U8 cv,
                                 uint m0, uint m1, uint m2, uint m3, uint m4, uint m5, uint m6, uint m7,
                                 uint m8, uint m9, uint m10, uint m11, uint m12, uint m13, uint m14, uint m15,
                                 uint block_len, uint flags) {
    uint s0 = cv.v0, s1 = cv.v1, s2 = cv.v2, s3 = cv.v3;
    uint s4 = cv.v4, s5 = cv.v5, s6 = cv.v6, s7 = cv.v7;
    uint s8 = 0x6A09E667u, s9 = 0xBB67AE85u, s10 = 0x3C6EF372u, s11 = 0xA54FF53Au;
    uint s12 = 0u, s13 = 0u, s14 = block_len, s15 = flags;
    SC_B3R(s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,
           m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15);
    SC_B3R(s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,
           m2,m6,m3,m10,m7,m0,m4,m13,m1,m11,m12,m5,m9,m14,m15,m8);
    SC_B3R(s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,
           m3,m4,m10,m12,m13,m2,m7,m14,m6,m5,m9,m0,m11,m15,m8,m1);
    SC_B3R(s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,
           m10,m7,m12,m9,m14,m3,m13,m15,m4,m0,m11,m2,m5,m8,m1,m6);
    SC_B3R(s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,
           m12,m13,m9,m11,m15,m10,m14,m8,m7,m2,m5,m3,m0,m1,m6,m4);
    SC_B3R(s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,
           m9,m14,m11,m5,m8,m12,m15,m1,m13,m3,m0,m10,m2,m6,m4,m7);
    SC_B3R(s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,
           m11,m15,m5,m0,m1,m9,m8,m6,m14,m10,m2,m12,m3,m4,m7,m13);
    return {s0^s8, s1^s9, s2^s10, s3^s11, s4^s12, s5^s13, s6^s14, s7^s15};
}

inline void sc_fs_b3_reg_from_sm(thread ScB3U8 &st, ScB3U8 key, uint keyed, ulong ctr,
                                 threadgroup const ulong *m_sm, uint d1,
                                 thread ulong &r0, thread ulong &r1) {
    uint base = keyed != 0u ? KEYED_HASH : 0u;
    ScB3U8 iv = keyed != 0u ? key : ScB3U8{0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
                                           0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u};
    uint nb_abs = (d1 <= 4u) ? 2u : 3u;
    uint total_blocks = nb_abs + 1u;
    ScB3U8 cv = iv;
    for (uint b = 0u; b < total_blocks; b++) {
        uint m0=0,m1=0,m2=0,m3=0,m4=0,m5=0,m6=0,m7=0,m8=0,m9=0,m10=0,m11=0,m12=0,m13=0,m14=0,m15=0;
        uint blen = 64u, fl = base;
        if (b == 0u) {
            ulong v0 = m_sm[0];
            m0=st.v0; m1=st.v1; m2=st.v2; m3=st.v3; m4=st.v4; m5=st.v5; m6=st.v6; m7=st.v7;
            m8=8u; m9=0u; m10=0x722D6373u; m11=0x646E756Fu; m12=16u*d1; m13=0u;
            m14=uint(v0); m15=uint(v0>>32);
            fl = base | CHUNK_START;
        } else if (b == 1u) {
            ulong v1=m_sm[1], v2=m_sm[2], v3=m_sm[3];
            m0=uint(v1); m1=uint(v1>>32); m2=uint(v2); m3=uint(v2>>32); m4=uint(v3); m5=uint(v3>>32);
            if (d1 >= 3u) { ulong v4=m_sm[4], v5=m_sm[5]; m6=uint(v4); m7=uint(v4>>32); m8=uint(v5); m9=uint(v5>>32); }
            if (d1 >= 4u) { ulong v6=m_sm[6], v7=m_sm[7]; m10=uint(v6); m11=uint(v6>>32); m12=uint(v7); m13=uint(v7>>32); }
            if (d1 >= 5u) { ulong v8=m_sm[8]; m14=uint(v8); m15=uint(v8>>32); }
            if (d1 <= 4u) { blen = (2u * d1 - 1u) * 8u; fl = base | CHUNK_END | ROOT; }
        } else if (b == 2u && nb_abs == 3u) {
            ulong v9 = m_sm[9];
            m0=uint(v9); m1=uint(v9>>32);
            if (d1 >= 6u) { ulong v10=m_sm[10], v11=m_sm[11]; m2=uint(v10); m3=uint(v10>>32); m4=uint(v11); m5=uint(v11>>32); }
            if (d1 >= 7u) { ulong v12=m_sm[12], v13=m_sm[13]; m6=uint(v12); m7=uint(v12>>32); m8=uint(v13); m9=uint(v13>>32); }
            if (d1 >= 8u) { ulong v14=m_sm[14], v15=m_sm[15]; m10=uint(v14); m11=uint(v14>>32); m12=uint(v15); m13=uint(v15>>32); }
            blen = (2u * d1 - 9u) * 8u;
            fl = base | CHUNK_END | ROOT;
        } else {
            cv = iv;
            m0=st.v0; m1=st.v1; m2=st.v2; m3=st.v3; m4=st.v4; m5=st.v5; m6=st.v6; m7=st.v7;
            m8=0x65757173u; m9=0x00657A65u | ((uint(ctr) & 0xFFu) << 24);
            m10=uint((ctr >> 8) & 0xFFFFFFFFUL); m11=uint(ctr >> 40);
            blen = 47u; fl = base | CHUNK_START | CHUNK_END | ROOT;
        }
        cv = sc_b3_compress_reg(cv, m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15, blen, fl);
        if (b + 1u == nb_abs) { st = cv; }
    }
    st = cv;
    r0 = gl_reduce128(ulong(st.v0) | (ulong(st.v1) << 32), ulong(st.v2) | (ulong(st.v3) << 32));
    r1 = gl_reduce128(ulong(st.v4) | (ulong(st.v5) << 32), ulong(st.v6) | (ulong(st.v7) << 32));
}

kernel void k_sc_fs_step_v3(device const ulong *part [[buffer(0)]],
                            device ulong *fs [[buffer(1)]],
                            device const ulong *mk [[buffer(2)]],
                            device ulong *out [[buffer(3)]],
                            constant FsStepArgs &a [[buffer(4)]],
                            device const ulong *xw [[buffer(5)]],
                            uint t [[thread_position_in_threadgroup]]) {
    // sm[0..15]: reduction tot[0..7], then s[0..d1-1]; sm[16..31]: masked m[0..d1-1]; sm[32..33]: r
    threadgroup ulong sm[34];
    uint d1 = a.d1;
    uint np = a.eval_one != 0u ? (a.de + 1u) : a.de;
    uint sg = t >> 5, lane = t & 31u;

    // Phase 1: Parallel SIMD SoA reduction (0 barriers if nthreads == 1, else 1 TG barrier)
    if (a.nthreads > 1u) {
        if (np <= 4u) {
            uint pi = sg >> 1, sub = sg & 1u;
            if (pi < np) {
                uint d = (a.eval_one != 0u || pi == 0u) ? pi : (pi + 1u);
                ulong base_off = ulong(d) * ulong(a.nthreads);
                fq2 acc = q2(0UL, 0UL);
                for (uint g = sub * 32u + lane; g < a.nthreads; g += 64u) {
                    acc = q2_add(acc, q2_at(part, (base_off + ulong(g)) * 2UL));
                }
                acc = sc_simd_sum_fq2(acc);
                if (lane == 0u) { sm[2u * sg] = acc.c0; sm[2u * sg + 1u] = acc.c1; }
            }
            threadgroup_barrier(mem_flags::mem_threadgroup);
        } else {
            if (sg < np) {
                uint d = (a.eval_one != 0u || sg == 0u) ? sg : (sg + 1u);
                ulong base_off = ulong(d) * ulong(a.nthreads);
                fq2 acc = q2(0UL, 0UL);
                for (uint g = lane; g < a.nthreads; g += 32u) {
                    acc = q2_add(acc, q2_at(part, (base_off + ulong(g)) * 2UL));
                }
                acc = sc_simd_sum_fq2(acc);
                if (lane == 0u) { sm[2u * sg] = acc.c0; sm[2u * sg + 1u] = acc.c1; }
            }
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
    }

    if (sg != 0u) { return; }

    // Phase 2: Build s[0..d1-1] in sm[0..15] and masked m[0..d1-1] in sm[16..31], strictly scoped
    {
        fq2 si = q2(0UL, 0UL);
        if (lane < d1 && (lane != 1u || a.eval_one != 0u) && lane <= a.de) {
            if (a.nthreads == 1u) {
                si = q2_at(part, ulong(lane) * 2UL);
            } else {
                uint pi = (a.eval_one != 0u || lane == 0u) ? lane : (lane - 1u);
                if (np <= 4u) {
                    si = q2_add(q2(sm[4u * pi], sm[4u * pi + 1u]), q2(sm[4u * pi + 2u], sm[4u * pi + 3u]));
                } else {
                    si = q2(sm[2u * pi], sm[2u * pi + 1u]);
                }
            }
        }
        simdgroup_barrier(mem_flags::mem_threadgroup);
        if (lane <= a.de && (lane != 1u || a.eval_one != 0u)) {
            sm[2u * lane] = si.c0; sm[2u * lane + 1u] = si.c1;
        }
        simdgroup_barrier(mem_flags::mem_threadgroup);
        if (a.eval_one == 0u && lane == 1u) {
            fq2 s1 = q2_sub(q2(fs[19], fs[20]), q2(sm[0], sm[1]));
            sm[2] = s1.c0; sm[3] = s1.c1;
            si = s1;
        }
        simdgroup_barrier(mem_flags::mem_threadgroup);
        if (lane > a.de && lane < d1) {
            ulong row = ulong(lane - a.de - 1u) * ulong(a.de + 1u);
            fq2 x = q2(0UL, 0UL);
            for (uint i = 0; i <= a.de; i++) {
                x = q2_add(x, q2_mulb(q2(sm[2u * i], sm[2u * i + 1u]), xw[row + ulong(i)]));
            }
            sm[2u * lane] = x.c0; sm[2u * lane + 1u] = x.c1;
            si = x;
        }
        if (lane < d1) {
            ulong rec = 4UL + ulong(d1) + ulong(a.j) * 2UL * ulong(2u + d1 + (d1 - 1u));
            fq2 c = q2_at(mk, 0UL), ap = q2_at(mk, 2UL);
            // [L2] host pushes real base-field scale Fp2::from_u64(1 << (n - 1 - j)); debug-asserted in metal.rs
            ulong scale0 = mk[rec];
            fq2 base = q2_add(q2_at(mk, rec + 2UL), q2(fs[21], fs[22]));
            fq2 app = sc_q2_mul_k(ap, q2(fs[23], fs[24]));
            fq2 g = q2_add(q2_mulb(q2_add(base, q2_at(mk, rec + 4UL + 2UL * ulong(lane))), scale0), q2_mulb(app, ulong(lane)));
            fq2 mi = q2_add(si, sc_q2_mul_k(c, g));
            sm[16u + 2u * lane] = mi.c0;
            sm[17u + 2u * lane] = mi.c1;
            ulong o = ulong(a.j) * 2UL * ulong(2u * d1 + 1u);
            out[o + 2UL * ulong(lane)]            = si.c0;
            out[o + 2UL * ulong(lane) + 1UL]      = si.c1;
            out[o + 2UL * ulong(d1 + lane)]       = mi.c0;
            out[o + 2UL * ulong(d1 + lane) + 1UL] = mi.c1;
        }
        // [L3] order both device reads of fs[19..25] and threadgroup writes of sm[0..31] before Phase 3/4 writes fs
        simdgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);
    }

    // Phase 3: Pure-scalar-register BLAKE3 on lane 0 (zero other values live across b3)
    if (lane == 0u) {
        ScB3U8 st  = {uint(fs[0]),uint(fs[1]),uint(fs[2]),uint(fs[3]),uint(fs[4]),uint(fs[5]),uint(fs[6]),uint(fs[7])};
        ScB3U8 key = {uint(fs[8]),uint(fs[9]),uint(fs[10]),uint(fs[11]),uint(fs[12]),uint(fs[13]),uint(fs[14]),uint(fs[15])};
        ulong r0, r1;
        sc_fs_b3_reg_from_sm(st, key, uint(fs[17]), fs[16], sm + 16, d1, r0, r1);
        sm[32] = r0; sm[33] = r1;
        fs[0]=st.v0; fs[1]=st.v1; fs[2]=st.v2; fs[3]=st.v3; fs[4]=st.v4; fs[5]=st.v5; fs[6]=st.v6; fs[7]=st.v7;
        fs[16] = fs[16] + 1UL;
        ulong o = ulong(a.j) * 2UL * ulong(2u * d1 + 1u);
        out[o + 4UL * ulong(d1)]       = r0;
        out[o + 4UL * ulong(d1) + 1UL] = r1;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);

    // Phase 4: Parallel Lagrange interpolation across lanes 0..d1-1 + Horner u_j(r) on lane 0
    {
        fq2 r = q2(sm[32], sm[33]);
        if (fs[18] != 0UL) {
            fq2 term = q2(0UL, 0UL);
            if (lane < d1) {
                fq2 si = q2(sm[2u * lane], sm[2u * lane + 1u]);
                fq2 num = q2(1UL, 0UL);
                for (uint m = 0; m < d1; m++) {
                    if (m != lane) { num = sc_q2_mul_k(num, q2(gl_sub(r.c0, ulong(m)), r.c1)); }
                }
                term = q2_mulb(sc_q2_mul_k(si, num), mk[4u + lane]);
            }
            for (ushort d = 4; d > 0; d >>= 1) {
                uint lo0 = simd_shuffle_down(uint(term.c0), d);
                uint hi0 = simd_shuffle_down(uint(term.c0 >> 32), d);
                uint lo1 = simd_shuffle_down(uint(term.c1), d);
                uint hi1 = simd_shuffle_down(uint(term.c1 >> 32), d);
                term.c0 = gl_add(term.c0, ulong(lo0) | (ulong(hi0) << 32));
                term.c1 = gl_add(term.c1, ulong(lo1) | (ulong(hi1) << 32));
            }
            if (lane == 0u) { fs[19] = term.c0; fs[20] = term.c1; }
        }
        if (lane == 0u) {
            uint D = d1 - 1u;
            ulong rec = 4UL + ulong(d1) + ulong(a.j) * 2UL * ulong(2u + d1 + D);
            fq2 uj = q2(0UL, 0UL);
            for (uint e = D; e > 0u; e--) {
                uj = sc_q2_mul_k(q2_add(uj, q2_at(mk, rec + 4UL + 2UL * ulong(d1) + 2UL * ulong(e - 1u))), r);
            }
            fq2 pre = q2_add(q2(fs[21], fs[22]), uj);
            fq2 prod = sc_q2_mul_k(q2(fs[23], fs[24]), r);
            fs[21] = pre.c0;  fs[22] = pre.c1;
            fs[23] = prod.c0; fs[24] = prod.c1;
        }
    }
}
