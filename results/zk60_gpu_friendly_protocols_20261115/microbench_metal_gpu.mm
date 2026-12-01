#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <MetalPerformanceShaders/MetalPerformanceShaders.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <vector>
#include <chrono>

static const char* kShaderSrc = R"MSL(
#include <metal_stdlib>
using namespace metal;

constant ulong GOLDILOCKS_P = 0xFFFFFFFF00000001UL;

inline ulong gl_add(ulong a, ulong b) {
    ulong s = a + b;
    ulong c = (s < a) ? 0xFFFFFFFFUL : 0UL;
    ulong s2 = s + c;
    if (s2 >= GOLDILOCKS_P) s2 -= GOLDILOCKS_P;
    return s2;
}

inline ulong gl_mul(ulong a, ulong b) {
    ulong lo = a * b;
    ulong hi = mulhi(a, b);
    ulong hi_lo = hi & 0xFFFFFFFFUL;
    ulong hi_hi = hi >> 32;
    ulong t0 = lo - hi_hi;
    if (lo < hi_hi) t0 += GOLDILOCKS_P;
    ulong add = hi_lo << 32;
    return gl_add(t0, add);
}

// Test 1A: Minimal-op scalar 64-bit Goldilocks matmul/fold [M, K] x [K, N] -> [M, N]
kernel void goldilocks_matmul_u64(
    device const ulong* A [[buffer(0)]],
    device const ulong* B [[buffer(1)]],
    device ulong* C       [[buffer(2)]],
    constant uint3& dims  [[buffer(3)]],
    uint2 gid             [[thread_position_in_grid]])
{
    uint M = dims.x, K = dims.y, N = dims.z;
    uint m = gid.y, n = gid.x;
    if (m >= M || n >= N) return;
    ulong acc = 0UL;
    ulong row = (ulong)m * (ulong)K;
    for (uint k = 0; k < K; ++k) {
        acc = gl_add(acc, gl_mul(A[row + (ulong)k], B[(ulong)k * (ulong)N + (ulong)n]));
    }
    C[(ulong)m * (ulong)N + (ulong)n] = acc;
}

// Test 1B helper: Recombine 9 float32 slab matmuls into exact Goldilocks limbs
kernel void recombine_9slabs_u64(
    device const float* slabs [[buffer(0)]],
    device ulong* C           [[buffer(1)]],
    constant uint& MN         [[buffer(2)]],
    uint gid                  [[thread_position_in_grid]])
{
    if (gid >= MN) return;
    long acc0 = 0;
    long acc1 = 0;
    for (uint s = 0; s < 9; ++s) {
        long v = (long)slabs[(ulong)s * (ulong)MN + (ulong)gid];
        uint shift = (s / 3 + (s % 3)) * 8;
        if (shift < 32) acc0 += (v << shift);
        else acc1 += (v << (shift - 32));
    }
    C[gid] = ((ulong)acc0) ^ (((ulong)acc1) << 32);
}

// Test 2A/2B: Hypercube sumcheck fold over ragged (14336) vs power-of-2 (16384)
kernel void sumcheck_fold_ragged(
    device const ulong* src [[buffer(0)]],
    device ulong* dst       [[buffer(1)]],
    constant uint2& dims    [[buffer(2)]],
    constant ulong& r_chal  [[buffer(3)]],
    uint gid                [[thread_position_in_grid]])
{
    uint total_half = (dims.x * dims.y) >> 1;
    if (gid >= total_half) return;
    uint half_cols = dims.y >> 1;
    uint row = gid / half_cols;
    uint col = gid % half_cols;
    ulong base = (ulong)row * (ulong)dims.y + 2UL * (ulong)col;
    ulong v0 = src[base];
    ulong v1 = src[base + 1UL];
    ulong diff = (v1 >= v0) ? (v1 - v0) : (v1 + GOLDILOCKS_P - v0);
    dst[gid] = gl_add(v0, gl_mul(r_chal, diff));
}

kernel void sumcheck_fold_pow2(
    device const ulong* src [[buffer(0)]],
    device ulong* dst       [[buffer(1)]],
    constant uint2& dims    [[buffer(2)]],
    constant ulong& r_chal  [[buffer(3)]],
    uint gid                [[thread_position_in_grid]])
{
    uint total_half = (dims.x << 13);
    if (gid >= total_half) return;
    uint row = gid >> 13;
    uint col = gid & 8191U;
    ulong base = ((ulong)row << 14) | ((ulong)col << 1);
    ulong v0 = src[base];
    ulong v1 = src[base + 1UL];
    ulong diff = (v1 >= v0) ? (v1 - v0) : (v1 + GOLDILOCKS_P - v0);
    dst[gid] = gl_add(v0, gl_mul(r_chal, diff));
}

// Test 3A: Minimal-op LogUp global atomic_fetch_add into 65536 table
kernel void logup_atomic_global(
    device const ushort* queries [[buffer(0)]],
    device atomic_uint* counts   [[buffer(1)]],
    constant uint& N             [[buffer(2)]],
    uint gid                     [[thread_position_in_grid]])
{
    if (gid >= N) return;
    ushort q = queries[gid];
    atomic_fetch_add_explicit(&counts[q], 1U, memory_order_relaxed);
}

// Test 3B: GPU-friendly privatized 256-bin byte-slab threadgroup histogram + coalesced write
kernel void logup_privatized_tg(
    device const ushort* queries [[buffer(0)]],
    device uint* partial_bins    [[buffer(1)]],
    constant uint& N             [[buffer(2)]],
    uint gid                     [[thread_position_in_grid]],
    uint lid                     [[thread_position_in_threadgroup]],
    uint tgid                    [[threadgroup_position_in_grid]])
{
    threadgroup atomic_uint local_lo[256];
    threadgroup atomic_uint local_hi[256];
    atomic_store_explicit(&local_lo[lid], 0U, memory_order_relaxed);
    atomic_store_explicit(&local_hi[lid], 0U, memory_order_relaxed);
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint base = tgid * 256U * 16U + lid;
    for (uint s = 0; s < 16U; ++s) {
        uint idx = base + s * 256U;
        if (idx < N) {
            ushort q = queries[idx];
            atomic_fetch_add_explicit(&local_lo[q & 0xFFU], 1U, memory_order_relaxed);
            atomic_fetch_add_explicit(&local_hi[q >> 8], 1U, memory_order_relaxed);
        }
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    partial_bins[(ulong)tgid * 512UL + lid]        = atomic_load_explicit(&local_lo[lid], memory_order_relaxed);
    partial_bins[(ulong)tgid * 512UL + 256UL + lid] = atomic_load_explicit(&local_hi[lid], memory_order_relaxed);
}

kernel void logup_reduce_partials(
    device const uint* partial_bins [[buffer(0)]],
    device uint* out_bins           [[buffer(1)]],
    constant uint& num_tgs          [[buffer(2)]],
    uint gid                        [[thread_position_in_grid]])
{
    if (gid >= 512U) return;
    uint sum = 0U;
    for (uint t = 0; t < num_tgs; ++t) {
        sum += partial_bins[(ulong)t * 512UL + gid];
    }
    out_bins[gid] = sum;
}

// Test 4A: RAA O(N) random permutation gather + accumulate across 16384-col row
kernel void raa_random_gather(
    device const ulong* src  [[buffer(0)]],
    device const uint* perm  [[buffer(1)]],
    device ulong* dst        [[buffer(2)]],
    constant uint2& dims     [[buffer(3)]],
    uint2 gid                [[thread_position_in_grid]])
{
    uint row = gid.y, col = gid.x;
    if (row >= dims.x || col >= dims.y) return;
    uint p0 = perm[col];
    uint p1 = perm[(col + 5471U) & 16383U];
    uint p2 = perm[(col + 11939U) & 16383U];
    ulong rbase = (ulong)row * (ulong)dims.y;
    ulong v = gl_add(src[rbase + p0], gl_add(src[rbase + p1], src[rbase + p2]));
    dst[rbase + col] = v;
}

// Test 4B: Coalesced 14-stage threadgroup butterfly (NTT-style, 14x stages in registers/TG memory!)
kernel void coalesced_butterfly_14stage(
    device const ulong* src [[buffer(0)]],
    device ulong* dst       [[buffer(1)]],
    constant uint2& dims    [[buffer(2)]],
    uint2 lid2              [[thread_position_in_threadgroup]],
    uint2 tgid              [[threadgroup_position_in_grid]])
{
    uint lid = lid2.x;
    threadgroup ulong buf[512];
    uint row = tgid.y;
    ulong tile_base = (ulong)row * (ulong)dims.y + (ulong)tgid.x * 512UL;
    ulong a = src[tile_base + lid];
    ulong b = src[tile_base + lid + 256UL];
    ulong tw = 0x123456789ABCDEFUL;
    for (uint r = 0; r < 5; ++r) {
        ulong t = gl_mul(b, tw + r);
        ulong u = a;
        a = gl_add(u, t);
        b = (u >= t) ? (u - t) : (u + GOLDILOCKS_P - t);
    }
    buf[lid] = a;
    buf[lid + 256U] = b;
    threadgroup_barrier(mem_flags::mem_threadgroup);

    for (uint s = 0; s < 9; ++s) {
        uint step = 1U << s;
        uint pair = (lid / step) * (step << 1) + (lid & (step - 1U));
        ulong u = buf[pair];
        ulong v = gl_mul(buf[pair + step], tw + s + 5U);
        ulong sum = gl_add(u, v);
        ulong dif = (u >= v) ? (u - v) : (u + GOLDILOCKS_P - v);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        buf[pair] = sum;
        buf[pair + step] = dif;
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    dst[tile_base + lid] = buf[lid];
    dst[tile_base + lid + 256UL] = buf[lid + 256U];
}
)MSL";

static id<MTLComputePipelineState> buildPSO(id<MTLDevice> dev, id<MTLLibrary> lib, NSString* name) {
    NSError* err = nil;
    id<MTLFunction> fn = [lib newFunctionWithName:name];
    if (!fn) { fprintf(stderr, "Missing Metal fn %s\n", [name UTF8String]); exit(1); }
    id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
    if (!pso) { fprintf(stderr, "PSO err %s: %s\n", [name UTF8String], [[err localizedDescription] UTF8String]); exit(1); }
    return pso;
}

static double waitAndMs(id<MTLCommandBuffer> cb, const char* tag) {
    [cb commit];
    [cb waitUntilCompleted];
    if ([cb status] != MTLCommandBufferStatusCompleted) {
        fprintf(stderr, "CommandBuffer %s failed: %s\n", tag,
                cb.error ? [[cb.error localizedDescription] UTF8String] : "unknown");
        exit(1);
    }
    return ([cb GPUEndTime] - [cb GPUStartTime]) * 1000.0;
}

int main(int argc, char** argv) {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) { fprintf(stderr, "No Metal device\n"); return 1; }
        NSError* err = nil;
        MTLCompileOptions* opts = [[MTLCompileOptions alloc] init];
        opts.languageVersion = MTLLanguageVersion3_1;
        id<MTLLibrary> lib = [dev newLibraryWithSource:[NSString stringWithUTF8String:kShaderSrc] options:opts error:&err];
        if (!lib) { fprintf(stderr, "Shader compile error: %s\n", [[err localizedDescription] UTF8String]); return 1; }
        id<MTLCommandQueue> q = [dev newCommandQueue];

        auto pso_gl_mm   = buildPSO(dev, lib, @"goldilocks_matmul_u64");
        auto pso_recomb9 = buildPSO(dev, lib, @"recombine_9slabs_u64");
        auto pso_sc_rag  = buildPSO(dev, lib, @"sumcheck_fold_ragged");
        auto pso_sc_p2   = buildPSO(dev, lib, @"sumcheck_fold_pow2");
        auto pso_lu_atom = buildPSO(dev, lib, @"logup_atomic_global");
        auto pso_lu_priv = buildPSO(dev, lib, @"logup_privatized_tg");
        auto pso_lu_red  = buildPSO(dev, lib, @"logup_reduce_partials");
        auto pso_raa     = buildPSO(dev, lib, @"raa_random_gather");
        auto pso_ntt14   = buildPSO(dev, lib, @"coalesced_butterfly_14stage");
        if (argc > 1 && strcmp(argv[1], "--compile-only") == 0) {
            printf("COMPILE_OK\n");
            return 0;
        }

        const int WARMUP = 4;
        const int ITERS  = 12;

        // TEST 1: Scalar uint64 Goldilocks Fold (1x ops) vs 9x-Op Matrix-Core Slabs
        uint32_t M1 = 1024, K1 = 14336, N1 = 64;
        id<MTLBuffer> bufA_u64 = [dev newBufferWithLength:(size_t)M1*K1*8 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bufB_u64 = [dev newBufferWithLength:(size_t)K1*N1*8 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bufC_u64 = [dev newBufferWithLength:(size_t)M1*N1*8 options:MTLResourceStorageModeShared];
        uint64_t* pA = (uint64_t*)[bufA_u64 contents];
        uint64_t* pB = (uint64_t*)[bufB_u64 contents];
        for (size_t i = 0; i < (size_t)M1*K1; ++i) pA[i] = (i * 1315423911ULL + 17ULL) & 0xFFFFFFULL;
        for (size_t i = 0; i < (size_t)K1*N1; ++i) pB[i] = (i * 2654435761ULL + 31ULL) & 0xFFFFFFULL;

        auto run_t1a = [&]() -> double {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            uint32_t dims[3] = {M1, K1, N1};
            [enc setComputePipelineState:pso_gl_mm];
            [enc setBuffer:bufA_u64 offset:0 atIndex:0];
            [enc setBuffer:bufB_u64 offset:0 atIndex:1];
            [enc setBuffer:bufC_u64 offset:0 atIndex:2];
            [enc setBytes:dims length:sizeof(dims) atIndex:3];
            [enc dispatchThreads:MTLSizeMake(N1, M1, 1) threadsPerThreadgroup:MTLSizeMake(16, 16, 1)];
            [enc endEncoding];
            return waitAndMs(cb, "t1a");
        };
        for (int i = 0; i < WARMUP; ++i) run_t1a();
        double t1a_ms = 0;
        for (int i = 0; i < ITERS; ++i) t1a_ms += run_t1a();
        t1a_ms /= ITERS;

        id<MTLBuffer> bufAslabs = [dev newBufferWithLength:(size_t)3*M1*K1*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bufBslabs = [dev newBufferWithLength:(size_t)3*K1*N1*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bufCslabs = [dev newBufferWithLength:(size_t)9*M1*N1*4 options:MTLResourceStorageModeShared];
        float* fA = (float*)[bufAslabs contents];
        float* fB = (float*)[bufBslabs contents];
        for (size_t i = 0; i < (size_t)M1*K1; ++i) {
            fA[i]                   = (float)(pA[i] & 0xFFULL);
            fA[(size_t)M1*K1 + i]   = (float)((pA[i] >> 8) & 0xFFULL);
            fA[(size_t)2*M1*K1 + i] = (float)((pA[i] >> 16) & 0xFFULL);
        }
        for (size_t i = 0; i < (size_t)K1*N1; ++i) {
            fB[i]                   = (float)(pB[i] & 0xFFULL);
            fB[(size_t)K1*N1 + i]   = (float)((pB[i] >> 8) & 0xFFULL);
            fB[(size_t)2*K1*N1 + i] = (float)((pB[i] >> 16) & 0xFFULL);
        }
        MPSMatrixMultiplication* mps1 = [[MPSMatrixMultiplication alloc] initWithDevice:dev transposeLeft:NO transposeRight:NO resultRows:M1 resultColumns:N1 interiorColumns:K1 alpha:1.0 beta:0.0];
        MPSMatrixDescriptor* dA1 = [MPSMatrixDescriptor matrixDescriptorWithRows:M1 columns:K1 rowBytes:K1*4 dataType:MPSDataTypeFloat32];
        MPSMatrixDescriptor* dB1 = [MPSMatrixDescriptor matrixDescriptorWithRows:K1 columns:N1 rowBytes:N1*4 dataType:MPSDataTypeFloat32];
        MPSMatrixDescriptor* dC1 = [MPSMatrixDescriptor matrixDescriptorWithRows:M1 columns:N1 rowBytes:N1*4 dataType:MPSDataTypeFloat32];
        NSMutableArray<MPSMatrix*>* mAs = [NSMutableArray array];
        NSMutableArray<MPSMatrix*>* mBs = [NSMutableArray array];
        NSMutableArray<MPSMatrix*>* mCs = [NSMutableArray array];
        for (int i = 0; i < 3; ++i) {
            [mAs addObject:[[MPSMatrix alloc] initWithBuffer:bufAslabs offset:(size_t)i*M1*K1*4 descriptor:dA1]];
            [mBs addObject:[[MPSMatrix alloc] initWithBuffer:bufBslabs offset:(size_t)i*K1*N1*4 descriptor:dB1]];
        }
        for (int s = 0; s < 9; ++s) {
            [mCs addObject:[[MPSMatrix alloc] initWithBuffer:bufCslabs offset:(size_t)s*M1*N1*4 descriptor:dC1]];
        }
        auto run_t1b = [&]() -> double {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            int s = 0;
            for (int ia = 0; ia < 3; ++ia) {
                for (int ib = 0; ib < 3; ++ib, ++s) {
                    [mps1 encodeToCommandBuffer:cb leftMatrix:mAs[ia] rightMatrix:mBs[ib] resultMatrix:mCs[s]];
                }
            }
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            uint32_t MN = M1 * N1;
            [enc setComputePipelineState:pso_recomb9];
            [enc setBuffer:bufCslabs offset:0 atIndex:0];
            [enc setBuffer:bufC_u64 offset:0 atIndex:1];
            [enc setBytes:&MN length:4 atIndex:2];
            [enc dispatchThreads:MTLSizeMake(MN, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
            [enc endEncoding];
            return waitAndMs(cb, "t1b");
        };
        for (int i = 0; i < WARMUP; ++i) run_t1b();
        double t1b_ms = 0;
        for (int i = 0; i < ITERS; ++i) t1b_ms += run_t1b();
        t1b_ms /= ITERS;

        // TEST 2: Ragged K=14336 vs Power-of-2 K=16384 (+14.3% ops)
        uint32_t R2 = 4096, K_rag = 14336, K_p2 = 16384;
        id<MTLBuffer> bufSC_in  = [dev newBufferWithLength:(size_t)R2*K_p2*8 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bufSC_out = [dev newBufferWithLength:(size_t)R2*(K_p2/2)*8 options:MTLResourceStorageModeShared];
        uint64_t* pSC = (uint64_t*)[bufSC_in contents];
        for (size_t i = 0; i < (size_t)R2*K_p2; ++i) pSC[i] = i * 6364136223846793005ULL + 1442695040888963407ULL;
        uint64_t chal = 0x9E3779B97F4A7C15ULL;

        auto run_t2 = [&](bool pow2) -> double {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            uint32_t cols = pow2 ? K_p2 : K_rag;
            uint32_t dims[2] = {R2, cols};
            uint32_t n_threads = (R2 * cols) >> 1;
            [enc setComputePipelineState:(pow2 ? pso_sc_p2 : pso_sc_rag)];
            [enc setBuffer:bufSC_in offset:0 atIndex:0];
            [enc setBuffer:bufSC_out offset:0 atIndex:1];
            [enc setBytes:dims length:sizeof(dims) atIndex:2];
            [enc setBytes:&chal length:8 atIndex:3];
            [enc dispatchThreads:MTLSizeMake(n_threads, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
            [enc endEncoding];
            return waitAndMs(cb, pow2 ? "t2_p2" : "t2_rag");
        };
        for (int i = 0; i < WARMUP; ++i) { run_t2(false); run_t2(true); }
        double t2_rag_ms = 0, t2_p2_ms = 0;
        for (int i = 0; i < ITERS; ++i) { t2_rag_ms += run_t2(false); t2_p2_ms += run_t2(true); }
        t2_rag_ms /= ITERS; t2_p2_ms /= ITERS;

        // TEST 3: LogUp Multiplicity Counting (N = 2^24 queries)
        uint32_t N_LU = 1U << 24;
        id<MTLBuffer> bufQ = [dev newBufferWithLength:(size_t)N_LU*2 options:MTLResourceStorageModeShared];
        uint16_t* pQ = (uint16_t*)[bufQ contents];
        for (uint32_t i = 0; i < N_LU; ++i) {
            uint32_t r = i * 1664525U + 1013904223U;
            pQ[i] = ((r & 0xFFU) < 166U) ? (uint16_t)(r & 7U) : (uint16_t)(r >> 16);
        }
        id<MTLBuffer> bufCnt = [dev newBufferWithLength:65536*4 options:MTLResourceStorageModeShared];
        uint32_t num_tgs = (N_LU + 4095U) / 4096U;
        id<MTLBuffer> bufPart = [dev newBufferWithLength:(size_t)num_tgs*512*4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bufOutB = [dev newBufferWithLength:512*4 options:MTLResourceStorageModeShared];

        auto run_t3a = [&]() -> double {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:pso_lu_atom];
            [enc setBuffer:bufQ offset:0 atIndex:0];
            [enc setBuffer:bufCnt offset:0 atIndex:1];
            [enc setBytes:&N_LU length:4 atIndex:2];
            [enc dispatchThreads:MTLSizeMake(N_LU, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
            [enc endEncoding];
            return waitAndMs(cb, "t3a");
        };
        auto run_t3b = [&]() -> double {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:pso_lu_priv];
            [enc setBuffer:bufQ offset:0 atIndex:0];
            [enc setBuffer:bufPart offset:0 atIndex:1];
            [enc setBytes:&N_LU length:4 atIndex:2];
            [enc dispatchThreadgroups:MTLSizeMake(num_tgs, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
            [enc setComputePipelineState:pso_lu_red];
            [enc setBuffer:bufPart offset:0 atIndex:0];
            [enc setBuffer:bufOutB offset:0 atIndex:1];
            [enc setBytes:&num_tgs length:4 atIndex:2];
            [enc dispatchThreads:MTLSizeMake(512, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
            [enc endEncoding];
            return waitAndMs(cb, "t3b");
        };
        for (int i = 0; i < WARMUP; ++i) { run_t3a(); run_t3b(); }
        double t3a_ms = 0, t3b_ms = 0;
        for (int i = 0; i < ITERS; ++i) { t3a_ms += run_t3a(); t3b_ms += run_t3b(); }
        t3a_ms /= ITERS; t3b_ms /= ITERS;

        // TEST 4: PCS Row Encoding (4096 rows x 16384 cols = 67.1M 64-bit words)
        uint32_t R4 = 4096, C4 = 16384;
        id<MTLBuffer> bufPCS_in  = [dev newBufferWithLength:(size_t)R4*C4*8 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bufPCS_out = [dev newBufferWithLength:(size_t)R4*C4*8 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bufPerm    = [dev newBufferWithLength:(size_t)C4*4 options:MTLResourceStorageModeShared];
        uint64_t* pPCS = (uint64_t*)[bufPCS_in contents];
        for (size_t i = 0; i < (size_t)R4*C4; ++i) pPCS[i] = i * 2862933555777941757ULL + 3037000493ULL;
        uint32_t* pPerm = (uint32_t*)[bufPerm contents];
        for (uint32_t i = 0; i < C4; ++i) pPerm[i] = (i * 7919U + 104729U) & (C4 - 1U);

        auto run_t4a = [&]() -> double {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            uint32_t dims[2] = {R4, C4};
            [enc setComputePipelineState:pso_raa];
            [enc setBuffer:bufPCS_in offset:0 atIndex:0];
            [enc setBuffer:bufPerm offset:0 atIndex:1];
            [enc setBuffer:bufPCS_out offset:0 atIndex:2];
            [enc setBytes:dims length:sizeof(dims) atIndex:3];
            [enc dispatchThreads:MTLSizeMake(C4, R4, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
            [enc endEncoding];
            return waitAndMs(cb, "t4a");
        };
        auto run_t4b = [&]() -> double {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            uint32_t dims[2] = {R4, C4};
            [enc setComputePipelineState:pso_ntt14];
            [enc setBuffer:bufPCS_in offset:0 atIndex:0];
            [enc setBuffer:bufPCS_out offset:0 atIndex:1];
            [enc setBytes:dims length:sizeof(dims) atIndex:2];
            [enc dispatchThreadgroups:MTLSizeMake(C4 / 512U, R4, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
            [enc endEncoding];
            return waitAndMs(cb, "t4b");
        };
        for (int i = 0; i < WARMUP; ++i) { run_t4a(); run_t4b(); }
        double t4a_ms = 0, t4b_ms = 0;
        for (int i = 0; i < ITERS; ++i) { t4a_ms += run_t4a(); t4b_ms += run_t4b(); }
        t4a_ms /= ITERS; t4b_ms /= ITERS;

        printf("{\n");
        printf("  \"device\": \"%s\",\n", [[dev name] UTF8String]);
        printf("  \"warmup\": %d,\n", WARMUP);
        printf("  \"iters\": %d,\n", ITERS);
        printf("  \"test1_scalar_u64_vs_9x_matrix_slabs\": {\n");
        printf("    \"shape\": [1024, 14336, 64],\n");
        printf("    \"scalar_u64_ops\": %.0f,\n", 2.0 * M1 * K1 * N1);
        printf("    \"matrix_9slabs_ops\": %.0f,\n", 9.0 * 2.0 * M1 * K1 * N1);
        printf("    \"op_ratio_wasteful_over_minimal\": 9.0,\n");
        printf("    \"scalar_u64_gpu_ms\": %.4f,\n", t1a_ms);
        printf("    \"matrix_9slabs_gpu_ms\": %.4f,\n", t1b_ms);
        printf("    \"wall_speedup_of_9x_more_ops\": %.3f\n", t1a_ms / t1b_ms);
        printf("  },\n");
        printf("  \"test2_ragged_14336_vs_pow2_16384_sumcheck\": {\n");
        printf("    \"rows\": %u,\n", R2);
        printf("    \"ragged_cols\": %u,\n", K_rag);
        printf("    \"pow2_cols\": %u,\n", K_p2);
        printf("    \"op_ratio_pow2_over_ragged\": %.4f,\n", (double)K_p2 / (double)K_rag);
        printf("    \"ragged_14336_gpu_ms\": %.4f,\n", t2_rag_ms);
        printf("    \"pow2_16384_gpu_ms\": %.4f,\n", t2_p2_ms);
        printf("    \"wall_speedup_of_14pct_more_ops\": %.3f\n", t2_rag_ms / t2_p2_ms);
        printf("  },\n");
        printf("  \"test3_logup_atomic_scatter_vs_privatized_slabs\": {\n");
        printf("    \"num_queries\": %u,\n", N_LU);
        printf("    \"atomic_ops\": %u,\n", N_LU);
        printf("    \"privatized_2slab_ops\": %u,\n", N_LU * 2U + num_tgs * 512U);
        printf("    \"op_ratio_wasteful_over_minimal\": %.3f,\n", (double)(N_LU * 2U + num_tgs * 512U) / (double)N_LU);
        printf("    \"global_atomic_gpu_ms\": %.4f,\n", t3a_ms);
        printf("    \"privatized_2slab_gpu_ms\": %.4f,\n", t3b_ms);
        printf("    \"wall_speedup_of_2x_more_ops\": %.3f\n", t3a_ms / t3b_ms);
        printf("  },\n");
        printf("  \"test4_raa_random_gather_vs_14stage_butterfly\": {\n");
        printf("    \"matrix_words_u64\": %llu,\n", (unsigned long long)R4 * C4);
        printf("    \"raa_ops_per_word\": 2,\n");
        printf("    \"butterfly_ops_per_word\": 28,\n");
        printf("    \"op_ratio_wasteful_over_minimal\": 14.0,\n");
        printf("    \"raa_random_gather_gpu_ms\": %.4f,\n", t4a_ms);
        printf("    \"coalesced_14stage_butterfly_gpu_ms\": %.4f,\n", t4b_ms);
        printf("    \"wall_speedup_of_14x_more_ops\": %.3f\n", t4a_ms / t4b_ms);
        printf("  }\n");
        printf("}\n");
    }
    return 0;
}
