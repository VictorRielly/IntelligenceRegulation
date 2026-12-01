#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <MetalPerformanceShaders/MetalPerformanceShaders.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <chrono>

static const char* kExactIntGemmMSL = R"MSL(
#include <metal_stdlib>
#include <metal_simdgroup_matrix>
using namespace metal;

struct GemmParams {
    uint M;
    uint K;
    uint N;
    uint is_i8;
};

// 0-ULP Exact Integer GEMM using Apple GPU simdgroup_float8x8 hardware matrix cores!
// Computes C[M, N] = X[M, K] @ W[N, K]^T in exact int64:
// - If is_i8 == 1: X is int8 [-128..127], W is int8 [-127..127].
// - If is_i8 == 0: X is int16 [-32768..32767] split into lo uint8 [0..255] + hi int8 [-128..127].
// Flushes float32 matrix-core accumulators to int64 every 16 tiles (512 cols):
// worst-case partial sum (with int8 -128) = 512 * 255 * 128 = 16,711,680 < 16,777,216 = 2^24 (margin 65,536; max exact chunk = 514 cols) -> ZERO ULP ROUNDING!
kernel void exact_int_gemm_simd(
    device const uchar* X_raw   [[buffer(0)]],
    device const char*  W_i8    [[buffer(1)]],
    device long*        C_i64   [[buffer(2)]],
    constant GemmParams& p      [[buffer(3)]],
    uint tid                    [[thread_index_in_threadgroup]],
    uint sg_id                  [[simdgroup_index_in_threadgroup]],
    uint sg_lane                [[thread_index_in_simdgroup]],
    uint2 tgid                  [[threadgroup_position_in_grid]])
{
    threadgroup float A_lo[32][36];
    threadgroup float A_hi[32][36];
    threadgroup float Bt_smem[32][68];
    threadgroup float C_scratch[4][64];

    const uint m0 = tgid.y * 32U;
    const uint n0 = tgid.x * 64U;
    const uint M = p.M, K = p.K, N = p.N;
    const bool i8_mode = (p.is_i8 != 0U);

    device const char* X_i8 = reinterpret_cast<device const char*>(X_raw);
    device const ushort* X_u16 = reinterpret_cast<device const ushort*>(X_raw);

    simdgroup_float8x8 acc_lo[4][2];
    simdgroup_float8x8 acc_hi[4][2];
    long i64_acc[16];
    for (uint i = 0; i < 16U; ++i) i64_acc[i] = 0L;
    for (uint r = 0; r < 4U; ++r) {
        for (uint c = 0; c < 2U; ++c) {
            acc_lo[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);
            if (!i8_mode) {
                acc_hi[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);
            }
        }
    }

    const uint num_tiles = (K + 31U) >> 5;
    for (uint t = 0; t < num_tiles; ++t) {
        const uint k0 = t << 5;

        // Cooperative load of X [32, 32]
        for (uint idx = tid; idx < 1024U; idx += 128U) {
            uint r_loc = idx >> 5;
            uint k_loc = idx & 31U;
            uint gm = m0 + r_loc;
            uint gk = k0 + k_loc;
            if (gm < M && gk < K) {
                ulong x_off = (ulong)gm * (ulong)K + (ulong)gk;
                if (i8_mode) {
                    A_lo[r_loc][k_loc] = (float)X_i8[x_off];
                } else {
                    ushort u = X_u16[x_off];
                    short s_val = as_type<short>(u);
                    A_lo[r_loc][k_loc] = (float)(u & 0xFFU);
                    A_hi[r_loc][k_loc] = (float)(s_val >> 8);
                }
            } else {
                A_lo[r_loc][k_loc] = 0.0f;
                if (!i8_mode) A_hi[r_loc][k_loc] = 0.0f;
            }
        }

        // Coalesced load of W [64, 32] -> Bt_smem [32, 64]
        for (uint idx = tid; idx < 2048U; idx += 128U) {
            uint n_loc = idx >> 5;
            uint k_loc = idx & 31U;
            uint gn = n0 + n_loc;
            uint gk = k0 + k_loc;
            Bt_smem[k_loc][n_loc] = (gn < N && gk < K)
                ? (float)W_i8[(ulong)gn * (ulong)K + (ulong)gk]
                : 0.0f;
        }

        threadgroup_barrier(mem_flags::mem_threadgroup);

        for (uint ks = 0; ks < 32U; ks += 8U) {
            simdgroup_float8x8 fragB0, fragB1;
            simdgroup_load(fragB0, &Bt_smem[ks][sg_id * 16U], 68);
            simdgroup_load(fragB1, &Bt_smem[ks][sg_id * 16U + 8U], 68);
            for (uint r = 0; r < 4U; ++r) {
                simdgroup_float8x8 fragA_lo;
                simdgroup_load(fragA_lo, &A_lo[r * 8U][ks], 36);
                simdgroup_multiply_accumulate(acc_lo[r][0], fragA_lo, fragB0, acc_lo[r][0]);
                simdgroup_multiply_accumulate(acc_lo[r][1], fragA_lo, fragB1, acc_lo[r][1]);
                if (!i8_mode) {
                    simdgroup_float8x8 fragA_hi;
                    simdgroup_load(fragA_hi, &A_hi[r * 8U][ks], 36);
                    simdgroup_multiply_accumulate(acc_hi[r][0], fragA_hi, fragB0, acc_hi[r][0]);
                    simdgroup_multiply_accumulate(acc_hi[r][1], fragA_hi, fragB1, acc_hi[r][1]);
                }
            }
        }

        // Flush exact integer float32 sums (< 2^24) into int64 every 16 tiles (512 cols) or at end
        if (((t + 1U) & 15U) == 0U || (t + 1U) == num_tiles) {
            for (uint r = 0; r < 4U; ++r) {
                for (uint c = 0; c < 2U; ++c) {
                    uint base_i = (r * 2U + c) * 2U;
                    simdgroup_store(acc_lo[r][c], &C_scratch[sg_id][0], 8);
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    long lo0 = (long)C_scratch[sg_id][sg_lane];
                    long lo1 = (long)C_scratch[sg_id][sg_lane + 32U];
                    acc_lo[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);
                    if (!i8_mode) {
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        simdgroup_store(acc_hi[r][c], &C_scratch[sg_id][0], 8);
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        long hi0 = (long)C_scratch[sg_id][sg_lane];
                        long hi1 = (long)C_scratch[sg_id][sg_lane + 32U];
                        acc_hi[r][c] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);
                        i64_acc[base_i + 0U] += hi0 * 256L + lo0;
                        i64_acc[base_i + 1U] += hi1 * 256L + lo1;
                    } else {
                        i64_acc[base_i + 0U] += lo0;
                        i64_acc[base_i + 1U] += lo1;
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                }
            }
        }

        threadgroup_barrier(mem_flags::mem_threadgroup);
    }

    // Write exact int64 results to C_i64 [M, N]
    const uint row_in_8_0 = sg_lane >> 3;
    const uint row_in_8_1 = row_in_8_0 + 4U;
    const uint col_in_8   = sg_lane & 7U;
    for (uint r = 0; r < 4U; ++r) {
        for (uint c = 0; c < 2U; ++c) {
            uint base_i = (r * 2U + c) * 2U;
            uint gn = n0 + sg_id * 16U + c * 8U + col_in_8;
            if (gn < N) {
                uint gm0 = m0 + r * 8U + row_in_8_0;
                uint gm1 = m0 + r * 8U + row_in_8_1;
                if (gm0 < M) C_i64[(ulong)gm0 * (ulong)N + (ulong)gn] = i64_acc[base_i + 0U];
                if (gm1 < M) C_i64[(ulong)gm1 * (ulong)N + (ulong)gn] = i64_acc[base_i + 1U];
            }
        }
    }
}

// Lightweight FP16 RMSNorm + SwiGLU elementwise kernel for realistic GPU FP16 Llama-3-8B baseline
kernel void fp16_rmsnorm_rows(
    device const half* x [[buffer(0)]],
    device half* y       [[buffer(1)]],
    constant uint& D     [[buffer(2)]],
    uint row             [[threadgroup_position_in_grid]],
    uint lid             [[thread_position_in_threadgroup]])
{
    threadgroup float partial[256];
    float ss = 0.0f;
    ulong base = (ulong)row * (ulong)D;
    for (uint i = lid; i < D; i += 256U) {
        float v = (float)x[base + i];
        ss += v * v;
    }
    partial[lid] = ss;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint stride = 128U; stride > 0U; stride >>= 1U) {
        if (lid < stride) partial[lid] += partial[lid + stride];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    float inv = rsqrt(partial[0] / (float)D + 1e-5f);
    for (uint i = lid; i < D; i += 256U) {
        y[base + i] = (half)((float)x[base + i] * inv);
    }
}

kernel void fp16_swiglu(
    device const half* gate [[buffer(0)]],
    device const half* up   [[buffer(1)]],
    device half* out        [[buffer(2)]],
    constant uint& total    [[buffer(3)]],
    uint gid                [[thread_position_in_grid]])
{
    if (gid >= total) return;
    float g = (float)gate[gid];
    float s = g / (1.0f + exp(-g));
    out[gid] = (half)(s * (float)up[gid]);
}
)MSL";

struct WeightSlot {
    id<MTLBuffer> buf = nil;
    uint32_t N = 0;
    uint32_t K = 0;
};

static id<MTLDevice> g_dev = nil;
static id<MTLCommandQueue> g_queue = nil;
static id<MTLComputePipelineState> g_pso_gemm = nil;
static id<MTLComputePipelineState> g_pso_fp16_norm = nil;
static id<MTLComputePipelineState> g_pso_fp16_swiglu = nil;
static std::vector<WeightSlot> g_slots;
static id<MTLBuffer> g_x_buf = nil;
static id<MTLBuffer> g_out_bufs[3] = {nil, nil, nil};
static size_t g_out_cap[3] = {0, 0, 0};

extern "C" {

int zk60_metal_init(char* dev_name_out, int max_len) {
    @autoreleasepool {
        g_dev = MTLCreateSystemDefaultDevice();
        if (!g_dev) return -1;
        if (dev_name_out && max_len > 0) {
            snprintf(dev_name_out, (size_t)max_len, "%s", [[g_dev name] UTF8String]);
        }
        NSError* err = nil;
        MTLCompileOptions* opts = [[MTLCompileOptions alloc] init];
        opts.languageVersion = MTLLanguageVersion3_1;
        id<MTLLibrary> lib = [g_dev newLibraryWithSource:[NSString stringWithUTF8String:kExactIntGemmMSL]
                                                 options:opts error:&err];
        if (!lib) {
            fprintf(stderr, "Metal compile err: %s\n", [[err localizedDescription] UTF8String]);
            return -2;
        }
        id<MTLFunction> fn1 = [lib newFunctionWithName:@"exact_int_gemm_simd"];
        id<MTLFunction> fn2 = [lib newFunctionWithName:@"fp16_rmsnorm_rows"];
        id<MTLFunction> fn3 = [lib newFunctionWithName:@"fp16_swiglu"];
        if (!fn1 || !fn2 || !fn3) return -3;
        g_pso_gemm = [g_dev newComputePipelineStateWithFunction:fn1 error:&err];
        g_pso_fp16_norm = [g_dev newComputePipelineStateWithFunction:fn2 error:&err];
        g_pso_fp16_swiglu = [g_dev newComputePipelineStateWithFunction:fn3 error:&err];
        if (!g_pso_gemm || !g_pso_fp16_norm || !g_pso_fp16_swiglu) return -4;
        g_queue = [g_dev newCommandQueue];
        g_slots.resize(256);
        // Max X size: 256 * 14336 * 2 bytes = 7.34 MB
        g_x_buf = [g_dev newBufferWithLength:(256ULL * 14336ULL * 2ULL) options:MTLResourceStorageModeShared];
        // Pre-size output buffers: slot 0 up to [128, 128256] int64 (~131.3 MB), slots 1..2 up to [128, 14336] int64
        g_out_cap[0] = 128ULL * 128256ULL * sizeof(int64_t);
        g_out_cap[1] = 128ULL * 14336ULL * sizeof(int64_t);
        g_out_cap[2] = 128ULL * 14336ULL * sizeof(int64_t);
        for (int i = 0; i < 3; ++i) {
            g_out_bufs[i] = [g_dev newBufferWithLength:g_out_cap[i] options:MTLResourceStorageModeShared];
        }
        return 0;
    }
}

int zk60_metal_register_weight(int slot_id, const int8_t* data, uint32_t N, uint32_t K) {
    @autoreleasepool {
        if (slot_id < 0) return -1;
        if ((size_t)slot_id >= g_slots.size()) g_slots.resize((size_t)slot_id + 16);
        size_t nbytes = (size_t)N * (size_t)K;
        id<MTLBuffer> b = [g_dev newBufferWithBytes:data length:nbytes options:MTLResourceStorageModeShared];
        if (!b) return -2;
        g_slots[(size_t)slot_id].buf = b;
        g_slots[(size_t)slot_id].N = N;
        g_slots[(size_t)slot_id].K = K;
        return 0;
    }
}

void zk60_metal_release_weights() {
    @autoreleasepool {
        for (auto& s : g_slots) s.buf = nil;
        g_slots.clear();
    }
}

double zk60_metal_gemm_batch(
    const void* x_ptr, int is_i8, uint32_t M, uint32_t K,
    const int* slot_ids, int num_slots, int64_t** out_ptrs)
{
    @autoreleasepool {
        if (num_slots <= 0 || num_slots > 3) return -1.0;
        size_t x_bytes = (size_t)M * (size_t)K * (is_i8 ? 1ULL : 2ULL);
        memcpy([g_x_buf contents], x_ptr, x_bytes);

        id<MTLCommandBuffer> cb = [g_queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:g_pso_gemm];
        [enc setBuffer:g_x_buf offset:0 atIndex:0];

        for (int i = 0; i < num_slots; ++i) {
            const WeightSlot& ws = g_slots[(size_t)slot_ids[i]];
            uint32_t params[4] = {M, K, ws.N, (uint32_t)(is_i8 ? 1 : 0)};
            [enc setBuffer:ws.buf offset:0 atIndex:1];
            [enc setBuffer:g_out_bufs[i] offset:0 atIndex:2];
            [enc setBytes:params length:sizeof(params) atIndex:3];
            uint32_t gridX = (ws.N + 63U) / 64U;
            uint32_t gridY = (M + 31U) / 32U;
            [enc dispatchThreadgroups:MTLSizeMake(gridX, gridY, 1)
                threadsPerThreadgroup:MTLSizeMake(128, 1, 1)];
        }
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        if ([cb status] != MTLCommandBufferStatusCompleted) {
            fprintf(stderr, "Metal int gemm failed!\n");
            return -2.0;
        }
        for (int i = 0; i < num_slots; ++i) {
            const WeightSlot& ws = g_slots[(size_t)slot_ids[i]];
            size_t out_bytes = (size_t)M * (size_t)ws.N * sizeof(int64_t);
            memcpy(out_ptrs[i], [g_out_bufs[i] contents], out_bytes);
        }
        return ([cb GPUEndTime] - [cb GPUStartTime]) * 1000.0;
    }
}

// Cache-realistic native M3 Ultra GPU float16 32-layer + 128,256-vocab Llama-3-8B forward benchmark!
// Cycles 6 distinct 436 MB float16 layer weight sets (2.62 GB > 13x M3 Ultra SLC) across 32 layers + full 1.05 GB FP16 LM head
// in a single command buffer per forward pass so every DRAM read, MPSMatrixMultiplication, RMSNorm, attention, and SwiGLU is measured!
double zk60_metal_bench_fp16_llama8b(uint32_t T, int warmup, int iters, double* out_wall_ms) {
    @autoreleasepool {
        const uint32_t D = 4096, KV = 1024, F = 14336, V = 128256, H = 32, DH = 128;
        const int RING = 6; // 6 * 436 MB = 2.62 GB > SLC cache, exact DRAM streaming behavior of 32 distinct layers!
        struct FP16LayerBufs {
            id<MTLBuffer> wq, wk, wv, wo, wg, wu, wd;
            MPSMatrix *mq, *mk, *mv, *mo, *mg, *mu, *md;
        };
        std::vector<FP16LayerBufs> ring(RING);
        auto mkMat = [&](uint32_t rows, uint32_t cols, __strong id<MTLBuffer>* b_out) -> MPSMatrix* {
            size_t bytes = (size_t)rows * (size_t)cols * 2ULL;
            id<MTLBuffer> b = [g_dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
            *b_out = b;
            uint16_t* p = (uint16_t*)[b contents];
            // Initialize to valid non-zero FP16 numbers (~0.01 = 0x211F)
            for (size_t i = 0; i < (size_t)rows * cols; i += 64) p[i] = 0x211FU;
            MPSMatrixDescriptor* desc = [MPSMatrixDescriptor matrixDescriptorWithRows:rows columns:cols rowBytes:cols*2 dataType:MPSDataTypeFloat16];
            return [[MPSMatrix alloc] initWithBuffer:b descriptor:desc];
        };
        for (int r = 0; r < RING; ++r) {
            ring[r].mq = mkMat(D, D, &ring[r].wq);
            ring[r].mk = mkMat(KV, D, &ring[r].wk);
            ring[r].mv = mkMat(KV, D, &ring[r].wv);
            ring[r].mo = mkMat(D, D, &ring[r].wo);
            ring[r].mg = mkMat(F, D, &ring[r].wg);
            ring[r].mu = mkMat(F, D, &ring[r].wu);
            ring[r].md = mkMat(D, F, &ring[r].wd);
        }
        id<MTLBuffer> bHead = nil;
        MPSMatrix* mHead = mkMat(V, D, &bHead);

        id<MTLBuffer> bx = nil, by = nil, bq = nil, bk = nil, bv = nil, bs = nil;
        id<MTLBuffer> bo = nil, bao = nil, bg = nil, bu = nil, bh = nil, blogits = nil;
        MPSMatrix* mx      = mkMat(T, D, &bx);
        MPSMatrix* my      = mkMat(T, D, &by);
        MPSMatrix* mq_act  = mkMat(T, D, &bq);
        MPSMatrix* mk_act  = mkMat(T, KV, &bk);
        MPSMatrix* mv_act  = mkMat(T, KV, &bv);
        MPSMatrix* ms_act  = mkMat(H * T, T, &bs);
        MPSMatrix* mo_act  = mkMat(T, D, &bo);
        MPSMatrix* mao_act = mkMat(T, D, &bao);
        MPSMatrix* mg_act  = mkMat(T, F, &bg);
        MPSMatrix* mu_act  = mkMat(T, F, &bu);
        MPSMatrix* mh_act  = mkMat(T, F, &bh);
        MPSMatrix* mlogits = mkMat(T, V, &blogits);

        MPSMatrixMultiplication* mm_dd = [[MPSMatrixMultiplication alloc] initWithDevice:g_dev transposeLeft:NO transposeRight:YES resultRows:T resultColumns:D interiorColumns:D alpha:1.0 beta:0.0];
        MPSMatrixMultiplication* mm_dkv = [[MPSMatrixMultiplication alloc] initWithDevice:g_dev transposeLeft:NO transposeRight:YES resultRows:T resultColumns:KV interiorColumns:D alpha:1.0 beta:0.0];
        MPSMatrixMultiplication* mm_df = [[MPSMatrixMultiplication alloc] initWithDevice:g_dev transposeLeft:NO transposeRight:YES resultRows:T resultColumns:F interiorColumns:D alpha:1.0 beta:0.0];
        MPSMatrixMultiplication* mm_fd_res = [[MPSMatrixMultiplication alloc] initWithDevice:g_dev transposeLeft:NO transposeRight:YES resultRows:T resultColumns:D interiorColumns:F alpha:1.0 beta:1.0];
        MPSMatrixMultiplication* mm_dd_res = [[MPSMatrixMultiplication alloc] initWithDevice:g_dev transposeLeft:NO transposeRight:YES resultRows:T resultColumns:D interiorColumns:D alpha:1.0 beta:1.0];
        MPSMatrixMultiplication* mm_score = [[MPSMatrixMultiplication alloc] initWithDevice:g_dev transposeLeft:NO transposeRight:YES resultRows:H*T resultColumns:T interiorColumns:DH alpha:0.088388 beta:0.0];
        MPSMatrixMultiplication* mm_sv = [[MPSMatrixMultiplication alloc] initWithDevice:g_dev transposeLeft:NO transposeRight:NO resultRows:H*T resultColumns:DH interiorColumns:T alpha:1.0 beta:0.0];
        MPSMatrixMultiplication* mm_head = [[MPSMatrixMultiplication alloc] initWithDevice:g_dev transposeLeft:NO transposeRight:YES resultRows:T resultColumns:V interiorColumns:D alpha:1.0 beta:0.0];

        MPSMatrixDescriptor* dQ_ht = [MPSMatrixDescriptor matrixDescriptorWithRows:H*T columns:DH rowBytes:DH*2 dataType:MPSDataTypeFloat16];
        MPSMatrixDescriptor* dK_t  = [MPSMatrixDescriptor matrixDescriptorWithRows:T columns:DH rowBytes:DH*2 dataType:MPSDataTypeFloat16];
        MPSMatrix* mQ_ht = [[MPSMatrix alloc] initWithBuffer:bq descriptor:dQ_ht];
        MPSMatrix* mK_t  = [[MPSMatrix alloc] initWithBuffer:bk descriptor:dK_t];
        MPSMatrix* mV_t  = [[MPSMatrix alloc] initWithBuffer:bv descriptor:dK_t];
        MPSMatrix* mO_ht = [[MPSMatrix alloc] initWithBuffer:bo descriptor:dQ_ht];

        auto run_once = [&](double* wall_out) -> double {
            auto t0 = std::chrono::steady_clock::now();
            id<MTLCommandBuffer> cb = [g_queue commandBuffer];
            for (int l = 0; l < 32; ++l) {
                const auto& lw = ring[l % RING];
                {
                    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                    uint32_t d_arg = D;
                    [enc setComputePipelineState:g_pso_fp16_norm];
                    [enc setBuffer:bx offset:0 atIndex:0];
                    [enc setBuffer:by offset:0 atIndex:1];
                    [enc setBytes:&d_arg length:4 atIndex:2];
                    [enc dispatchThreadgroups:MTLSizeMake(T, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                    [enc endEncoding];
                }
                [mm_dd encodeToCommandBuffer:cb leftMatrix:my rightMatrix:lw.mq resultMatrix:mq_act];
                [mm_dkv encodeToCommandBuffer:cb leftMatrix:my rightMatrix:lw.mk resultMatrix:mk_act];
                [mm_dkv encodeToCommandBuffer:cb leftMatrix:my rightMatrix:lw.mv resultMatrix:mv_act];
                [mm_score encodeToCommandBuffer:cb leftMatrix:mQ_ht rightMatrix:mK_t resultMatrix:ms_act];
                [mm_sv encodeToCommandBuffer:cb leftMatrix:ms_act rightMatrix:mV_t resultMatrix:mO_ht];
                [mm_dd_res encodeToCommandBuffer:cb leftMatrix:mo_act rightMatrix:lw.mo resultMatrix:mx];
                {
                    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                    uint32_t d_arg = D;
                    [enc setComputePipelineState:g_pso_fp16_norm];
                    [enc setBuffer:bx offset:0 atIndex:0];
                    [enc setBuffer:by offset:0 atIndex:1];
                    [enc setBytes:&d_arg length:4 atIndex:2];
                    [enc dispatchThreadgroups:MTLSizeMake(T, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                    [enc endEncoding];
                }
                [mm_df encodeToCommandBuffer:cb leftMatrix:my rightMatrix:lw.mg resultMatrix:mg_act];
                [mm_df encodeToCommandBuffer:cb leftMatrix:my rightMatrix:lw.mu resultMatrix:mu_act];
                {
                    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                    uint32_t tf = T * F;
                    [enc setComputePipelineState:g_pso_fp16_swiglu];
                    [enc setBuffer:bg offset:0 atIndex:0];
                    [enc setBuffer:bu offset:0 atIndex:1];
                    [enc setBuffer:bh offset:0 atIndex:2];
                    [enc setBytes:&tf length:4 atIndex:3];
                    [enc dispatchThreads:MTLSizeMake(tf, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                    [enc endEncoding];
                }
                [mm_fd_res encodeToCommandBuffer:cb leftMatrix:mh_act rightMatrix:lw.md resultMatrix:mx];
            }
            {
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                uint32_t d_arg = D;
                [enc setComputePipelineState:g_pso_fp16_norm];
                [enc setBuffer:bx offset:0 atIndex:0];
                [enc setBuffer:by offset:0 atIndex:1];
                [enc setBytes:&d_arg length:4 atIndex:2];
                [enc dispatchThreadgroups:MTLSizeMake(T, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                [enc endEncoding];
            }
            [mm_head encodeToCommandBuffer:cb leftMatrix:my rightMatrix:mHead resultMatrix:mlogits];
            [cb commit];
            [cb waitUntilCompleted];
            auto t1 = std::chrono::steady_clock::now();
            if (wall_out) *wall_out = std::chrono::duration<double, std::milli>(t1 - t0).count();
            return ([cb GPUEndTime] - [cb GPUStartTime]) * 1000.0;
        };

        double dummy = 0;
        for (int i = 0; i < warmup; ++i) run_once(&dummy);
        double gpu_sum = 0.0, wall_sum = 0.0;
        for (int i = 0; i < iters; ++i) {
            double w = 0.0;
            gpu_sum += run_once(&w);
            wall_sum += w;
        }
        if (out_wall_ms) *out_wall_ms = wall_sum / iters;
        return gpu_sum / iters;
    }
}

} // extern "C"
