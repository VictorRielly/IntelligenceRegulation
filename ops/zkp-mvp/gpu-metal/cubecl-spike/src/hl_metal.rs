//! hashline's hand-written Metal NTT, dispatched here for the kernel-only timing.
//!
//! The kernels are hashline's own: `metal_kernels.metal` is compiled at run time
//! from hashline's source file, exactly as hashline's `ctx()` does
//! (`new_library_with_source`, default `CompileOptions`). The host side below
//! repeats hashline's `encode_fused` for a plain forward NTT (MODE_COPY, the
//! forward tables, no scale) with its defaults (HL_A27_NTT4 on: r4 = 1;
//! HL_METAL_HEAD_TW on: the compact head table; HL_A27_NTT on: pow2 = 6;
//! 512 threads per threadgroup; head and tail in one compute encoder).
//! hashline exposes no stand-alone NTT entry point: its NTT runs inside
//! `metal_commit`, which the identity check calls through the public API.

use metal::{Buffer, CommandQueue, CompileOptions, ComputePipelineState, Device, MTLResourceOptions, MTLSize};
use std::ffi::c_void;

use crate::cube_ntt::{compact, pow2_exponents, TILE_LOG};
use zkp_core::field::Fp;
use zkp_core::ntt::NttTables;

const SRC: &str = include_str!("../../hashline/src/gpu/metal_kernels.metal");

#[repr(C)]
struct HeadArgs {
    rows: u64,
    log_n: u32,
    log_src: u32,
    mode: u32,
    max_log: u32,
    q: u64,
    scale: u64,
    apply_scale: u32,
    use_hw: u32,
    pow2: u32,
    r4: u32,
}

#[repr(C)]
struct TailArgs {
    rows: u64,
    log_n: u32,
    max_log: u32,
    scale: u64,
    apply_scale: u32,
    r4: u32,
}

pub struct HlMetal {
    pub device: Device,
    queue: CommandQueue,
    head: ComputePipelineState,
    tail: ComputePipelineState,
    hchunk: ComputePipelineState,
    hmerge: ComputePipelineState,
    tw: Buffer,
    hw: Buffer,
    hx: Buffer,
    max_log: u32,
}

fn buf_from<T: Copy>(device: &Device, v: &[T]) -> Buffer {
    device.new_buffer_with_data(
        v.as_ptr() as *const c_void,
        std::mem::size_of_val(v).max(8) as u64,
        MTLResourceOptions::StorageModeShared,
    )
}

/// One run's timings: GPU (GPUEndTime - GPUStartTime of the command buffer) and
/// host wall time from encode to completion, both in seconds.
pub struct Timed {
    pub gpu_s: f64,
    pub wall_s: f64,
}

impl HlMetal {
    pub fn new(ntt: &NttTables) -> Result<HlMetal, String> {
        let device = Device::system_default().ok_or("no Metal device")?;
        let lib = device.new_library_with_source(SRC, &CompileOptions::new()).map_err(|e| format!("metal compile: {e}"))?;
        let mk = |name: &str| -> Result<ComputePipelineState, String> {
            let f = lib.get_function(name, None).map_err(|e| format!("metal function {name}: {e}"))?;
            device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal pipeline {name}: {e}"))
        };
        let head = mk("k_ntt_head")?;
        let tail = mk("k_ntt_tail")?;
        let hchunk = mk("k_hash_chunk")?;
        let hmerge = mk("k_hash_merge")?;
        let (fw, _) = ntt.twiddle_tables();
        let hwv = compact(fw, ntt.max_log);
        let hxv = pow2_exponents(&hwv).ok_or("pow2 exponents missing")?;
        let tw = buf_from(&device, fw);
        let hw = buf_from(&device, &hwv);
        let hx = buf_from(&device, &hxv);
        let queue = device.new_command_queue();
        Ok(HlMetal { device, queue, head, tail, hchunk, hmerge, tw, hw, hx, max_log: ntt.max_log })
    }

    pub fn buffer(&self, data: &[u64]) -> Buffer {
        buf_from(&self.device, data)
    }
    pub fn empty(&self, words: usize) -> Buffer {
        self.device.new_buffer((words * 8) as u64, MTLResourceOptions::StorageModeShared)
    }

    /// hashline's `encode_fused(.., MODE_COPY, forward tables, scale None)`, one
    /// command buffer, waited on.
    pub fn forward(&self, src: &Buffer, dst: &Buffer, rows: u64, log_n: u32) -> Timed {
        let t0 = std::time::Instant::now();
        let cb = self.queue.new_command_buffer();
        let enc = cb.new_compute_command_encoder();
        let l = log_n.min(TILE_LOG);
        let tile = 1u64 << l;
        enc.set_compute_pipeline_state(&self.head);
        enc.set_buffer(0, Some(src), 0);
        enc.set_buffer(1, Some(src), 0);
        enc.set_buffer(2, Some(src), 0);
        enc.set_buffer(3, Some(dst), 0);
        enc.set_buffer(4, Some(&self.tw), 0);
        enc.set_buffer(6, Some(&self.hw), 0);
        enc.set_buffer(7, Some(&self.hx), 0);
        let args = HeadArgs {
            rows, log_n, log_src: log_n, mode: 0, max_log: self.max_log, q: 0, scale: 1, apply_scale: 0, use_hw: 1,
            pow2: l.min(6), r4: 1,
        };
        enc.set_bytes(5, std::mem::size_of::<HeadArgs>() as u64, &args as *const HeadArgs as *const c_void);
        let th = (tile / 4).max(1).min(self.head.max_total_threads_per_threadgroup());
        enc.dispatch_thread_groups(MTLSize::new((1u64 << log_n) / tile, rows, 1), MTLSize::new(th, 1, 1));
        if log_n > TILE_LOG {
            enc.set_compute_pipeline_state(&self.tail);
            enc.set_buffer(0, Some(dst), 0);
            enc.set_buffer(1, Some(&self.tw), 0);
            let ta = TailArgs { rows, log_n, max_log: self.max_log, scale: 1, apply_scale: 0, r4: 1 };
            enc.set_bytes(2, std::mem::size_of::<TailArgs>() as u64, &ta as *const TailArgs as *const c_void);
            let th = ((1u64 << TILE_LOG) / 4).min(self.tail.max_total_threads_per_threadgroup());
            enc.dispatch_thread_groups(MTLSize::new(1u64 << (log_n - TILE_LOG), rows, 1), MTLSize::new(th, 1, 1));
        }
        enc.end_encoding();
        cb.commit();
        cb.wait_until_completed();
        let wall_s = t0.elapsed().as_secs_f64();
        Timed { gpu_s: gpu_span(cb), wall_s }
    }

    /// hashline's `encode_hash` with HL_A28_HASH on (its default), unkeyed
    /// (`key` None) or keyed (`keyed = 1`, the key's 8 little-endian words, as
    /// `commit_impl` builds `HashArgs`): `k_hash_chunk` (64-thread groups, a
    /// (column, chunk) grid), then `k_hash_merge` (dispatch_2d: min(256, max)
    /// threads) when a column has more than one chunk. One command buffer, waited on.
    pub fn leaves(&self, enc_buf: &Buffer, cvs: &Buffer, leaves: &Buffer, rows: u64, nn: u64, key: Option<&[u8; 32]>) -> Timed {
        let t0 = std::time::Instant::now();
        let cb = self.queue.new_command_buffer();
        let enc = cb.new_compute_command_encoder();
        let mut kw = [0u32; 8];
        if let Some(k) = key {
            for (i, w) in kw.iter_mut().enumerate() {
                *w = u32::from_le_bytes([k[4 * i], k[4 * i + 1], k[4 * i + 2], k[4 * i + 3]]);
            }
        }
        let args = HashArgs { rows, nn, keyed: key.is_some() as u32, pad0: 0, key: kw };
        let chunks = (rows * 8).div_ceil(1024);
        enc.set_compute_pipeline_state(&self.hchunk);
        enc.set_buffer(0, Some(enc_buf), 0);
        enc.set_buffer(1, Some(if chunks == 1 { leaves } else { cvs }), 0);
        enc.set_buffer(2, Some(leaves), 0);
        enc.set_bytes(3, std::mem::size_of::<HashArgs>() as u64, &args as *const HashArgs as *const c_void);
        let tg = self.hchunk.max_total_threads_per_threadgroup().min(64).min(nn.max(1));
        enc.dispatch_threads(MTLSize::new(nn, chunks, 1), MTLSize::new(tg, 1, 1));
        if chunks > 1 {
            enc.set_compute_pipeline_state(&self.hmerge);
            enc.set_buffer(0, Some(cvs), 0);
            enc.set_buffer(1, Some(leaves), 0);
            enc.set_bytes(2, std::mem::size_of::<HashArgs>() as u64, &args as *const HashArgs as *const c_void);
            let tg = self.hmerge.max_total_threads_per_threadgroup().min(256).min(nn.max(1));
            enc.dispatch_threads(MTLSize::new(nn, 1, 1), MTLSize::new(tg, 1, 1));
        }
        enc.end_encoding();
        cb.commit();
        cb.wait_until_completed();
        let wall_s = t0.elapsed().as_secs_f64();
        Timed { gpu_s: gpu_span(cb), wall_s }
    }

    pub fn read_u32(buf: &Buffer, words: usize) -> Vec<u32> {
        // SAFETY: a shared buffer of at least `words` u32s, the GPU done with it
        unsafe { std::slice::from_raw_parts(buf.contents() as *const u32, words) }.to_vec()
    }

    pub fn read(buf: &Buffer, words: usize) -> Vec<u64> {
        // SAFETY: a shared buffer of at least `words` u64s, the GPU done with it
        unsafe { std::slice::from_raw_parts(buf.contents() as *const u64, words) }.to_vec()
    }
}

/// GPUEndTime - GPUStartTime of a completed command buffer, in seconds.
fn gpu_span(cb: &metal::CommandBufferRef) -> f64 {
    // SAFETY: both are plain CFTimeInterval properties of MTLCommandBuffer
    unsafe {
        use metal::foreign_types::ForeignTypeRef;
        use objc::{msg_send, sel, sel_impl};
        let p = cb.as_ptr() as *mut objc::runtime::Object;
        let s: f64 = msg_send![p, GPUStartTime];
        let e: f64 = msg_send![p, GPUEndTime];
        e - s
    }
}

#[repr(C)]
struct HashArgs {
    rows: u64,
    nn: u64,
    keyed: u32,
    pad0: u32,
    key: [u32; 8],
}

pub fn fp_to_u64(v: &[Fp]) -> Vec<u64> {
    v.iter().map(|x| x.0).collect()
}
