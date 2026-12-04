
// Timing control L only. An unrelated 5,280-byte AArch64 text payload.
// Nothing in the former P sources calls this or reads the anchor. Avoid even
// an opt-in runtime branch. The link-side no_dead_strip directive is needed
// in addition to Rust's object-side #[used] on this Darwin experiment.
#[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
#[inline(never)]
#[no_mangle]
extern "C" fn zk60_t5_layout_control_never() {
    // No inputs, memory access, stack access, flags or observable side effects.
    unsafe {
        core::arch::asm!(
            ".rept 1319",
            "nop",
            ".endr",
            options(nomem, nostack, preserves_flags),
        );
    }
}

#[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
#[used]
#[no_mangle]
static zk60_t5_layout_control_keep: extern "C" fn() = zk60_t5_layout_control_never;

#[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
core::arch::global_asm!(".no_dead_strip _zk60_t5_layout_control_keep");
