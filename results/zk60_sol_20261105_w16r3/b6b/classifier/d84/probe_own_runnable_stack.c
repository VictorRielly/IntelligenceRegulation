/* Darwin arm64 capability check, not a runtime profiler or a prover fixture.
 * Samples only two pthreads created by this executable. Outputs no addresses.
 */
#include <assert.h>
#include <dlfcn.h>
#include <mach/arm/thread_status.h>
#include <mach/mach.h>
#include <mach/mach_vm.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

static atomic_bool stop = false, spinning = false, parking = false;
static pthread_mutex_t mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t cv = PTHREAD_COND_INITIALIZER;

__attribute__((noinline)) void zk60_probe_hot_leaf(void) {
    atomic_store(&spinning, true);
    while (!atomic_load_explicit(&stop, memory_order_relaxed)) {
        __asm__ volatile("nop" ::: "memory");
    }
}

__attribute__((noinline)) void zk60_probe_hot_parent(void) {
    zk60_probe_hot_leaf();
}

static void *hot_worker(void *unused) {
    (void) unused;
    zk60_probe_hot_parent();
    return NULL;
}

static void *parked_worker(void *unused) {
    (void) unused;
    assert(pthread_mutex_lock(&mutex) == 0);
    atomic_store(&parking, true);
    while (!atomic_load(&stop)) assert(pthread_cond_wait(&cv, &mutex) == 0);
    assert(pthread_mutex_unlock(&mutex) == 0);
    return NULL;
}

static bool named(uintptr_t address, const char *name) {
    Dl_info d;
    return address != 0 && dladdr((const void *)address, &d) && d.dli_sname && !strcmp(d.dli_sname, name);
}

static int state_of(thread_act_t target) {
    thread_basic_info_data_t info;
    mach_msg_type_number_t count = THREAD_BASIC_INFO_COUNT;
    kern_return_t code = thread_info(target, THREAD_BASIC_INFO, (thread_info_t)&info, &count);
    return code == KERN_SUCCESS && count == THREAD_BASIC_INFO_COUNT ? info.run_state : -1;
}

static bool read_frame(uintptr_t fp, uintptr_t lo, uintptr_t hi, uintptr_t frame[2]) {
    mach_vm_size_t used = 0;
    if (fp < lo || fp > hi - 2*sizeof(uintptr_t) || fp % 16 != 0) return false;
    return mach_vm_read_overwrite(mach_task_self(), fp, 2*sizeof(uintptr_t), (mach_vm_address_t)frame, &used)
        == KERN_SUCCESS && used == 2*sizeof(uintptr_t);
}

static bool own_hot_stack(pthread_t tid, bool *hot_pc, bool *hot_parent) {
    uintptr_t hi = (uintptr_t)pthread_get_stackaddr_np(tid);
    uintptr_t lo = hi - pthread_get_stacksize_np(tid);
    thread_act_t target = pthread_mach_thread_np(tid);
    if (state_of(target) != TH_STATE_RUNNING || thread_suspend(target) != KERN_SUCCESS) return false;
    uintptr_t pc = 0, lr = 0, callers[8] = {0};
    arm_thread_state64_t regs;
    mach_msg_type_number_t count = ARM_THREAD_STATE64_COUNT;
    if (thread_get_state(target, ARM_THREAD_STATE64, (thread_state_t)&regs, &count) == KERN_SUCCESS &&
        count == ARM_THREAD_STATE64_COUNT) {
        arm_thread_state64_ptrauth_strip(regs);
        pc = arm_thread_state64_get_pc(regs);
        lr = arm_thread_state64_get_lr(regs);
        uintptr_t fp = arm_thread_state64_get_fp(regs);
        for (size_t i = 0; i < sizeof(callers)/sizeof(*callers); ++i) {
            uintptr_t frame[2];
            if (!read_frame(fp, lo, hi, frame)) break;
            callers[i] = frame[1];
            if (frame[0] <= fp) break;
            fp = frame[0];
        }
    }
    /* Never enter the loader or reporting code while the target is stopped. */
    assert(thread_resume(target) == KERN_SUCCESS);
    *hot_pc = named(pc, "zk60_probe_hot_leaf");
    *hot_parent = named(lr, "zk60_probe_hot_parent");
    for (size_t i = 0; i < sizeof(callers)/sizeof(*callers); ++i) {
        *hot_parent |= named(callers[i], "zk60_probe_hot_parent");
    }
    return pc != 0;
}

int main(void) {
    pthread_t hot, parked;
    assert(pthread_create(&hot, NULL, hot_worker, NULL) == 0);
    assert(pthread_create(&parked, NULL, parked_worker, NULL) == 0);
    const struct timespec tick = {0, 2000000};
    for (int i = 0; i < 500 && !(atomic_load(&spinning) && atomic_load(&parking)); ++i) nanosleep(&tick, NULL);
    unsigned stacks = 0, hot_leaves = 0, hot_parents = 0, waiting = 0, mismatches = 0;
    for (int i = 0; i < 35; ++i) {
        bool leaf = false, parent = false;
        stacks += own_hot_stack(hot, &leaf, &parent);
        hot_leaves += leaf;
        hot_parents += leaf && parent;
        int state = state_of(pthread_mach_thread_np(parked));
        waiting += state == TH_STATE_WAITING || state == TH_STATE_UNINTERRUPTIBLE;
        mismatches += state == TH_STATE_RUNNING;
        nanosleep(&tick, NULL);
    }
    assert(pthread_mutex_lock(&mutex) == 0);
    atomic_store(&stop, true);
    assert(pthread_cond_signal(&cv) == 0);
    assert(pthread_mutex_unlock(&mutex) == 0);
    assert(pthread_join(hot, NULL) == 0);
    assert(pthread_join(parked, NULL) == 0);
    printf("{\"observations\":35,\"runnable_register_snapshots\":%u,\"hot_leaves\":%u,\"hot_parent_chains\":%u,"
           "\"blocked_state_samples\":%u,\"parked_marked_running\":%u}\n", stacks, hot_leaves, hot_parents, waiting, mismatches);
    return stacks >= 28 && hot_leaves >= 28 && hot_parents >= 28 && waiting >= 28 && mismatches <= 7 ? 0 : 1;
}
