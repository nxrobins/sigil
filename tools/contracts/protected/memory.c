// Darwin arm64 only. XNU's POSIX_SPAWN_SETEXEC applies both fatal
// footprint limits to this same PID before the worker reads any input.
// posix_spawnattr_setjetsam_ext is a private, version-dependent interface.
// See Apple's xnu bsd/sys/spawn_internal.h and bsd/kern/kern_exec.c.
// Require both the host qualification test and the kernel readback.
#include <crt_externs.h>
#include <limits.h>
#include <mach/mach.h>
#include <mach-o/dyld.h>
#include <spawn.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if !defined(__APPLE__) || !defined(__arm64__)
#error Darwin arm64 only
#endif

extern int posix_spawnattr_setjetsam_ext(posix_spawnattr_t *, short, int,
                                         int, int) __attribute__((weak_import));

enum { ACTIVE_FATAL = 0x04, INACTIVE_FATAL = 0x08, DEFAULT_PRIORITY = -1 };
#define MARKER "SIGIL_G_FOOTPRINT_REEXEC"
#define MIB (UINT64_C(1) << 20)
#define WORKER_MIB 512

// The marker prevents re-exec loops. It is never evidence of enforcement.
// The pinned transport starts with a cleared environment and a private,
// operator-controlled, absolute path to the verified executable.
static int enforce(int mib) {
    task_vm_info_data_t state = {0};
    mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
    if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&state, &count)
            != KERN_SUCCESS || count < TASK_VM_INFO_REV4_COUNT ||
        !state.phys_footprint || state.phys_footprint >= mib * MIB) {
        return 0;
    }
    const char *marker = getenv(MARKER);
    if (marker != NULL) {
        return strcmp(marker, "1") == 0 &&
               state.limit_bytes_remaining == mib * MIB - state.phys_footprint;
    }

    // Never replace an observed smaller limit, including a nonfatal one.
    // A zero remainder is the normal unbounded launch on qualified Macs.
    if ((state.limit_bytes_remaining &&
         state.limit_bytes_remaining < mib * MIB - state.phys_footprint) ||
        !posix_spawnattr_setjetsam_ext) {
        return 0;
    }
    char exe[PATH_MAX];
    uint32_t size = sizeof(exe);
    if (_NSGetExecutablePath(exe, &size) != 0 || exe[0] != '/') {
        return 0;
    }
    char *const env[] = {MARKER "=1", "RAYON_NUM_THREADS=1",
                         "SIGIL_Z3_CACHE=off", NULL};
    posix_spawnattr_t attr;
    if (posix_spawnattr_init(&attr) != 0) {
        return 0;
    }
    if (posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETEXEC) == 0 &&
        posix_spawnattr_setjetsam_ext(&attr, ACTIVE_FATAL | INACTIVE_FATAL,
                                     DEFAULT_PRIORITY, mib, mib) == 0) {
        // Success replaces this process image. Any return is failure.
        (void)posix_spawn(NULL, exe, NULL, &attr, *_NSGetArgv(), env);
    }
    posix_spawnattr_destroy(&attr);
    return 0;
}

int sigil_worker_memory(void) {
    return enforce(WORKER_MIB);
}
