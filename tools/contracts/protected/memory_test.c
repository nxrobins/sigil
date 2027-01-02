// Qualification-only child. Link none of the test modes into the worker.
#include "memory.c"
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc != 2) {
        return 2;
    }
    if (strcmp(argv[1], "worker") == 0) {
        if (!sigil_worker_memory()) {
            return 3;
        }
        printf("%d %d %d\n", getpid(), getpgrp(), WORKER_MIB);
        return 0;
    }
    if (strcmp(argv[1], "mismatch") == 0) {
        if (!enforce(64)) {
            return 4;
        }
        return sigil_worker_memory() ? 5 : 0;
    }
    if (strcmp(argv[1], "smaller") == 0) {
        if (!enforce(32) || unsetenv(MARKER) != 0) {
            return 4;
        }
        return sigil_worker_memory() ? 5 : 0;
    }
    int cap;
    size_t length;
    if (strcmp(argv[1], "lower") == 0 || strcmp(argv[1], "higher") == 0) {
        cap = strcmp(argv[1], "lower") == 0 ? 32 : 64;
        length = 48 * MIB;
    } else if (strcmp(argv[1], "production") == 0 ||
               strcmp(argv[1], "control") == 0) {
        cap = strcmp(argv[1], "production") == 0 ? WORKER_MIB : 544;
        length = 528 * MIB;
    } else {
        return 2;
    }
    if (!(cap == WORKER_MIB ? sigil_worker_memory() : enforce(cap))) {
        return 6;
    }
    volatile unsigned char *p = mmap(NULL, length, PROT_READ | PROT_WRITE,
                                     MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p == MAP_FAILED) {
        return 7;
    }
    printf("enforced %d MiB\n", cap);
    fflush(stdout);
    for (size_t i = 0; i < length; i += 16384) {
        p[i] = 0x5a;
    }
    usleep(200000);
    return p[length - 16384] == 0x5a ? 0 : 8;
}
