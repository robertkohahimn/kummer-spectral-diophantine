#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

/*
 * Independent deterministic verifier for Brocard's problem: n! + 1 = m^2
 * Checks all 8 <= n <= N_MAX by verifying that for every n in [8, N_MAX],
 * there is a prime p > N_MAX such that (n! + 1) is a quadratic non-residue mod p.
 * (Since p > N_MAX >= n, p never divides n!, and if n! + 1 = m^2 then n! + 1
 *  must be a quadratic residue mod p.)
 */

#define N_MAX 150000000U
#define NUM_PRIMES 36

static int is_prime_u64(uint64_t n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    if (n % 3 == 0) return n == 3;
    for (uint64_t i = 5; i * i <= n; i += 6) {
        if (n % i == 0 || n % (i + 2) == 0) return 0;
    }
    return 1;
}

/* Global survivor bitset: bit n is 1 if n has NOT yet been eliminated. */
static uint8_t *survivors;
static uint64_t primes[NUM_PRIMES];

/* Worker thread: builds local QR table for prime p, computes which n are QR mod p,
 * and returns a bitset (or directly ANDs into survivors under no-race? Better:
 * each thread computes a bitset of QR-survivors for its assigned primes, then main ANDs them!) */
typedef struct {
    int tid;
    int start_idx;
    int end_idx;
    uint8_t *local_keep;
} thread_arg_t;

static void *worker(void *arg) {
    thread_arg_t *ta = (thread_arg_t *)arg;
    size_t bitset_bytes = (N_MAX + 8) / 8;
    uint8_t *keep = (uint8_t *)malloc(bitset_bytes);
    memset(keep, 0xFF, bitset_bytes);

    /* Max prime size for QR table */
    uint64_t max_p = primes[ta->end_idx - 1];
    size_t qr_bytes = (max_p + 8) / 8;
    uint8_t *qr = (uint8_t *)malloc(qr_bytes);

    for (int idx = ta->start_idx; idx < ta->end_idx; idx++) {
        uint64_t p = primes[idx];
        size_t p_bytes = (p + 8) / 8;
        memset(qr, 0, p_bytes);
        /* Mark all quadratic residues x^2 mod p (including 0) */
        uint64_t half = p / 2;
        for (uint64_t x = 0; x <= half; x++) {
            uint64_t r = (x * x) % p;
            qr[r >> 3] |= (uint8_t)(1U << (r & 7));
        }
        /* Scan n = 1..N_MAX computing f = n! mod p */
        uint64_t f = 1;
        for (uint32_t n = 1; n <= N_MAX; n++) {
            f = (f * n) % p;
            if (n >= 8 && (keep[n >> 3] & (1U << (n & 7)))) {
                uint64_t val = f + 1;
                if (val == p) val = 0;
                if (!(qr[val >> 3] & (1U << (val & 7)))) {
                    keep[n >> 3] &= (uint8_t)~(1U << (n & 7));
                }
            }
        }
    }
    free(qr);
    ta->local_keep = keep;
    return NULL;
}

int main(void) {
    /* Generate NUM_PRIMES consecutive primes > N_MAX */
    int found = 0;
    for (uint64_t c = N_MAX + 1; found < NUM_PRIMES; c++) {
        if (is_prime_u64(c)) {
            primes[found++] = c;
        }
    }
    printf("Testing Brocard's equation n! + 1 = m^2 for 8 <= n <= %u\n", N_MAX);
    printf("Using %d primes from %llu to %llu\n", NUM_PRIMES,
           (unsigned long long)primes[0], (unsigned long long)primes[NUM_PRIMES - 1]);
    fflush(stdout);

    int nthreads = 6;
    pthread_t threads[6];
    thread_arg_t args[6];
    int per = NUM_PRIMES / nthreads;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    for (int t = 0; t < nthreads; t++) {
        args[t].tid = t;
        args[t].start_idx = t * per;
        args[t].end_idx = (t == nthreads - 1) ? NUM_PRIMES : (t + 1) * per;
        args[t].local_keep = NULL;
        pthread_create(&threads[t], NULL, worker, &args[t]);
    }
    for (int t = 0; t < nthreads; t++) {
        pthread_join(threads[t], NULL);
    }

    size_t bitset_bytes = (N_MAX + 8) / 8;
    survivors = (uint8_t *)malloc(bitset_bytes);
    memset(survivors, 0xFF, bitset_bytes);
    for (int t = 0; t < nthreads; t++) {
        for (size_t i = 0; i < bitset_bytes; i++) {
            survivors[i] &= args[t].local_keep[i];
        }
        free(args[t].local_keep);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    uint64_t surv_count = 0;
    for (uint32_t n = 8; n <= N_MAX; n++) {
        if (survivors[n >> 3] & (1U << (n & 7))) {
            printf("SURVIVOR: n = %u\n", n);
            surv_count++;
        }
    }
    printf("Done in %.2f s. Total survivors in [8, %u]: %llu\n",
           elapsed, N_MAX, (unsigned long long)surv_count);

    /* Sanity check: verify n = 4, 5, 7 ARE quadratic residues mod ALL 36 primes! */
    int sanity_ok = 1;
    for (int idx = 0; idx < NUM_PRIMES; idx++) {
        uint64_t p = primes[idx];
        uint64_t f = 1;
        for (uint32_t n = 1; n <= 7; n++) {
            f = (f * n) % p;
            if (n == 4 || n == 5 || n == 7) {
                uint64_t val = (f + 1) % p;
                /* Euler criterion: val^((p-1)/2) mod p == 1 */
                uint64_t base = val, exp = (p - 1) / 2, res = 1;
                while (exp) {
                    if (exp & 1) res = (res * base) % p;
                    base = (base * base) % p;
                    exp >>= 1;
                }
                if (res != 1) {
                    printf("SANITY FAILURE at n=%u, p=%llu\n", n, (unsigned long long)p);
                    sanity_ok = 0;
                }
            }
        }
    }
    printf("Sanity check (n=4,5,7 are QR mod all %d primes): %s\n",
           NUM_PRIMES, sanity_ok ? "PASS" : "FAIL");
    free(survivors);
    return (surv_count == 0 && sanity_ok) ? 0 : 1;
}
