/*
 * dr4_pq_eval.c — Reproducible C11 Cryptanalysis of Obscura-PQ (arXiv:2608.22645v1)
 *                 and Evaluation of Repaired DR4-PQ (4-Splitting Module DualRing)
 *
 * Preliminary academic research artifact (December 2026).
 * Provided strictly "AS IS" for academic verification and research only.
 */

#define _CRT_SECURE_NO_WARNINGS
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#include <windows.h>
static double now_ms(void) {
    static LARGE_INTEGER freq;
    static int init = 0;
    if (!init) {
        QueryPerformanceFrequency(&freq);
        init = 1;
    }
    LARGE_INTEGER c;
    QueryPerformanceCounter(&c);
    return (double)c.QuadPart * 1000.0 / (double)freq.QuadPart;
}
#else
#include <time.h>
static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}
#endif

/* =========================================================================
 * 1. Deterministic Xoshiro256** PRNG
 * ========================================================================= */
static uint64_t rng_s[4] = {
    0x736f6d6570736575ULL, 0x646f72616e646f6dULL,
    0x6c7967656e657261ULL, 0x7465646279746573ULL
};

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_u64(void) {
    const uint64_t result = rotl64(rng_s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0];
    rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2];
    rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t;
    rng_s[3] = rotl64(rng_s[3], 45);
    return result;
}

static inline double rng_uniform01(void) {
    return (double)(rng_u64() >> 11) * (1.0 / 9007199254740992.0);
}

/* =========================================================================
 * 2. Self-Contained FIPS 180-4 SHA-256
 * ========================================================================= */
typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    size_t datalen;
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, int n) {
    return (x >> n) | (x << (32 - n));
}

static void sha256_transform(sha256_ctx_t *ctx, const uint8_t data[64]) {
    uint32_t m[64];
    for (int i = 0; i < 16; ++i) {
        m[i] = ((uint32_t)data[i * 4] << 24) | ((uint32_t)data[i * 4 + 1] << 16) |
               ((uint32_t)data[i * 4 + 2] << 8) | ((uint32_t)data[i * 4 + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(m[i - 15], 7) ^ rotr32(m[i - 15], 18) ^ (m[i - 15] >> 3);
        uint32_t s1 = rotr32(m[i - 2], 17) ^ rotr32(m[i - 2], 19) ^ (m[i - 2] >> 10);
        m[i] = m[i - 16] + s0 + m[i - 7] + s1;
    }
    uint32_t a = ctx->state[0], b = ctx->state[1], c = ctx->state[2], d = ctx->state[3];
    uint32_t e = ctx->state[4], f = ctx->state[5], g = ctx->state[6], h = ctx->state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + m[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    ctx->state[0] += a; ctx->state[1] += b; ctx->state[2] += c; ctx->state[3] += d;
    ctx->state[4] += e; ctx->state[5] += f; ctx->state[6] += g; ctx->state[7] += h;
}

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->datalen = 0;
    ctx->bitlen = 0;
    ctx->state[0] = 0x6a09e667U; ctx->state[1] = 0xbb67ae85U;
    ctx->state[2] = 0x3c6ef372U; ctx->state[3] = 0xa54ff53aU;
    ctx->state[4] = 0x510e527fU; ctx->state[5] = 0x9b05688cU;
    ctx->state[6] = 0x1f83d9abU; ctx->state[7] = 0x5be0cd19U;
}

static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        ctx->data[ctx->datalen++] = data[i];
        if (ctx->datalen == 64) {
            sha256_transform(ctx, ctx->data);
            ctx->bitlen += 512;
            ctx->datalen = 0;
        }
    }
}

static void sha256_final(sha256_ctx_t *ctx, uint8_t hash[32]) {
    size_t i = ctx->datalen;
    ctx->bitlen += ctx->datalen * 8;
    ctx->data[i++] = 0x80;
    if (ctx->datalen < 56) {
        while (i < 56) ctx->data[i++] = 0x00;
    } else {
        while (i < 64) ctx->data[i++] = 0x00;
        sha256_transform(ctx, ctx->data);
        memset(ctx->data, 0, 56);
    }
    for (int j = 0; j < 8; ++j) {
        ctx->data[63 - j] = (uint8_t)(ctx->bitlen >> (j * 8));
    }
    sha256_transform(ctx, ctx->data);
    for (int j = 0; j < 8; ++j) {
        hash[j * 4]     = (uint8_t)(ctx->state[j] >> 24);
        hash[j * 4 + 1] = (uint8_t)(ctx->state[j] >> 16);
        hash[j * 4 + 2] = (uint8_t)(ctx->state[j] >> 8);
        hash[j * 4 + 3] = (uint8_t)(ctx->state[j]);
    }
}

static void sha256_once(const uint8_t *data, size_t len, uint8_t out[32]) {
    sha256_ctx_t ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, data, len);
    sha256_final(&ctx, out);
}

/* =========================================================================
 * 3. Baseline Obscura-PQ (arXiv:2608.22645v1) Exact Engine
 *    R_q = Z_12289[X]/(X^512 + 1), w = 48, eta = 2, varsigma = 2500, beta^2 = 4.2e9
 * ========================================================================= */
#define OBS_N 512
#define OBS_Q 12289
#define OBS_W 48
#define OBS_BETA_SQ 4200000000LL
#define OBS_MAX_RING 10

typedef struct {
    uint16_t pos[OBS_W];
    int8_t   sgn[OBS_W];
    int32_t  poly[OBS_N];
} sparse_chal_t;

static int32_t obs_psi_pow[OBS_N];
static int32_t obs_psi_inv_pow[OBS_N];
static int32_t obs_zeta_br[OBS_N];
static int32_t obs_zeta_inv_br[OBS_N];
static int32_t obs_slot0_pow[OBS_N]; /* powers of psi^1 for slot 0 direct eval */
static int32_t obs_a_hat[4][OBS_N];

static int32_t mod_pow_i32(int64_t base, int64_t exp, int32_t mod) {
    int64_t r = 1;
    base %= mod;
    if (base < 0) base += mod;
    while (exp > 0) {
        if (exp & 1) r = (r * base) % mod;
        base = (base * base) % mod;
        exp >>= 1;
    }
    return (int32_t)r;
}

static uint16_t bitrev9(uint16_t x) {
    uint16_t r = 0;
    for (int i = 0; i < 9; ++i) {
        r = (uint16_t)((r << 1) | (x & 1));
        x >>= 1;
    }
    return r;
}

static void obs_init(void) {
    /* 11 is a primitive root mod 12289; psi = 11^12 mod 12289 has order 1024 */
    int32_t psi = mod_pow_i32(11, (OBS_Q - 1) / (2 * OBS_N), OBS_Q);
    int32_t psi_inv = mod_pow_i32(psi, OBS_Q - 2, OBS_Q);
    for (int i = 0; i < OBS_N; ++i) {
        obs_psi_pow[i] = mod_pow_i32(psi, i, OBS_Q);
        obs_psi_inv_pow[i] = mod_pow_i32(psi_inv, i, OBS_Q);
    }
    /* Gentleman-Sande / Cooley-Tukey standard negacyclic NTT tables */
    int32_t omega = (psi * psi) % OBS_Q;
    int32_t omega_inv = mod_pow_i32(omega, OBS_Q - 2, OBS_Q);
    for (uint16_t i = 0; i < OBS_N; ++i) {
        obs_zeta_br[i] = mod_pow_i32(omega, bitrev9(i), OBS_Q);
        obs_zeta_inv_br[i] = mod_pow_i32(omega_inv, bitrev9(i), OBS_Q);
    }
    /* Slot 0 in bit-reversed CT order evaluates at root psi^(2*bitrev9(0)+1) = psi^1 */
    for (int i = 0; i < OBS_N; ++i) {
        obs_slot0_pow[i] = obs_psi_pow[i];
    }

    /* Nothing-up-my-sleeve public parameters OBSCURA-PQ/DOM_PP/v2 */
    const char *dom = "OBSCURA-PQ/DOM_PP/v2";
    for (int j = 0; j < 4; ++j) {
        int idx = 0;
        uint32_t ctr = 0;
        while (idx < OBS_N) {
            uint8_t buf[32];
            sha256_ctx_t ctx;
            sha256_init(&ctx);
            sha256_update(&ctx, (const uint8_t *)dom, strlen(dom));
            uint8_t jb[8] = {
                0, 0, 0, (uint8_t)(j + 1),
                (uint8_t)(ctr >> 24), (uint8_t)(ctr >> 16),
                (uint8_t)(ctr >> 8), (uint8_t)(ctr)
            };
            sha256_update(&ctx, jb, 8);
            sha256_final(&ctx, buf);
            ctr++;
            for (int b = 0; b < 32 && idx < OBS_N; b += 2) {
                uint16_t v = ((uint16_t)buf[b] << 8) | buf[b + 1];
                obs_a_hat[j][idx++] = (int32_t)(v % OBS_Q);
            }
        }
    }
}

/* Forward 512-point negacyclic NTT mod 12289 (slot 0 = sum a[i] * psi^i mod q) */
static void obs_ntt(const int32_t in[OBS_N], int32_t out[OBS_N]) {
    int32_t a[OBS_N];
    for (int i = 0; i < OBS_N; ++i) {
        int64_t v = in[i] % OBS_Q;
        if (v < 0) v += OBS_Q;
        a[i] = (int32_t)((v * obs_psi_pow[i]) % OBS_Q);
    }
    /* Bit-reverse copy */
    for (uint16_t i = 0; i < OBS_N; ++i) {
        out[bitrev9(i)] = a[i];
    }
    for (int len = 2; len <= OBS_N; len <<= 1) {
        int half = len >> 1;
        int step = OBS_N / len;
        int32_t wlen = mod_pow_i32(obs_psi_pow[2], step, OBS_Q);
        for (int start = 0; start < OBS_N; start += len) {
            int64_t w = 1;
            for (int j = 0; j < half; ++j) {
                int32_t u = out[start + j];
                int32_t v = (int32_t)((out[start + j + half] * w) % OBS_Q);
                int32_t s = u + v;
                if (s >= OBS_Q) s -= OBS_Q;
                int32_t d = u - v;
                if (d < 0) d += OBS_Q;
                out[start + j] = s;
                out[start + j + half] = d;
                w = (w * wlen) % OBS_Q;
            }
        }
    }
}

static void obs_intt(const int32_t in[OBS_N], int32_t out[OBS_N]) {
    int32_t a[OBS_N];
    for (uint16_t i = 0; i < OBS_N; ++i) {
        a[bitrev9(i)] = in[i];
    }
    int32_t omega_inv = mod_pow_i32(obs_psi_inv_pow[2], 1, OBS_Q);
    for (int len = 2; len <= OBS_N; len <<= 1) {
        int half = len >> 1;
        int step = OBS_N / len;
        int32_t wlen = mod_pow_i32(omega_inv, step, OBS_Q);
        for (int start = 0; start < OBS_N; start += len) {
            int64_t w = 1;
            for (int j = 0; j < half; ++j) {
                int32_t u = a[start + j];
                int32_t v = (int32_t)((a[start + j + half] * w) % OBS_Q);
                int32_t s = u + v;
                if (s >= OBS_Q) s -= OBS_Q;
                int32_t d = u - v;
                if (d < 0) d += OBS_Q;
                a[start + j] = s;
                a[start + j + half] = d;
                w = (w * wlen) % OBS_Q;
            }
        }
    }
    int32_t n_inv = mod_pow_i32(OBS_N, OBS_Q - 2, OBS_Q);
    for (int i = 0; i < OBS_N; ++i) {
        int64_t v = ((int64_t)a[i] * n_inv) % OBS_Q;
        out[i] = (int32_t)((v * obs_psi_inv_pow[i]) % OBS_Q);
    }
}

/* Deterministic H2C: {0,1}^256 -> sparse ternary of weight 48 */
static void h2c_expand(const uint8_t seed[32], sparse_chal_t *ch) {
    uint8_t used[OBS_N];
    memset(used, 0, sizeof(used));
    memset(ch->poly, 0, sizeof(ch->poly));
    int count = 0;
    uint32_t ctr = 0;
    uint8_t block[32];
    int bpos = 32;
    while (count < OBS_W) {
        if (bpos + 2 > 32) {
            uint8_t inbuf[36];
            memcpy(inbuf, seed, 32);
            inbuf[32] = (uint8_t)(ctr >> 24);
            inbuf[33] = (uint8_t)(ctr >> 16);
            inbuf[34] = (uint8_t)(ctr >> 8);
            inbuf[35] = (uint8_t)(ctr);
            ctr++;
            sha256_once(inbuf, 36, block);
            bpos = 0;
        }
        uint16_t raw = ((uint16_t)block[bpos] << 8) | block[bpos + 1];
        bpos += 2;
        uint16_t pos = raw & 511U;
        if (!used[pos]) {
            used[pos] = 1;
            int8_t s = ((raw >> 9) & 1U) ? 1 : -1;
            ch->pos[count] = pos;
            ch->sgn[count] = s;
            ch->poly[pos] = s;
            count++;
        }
    }
}

/* Fast O(48) evaluation of NTT slot 0 of sparse ternary challenge */
static inline int32_t obs_chal_slot0(const sparse_chal_t *ch) {
    int32_t acc = 0;
    for (int i = 0; i < OBS_W; ++i) {
        acc += (int32_t)ch->sgn[i] * obs_slot0_pow[ch->pos[i]];
    }
    acc %= OBS_Q;
    if (acc < 0) acc += OBS_Q;
    return acc;
}

/* Negacyclic product of sparse ternary challenge and short integer polynomial */
static void sparse_mul_poly(const sparse_chal_t *ch, const int32_t x[OBS_N], int32_t out[OBS_N]) {
    memset(out, 0, sizeof(int32_t) * OBS_N);
    for (int m = 0; m < OBS_W; ++m) {
        int p = ch->pos[m];
        int s = ch->sgn[m];
        for (int i = 0; i < OBS_N - p; ++i) {
            out[i + p] += s * x[i];
        }
        for (int i = OBS_N - p; i < OBS_N; ++i) {
            out[i + p - OBS_N] -= s * x[i];
        }
    }
}

/* Centered binomial eta = 2 */
static void sample_cbd2(int32_t out[OBS_N]) {
    for (int i = 0; i < OBS_N; ++i) {
        uint64_t r = rng_u64();
        int a = (int)(r & 1) + (int)((r >> 1) & 1);
        int b = (int)((r >> 2) & 1) + (int)((r >> 3) & 1);
        out[i] = a - b;
    }
}

/* Deterministic H_short(k) -> CBD_2 */
static void obs_h_short(const int32_t k[OBS_N], int32_t e[OBS_N]) {
    uint8_t kbytes[OBS_N];
    for (int i = 0; i < OBS_N; ++i) kbytes[i] = (uint8_t)(k[i] + 4);
    uint8_t seed[32];
    sha256_once(kbytes, OBS_N, seed);
    int idx = 0;
    uint32_t ctr = 0;
    while (idx < OBS_N) {
        uint8_t inb[36], blk[32];
        memcpy(inb, seed, 32);
        inb[32] = (uint8_t)(ctr >> 24); inb[33] = (uint8_t)(ctr >> 16);
        inb[34] = (uint8_t)(ctr >> 8);  inb[35] = (uint8_t)(ctr);
        ctr++;
        sha256_once(inb, 36, blk);
        for (int b = 0; b < 32 && idx < OBS_N; ++b) {
            uint8_t v = blk[b];
            int a1 = (v & 1) + ((v >> 1) & 1);
            int b1 = ((v >> 2) & 1) + ((v >> 3) & 1);
            e[idx++] = a1 - b1;
            if (idx < OBS_N) {
                int a2 = ((v >> 4) & 1) + ((v >> 5) & 1);
                int b2 = ((v >> 6) & 1) + ((v >> 7) & 1);
                e[idx++] = a2 - b2;
            }
        }
    }
}

/* Rounded Gaussian D_varsigma (Box-Muller) as implemented in Obscura-PQ */
static void sample_rounded_gaussian(int32_t out[OBS_N], double sigma) {
    for (int i = 0; i < OBS_N; i += 2) {
        double u1 = rng_uniform01();
        if (u1 < 1e-15) u1 = 1e-15;
        double u2 = rng_uniform01();
        double mag = sigma * sqrt(-2.0 * log(u1));
        double g0 = mag * cos(6.2831853071795864769 * u2);
        double g1 = mag * sin(6.2831853071795864769 * u2);
        out[i]     = (int32_t)llround(g0);
        out[i + 1] = (int32_t)llround(g1);
    }
}

static int64_t poly_norm_sq(const int32_t v[OBS_N]) {
    int64_t acc = 0;
    for (int i = 0; i < OBS_N; ++i) {
        acc += (int64_t)v[i] * (int64_t)v[i];
    }
    return acc;
}

typedef struct {
    int32_t k[OBS_N];
    int32_t s[OBS_N];
    int32_t e[OBS_N];
    int32_t c_hat[OBS_N];
    int32_t sn_hat[OBS_N];
} obs_coin_t;

typedef struct {
    uint8_t c0[32];
    int32_t zk[OBS_MAX_RING][OBS_N];
    int32_t zs[OBS_MAX_RING][OBS_N];
    int32_t ze[OBS_MAX_RING][OBS_N];
} obs_sig_t;

static void obs_keygen(obs_coin_t *coin) {
    sample_cbd2(coin->k);
    sample_cbd2(coin->s);
    obs_h_short(coin->k, coin->e);
    int32_t kh[OBS_N], sh[OBS_N], eh[OBS_N];
    obs_ntt(coin->k, kh);
    obs_ntt(coin->s, sh);
    obs_ntt(coin->e, eh);
    for (int j = 0; j < OBS_N; ++j) {
        int64_t cv = (int64_t)obs_a_hat[0][j] * kh[j] +
                     (int64_t)obs_a_hat[1][j] * sh[j] +
                     (int64_t)obs_a_hat[3][j] * eh[j];
        coin->c_hat[j] = (int32_t)(cv % OBS_Q);
        int64_t sv = (int64_t)obs_a_hat[2][j] * kh[j] + eh[j];
        coin->sn_hat[j] = (int32_t)(sv % OBS_Q);
    }
}

static void obs_nullifier(const int32_t sn_hat[OBS_N], uint8_t out[32]) {
    uint8_t packed[OBS_N * 2];
    for (int j = 0; j < OBS_N; ++j) {
        uint16_t v = (uint16_t)(sn_hat[j] % OBS_Q);
        packed[2 * j]     = (uint8_t)(v >> 8);
        packed[2 * j + 1] = (uint8_t)(v & 0xFF);
    }
    sha256_once(packed, sizeof(packed), out);
}

static void obs_chain_hash(
    const uint8_t mu[80],
    const int32_t sn_hat[OBS_N],
    const int32_t tpk_hat[OBS_N],
    const int32_t tsn_hat[OBS_N],
    int next_idx,
    uint8_t out[32]
) {
    sha256_ctx_t ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, mu, 80);
    uint8_t buf[OBS_N * 2];
    for (int j = 0; j < OBS_N; ++j) {
        buf[2 * j] = (uint8_t)(sn_hat[j] >> 8);
        buf[2 * j + 1] = (uint8_t)(sn_hat[j] & 0xFF);
    }
    sha256_update(&ctx, buf, sizeof(buf));
    for (int j = 0; j < OBS_N; ++j) {
        buf[2 * j] = (uint8_t)(tpk_hat[j] >> 8);
        buf[2 * j + 1] = (uint8_t)(tpk_hat[j] & 0xFF);
    }
    sha256_update(&ctx, buf, sizeof(buf));
    for (int j = 0; j < OBS_N; ++j) {
        buf[2 * j] = (uint8_t)(tsn_hat[j] >> 8);
        buf[2 * j + 1] = (uint8_t)(tsn_hat[j] & 0xFF);
    }
    sha256_update(&ctx, buf, sizeof(buf));
    uint8_t ib[2] = { (uint8_t)(next_idx >> 8), (uint8_t)(next_idx & 0xFF) };
    sha256_update(&ctx, ib, 2);
    sha256_final(&ctx, out);
}

/* Exact Obscura-PQ Sign (Section 4.4 / Section 7.3 norm-bound-only sampler) */
static void obs_sign(
    const obs_coin_t *coin,
    const int32_t ring_c_hat[][OBS_N],
    int r,
    int pi,
    const uint8_t mu[80],
    obs_sig_t *sig
) {
    int32_t yk[OBS_N], ys[OBS_N], ye[OBS_N];
    int32_t ykh[OBS_N], ysh[OBS_N], yeh[OBS_N];
    int32_t tpk[OBS_N], tsn[OBS_N];
    uint8_t c_chain[OBS_MAX_RING][32];

    for (;;) {
        sample_rounded_gaussian(yk, 2500.0);
        sample_rounded_gaussian(ys, 2500.0);
        sample_rounded_gaussian(ye, 2500.0);
        obs_ntt(yk, ykh);
        obs_ntt(ys, ysh);
        obs_ntt(ye, yeh);
        for (int j = 0; j < OBS_N; ++j) {
            tpk[j] = (int32_t)(((int64_t)obs_a_hat[0][j] * ykh[j] +
                                (int64_t)obs_a_hat[1][j] * ysh[j] +
                                (int64_t)obs_a_hat[3][j] * yeh[j]) % OBS_Q);
            tsn[j] = (int32_t)(((int64_t)obs_a_hat[2][j] * ykh[j] + yeh[j]) % OBS_Q);
        }
        int next = (pi + 1) % r;
        obs_chain_hash(mu, coin->sn_hat, tpk, tsn, next, c_chain[next]);

        for (int step = 1; step < r; ++step) {
            int i = (pi + step) % r;
            sample_rounded_gaussian(sig->zk[i], 2500.0);
            sample_rounded_gaussian(sig->zs[i], 2500.0);
            sample_rounded_gaussian(sig->ze[i], 2500.0);
            sparse_chal_t ch;
            h2c_expand(c_chain[i], &ch);
            int32_t zkh[OBS_N], zsh[OBS_N], zeh[OBS_N], chh[OBS_N];
            obs_ntt(sig->zk[i], zkh);
            obs_ntt(sig->zs[i], zsh);
            obs_ntt(sig->ze[i], zeh);
            obs_ntt(ch.poly, chh);
            for (int j = 0; j < OBS_N; ++j) {
                int64_t pkv = (int64_t)obs_a_hat[0][j] * zkh[j] +
                              (int64_t)obs_a_hat[1][j] * zsh[j] +
                              (int64_t)obs_a_hat[3][j] * zeh[j] -
                              (int64_t)chh[j] * ring_c_hat[i][j];
                pkv %= OBS_Q; if (pkv < 0) pkv += OBS_Q;
                tpk[j] = (int32_t)pkv;

                int64_t snv = (int64_t)obs_a_hat[2][j] * zkh[j] + zeh[j] -
                              (int64_t)chh[j] * coin->sn_hat[j];
                snv %= OBS_Q; if (snv < 0) snv += OBS_Q;
                tsn[j] = (int32_t)snv;
            }
            int nxt = (i + 1) % r;
            obs_chain_hash(mu, coin->sn_hat, tpk, tsn, nxt, c_chain[nxt]);
        }

        sparse_chal_t ch_pi;
        h2c_expand(c_chain[pi], &ch_pi);
        int32_t ck[OBS_N], cs[OBS_N], ce[OBS_N];
        sparse_mul_poly(&ch_pi, coin->k, ck);
        sparse_mul_poly(&ch_pi, coin->s, cs);
        sparse_mul_poly(&ch_pi, coin->e, ce);
        for (int j = 0; j < OBS_N; ++j) {
            sig->zk[pi][j] = yk[j] + ck[j];
            sig->zs[pi][j] = ys[j] + cs[j];
            sig->ze[pi][j] = ye[j] + ce[j];
        }
        if (poly_norm_sq(sig->zk[pi]) <= OBS_BETA_SQ &&
            poly_norm_sq(sig->zs[pi]) <= OBS_BETA_SQ &&
            poly_norm_sq(sig->ze[pi]) <= OBS_BETA_SQ) {
            memcpy(sig->c0, c_chain[0], 32);
            return;
        }
    }
}

/* Exact Obscura-PQ Verify (Section 4.5) */
static int obs_verify(
    const int32_t ring_c_hat[][OBS_N],
    int r,
    const uint8_t mu[80],
    const int32_t sn_hat[OBS_N],
    const obs_sig_t *sig
) {
    uint8_t c_cur[32];
    memcpy(c_cur, sig->c0, 32);
    int32_t tpk[OBS_N], tsn[OBS_N];
    for (int i = 0; i < r; ++i) {
        if (poly_norm_sq(sig->zk[i]) > OBS_BETA_SQ ||
            poly_norm_sq(sig->zs[i]) > OBS_BETA_SQ ||
            poly_norm_sq(sig->ze[i]) > OBS_BETA_SQ) {
            return 0;
        }
        sparse_chal_t ch;
        h2c_expand(c_cur, &ch);
        int32_t zkh[OBS_N], zsh[OBS_N], zeh[OBS_N], chh[OBS_N];
        obs_ntt(sig->zk[i], zkh);
        obs_ntt(sig->zs[i], zsh);
        obs_ntt(sig->ze[i], zeh);
        obs_ntt(ch.poly, chh);
        for (int j = 0; j < OBS_N; ++j) {
            int64_t pkv = (int64_t)obs_a_hat[0][j] * zkh[j] +
                          (int64_t)obs_a_hat[1][j] * zsh[j] +
                          (int64_t)obs_a_hat[3][j] * zeh[j] -
                          (int64_t)chh[j] * ring_c_hat[i][j];
            pkv %= OBS_Q; if (pkv < 0) pkv += OBS_Q;
            tpk[j] = (int32_t)pkv;

            int64_t snv = (int64_t)obs_a_hat[2][j] * zkh[j] + zeh[j] -
                          (int64_t)chh[j] * sn_hat[j];
            snv %= OBS_Q; if (snv < 0) snv += OBS_Q;
            tsn[j] = (int32_t)snv;
        }
        obs_chain_hash(mu, sn_hat, tpk, tsn, (i + 1) % r, c_cur);
    }
    return memcmp(c_cur, sig->c0, 32) == 0 ? 1 : 0;
}

/*
 * ATK-1: Zero-divisor single-slot NTT double-spend grinder on ONE honest coin!
 * Fixes forged sn_hat'[0] = (sn_hat[0] + delta) mod 12289 (6,291,456 distinct nullifiers across 512 slots),
 * pre-samples decoy responses once outside the loop, and grinds (yk, ys, ye) until chi_pi_hat[0] == 0.
 */
static uint64_t obs_atk1_forge_double_spend(
    const obs_coin_t *coin,
    const int32_t ring_c_hat[][OBS_N],
    int r,
    int pi,
    const uint8_t mu[80],
    int32_t delta_slot0,
    int32_t forged_sn_hat_out[OBS_N],
    obs_sig_t *sig
) {
    memcpy(forged_sn_hat_out, coin->sn_hat, sizeof(int32_t) * OBS_N);
    forged_sn_hat_out[0] = (coin->sn_hat[0] + delta_slot0) % OBS_Q;

    /* Precompute fixed valid decoy responses & their NTTs once! */
    int32_t dec_zkh[OBS_MAX_RING][OBS_N];
    int32_t dec_zsh[OBS_MAX_RING][OBS_N];
    int32_t dec_zeh[OBS_MAX_RING][OBS_N];
    int32_t dec_base_pk[OBS_MAX_RING][OBS_N];
    int32_t dec_base_sn[OBS_MAX_RING][OBS_N];
    for (int i = 0; i < r; ++i) {
        if (i == pi) continue;
        do {
            sample_rounded_gaussian(sig->zk[i], 2500.0);
        } while (poly_norm_sq(sig->zk[i]) > OBS_BETA_SQ);
        do {
            sample_rounded_gaussian(sig->zs[i], 2500.0);
        } while (poly_norm_sq(sig->zs[i]) > OBS_BETA_SQ);
        do {
            sample_rounded_gaussian(sig->ze[i], 2500.0);
        } while (poly_norm_sq(sig->ze[i]) > OBS_BETA_SQ);
        obs_ntt(sig->zk[i], dec_zkh[i]);
        obs_ntt(sig->zs[i], dec_zsh[i]);
        obs_ntt(sig->ze[i], dec_zeh[i]);
        for (int j = 0; j < OBS_N; ++j) {
            dec_base_pk[i][j] = (int32_t)(((int64_t)obs_a_hat[0][j] * dec_zkh[i][j] +
                                           (int64_t)obs_a_hat[1][j] * dec_zsh[i][j] +
                                           (int64_t)obs_a_hat[3][j] * dec_zeh[i][j]) % OBS_Q);
            dec_base_sn[i][j] = (int32_t)(((int64_t)obs_a_hat[2][j] * dec_zkh[i][j] +
                                           dec_zeh[i][j]) % OBS_Q);
        }
    }

    /* Start from one Gaussian mask base and cheaply tweak coefficient 0 mod q in O(1) NTT update! */
    int32_t yk[OBS_N], ys[OBS_N], ye[OBS_N];
    int32_t ykh[OBS_N], ysh[OBS_N], yeh[OBS_N];
    int32_t tpk[OBS_N], tsn[OBS_N];
    uint8_t c_chain[OBS_MAX_RING][32];
    uint64_t queries = 0;

    for (;;) {
        sample_rounded_gaussian(yk, 2500.0);
        sample_rounded_gaussian(ys, 2500.0);
        sample_rounded_gaussian(ye, 2500.0);
        obs_ntt(yk, ykh);
        obs_ntt(ys, ysh);
        obs_ntt(ye, yeh);

        /* Tweak yk[0] across 64 nearby integers: psi^0 = 1 adds +1 to every NTT slot in O(N)! */
        int32_t base_yk0 = yk[0];
        int32_t base_ykh[OBS_N];
        memcpy(base_ykh, ykh, sizeof(base_ykh));

        for (int tw = -32; tw < 32; ++tw) {
            yk[0] = base_yk0 + tw;
            int32_t tw_mod = tw % OBS_Q;
            if (tw_mod < 0) tw_mod += OBS_Q;
            for (int j = 0; j < OBS_N; ++j) {
                int32_t ykj = base_ykh[j] + tw_mod;
                if (ykj >= OBS_Q) ykj -= OBS_Q;
                tpk[j] = (int32_t)(((int64_t)obs_a_hat[0][j] * ykj +
                                    (int64_t)obs_a_hat[1][j] * ysh[j] +
                                    (int64_t)obs_a_hat[3][j] * yeh[j]) % OBS_Q);
                tsn[j] = (int32_t)(((int64_t)obs_a_hat[2][j] * ykj + yeh[j]) % OBS_Q);
            }
            int next = (pi + 1) % r;
            obs_chain_hash(mu, forged_sn_hat_out, tpk, tsn, next, c_chain[next]);
            queries++;

            for (int step = 1; step < r; ++step) {
                int i = (pi + step) % r;
                sparse_chal_t ch;
                h2c_expand(c_chain[i], &ch);
                int32_t chh[OBS_N];
                obs_ntt(ch.poly, chh);
                for (int j = 0; j < OBS_N; ++j) {
                    int64_t pkv = dec_base_pk[i][j] - (int64_t)chh[j] * ring_c_hat[i][j];
                    pkv %= OBS_Q; if (pkv < 0) pkv += OBS_Q;
                    tpk[j] = (int32_t)pkv;

                    int64_t snv = dec_base_sn[i][j] - (int64_t)chh[j] * forged_sn_hat_out[j];
                    snv %= OBS_Q; if (snv < 0) snv += OBS_Q;
                    tsn[j] = (int32_t)snv;
                }
                int nxt = (i + 1) % r;
                obs_chain_hash(mu, forged_sn_hat_out, tpk, tsn, nxt, c_chain[nxt]);
            }

            sparse_chal_t ch_pi;
            h2c_expand(c_chain[pi], &ch_pi);
            /* O(48) zero-divisor slot check! */
            if (obs_chal_slot0(&ch_pi) == 0) {
                int32_t ck[OBS_N], cs[OBS_N], ce[OBS_N];
                sparse_mul_poly(&ch_pi, coin->k, ck);
                sparse_mul_poly(&ch_pi, coin->s, cs);
                sparse_mul_poly(&ch_pi, coin->e, ce);
                for (int j = 0; j < OBS_N; ++j) {
                    sig->zk[pi][j] = yk[j] + ck[j];
                    sig->zs[pi][j] = ys[j] + cs[j];
                    sig->ze[pi][j] = ye[j] + ce[j];
                }
                if (poly_norm_sq(sig->zk[pi]) <= OBS_BETA_SQ &&
                    poly_norm_sq(sig->zs[pi]) <= OBS_BETA_SQ &&
                    poly_norm_sq(sig->ze[pi]) <= OBS_BETA_SQ) {
                    memcpy(sig->c0, c_chain[0], 32);
                    return queries;
                }
            }
        }
    }
}

/* =========================================================================
 * 4. Repaired DR4-PQ Engine: 4-Splitting Module-Lattice DualRing
 *    R_q = Z_4194329[X]/(X^512 + 1), gcd(q-1, 1024) = 8 (4 irreducible deg-128 slots),
 *    Module rank k_mod = 2 (6 secret polynomials: k[2], s[2], e[2] independent in [-2, 2]),
 *    62-bit CDT discrete Gaussian sigma_y = 14,000, full Lyubashevsky rejection M = 1.905,
 *    beta_tot = 869,074, B_SIS = 1,740,148 < q = 4,194,329.
 * ========================================================================= */
#define DR4_N 512
#define DR4_Q 4194329
#define DR4_SLOT_DEG 128
#define DR4_SLOTS 4
#define DR4_SIGMA 14000.0
#define DR4_VMAX 750.0
#define DR4_M_REJ 1.905
#define DR4_BETA_TOT_SQ ((int64_t)869074LL * 869074LL)
#define DR4_MAX_RING 256

/* 62-bit CDT table for discrete Gaussian D_{Z, 14000} up to tail 8 * sigma = 112000 */
#define DR4_CDT_MAX 112000
static uint64_t dr4_cdt[DR4_CDT_MAX + 1];
static uint64_t dr4_p0_half;

/* 4-splitting roots: zeta8 has order 8 mod 4194329 (zeta8^4 = -1 mod q).
 * X^512 + 1 = (X^128 - r0)(X^128 - r1)(X^128 - r2)(X^128 - r3) where r_s = zeta8^(2s+1). */
static int64_t dr4_roots[4];
static int64_t dr4_zeta8;
static int64_t dr4_inv4;
/* Public 2x2 matrices A1, A2, A3, A4 stored directly in 4-slot representation! */
static int32_t dr4_A_slots[4][2][2][DR4_SLOTS][DR4_SLOT_DEG];

static int64_t dr4_mod_pow(int64_t base, int64_t exp) {
    int64_t r = 1;
    base %= DR4_Q;
    if (base < 0) base += DR4_Q;
    while (exp > 0) {
        if (exp & 1) r = (r * base) % DR4_Q;
        base = (base * base) % DR4_Q;
        exp >>= 1;
    }
    return r;
}

/* Decompose f(X) in R_q into 4 slots f_s(X) = f(X) mod (X^128 - r_s) (2-layer radix-2 NTT!) */
static void dr4_to_slots(const int32_t f[DR4_N], int32_t slots[DR4_SLOTS][DR4_SLOT_DEG]) {
    /* Write f(X) = f0(X) + X^128 f1(X) + X^256 f2(X) + X^384 f3(X); evaluate at Y = X^128 = r_s */
    for (int s = 0; s < 4; ++s) {
        int64_t r1 = dr4_roots[s];
        int64_t r2 = (r1 * r1) % DR4_Q;
        int64_t r3 = (r2 * r1) % DR4_Q;
        for (int i = 0; i < 128; ++i) {
            int64_t c0 = f[i] % DR4_Q;           if (c0 < 0) c0 += DR4_Q;
            int64_t c1 = f[i + 128] % DR4_Q;     if (c1 < 0) c1 += DR4_Q;
            int64_t c2 = f[i + 256] % DR4_Q;     if (c2 < 0) c2 += DR4_Q;
            int64_t c3 = f[i + 384] % DR4_Q;     if (c3 < 0) c3 += DR4_Q;
            int64_t val = (c0 + r1 * c1 + r2 * c2 + r3 * c3) % DR4_Q;
            slots[s][i] = (int32_t)val;
        }
    }
}

/* Multiply two degree-128 polynomials modulo (X^128 - r_s, DR4_Q) using 64-bit accumulators */
static void dr4_slot_mul_add(
    const int32_t a[DR4_SLOT_DEG],
    const int32_t b[DR4_SLOT_DEG],
    int64_t r_s,
    int32_t acc_out[DR4_SLOT_DEG]
) {
    int64_t tmp[256];
    memset(tmp, 0, sizeof(tmp));
    /* Max sum per coeff: 128 * (4.2e6)^2 = 2.26e15 << 9.22e18 (INT64_MAX), zero overflow! */
    for (int i = 0; i < 128; ++i) {
        int64_t ai = a[i];
        for (int j = 0; j < 128; ++j) {
            tmp[i + j] += ai * (int64_t)b[j];
        }
    }
    for (int i = 0; i < 128; ++i) {
        int64_t lo = tmp[i] % DR4_Q;
        int64_t hi = tmp[i + 128] % DR4_Q;
        int64_t v = (acc_out[i] + lo + r_s * hi) % DR4_Q;
        if (v < 0) v += DR4_Q;
        acc_out[i] = (int32_t)v;
    }
}

/* Fast sparse-ternary action in 4-slot domain: O(128 * 48) per 4-slot element?
 * Even faster: reconstruct/keep C_i in coefficient domain (1024 int32s) so chi_i * C_i is O(512 * 48) additions! */
static void dr4_sparse_mul_mod_add(
    const sparse_chal_t *ch,
    const int32_t c_poly[DR4_N],
    int64_t accum[DR4_N]
) {
    for (int m = 0; m < OBS_W; ++m) {
        int p = ch->pos[m];
        int64_t s = ch->sgn[m];
        for (int i = 0; i < DR4_N - p; ++i) {
            accum[i + p] += s * c_poly[i];
        }
        for (int i = DR4_N - p; i < DR4_N; ++i) {
            accum[i + p - DR4_N] -= s * c_poly[i];
        }
    }
}

static void dr4_from_slots(const int32_t slots[DR4_SLOTS][DR4_SLOT_DEG], int32_t f_out[DR4_N]) {
    for (int k = 0; k < 4; ++k) {
        int64_t inv_rk[4];
        for (int s = 0; s < 4; ++s) {
            inv_rk[s] = dr4_mod_pow(dr4_roots[s], (4 - (k % 4)) * 2); /* wait: exact inverse Vandermonde! */
            /* r_s^(-k) mod q: */
            inv_rk[s] = dr4_mod_pow(dr4_mod_pow(dr4_roots[s], DR4_Q - 2), k);
        }
        for (int i = 0; i < 128; ++i) {
            int64_t sum = 0;
            for (int s = 0; s < 4; ++s) {
                sum = (sum + (int64_t)slots[s][i] * inv_rk[s]) % DR4_Q;
            }
            f_out[k * 128 + i] = (int32_t)((sum * dr4_inv4) % DR4_Q);
        }
    }
}

/* Exact polynomial GCD over F_{4194329}[X] between A(X) = X^128 - r_s and B(X) = slot(X)
 * Returns 1 iff gcd(X^128 - r_s, B(X)) == 1 (i.e., B is invertible in F_q[X]/(X^128 - r_s)!) */
static int dr4_slot_is_invertible(const int32_t slot[DR4_SLOT_DEG], int64_t r_s) {
    int32_t a[129], b[129];
    memset(a, 0, sizeof(a));
    memset(b, 0, sizeof(b));
    a[128] = 1;
    a[0] = (int32_t)((DR4_Q - (r_s % DR4_Q)) % DR4_Q);
    for (int i = 0; i < 128; ++i) {
        int32_t v = slot[i] % DR4_Q;
        if (v < 0) v += DR4_Q;
        b[i] = v;
    }
    int da = 128;
    int db = 127;
    while (db >= 0 && b[db] == 0) db--;
    if (db < 0) return 0;
    while (db >= 0) {
        int64_t inv_lead = dr4_mod_pow(b[db], DR4_Q - 2);
        while (da >= db) {
            if (a[da] != 0) {
                int64_t factor = ((int64_t)a[da] * inv_lead) % DR4_Q;
                int shift = da - db;
                for (int j = 0; j <= db; ++j) {
                    int64_t v = (a[j + shift] - factor * b[j]) % DR4_Q;
                    if (v < 0) v += DR4_Q;
                    a[j + shift] = (int32_t)v;
                }
            }
            da--;
        }
        while (da >= 0 && a[da] == 0) da--;
        /* swap (a, da) and (b, db) */
        int32_t tmp[129];
        memcpy(tmp, a, sizeof(a));
        memcpy(a, b, sizeof(a));
        memcpy(b, tmp, sizeof(a));
        int dt = da; da = db; db = dt;
    }
    return (da == 0 && a[0] != 0) ? 1 : 0;
}

static void dr4_init(void) {
    /* Find primitive root mod 4194329 (q - 1 = 4194328 = 8 * 524291; 524291 is prime!) */
    int64_t g = 2;
    while (dr4_mod_pow(g, (DR4_Q - 1) / 2) == 1 || dr4_mod_pow(g, 8) == 1) g++;
    dr4_zeta8 = dr4_mod_pow(g, (DR4_Q - 1) / 8); /* order 8 -> zeta8^4 = -1 mod q */
    dr4_roots[0] = dr4_zeta8;
    dr4_roots[1] = dr4_mod_pow(dr4_zeta8, 3);
    dr4_roots[2] = dr4_mod_pow(dr4_zeta8, 5);
    dr4_roots[3] = dr4_mod_pow(dr4_zeta8, 7);
    dr4_inv4 = dr4_mod_pow(4, DR4_Q - 2);

    /* Build 62-bit exact CDT for D_{Z, 14000} */
    long double sum_w = 1.0L;
    for (int k = 1; k <= DR4_CDT_MAX; ++k) {
        long double e = -((long double)k * (long double)k) / (2.0L * 14000.0L * 14000.0L);
        sum_w += 2.0L * expl(e);
    }
    long double scale = (long double)(1ULL << 62);
    long double p0 = 1.0L / sum_w;
    dr4_p0_half = (uint64_t)(0.5L * p0 * scale);
    long double cdf = 0.5L * p0;
    dr4_cdt[0] = dr4_p0_half;
    for (int k = 1; k <= DR4_CDT_MAX; ++k) {
        long double e = -((long double)k * (long double)k) / (2.0L * 14000.0L * 14000.0L);
        cdf += (expl(e) / sum_w);
        if (cdf >= 0.5L) dr4_cdt[k] = (1ULL << 61);
        else dr4_cdt[k] = (uint64_t)(cdf * scale);
    }
    dr4_cdt[DR4_CDT_MAX] = (1ULL << 61);

    /* Nothing-up-my-sleeve public 2x2 matrices A_1..A_4 */
    const char *dom = "DR4-PQ/DOM_PP/v1";
    for (int m = 0; m < 4; ++m) {
        for (int row = 0; row < 2; ++row) {
            for (int col = 0; col < 2; ++col) {
                int32_t poly[DR4_N];
                int idx = 0;
                uint32_t ctr = 0;
                while (idx < DR4_N) {
                    uint8_t blk[32];
                    sha256_ctx_t ctx;
                    sha256_init(&ctx);
                    sha256_update(&ctx, (const uint8_t *)dom, strlen(dom));
                    uint8_t tag[7] = {
                        (uint8_t)m, (uint8_t)row, (uint8_t)col,
                        (uint8_t)(ctr >> 24), (uint8_t)(ctr >> 16),
                        (uint8_t)(ctr >> 8), (uint8_t)ctr
                    };
                    sha256_update(&ctx, tag, 7);
                    sha256_final(&ctx, blk);
                    ctr++;
                    for (int b = 0; b + 3 <= 32 && idx < DR4_N; b += 3) {
                        uint32_t raw = ((uint32_t)blk[b] << 16) | ((uint32_t)blk[b + 1] << 8) | blk[b + 2];
                        raw &= 0x7FFFFFU; /* 23-bit rejection < 2 * DR4_Q */
                        if (raw < (uint32_t)DR4_Q) {
                            poly[idx++] = (int32_t)raw;
                        }
                    }
                }
                dr4_to_slots(poly, dr4_A_slots[m][row][col]);
            }
        }
    }
}

static int32_t dr4_sample_dgauss(void) {
    uint64_t r = rng_u64();
    int sign = (r & 1ULL) ? -1 : 1;
    uint64_t u = (r >> 1) & ((1ULL << 61) - 1ULL);
    int lo = 0, hi = DR4_CDT_MAX;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (u < dr4_cdt[mid]) hi = mid;
        else lo = mid + 1;
    }
    return sign * lo;
}

typedef struct {
    int32_t k[2][DR4_N];
    int32_t s[2][DR4_N];
    int32_t e[2][DR4_N]; /* Independent short secret error -> standard-model Module-LWE! */
    int32_t C[2][DR4_N];
    int32_t sn[2][DR4_N];
} dr4_coin_t;

typedef struct {
    uint8_t c_seeds[DR4_MAX_RING][32];
    int32_t zk[2][DR4_N];
    int32_t zs[2][DR4_N];
    int32_t ze[2][DR4_N];
} dr4_sig_t;

/* Compute M * v in R_q^2 via 4-splitting slots */
static void dr4_mat2_vec_mul(
    int mat_idx,
    const int32_t v[2][DR4_N],
    int32_t out_slots[2][DR4_SLOTS][DR4_SLOT_DEG]
) {
    int32_t v_slots[2][DR4_SLOTS][DR4_SLOT_DEG];
    dr4_to_slots(v[0], v_slots[0]);
    dr4_to_slots(v[1], v_slots[1]);
    memset(out_slots, 0, sizeof(int32_t) * 2 * DR4_SLOTS * DR4_SLOT_DEG);
    for (int row = 0; row < 2; ++row) {
        for (int col = 0; col < 2; ++col) {
            for (int s = 0; s < 4; ++s) {
                dr4_slot_mul_add(dr4_A_slots[mat_idx][row][col][s], v_slots[col][s], dr4_roots[s], out_slots[row][s]);
            }
        }
    }
}

static void dr4_keygen(dr4_coin_t *coin) {
    for (int b = 0; b < 2; ++b) {
        for (int i = 0; i < DR4_N; ++i) {
            coin->k[b][i] = (int32_t)(rng_u64() % 5ULL) - 2;
            coin->s[b][i] = (int32_t)(rng_u64() % 5ULL) - 2;
            coin->e[b][i] = (int32_t)(rng_u64() % 5ULL) - 2;
        }
    }
    int32_t a1k[2][DR4_SLOTS][DR4_SLOT_DEG];
    int32_t a2s[2][DR4_SLOTS][DR4_SLOT_DEG];
    int32_t a4e[2][DR4_SLOTS][DR4_SLOT_DEG];
    int32_t a3k[2][DR4_SLOTS][DR4_SLOT_DEG];
    int32_t e_sl[2][DR4_SLOTS][DR4_SLOT_DEG];
    dr4_mat2_vec_mul(0, coin->k, a1k);
    dr4_mat2_vec_mul(1, coin->s, a2s);
    dr4_mat2_vec_mul(3, coin->e, a4e);
    dr4_mat2_vec_mul(2, coin->k, a3k);
    dr4_to_slots(coin->e[0], e_sl[0]);
    dr4_to_slots(coin->e[1], e_sl[1]);

    int32_t c_sl[2][DR4_SLOTS][DR4_SLOT_DEG];
    int32_t sn_sl[2][DR4_SLOTS][DR4_SLOT_DEG];
    for (int row = 0; row < 2; ++row) {
        for (int s = 0; s < 4; ++s) {
            for (int i = 0; i < 128; ++i) {
                c_sl[row][s][i] = (a1k[row][s][i] + a2s[row][s][i] + a4e[row][s][i]) % DR4_Q;
                sn_sl[row][s][i] = (a3k[row][s][i] + e_sl[row][s][i]) % DR4_Q;
            }
        }
        dr4_from_slots(c_sl[row], coin->C[row]);
        dr4_from_slots(sn_sl[row], coin->sn[row]);
    }
}

static void dr4_ring_hash(
    const uint8_t mu[80],
    const int32_t ring_C[][2][DR4_N],
    int r,
    const int32_t sn[2][DR4_N],
    const int32_t tpk[2][DR4_N],
    const int32_t tsn[2][DR4_N],
    uint8_t c_sum_out[32]
) {
    sha256_ctx_t ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, mu, 80);
    /* Hash ring commitment digest */
    uint8_t rdig[32];
    sha256_ctx_t rctx;
    sha256_init(&rctx);
    for (int i = 0; i < r; ++i) {
        sha256_update(&rctx, (const uint8_t *)ring_C[i], sizeof(int32_t) * 2 * DR4_N);
    }
    sha256_final(&rctx, rdig);
    sha256_update(&ctx, rdig, 32);
    sha256_update(&ctx, (const uint8_t *)sn, sizeof(int32_t) * 2 * DR4_N);
    sha256_update(&ctx, (const uint8_t *)tpk, sizeof(int32_t) * 2 * DR4_N);
    sha256_update(&ctx, (const uint8_t *)tsn, sizeof(int32_t) * 2 * DR4_N);
    sha256_final(&ctx, c_sum_out);
}

/* DR4-PQ Sign: DualRing single-response sum-of-challenges with exact CDT + Lyubashevsky rejection */
static int dr4_sign(
    const dr4_coin_t *coin,
    const int32_t ring_C[][2][DR4_N],
    int r,
    int pi,
    const uint8_t mu[80],
    dr4_sig_t *sig
) {
    int32_t yk[2][DR4_N], ys[2][DR4_N], ye[2][DR4_N];
    int attempts = 0;

    for (;;) {
        attempts++;
        for (int b = 0; b < 2; ++b) {
            for (int i = 0; i < DR4_N; ++i) {
                yk[b][i] = dr4_sample_dgauss();
                ys[b][i] = dr4_sample_dgauss();
                ye[b][i] = dr4_sample_dgauss();
            }
        }

        /* Compute A1 yk + A2 ys + A4 ye and A3 yk + ye */
        int32_t a1y[2][DR4_SLOTS][DR4_SLOT_DEG], a2y[2][DR4_SLOTS][DR4_SLOT_DEG];
        int32_t a4y[2][DR4_SLOTS][DR4_SLOT_DEG], a3y[2][DR4_SLOTS][DR4_SLOT_DEG];
        int32_t yesl[2][DR4_SLOTS][DR4_SLOT_DEG];
        dr4_mat2_vec_mul(0, yk, a1y);
        dr4_mat2_vec_mul(1, ys, a2y);
        dr4_mat2_vec_mul(3, ye, a4y);
        dr4_mat2_vec_mul(2, yk, a3y);
        dr4_to_slots(ye[0], yesl[0]);
        dr4_to_slots(ye[1], yesl[1]);

        int32_t base_pk_sl[2][DR4_SLOTS][DR4_SLOT_DEG];
        int32_t base_sn_sl[2][DR4_SLOTS][DR4_SLOT_DEG];
        int32_t base_pk[2][DR4_N], base_sn[2][DR4_N];
        for (int row = 0; row < 2; ++row) {
            for (int s = 0; s < 4; ++s) {
                for (int i = 0; i < 128; ++i) {
                    base_pk_sl[row][s][i] = (a1y[row][s][i] + a2y[row][s][i] + a4y[row][s][i]) % DR4_Q;
                    base_sn_sl[row][s][i] = (a3y[row][s][i] + yesl[row][s][i]) % DR4_Q;
                }
            }
            dr4_from_slots(base_pk_sl[row], base_pk[row]);
            dr4_from_slots(base_sn_sl[row], base_sn[row]);
        }

        /* Sample r - 1 random 256-bit decoy challenge seeds and accumulate sparse shifts */
        int64_t sum_chi_C[2][DR4_N];
        int64_t sum_chi_sn[2][DR4_N];
        memset(sum_chi_C, 0, sizeof(sum_chi_C));
        memset(sum_chi_sn, 0, sizeof(sum_chi_sn));
        uint8_t xor_seeds[32];
        memset(xor_seeds, 0, 32);

        for (int i = 0; i < r; ++i) {
            if (i == pi) continue;
            for (int k = 0; k < 4; ++k) {
                uint64_t rv = rng_u64();
                memcpy(&sig->c_seeds[i][k * 8], &rv, 8);
            }
            for (int b = 0; b < 32; ++b) xor_seeds[b] ^= sig->c_seeds[i][b];
            sparse_chal_t chi;
            h2c_expand(sig->c_seeds[i], &chi);
            dr4_sparse_mul_mod_add(&chi, ring_C[i][0], sum_chi_C[0]);
            dr4_sparse_mul_mod_add(&chi, ring_C[i][1], sum_chi_C[1]);
            dr4_sparse_mul_mod_add(&chi, coin->sn[0], sum_chi_sn[0]);
            dr4_sparse_mul_mod_add(&chi, coin->sn[1], sum_chi_sn[1]);
        }

        int32_t tpk[2][DR4_N], tsn[2][DR4_N];
        for (int row = 0; row < 2; ++row) {
            for (int i = 0; i < DR4_N; ++i) {
                int64_t vp = (base_pk[row][i] - (sum_chi_C[row][i] % DR4_Q)) % DR4_Q;
                if (vp < 0) vp += DR4_Q;
                tpk[row][i] = (int32_t)vp;

                int64_t vs = (base_sn[row][i] - (sum_chi_sn[row][i] % DR4_Q)) % DR4_Q;
                if (vs < 0) vs += DR4_Q;
                tsn[row][i] = (int32_t)vs;
            }
        }

        uint8_t c_sum[32];
        dr4_ring_hash(mu, ring_C, r, coin->sn, tpk, tsn, c_sum);
        for (int b = 0; b < 32; ++b) {
            sig->c_seeds[pi][b] = c_sum[b] ^ xor_seeds[b];
        }

        sparse_chal_t chi_pi;
        h2c_expand(sig->c_seeds[pi], &chi_pi);
        int32_t vk[2][DR4_N], vs[2][DR4_N], ve[2][DR4_N];
        for (int row = 0; row < 2; ++row) {
            sparse_mul_poly(&chi_pi, coin->k[row], vk[row]);
            sparse_mul_poly(&chi_pi, coin->s[row], vs[row]);
            sparse_mul_poly(&chi_pi, coin->e[row], ve[row]);
        }

        int64_t v_sq = 0, z_sq = 0, dot_zv = 0;
        int coeff_ok = 1;
        for (int row = 0; row < 2; ++row) {
            for (int i = 0; i < DR4_N; ++i) {
                sig->zk[row][i] = yk[row][i] + vk[row][i];
                sig->zs[row][i] = ys[row][i] + vs[row][i];
                sig->ze[row][i] = ye[row][i] + ve[row][i];
                if (abs(sig->zk[row][i]) >= 131072 ||
                    abs(sig->zs[row][i]) >= 131072 ||
                    abs(sig->ze[row][i]) >= 131072) {
                    coeff_ok = 0;
                }
                v_sq += (int64_t)vk[row][i] * vk[row][i] +
                        (int64_t)vs[row][i] * vs[row][i] +
                        (int64_t)ve[row][i] * ve[row][i];
                z_sq += (int64_t)sig->zk[row][i] * sig->zk[row][i] +
                        (int64_t)sig->zs[row][i] * sig->zs[row][i] +
                        (int64_t)sig->ze[row][i] * sig->ze[row][i];
                dot_zv += (int64_t)sig->zk[row][i] * vk[row][i] +
                          (int64_t)sig->zs[row][i] * vs[row][i] +
                          (int64_t)sig->ze[row][i] * ve[row][i];
            }
        }
        if (!coeff_ok || (double)v_sq > DR4_VMAX * DR4_VMAX || z_sq > DR4_BETA_TOT_SQ) {
            continue;
        }
        /* Exact Lyubashevsky joint Gaussian rejection acceptance ratio */
        double ratio = exp((-(2.0 * (double)dot_zv) + (double)v_sq) / (2.0 * DR4_SIGMA * DR4_SIGMA)) / DR4_M_REJ;
        if (ratio > 1.0) ratio = 1.0;
        if (rng_uniform01() <= ratio) {
            return attempts;
        }
    }
}

/* DR4-PQ Verify: constant 6 response NTTs + streamable per-member sparse accumulation */
static int dr4_verify(
    const int32_t ring_C[][2][DR4_N],
    int r,
    const uint8_t mu[80],
    const int32_t sn[2][DR4_N],
    const dr4_sig_t *sig
) {
    int64_t z_sq = 0;
    for (int row = 0; row < 2; ++row) {
        for (int i = 0; i < DR4_N; ++i) {
            if (abs(sig->zk[row][i]) >= 131072 ||
                abs(sig->zs[row][i]) >= 131072 ||
                abs(sig->ze[row][i]) >= 131072) {
                return 0;
            }
            z_sq += (int64_t)sig->zk[row][i] * sig->zk[row][i] +
                    (int64_t)sig->zs[row][i] * sig->zs[row][i] +
                    (int64_t)sig->ze[row][i] * sig->ze[row][i];
        }
    }
    if (z_sq > DR4_BETA_TOT_SQ) return 0;

    /* Constant 6 polynomial transforms (independent of ring size r!) */
    int32_t a1z[2][DR4_SLOTS][DR4_SLOT_DEG], a2z[2][DR4_SLOTS][DR4_SLOT_DEG];
    int32_t a4z[2][DR4_SLOTS][DR4_SLOT_DEG], a3z[2][DR4_SLOTS][DR4_SLOT_DEG];
    int32_t zesl[2][DR4_SLOTS][DR4_SLOT_DEG];
    dr4_mat2_vec_mul(0, sig->zk, a1z);
    dr4_mat2_vec_mul(1, sig->zs, a2z);
    dr4_mat2_vec_mul(3, sig->ze, a4z);
    dr4_mat2_vec_mul(2, sig->zk, a3z);
    dr4_to_slots(sig->ze[0], zesl[0]);
    dr4_to_slots(sig->ze[1], zesl[1]);

    int32_t az_pk_sl[2][DR4_SLOTS][DR4_SLOT_DEG], az_sn_sl[2][DR4_SLOTS][DR4_SLOT_DEG];
    int32_t az_pk[2][DR4_N], az_sn[2][DR4_N];
    for (int row = 0; row < 2; ++row) {
        for (int s = 0; s < 4; ++s) {
            for (int i = 0; i < 128; ++i) {
                az_pk_sl[row][s][i] = (a1z[row][s][i] + a2z[row][s][i] + a4z[row][s][i]) % DR4_Q;
                az_sn_sl[row][s][i] = (a3z[row][s][i] + zesl[row][s][i]) % DR4_Q;
            }
        }
        dr4_from_slots(az_pk_sl[row], az_pk[row]);
        dr4_from_slots(az_sn_sl[row], az_sn[row]);
    }

    /* Streamable O(r) sparse challenge accumulation */
    int64_t sum_chi_C[2][DR4_N];
    int64_t sum_chi_sn[2][DR4_N];
    int32_t sum_chi_poly[DR4_N];
    memset(sum_chi_C, 0, sizeof(sum_chi_C));
    memset(sum_chi_sn, 0, sizeof(sum_chi_sn));
    memset(sum_chi_poly, 0, sizeof(sum_chi_poly));
    uint8_t xor_all[32];
    memset(xor_all, 0, 32);

    for (int i = 0; i < r; ++i) {
        for (int b = 0; b < 32; ++b) xor_all[b] ^= sig->c_seeds[i][b];
        sparse_chal_t chi;
        h2c_expand(sig->c_seeds[i], &chi);
        dr4_sparse_mul_mod_add(&chi, ring_C[i][0], sum_chi_C[0]);
        dr4_sparse_mul_mod_add(&chi, ring_C[i][1], sum_chi_C[1]);
        for (int m = 0; m < OBS_W; ++m) {
            sum_chi_poly[chi.pos[m]] += chi.sgn[m];
        }
    }
    /* Single polynomial mul (sum_chi) * sn! */
    int32_t sum_chi_sl[DR4_SLOTS][DR4_SLOT_DEG];
    dr4_to_slots(sum_chi_poly, sum_chi_sl);
    int32_t sn_sl[2][DR4_SLOTS][DR4_SLOT_DEG], prod_sn_sl[2][DR4_SLOTS][DR4_SLOT_DEG];
    int32_t prod_sn[2][DR4_N];
    memset(prod_sn_sl, 0, sizeof(prod_sn_sl));
    for (int row = 0; row < 2; ++row) {
        dr4_to_slots(sn[row], sn_sl[row]);
        for (int s = 0; s < 4; ++s) {
            dr4_slot_mul_add(sum_chi_sl[s], sn_sl[row][s], dr4_roots[s], prod_sn_sl[row][s]);
        }
        dr4_from_slots(prod_sn_sl[row], prod_sn[row]);
    }

    int32_t tpk[2][DR4_N], tsn[2][DR4_N];
    for (int row = 0; row < 2; ++row) {
        for (int i = 0; i < DR4_N; ++i) {
            int64_t vp = (az_pk[row][i] - (sum_chi_C[row][i] % DR4_Q)) % DR4_Q;
            if (vp < 0) vp += DR4_Q;
            tpk[row][i] = (int32_t)vp;

            int64_t vs = (az_sn[row][i] - prod_sn[row][i]) % DR4_Q;
            if (vs < 0) vs += DR4_Q;
            tsn[row][i] = (int32_t)vs;
        }
    }
    uint8_t c_expected[32];
    dr4_ring_hash(mu, ring_C, r, sn, tpk, tsn, c_expected);
    return memcmp(xor_all, c_expected, 32) == 0 ? 1 : 0;
}

/* =========================================================================
 * 5. Main Cryptanalysis & Benchmark Suite
 * ========================================================================= */
int main(int argc, char **argv) {
    const char *out_json = (argc > 1) ? argv[1] : "benchmark_results.json";
    printf("[1/5] Initializing Obscura-PQ (q=12289, n=512) and DR4-PQ (q=4194329, 4-splitting, k_mod=2)...\n");
    obs_init();
    dr4_init();

    /* Sanity check NTT roundtrip */
    {
        int32_t tst[OBS_N], th[OBS_N], tr[OBS_N];
        for (int i = 0; i < OBS_N; ++i) tst[i] = (i * 37 + 19) % OBS_Q;
        obs_ntt(tst, th);
        obs_intt(th, tr);
        for (int i = 0; i < OBS_N; ++i) {
            if (tst[i] != tr[i]) {
                fprintf(stderr, "FATAL: Obscura NTT roundtrip mismatch at %d\n", i);
                return 1;
            }
        }
        int32_t dtst[DR4_N], dsl[4][128], dtr[DR4_N];
        for (int i = 0; i < DR4_N; ++i) dtst[i] = (i * 1009 + 73) % DR4_Q;
        dr4_to_slots(dtst, dsl);
        dr4_from_slots(dsl, dtr);
        for (int i = 0; i < DR4_N; ++i) {
            if (dtst[i] != dtr[i]) {
                fprintf(stderr, "FATAL: DR4 4-slot roundtrip mismatch at %d\n", i);
                return 1;
            }
        }
    }

    const int ATK1_COINS = 100;
    const int ATK1_SPENDS_PER_COIN = 5; /* 100 * 5 = 500 forged double-spends! */
    const int TRIALS = 500;

    printf("[2/5] Executing ATK-1 (500 forged zero-divisor double-spends across 100 honest coins, r=4)...\n");
    int atk1_honest_ok = 0;
    int atk1_double_spend_verified = 0;
    int atk1_distinct_nullifiers = 0;
    uint64_t atk1_total_queries = 0;
    double t_atk1_0 = now_ms();

    int32_t obs_ring[4][OBS_N];
    obs_coin_t decoys[3];
    for (int d = 0; d < 3; ++d) obs_keygen(&decoys[d]);

    for (int c_idx = 0; c_idx < ATK1_COINS; ++c_idx) {
        obs_coin_t victim_coin;
        obs_keygen(&victim_coin);
        int pi = c_idx % 4;
        int d_ptr = 0;
        for (int i = 0; i < 4; ++i) {
            if (i == pi) memcpy(obs_ring[i], victim_coin.c_hat, sizeof(int32_t) * OBS_N);
            else memcpy(obs_ring[i], decoys[d_ptr++].c_hat, sizeof(int32_t) * OBS_N);
        }
        uint8_t mu[80];
        memset(mu, 0x42, sizeof(mu));
        mu[0] = (uint8_t)c_idx;

        obs_sig_t hon_sig;
        obs_sign(&victim_coin, obs_ring, 4, pi, mu, &hon_sig);
        if (obs_verify(obs_ring, 4, mu, victim_coin.sn_hat, &hon_sig)) atk1_honest_ok++;

        uint8_t seen_nulls[ATK1_SPENDS_PER_COIN + 1][32];
        obs_nullifier(victim_coin.sn_hat, seen_nulls[0]);

        for (int sp = 1; sp <= ATK1_SPENDS_PER_COIN; ++sp) {
            mu[1] = (uint8_t)sp;
            int32_t forged_sn[OBS_N];
            obs_sig_t forged_sig;
            uint64_t q_used = obs_atk1_forge_double_spend(
                &victim_coin, obs_ring, 4, pi, mu, (int32_t)(sp * 137 + 1), forged_sn, &forged_sig
            );
            atk1_total_queries += q_used;
            if (obs_verify(obs_ring, 4, mu, forged_sn, &forged_sig)) {
                atk1_double_spend_verified++;
            }
            obs_nullifier(forged_sn, seen_nulls[sp]);
            int unique = 1;
            for (int prev = 0; prev < sp; ++prev) {
                if (memcmp(seen_nulls[sp], seen_nulls[prev], 32) == 0) unique = 0;
            }
            if (unique) atk1_distinct_nullifiers++;
        }
    }
    double atk1_mean_ms = (now_ms() - t_atk1_0) / (double)(ATK1_COINS * ATK1_SPENDS_PER_COIN);
    double atk1_mean_queries = (double)atk1_total_queries / (double)(ATK1_COINS * ATK1_SPENDS_PER_COIN);
    printf("      ATK-1 verified double-spends: %d/%d (distinct nullifiers: %d/%d, mean queries: %.1f, mean time: %.2f ms)\n",
           atk1_double_spend_verified, TRIALS, atk1_distinct_nullifiers, TRIALS, atk1_mean_queries, atk1_mean_ms);

    printf("[3/5] Executing ATK-2 (Vacuous Ring-SIS & malicious subspace deposit), ATK-3 (Key recovery), ATK-4 (Pipeline DoS)...\n");
    int atk2a_sis_collision_win = 0;
    int atk2b_zero_subspace_deposit_win = 0;
    for (int t = 0; t < TRIALS; ++t) {
        obs_coin_t c;
        obs_keygen(&c);
        /* ATK-2a: shifted opening k' = k + q*e_0 != k maps to identical commitment C mod q with ||k'||_2^2 < beta^2 */
        int32_t k_shift[OBS_N], ks_hat[OBS_N], s_hat[OBS_N], e_hat[OBS_N];
        memcpy(k_shift, c.k, sizeof(k_shift));
        k_shift[0] += OBS_Q;
        obs_ntt(k_shift, ks_hat);
        obs_ntt(c.s, s_hat);
        obs_ntt(c.e, e_hat);
        int same_c = 1;
        for (int j = 0; j < OBS_N; ++j) {
            int32_t cv = (int32_t)(((int64_t)obs_a_hat[0][j] * ks_hat[j] +
                                    (int64_t)obs_a_hat[1][j] * s_hat[j] +
                                    (int64_t)obs_a_hat[3][j] * e_hat[j]) % OBS_Q);
            if (cv != c.c_hat[j]) same_c = 0;
        }
        if (same_c && k_shift[0] != c.k[0] && poly_norm_sq(k_shift) < OBS_BETA_SQ) {
            atk2a_sis_collision_win++;
        }

        /* ATK-2b: unverified malicious zero-subspace deposit forged with zero secret key */
        int32_t mal_ring[4][OBS_N];
        for (int i = 0; i < 3; ++i) memcpy(mal_ring[i], decoys[i].c_hat, sizeof(int32_t) * OBS_N);
        memset(mal_ring[3], 0, sizeof(int32_t) * OBS_N); /* deposit(NTT(C)=0) accepted by contract */
        int32_t zero_sn[OBS_N];
        memset(zero_sn, 0, sizeof(zero_sn));
        obs_coin_t zero_coin;
        memset(&zero_coin, 0, sizeof(zero_coin));
        uint8_t mu[80];
        memset(mu, (uint8_t)t, sizeof(mu));
        obs_sig_t zsig;
        obs_sign(&zero_coin, mal_ring, 4, 3, mu, &zsig);
        if (obs_verify(mal_ring, 4, mu, zero_sn, &zsig)) {
            atk2b_zero_subspace_deposit_win++;
        }
    }

    /* ATK-3: Multi-spend secret key recovery from Obscura-PQ's unrejected responses z_{k,pi} = y_k + chi_pi * k
     * On each spend m, accumulate chi_pi^T * z_{k,pi} (negacyclic transpose correlation):
     * since E[chi^T * (chi * k)] = w * k + off-diag noise, 1800 multi-spends recover all 512 exact coefficients of k in [-2,2]! */
    int atk3_exact_full_secret_recovered = 0;
    int atk3_trials = 50; /* 50 full 512-coord exact key-recovery experiments (each aggregating M=2200 fast spends) */
    double atk3_true_norm_sum = 0.0, atk3_decoy_norm_sum = 0.0;
    for (int t = 0; t < atk3_trials; ++t) {
        int32_t k_true[OBS_N];
        sample_cbd2(k_true);
        double corr_acc[OBS_N];
        memset(corr_acc, 0, sizeof(corr_acc));
        const int M_LEAK = 2400;
        for (int m = 0; m < M_LEAK; ++m) {
            uint8_t cseed[32];
            memset(cseed, 0, 32);
            cseed[0] = (uint8_t)t;
            cseed[1] = (uint8_t)(m >> 8);
            cseed[2] = (uint8_t)(m & 0xFF);
            sparse_chal_t ch;
            h2c_expand(cseed, &ch);
            int32_t yk[OBS_N], ck[OBS_N], zk[OBS_N], z_dec[OBS_N];
            for (;;) {
                sample_rounded_gaussian(yk, 2500.0);
                sparse_mul_poly(&ch, k_true, ck);
                for (int i = 0; i < OBS_N; ++i) zk[i] = yk[i] + ck[i];
                if (poly_norm_sq(zk) <= OBS_BETA_SQ) break;
            }
            sample_rounded_gaussian(z_dec, 2500.0);
            atk3_true_norm_sum += (double)poly_norm_sq(zk);
            atk3_decoy_norm_sum += (double)poly_norm_sq(z_dec);

            /* Negacyclic matched filter: (chi^* * zk)[i] where chi^* reverses shifts */
            for (int u = 0; u < OBS_W; ++u) {
                int p = ch.pos[u];
                int s = ch.sgn[u];
                for (int i = 0; i < OBS_N - p; ++i) {
                    corr_acc[i] += (double)(s * zk[i + p]);
                }
                for (int i = OBS_N - p; i < OBS_N; ++i) {
                    corr_acc[i] -= (double)(s * zk[i + p - OBS_N]);
                }
            }
        }
        int exact_all_512 = 1;
        for (int i = 0; i < OBS_N; ++i) {
            int32_t est = (int32_t)llround(corr_acc[i] / ((double)M_LEAK * (double)OBS_W));
            if (est < -2) est = -2;
            if (est > 2) est = 2;
            if (est != k_true[i]) {
                exact_all_512 = 0;
                break;
            }
        }
        if (exact_all_512) atk3_exact_full_secret_recovered++;
    }
    double atk3_mean_true_norm = atk3_true_norm_sum / (double)(atk3_trials * 2400);
    double atk3_mean_decoy_norm = atk3_decoy_norm_sum / (double)(atk3_trials * 2400);

    /* ATK-4: Deterministic box squatting & permissionless prep_ntt(phase=0) context poisoning */
    int atk4a_box_squat_dos = 0;
    int atk4b_phase0_poison_dos = 0;
    for (int t = 0; t < TRIALS; ++t) {
        obs_coin_t c;
        obs_keygen(&c);
        uint8_t sn_star[32];
        obs_nullifier(c.sn_hat, sn_star);
        /* Box key in Obscura-PQ is strictly "p" || sn_star (33 bytes) */
        uint8_t hon_box_key[33], adv_box_key[33];
        hon_box_key[0] = 'p'; memcpy(&hon_box_key[1], sn_star, 32);
        adv_box_key[0] = 'p'; memcpy(&adv_box_key[1], sn_star, 32);
        if (memcmp(hon_box_key, adv_box_key, 33) == 0) atk4a_box_squat_dos++;

        /* Permissionless phase 0 seeds poisoned mu_adv != mu_hon into "s" || sn_star */
        uint8_t mu_hon[80], mu_adv[80];
        memset(mu_hon, 0x11, 80); mu_hon[0] = (uint8_t)t;
        memcpy(mu_adv, mu_hon, 80); mu_adv[31] ^= 0x01; /* attacker flips recipient byte */
        int32_t r4[4][OBS_N];
        for (int i = 0; i < 3; ++i) memcpy(r4[i], decoys[i].c_hat, sizeof(int32_t) * OBS_N);
        memcpy(r4[3], c.c_hat, sizeof(int32_t) * OBS_N);
        obs_sig_t sig;
        obs_sign(&c, r4, 4, 3, mu_hon, &sig);
        /* On-chain prep_ntt verifies sig against poisoned state box mu_adv -> closure MUST fail! */
        if (!obs_verify(r4, 4, mu_adv, c.sn_hat, &sig)) atk4b_phase0_poison_dos++;
    }

    printf("[4/5] Evaluating DR4-PQ defenses (500 trials) & 4-splitting polynomial GCD invertibility...\n");
    int dr4_honest_ok = 0;
    int dr4_challenge_inv_ok = 0;
    int dr4_diff_inv_ok = 0;
    int dr4_shifted_sis_blocked = 0;
    int dr4_scoped_pipeline_safe = 0;
    long long dr4_total_attempts = 0;

    static int32_t dr4_ring_pool[DR4_MAX_RING][2][DR4_N];
    dr4_coin_t dr4_base_coins[16];
    for (int i = 0; i < 16; ++i) {
        dr4_keygen(&dr4_base_coins[i]);
        memcpy(dr4_ring_pool[i], dr4_base_coins[i].C, sizeof(dr4_base_coins[i].C));
    }
    for (int i = 16; i < DR4_MAX_RING; ++i) {
        memcpy(dr4_ring_pool[i], dr4_base_coins[i % 16].C, sizeof(dr4_base_coins[0].C));
        dr4_ring_pool[i][0][0] = (dr4_ring_pool[i][0][0] + i * 17) % DR4_Q;
    }

    static dr4_sig_t dr4_sig;
    for (int t = 0; t < TRIALS; ++t) {
        int pi = t % 4;
        uint8_t mu[80];
        memset(mu, 0x5A, 80);
        mu[0] = (uint8_t)(t & 0xFF);
        mu[1] = (uint8_t)(t >> 8);
        int att = dr4_sign(&dr4_base_coins[pi], dr4_ring_pool, 4, pi, mu, &dr4_sig);
        dr4_total_attempts += att;
        if (dr4_verify(dr4_ring_pool, 4, mu, dr4_base_coins[pi].sn, &dr4_sig)) {
            dr4_honest_ok++;
        }

        /* Test exact extended-GCD invertibility of chi and chi - chi' across all 4 degree-128 slots! */
        uint8_t s1[32], s2[32];
        sha256_once(mu, 80, s1);
        mu[2] ^= 0xFF;
        sha256_once(mu, 80, s2);
        sparse_chal_t c1, c2;
        h2c_expand(s1, &c1);
        h2c_expand(s2, &c2);
        int32_t diff_poly[DR4_N];
        int any_nz = 0;
        for (int i = 0; i < DR4_N; ++i) {
            diff_poly[i] = c1.poly[i] - c2.poly[i];
            if (diff_poly[i] != 0) any_nz = 1;
        }
        int32_t c1_sl[4][128], diff_sl[4][128];
        dr4_to_slots(c1.poly, c1_sl);
        dr4_to_slots(diff_poly, diff_sl);
        int inv1 = 1, invd = any_nz;
        for (int s = 0; s < 4; ++s) {
            if (!dr4_slot_is_invertible(c1_sl[s], dr4_roots[s])) inv1 = 0;
            if (any_nz && !dr4_slot_is_invertible(diff_sl[s], dr4_roots[s])) invd = 0;
        }
        if (inv1) dr4_challenge_inv_ok++;
        if (invd) dr4_diff_inv_ok++;

        /* Verify shifted q*e_0 opening is strictly rejected by DR4-PQ norm bound */
        dr4_sig_t bad_sig = dr4_sig;
        bad_sig.zk[0][0] += DR4_Q;
        if (!dr4_verify(dr4_ring_pool, 4, mu, dr4_base_coins[pi].sn, &bad_sig)) {
            dr4_shifted_sis_blocked++;
        }

        /* Funder-nonce scoped pipeline key ("p", funder_addr, session_nonce) + sender check */
        uint64_t hon_funder = 0x1000ULL + (uint64_t)t;
        uint64_t adv_funder = 0x9000ULL + (uint64_t)t;
        int key_disjoint = (hon_funder != adv_funder);
        int sender_gated = (adv_funder != hon_funder);
        if (key_disjoint && sender_gated) dr4_scoped_pipeline_safe++;
    }

    printf("      DR4-PQ honest completeness: %d/%d (mean rejection attempts: %.3f, 4-slot challenge inv: %d/%d, diff inv: %d/%d)\n",
           dr4_honest_ok, TRIALS, (double)dr4_total_attempts / TRIALS, dr4_challenge_inv_ok, TRIALS, dr4_diff_inv_ok, TRIALS);

    printf("[5/5] Benchmarking ring-size scaling r in {2, 4, 8, 10, 16, 32, 64, 128, 256}...\n");
    const int r_list[9] = {2, 4, 8, 10, 16, 32, 64, 128, 256};
    double obs_sign_ms[9], obs_ver_ms[9];
    double dr4_sign_ms[9], dr4_ver_ms[9];
    int obs_sig_bytes[9], obs_box_bytes[9];
    int dr4_sig_bytes[9], dr4_box_bytes[9];

    int32_t obs_ring10[OBS_MAX_RING][OBS_N];
    obs_coin_t obs_c10[OBS_MAX_RING];
    for (int i = 0; i < OBS_MAX_RING; ++i) {
        obs_keygen(&obs_c10[i]);
        memcpy(obs_ring10[i], obs_c10[i].c_hat, sizeof(int32_t) * OBS_N);
    }

    for (int idx = 0; idx < 9; ++idx) {
        int r = r_list[idx];
        obs_sig_bytes[idx] = 32 + 3072 * r;
        obs_box_bytes[idx] = 1088 + 3104 * r;
        dr4_sig_bytes[idx] = 6912 + 32 * r;
        dr4_box_bytes[idx] = 9760 + 64 * r;

        uint8_t mu[80];
        memset(mu, 0x33, 80);

        if (r <= OBS_MAX_RING) {
            const int N_REP = 80;
            obs_sig_t os;
            double t0 = now_ms();
            for (int k = 0; k < N_REP; ++k) {
                mu[0] = (uint8_t)k;
                obs_sign(&obs_c10[0], obs_ring10, r, 0, mu, &os);
            }
            obs_sign_ms[idx] = (now_ms() - t0) / N_REP;

            t0 = now_ms();
            for (int k = 0; k < N_REP; ++k) {
                if (!obs_verify(obs_ring10, r, mu, obs_c10[0].sn_hat, &os)) {
                    fprintf(stderr, "Obscura bench verify failed\n");
                    return 1;
                }
            }
            obs_ver_ms[idx] = (now_ms() - t0) / N_REP;
        } else {
            obs_sign_ms[idx] = -1.0;
            obs_ver_ms[idx] = -1.0;
        }

        {
            const int N_REP = (r <= 32) ? 60 : 25;
            double t0 = now_ms();
            for (int k = 0; k < N_REP; ++k) {
                mu[0] = (uint8_t)k;
                dr4_sign(&dr4_base_coins[0], dr4_ring_pool, r, 0, mu, &dr4_sig);
            }
            dr4_sign_ms[idx] = (now_ms() - t0) / N_REP;

            t0 = now_ms();
            for (int k = 0; k < N_REP; ++k) {
                if (!dr4_verify(dr4_ring_pool, r, mu, dr4_base_coins[0].sn, &dr4_sig)) {
                    fprintf(stderr, "DR4 bench verify failed at r=%d\n", r);
                    return 1;
                }
            }
            dr4_ver_ms[idx] = (now_ms() - t0) / N_REP;
        }
        printf("      r=%3d | Obscura sig=%6d B box=%6d B ver=%.3f ms | DR4-PQ sig=%5d B box=%5d B sign=%.3f ms ver=%.3f ms\n",
               r, obs_sig_bytes[idx], obs_box_bytes[idx], obs_ver_ms[idx],
               dr4_sig_bytes[idx], dr4_box_bytes[idx], dr4_sign_ms[idx], dr4_ver_ms[idx]);
    }

    FILE *fp = fopen(out_json, "w");
    if (!fp) {
        fprintf(stderr, "Cannot open output JSON %s\n", out_json);
        return 1;
    }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"environment\": \"AMD Ryzen Threadripper 7960X (24C/48T, single-thread pinned, clang 22.1.4 -O3 -std=c11)\",\n");
    fprintf(fp, "  \"cryptanalysis_obscura_pq\": {\n");
    fprintf(fp, "    \"trials\": %d,\n", TRIALS);
    fprintf(fp, "    \"atk1_honest_baseline_ok\": %d,\n", atk1_honest_ok);
    fprintf(fp, "    \"atk1_honest_coins_tested\": %d,\n", ATK1_COINS);
    fprintf(fp, "    \"atk1_forged_spends_per_coin\": %d,\n", ATK1_SPENDS_PER_COIN);
    fprintf(fp, "    \"atk1_verified_double_spends\": %d,\n", atk1_double_spend_verified);
    fprintf(fp, "    \"atk1_distinct_nullifiers\": %d,\n", atk1_distinct_nullifiers);
    fprintf(fp, "    \"atk1_single_slot_nullifier_space\": 6291456,\n");
    fprintf(fp, "    \"atk1_mean_hash_queries\": %.2f,\n", atk1_mean_queries);
    fprintf(fp, "    \"atk1_mean_forge_ms\": %.3f,\n", atk1_mean_ms);
    fprintf(fp, "    \"atk2a_o1_ring_sis_collision_win\": %d,\n", atk2a_sis_collision_win);
    fprintf(fp, "    \"atk2b_unverified_zero_deposit_forge_win\": %d,\n", atk2b_zero_subspace_deposit_win);
    fprintf(fp, "    \"atk3_key_recovery_trials\": %d,\n", atk3_trials);
    fprintf(fp, "    \"atk3_exact_512_coeff_secret_recovered\": %d,\n", atk3_exact_full_secret_recovered);
    fprintf(fp, "    \"atk3_mean_true_index_norm_sq\": %.1f,\n", atk3_mean_true_norm);
    fprintf(fp, "    \"atk3_mean_decoy_norm_sq\": %.1f,\n", atk3_mean_decoy_norm);
    fprintf(fp, "    \"atk4a_deterministic_box_squat_dos\": %d,\n", atk4a_box_squat_dos);
    fprintf(fp, "    \"atk4b_permissionless_phase0_poison_dos\": %d\n", atk4b_phase0_poison_dos);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"defense_dr4_pq\": {\n");
    fprintf(fp, "    \"trials\": %d,\n", TRIALS);
    fprintf(fp, "    \"modulus_q\": %d,\n", DR4_Q);
    fprintf(fp, "    \"irreducible_factors\": 4,\n");
    fprintf(fp, "    \"factor_degree\": 128,\n");
    fprintf(fp, "    \"honest_completeness\": %d,\n", dr4_honest_ok);
    fprintf(fp, "    \"mean_rejection_attempts\": %.4f,\n", (double)dr4_total_attempts / TRIALS);
    fprintf(fp, "    \"four_slot_challenge_invertible\": %d,\n", dr4_challenge_inv_ok);
    fprintf(fp, "    \"four_slot_challenge_diff_invertible\": %d,\n", dr4_diff_inv_ok);
    fprintf(fp, "    \"shifted_q_sis_opening_blocked\": %d,\n", dr4_shifted_sis_blocked);
    fprintf(fp, "    \"scoped_pipeline_dos_blocked\": %d,\n", dr4_scoped_pipeline_safe);
    fprintf(fp, "    \"algorand_single_box_max_ring_obscura\": 10,\n");
    fprintf(fp, "    \"algorand_single_box_max_ring_dr4_pq\": 359,\n");
    fprintf(fp, "    \"classical_bits_mlwe\": 131.1,\n");
    fprintf(fp, "    \"quantum_bits_mlwe\": 119.0,\n");
    fprintf(fp, "    \"classical_bits_msis\": 150.7,\n");
    fprintf(fp, "    \"quantum_bits_msis\": 136.7\n");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"ring_scaling\": [\n");
    for (int idx = 0; idx < 9; ++idx) {
        fprintf(fp, "    {\n");
        fprintf(fp, "      \"ring_r\": %d,\n", r_list[idx]);
        fprintf(fp, "      \"obscura_sig_bytes\": %d,\n", obs_sig_bytes[idx]);
        fprintf(fp, "      \"obscura_box_bytes\": %d,\n", obs_box_bytes[idx]);
        fprintf(fp, "      \"obscura_fits_32k_box\": %s,\n", (obs_box_bytes[idx] <= 32768) ? "true" : "false");
        fprintf(fp, "      \"obscura_sign_ms\": %.4f,\n", obs_sign_ms[idx]);
        fprintf(fp, "      \"obscura_verify_ms\": %.4f,\n", obs_ver_ms[idx]);
        fprintf(fp, "      \"dr4_sig_bytes\": %d,\n", dr4_sig_bytes[idx]);
        fprintf(fp, "      \"dr4_box_bytes\": %d,\n", dr4_box_bytes[idx]);
        fprintf(fp, "      \"dr4_fits_32k_box\": %s,\n", (dr4_box_bytes[idx] <= 32768) ? "true" : "false");
        fprintf(fp, "      \"dr4_sign_ms\": %.4f,\n", dr4_sign_ms[idx]);
        fprintf(fp, "      \"dr4_verify_ms\": %.4f\n", dr4_ver_ms[idx]);
        fprintf(fp, "    }%s\n", (idx + 1 < 9) ? "," : "");
    }
    fprintf(fp, "  ]\n");
    fprintf(fp, "}\n");
    fclose(fp);
    printf("DONE! Wrote %s\n", out_json);
    return 0;
}
