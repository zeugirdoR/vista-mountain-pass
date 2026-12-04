// cuda/gh200_sieve.cu
// NVIDIA GH200 Grace Hopper (`sm_90a`) Batched Modular Spacetime Algebra (`STA = GA(1,3)`) Sieve
// Evaluates millions of postfix STA bytecode programs across K = 4 random F_p^16 worlds
// (p = 2^31 - 1 Mersenne prime) in Hopper registers and returns 128-bit algebraic fingerprints
// over 900 GB/s NVLink-C2C unified memory.

#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>

static constexpr uint32_t MOD_P = 2147483647u; // 2^31 - 1
static constexpr int NUM_WORLDS = 4;
static constexpr int MAX_PROG_LEN = 32;
static constexpr int MAX_STACK = 12;
static constexpr int MAX_VARS = 8;

// Precomputed 16x16 sign table for STA = GA(1,3) (+1, -1, -1, -1):
// entry [a * 16 + out] gives sign in {+1, -1} for e_a * e_{a ^ out} = sign * e_out
__constant__ int8_t c_mul_sign[256];
__constant__ int8_t c_wedge_sign[256];
__constant__ int8_t c_lcontr_sign[256];
__constant__ int8_t c_rev_sign[16];
__constant__ int8_t c_invol_sign[16];
__constant__ uint8_t c_popcount[16];

// Random variable assignments: [NUM_WORLDS][MAX_VARS][16]
__constant__ uint32_t c_vars[NUM_WORLDS * MAX_VARS * 16];

__device__ __forceinline__ uint32_t fp_add(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    s = (s & MOD_P) + (s >> 31);
    return s >= MOD_P ? s - MOD_P : s;
}

__device__ __forceinline__ uint32_t fp_sub(uint32_t a, uint32_t b) {
    return a >= b ? (a - b) : (MOD_P - (b - a));
}

__device__ __forceinline__ uint32_t fp_neg(uint32_t a) {
    return a == 0u ? 0u : (MOD_P - a);
}

__device__ __forceinline__ uint32_t fp_mul(uint32_t a, uint32_t b) {
    uint64_t prod = (uint64_t)a * (uint64_t)b;
    uint64_t lo = prod & (uint64_t)MOD_P;
    uint64_t hi = prod >> 31;
    uint64_t s = lo + hi;
    s = (s & (uint64_t)MOD_P) + (s >> 31);
    return (uint32_t)(s >= (uint64_t)MOD_P ? s - (uint64_t)MOD_P : s);
}

// Bytecode instruction encoding (uint32_t):
// bits 0..7   : opcode
// bits 8..15  : imm (var index or grade k)
// Opcodes:
//  0 = HALT
//  1 = PUSH_ONE
//  2 = PUSH_I (blade 15)
//  3 = PUSH_GAMMA0 (blade 1)
//  4 = PUSH_VAR (imm = var_idx 0..7)
//  5 = NEG
//  6 = REV
//  7 = INVOL
//  8 = CONJ
//  9 = DUAL (x * I)
// 10 = GRADE (imm = 0..4)
// 11 = ADD
// 12 = SUB
// 13 = MUL
// 14 = WEDGE
// 15 = LCONTR
// 16 = COMM (ab - ba)
// 17 = ANTI (ab + ba)

__global__ void gh200_eval_sta_batch_kernel(
    const uint32_t* __restrict__ progs, // [num_progs * MAX_PROG_LEN]
    uint64_t* __restrict__ out_hashes,  // [num_progs * 2] (lo, hi)
    int num_progs
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= num_progs) return;

    const uint32_t* code = progs + ((size_t)tid * MAX_PROG_LEN);

    uint64_t h_lo = 0x9E3779B97F4A7C15ULL;
    uint64_t h_hi = 0xBF58476D1CE4E5B9ULL;

    for (int w = 0; w < NUM_WORLDS; ++w) {
        uint32_t stack[MAX_STACK][16];
        int sp = 0;

        for (int pc = 0; pc < MAX_PROG_LEN; ++pc) {
            uint32_t instr = code[pc];
            uint32_t op = instr & 0xFFu;
            uint32_t imm = (instr >> 8) & 0xFFu;
            if (op == 0u) break;

            if (op == 1u) { // PUSH_ONE
                #pragma unroll
                for (int i = 0; i < 16; ++i) stack[sp][i] = (i == 0) ? 1u : 0u;
                sp++;
            } else if (op == 2u) { // PUSH_I
                #pragma unroll
                for (int i = 0; i < 16; ++i) stack[sp][i] = (i == 15) ? 1u : 0u;
                sp++;
            } else if (op == 3u) { // PUSH_GAMMA0
                #pragma unroll
                for (int i = 0; i < 16; ++i) stack[sp][i] = (i == 1) ? 1u : 0u;
                sp++;
            } else if (op == 4u) { // PUSH_VAR
                const uint32_t* vptr = &c_vars[(w * MAX_VARS + imm) * 16];
                #pragma unroll
                for (int i = 0; i < 16; ++i) stack[sp][i] = vptr[i];
                sp++;
            } else if (op == 5u) { // NEG
                int top = sp - 1;
                #pragma unroll
                for (int i = 0; i < 16; ++i) stack[top][i] = fp_neg(stack[top][i]);
            } else if (op == 6u) { // REV
                int top = sp - 1;
                #pragma unroll
                for (int i = 0; i < 16; ++i) {
                    if (c_rev_sign[i] < 0) stack[top][i] = fp_neg(stack[top][i]);
                }
            } else if (op == 7u) { // INVOL
                int top = sp - 1;
                #pragma unroll
                for (int i = 0; i < 16; ++i) {
                    if (c_invol_sign[i] < 0) stack[top][i] = fp_neg(stack[top][i]);
                }
            } else if (op == 8u) { // CONJ
                int top = sp - 1;
                #pragma unroll
                for (int i = 0; i < 16; ++i) {
                    if (c_rev_sign[i] * c_invol_sign[i] < 0) stack[top][i] = fp_neg(stack[top][i]);
                }
            } else if (op == 9u) { // DUAL (x * I)
                int top = sp - 1;
                uint32_t tmp[16];
                #pragma unroll
                for (int out = 0; out < 16; ++out) {
                    int a = out ^ 15;
                    int8_t sgn = c_mul_sign[a * 16 + out];
                    uint32_t v = stack[top][a];
                    tmp[out] = (sgn > 0) ? v : fp_neg(v);
                }
                #pragma unroll
                for (int i = 0; i < 16; ++i) stack[top][i] = tmp[i];
            } else if (op == 10u) { // GRADE k
                int top = sp - 1;
                #pragma unroll
                for (int i = 0; i < 16; ++i) {
                    if (c_popcount[i] != imm) stack[top][i] = 0u;
                }
            } else if (op == 11u) { // ADD
                sp--;
                int top = sp - 1;
                #pragma unroll
                for (int i = 0; i < 16; ++i) stack[top][i] = fp_add(stack[top][i], stack[sp][i]);
            } else if (op == 12u) { // SUB
                sp--;
                int top = sp - 1;
                #pragma unroll
                for (int i = 0; i < 16; ++i) stack[top][i] = fp_sub(stack[top][i], stack[sp][i]);
            } else if (op == 13u || op == 14u || op == 15u || op == 16u || op == 17u) {
                sp--;
                int top = sp - 1;
                uint32_t res[16];
                #pragma unroll
                for (int out = 0; out < 16; ++out) {
                    uint64_t acc = 0ULL;
                    #pragma unroll
                    for (int a = 0; a < 16; ++a) {
                        int b = a ^ out;
                        if (op == 13u) { // MUL
                            int8_t sgn = c_mul_sign[a * 16 + out];
                            uint32_t p = fp_mul(stack[top][a], stack[sp][b]);
                            acc += (sgn > 0) ? p : (p == 0u ? 0u : (MOD_P - p));
                        } else if (op == 14u) { // WEDGE
                            int8_t sgn = c_wedge_sign[a * 16 + out];
                            if (sgn != 0) {
                                uint32_t p = fp_mul(stack[top][a], stack[sp][b]);
                                acc += (sgn > 0) ? p : (p == 0u ? 0u : (MOD_P - p));
                            }
                        } else if (op == 15u) { // LCONTR
                            int8_t sgn = c_lcontr_sign[a * 16 + out];
                            if (sgn != 0) {
                                uint32_t p = fp_mul(stack[top][a], stack[sp][b]);
                                acc += (sgn > 0) ? p : (p == 0u ? 0u : (MOD_P - p));
                            }
                        } else if (op == 16u) { // COMM = ab - ba
                            int8_t s1 = c_mul_sign[a * 16 + out];
                            int8_t s2 = c_mul_sign[b * 16 + out];
                            uint32_t p1 = fp_mul(stack[top][a], stack[sp][b]);
                            uint32_t p2 = fp_mul(stack[sp][b], stack[top][a]);
                            uint32_t v1 = (s1 > 0) ? p1 : fp_neg(p1);
                            uint32_t v2 = (s2 > 0) ? p2 : fp_neg(p2);
                            acc += fp_sub(v1, v2);
                        } else { // ANTI = ab + ba
                            int8_t s1 = c_mul_sign[a * 16 + out];
                            int8_t s2 = c_mul_sign[b * 16 + out];
                            uint32_t p1 = fp_mul(stack[top][a], stack[sp][b]);
                            uint32_t p2 = fp_mul(stack[sp][b], stack[top][a]);
                            uint32_t v1 = (s1 > 0) ? p1 : fp_neg(p1);
                            uint32_t v2 = (s2 > 0) ? p2 : fp_neg(p2);
                            acc += fp_add(v1, v2);
                        }
                    }
                    uint64_t lo = acc & (uint64_t)MOD_P;
                    uint64_t hi = acc >> 31;
                    uint64_t s = lo + hi;
                    s = (s & (uint64_t)MOD_P) + (s >> 31);
                    if (s >= (uint64_t)MOD_P) s -= (uint64_t)MOD_P;
                    res[out] = (uint32_t)s;
                }
                #pragma unroll
                for (int i = 0; i < 16; ++i) stack[top][i] = res[i];
            }
        }

        // Fold exact 16-blade F_p result of world `w` into 128-bit algebraic fingerprint
        #pragma unroll
        for (int i = 0; i < 16; ++i) {
            uint64_t v = (uint64_t)stack[0][i] + 0x100000001B3ULL * (uint64_t)(w * 16 + i + 1);
            h_lo ^= v;
            h_lo *= 0xD6E8FEB86659FD93ULL;
            h_lo ^= (h_lo >> 32);
            h_hi ^= (v * 0x94D049BB133111EBULL) ^ h_lo;
            h_hi *= 0xBF58476D1CE4E5B9ULL;
            h_hi ^= (h_hi >> 29);
        }
    }

    out_hashes[(size_t)tid * 2]     = h_lo;
    out_hashes[(size_t)tid * 2 + 1] = h_hi;
}

static uint32_t* d_progs_buf = nullptr;
static uint64_t* d_hashes_buf = nullptr;
static size_t d_capacity = 0;

extern "C" {

int gh200_cuda_init(
    const int8_t* mul_sign,
    const int8_t* wedge_sign,
    const int8_t* lcontr_sign,
    const int8_t* rev_sign,
    const int8_t* invol_sign,
    const uint8_t* popcount_tbl,
    char* dev_name_out,
    int dev_name_cap
) {
    int count = 0;
    if (cudaGetDeviceCount(&count) != cudaSuccess || count <= 0) {
        return 0;
    }
    cudaDeviceProp prop;
    if (cudaGetDeviceProperties(&prop, 0) != cudaSuccess) {
        return 0;
    }
    snprintf(dev_name_out, dev_name_cap, "%s (%d SMs, %.1f GiB)",
             prop.name, prop.multiProcessorCount,
             (double)prop.totalGlobalMem / (1024.0 * 1024.0 * 1024.0));

    cudaMemcpyToSymbol(c_mul_sign, mul_sign, 256);
    cudaMemcpyToSymbol(c_wedge_sign, wedge_sign, 256);
    cudaMemcpyToSymbol(c_lcontr_sign, lcontr_sign, 256);
    cudaMemcpyToSymbol(c_rev_sign, rev_sign, 16);
    cudaMemcpyToSymbol(c_invol_sign, invol_sign, 16);
    cudaMemcpyToSymbol(c_popcount, popcount_tbl, 16);
    return 1;
}

int gh200_cuda_set_worlds(const uint32_t* host_vars) {
    cudaError_t err = cudaMemcpyToSymbol(
        c_vars, host_vars, sizeof(uint32_t) * NUM_WORLDS * MAX_VARS * 16);
    return err == cudaSuccess ? 1 : 0;
}

int gh200_cuda_eval_batch(
    const uint32_t* host_progs,
    uint64_t* host_hashes,
    int num_progs
) {
    if (num_progs <= 0) return 1;
    size_t needed = (size_t)num_progs;
    if (needed > d_capacity) {
        if (d_progs_buf) cudaFree(d_progs_buf);
        if (d_hashes_buf) cudaFree(d_hashes_buf);
        d_capacity = needed + 65536;
        if (cudaMalloc(&d_progs_buf, d_capacity * MAX_PROG_LEN * sizeof(uint32_t)) != cudaSuccess)
            return 0;
        if (cudaMalloc(&d_hashes_buf, d_capacity * 2 * sizeof(uint64_t)) != cudaSuccess)
            return 0;
    }

    if (cudaMemcpy(d_progs_buf, host_progs,
                   needed * MAX_PROG_LEN * sizeof(uint32_t),
                   cudaMemcpyHostToDevice) != cudaSuccess) {
        return 0;
    }

    int threads = 256;
    int blocks = (num_progs + threads - 1) / threads;
    gh200_eval_sta_batch_kernel<<<blocks, threads>>>(d_progs_buf, d_hashes_buf, num_progs);
    if (cudaGetLastError() != cudaSuccess) return 0;

    if (cudaMemcpy(host_hashes, d_hashes_buf,
                   needed * 2 * sizeof(uint64_t),
                   cudaMemcpyDeviceToHost) != cudaSuccess) {
        return 0;
    }
    return 1;
}

} // extern "C"
