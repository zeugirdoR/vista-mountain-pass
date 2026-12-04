# Vista Mountain-Pass Society of Mathematicians (`GH200` + Lean 4.36.0)

**Goal:** Discover human-readable, blackboard-sized mathematical identities (`<= 24` syntax nodes) in 4D Spacetime Algebra (`STA = GA(1,3)`) that have remained hidden because every algebraic bridge across them swells to thousands or tens of thousands of intermediate multivariate monomials—far larger than any university blackboard—and certify **100%** of discovered theorems in **Lean 4.36.0's C++ kernel (`0` `sorry`, `0` external dependencies)**.

Designed specifically for **TACC Vista (`vista.tacc.utexas.edu`)**:
- **Hardware per `gh` / `gh-dev` node:** 1x NVIDIA `H200` Hopper GPU (`96 GiB` HBM3, `-arch=sm_90a`) + 72-core `aarch64` NVIDIA Grace ARM Neoverse-V2 CPU (`120 GiB` LPDDR5X) linked via `900 GB/s` NVLink-C2C.
- **Zero-dependency offline build:** Pure Rust + CUDA C++ (`cuda/gh200_sieve.cu`) + standalone Lean 4.36.0 `Init` reflective prover (`lean/STAPolyReflect.lean`).

---

## Quickstart on TACC Vista (3 Commands on Login Node)

```bash
# 1. Clone into $WORK (avoid $HOME quota limits on TACC!)
cd $WORK
git clone https://github.com/zeugirdoR/vista-mountain-pass.git
cd vista-mountain-pass

# 2. One-command setup (loads gcc + cuda, installs aarch64 Rust & Lean 4.36.0 into $WORK, builds sm_90a binary)
bash scripts/vista_setup.sh

# 3A. Submit a 30-minute 1-node GH200 run on `gh-dev`:
sbatch slurm/vista_gh_dev.slurm

# 3B. Or launch an 8-node GH200 Archipelago (576 Grace cores + 8 H200 GPUs = 32 Schools) on `gh`:
sbatch slurm/vista_gh_production.slurm
```

*(Note: If your TACC account belongs to multiple allocations, uncomment `#SBATCH -A <YOUR_TACC_ALLOCATION>` in the `.slurm` file or pass `sbatch -A <ALLOCATION> ...`.)*

### Running Interactively on a Live `GH200` Node (`idev`)

```bash
idev -p gh-dev -N 1 -n 1 -t 01:00:00
# Once on the c6xx-xxx GH200 compute node:
cd $WORK/vista-mountain-pass
source env_vista.sh
./target/release/vista_mountain_pass \
    --rounds 30 \
    --batch-size 262144 \
    --max-board-nodes 24 \
    --min-peak-monoms 500 \
    --lean-bin "$LEAN_BIN" \
    --lean-lib lean \
    --out-dir "$SCRATCH/vista_live_test"
cat "$SCRATCH/vista_live_test/DISCOVERIES_node0.md"
```

---

## Anti-Slop Architecture: How Trivialities Are Eliminated

1. **GPU Layer (`cuda/gh200_sieve.cu`):** Evaluates millions of non-commutative `STA(1,3)` bytecode DAGs across $K = 4$ independent random $\mathbb{F}_{2^{31}-1}^{16}$ worlds in Hopper GPU registers, returning 128-bit algebraic fingerprints across NVLink-C2C.
2. **Free Star-Algebra & Parity Filter (`src/sta.rs`):** Rejects universal associative/involution/Jacobi/distributive/cyclic-trace laws and reversion/grade-involution parity vanishings (such as $\langle U\widetilde{U}\rangle_2 = 0$) that hold without 4D Clifford structure.
3. **Subterm Non-Degeneracy & Universal Substitution-Instance Elimination (`is_degenerate_or_substitution_instance`):** Rejects any identity containing a zero or no-op proper subterm, AND tests replacing every composite subterm $S$ with a fresh variable $Z$ of matching `STA` subspace (`Multivector`, `Spinor`, `Bivector`, `Vector`, scalar, pseudoscalar, trivector)—eliminating inflated substitution instances of simpler laws.
4. **Exact Symbolic `i128` Mountain-Pass Profiler (`prove_and_profile_swell`):** Expands surviving candidates over $\mathbb{Z}[c_0,\dots,c_{47}]$ in graded-lexicographic sparse polynomials, measuring the exact intermediate monomial peak (`peak_monomials`) and `swell_ratio = peak_monomials / statement_nodes`, plus testing whether the identity breaks in Riemannian `GA(4,0)` (`(+1,+1,+1,+1)`).
5. **Unconditional Lean 4.36.0 C++ Kernel Gatekeeper (`lean/STAPolyReflect.lean`):** Emits every surviving theorem as a universally quantified theorem proved via `sta_eq_of_norm_eq env L R rfl` (`0` `sorry`, `0` external libraries).
