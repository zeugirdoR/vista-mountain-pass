#!/bin/bash
#SBATCH -J mountain_dev
#SBATCH -o mountain_dev.o%j
#SBATCH -e mountain_dev.e%j
#SBATCH -p gh-dev
#SBATCH -N 1
#SBATCH -n 1
#SBATCH -t 00:30:00

# Optional: uncomment and set your project allocation if you have multiple TACC projects:
# #SBATCH -A <YOUR_TACC_ALLOCATION>

set -euo pipefail

REPO_DIR="${SLURM_SUBMIT_DIR:-$PWD}"
source "$REPO_DIR/env_vista.sh"

RUN_DIR="${SCRATCH:-$REPO_DIR}/vista_mountain_runs/dev_${SLURM_JOB_ID}"
mkdir -p "$RUN_DIR"

echo "Running on TACC Vista GH200 node: $(hostname)"
nvidia-smi || true

"$REPO_DIR/target/release/vista_mountain_pass" \
    --rounds 24 \
    --batch-size 262144 \
    --max-board-nodes 24 \
    --min-peak-monoms 500 \
    --max-peak-monoms 20000 \
    --max-per-school 12 \
    --lean-bin "$LEAN_BIN" \
    --lean-lib "$REPO_DIR/lean" \
    --out-dir "$RUN_DIR" \
    --congress-dir "$RUN_DIR/congress"

echo "Results & Lean-certified theorems written to: $RUN_DIR"
cat "$RUN_DIR/DISCOVERIES_node0.md"
