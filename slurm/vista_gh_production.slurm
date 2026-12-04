#!/bin/bash
#SBATCH -J mountain_gh8
#SBATCH -o mountain_gh8.o%j
#SBATCH -e mountain_gh8.e%j
#SBATCH -p gh
#SBATCH -N 8
#SBATCH -n 8
#SBATCH -t 06:00:00

# Optional: uncomment and set your project allocation if you have multiple TACC projects:
# #SBATCH -A <YOUR_TACC_ALLOCATION>

set -euo pipefail

REPO_DIR="${SLURM_SUBMIT_DIR:-$PWD}"
source "$REPO_DIR/env_vista.sh"

RUN_DIR="${SCRATCH:-$REPO_DIR}/vista_mountain_runs/prod_${SLURM_JOB_ID}"
CONGRESS_DIR="$RUN_DIR/congress"
mkdir -p "$CONGRESS_DIR"

echo "Launching 8-Node GH200 Archipelago (576 Grace ARM64 cores + 8 H200 GPUs = 32 Schools)"
echo "Output directory: $RUN_DIR"

# Launch 1 archipelago process per GH200 node (each driving all 72 Grace cores + 1 H200 GPU!)
srun -N "${SLURM_NNODES}" -n "${SLURM_NNODES}" --ntasks-per-node=1 \
    "$REPO_DIR/target/release/vista_mountain_pass" \
    --rounds 120 \
    --batch-size 524288 \
    --max-board-nodes 24 \
    --min-peak-monoms 1000 \
    --max-peak-monoms 25000 \
    --max-per-school 16 \
    --lean-bin "$LEAN_BIN" \
    --lean-lib "$REPO_DIR/lean" \
    --out-dir "$RUN_DIR" \
    --congress-dir "$CONGRESS_DIR"

# Merge global cross-node Hall of Fame sorted by Swell Ratio
echo "========================================================================"
echo "  GLOBAL 8-NODE GH200 TOP MOUNTAIN-PASS DISCOVERIES"
echo "========================================================================"
sort -t$'\t' -k5,5nr "$CONGRESS_DIR"/node_*_latest.tsv | head -n 40 | tee "$RUN_DIR/GLOBAL_TOP40.tsv"

# Archive verified Lean proofs & Markdown reports to $WORK
if [ -n "${WORK:-}" ]; then
    ARCHIVE_DIR="$WORK/vista_mountain_archive/job_${SLURM_JOB_ID}"
    mkdir -p "$ARCHIVE_DIR"
    cp -r "$RUN_DIR"/DISCOVERIES_node*.md "$RUN_DIR"/verified_discoveries_node*.lean "$RUN_DIR/GLOBAL_TOP40.tsv" "$ARCHIVE_DIR/"
    echo "Archived Lean-certified discoveries to: $ARCHIVE_DIR"
fi
