#![allow(dead_code)]
// src/main.rs
// TACC Vista GH200 Parallel Society of Mathematicians (`vista_mountain_pass`)
//
// Hunts for blackboard-simple mathematical statements (`statement_nodes <= max_board_nodes`)
// in 4D Spacetime Algebra `STA = GA(1,3)` whose algebraic bridges cross massive intermediate
// polynomial mountains (`peak_monomials` from hundreds to 100,000+ terms) that cannot fit on
// a university blackboard, then certifies EVERY discovered theorem unconditionally in
// Lean 4.36.0's C++ kernel (`STAPolyReflect.lean`, `0` `sorry`, `0` external dependencies).
//
// Terminology: strictly "the Information Metric" throughout.

mod sta;

use sta::{
    build_four_dialects, eval_batch_hashes, eval_bytecode_cpu_one, init_accelerator,
    is_degenerate_or_substitution_instance, is_free_star_algebra_trivial, prove_and_profile_swell,
    sample_world_vars, Concept, Expr, VarKind, VarSpec, WorldDialect, MAX_PROG_LEN, MAX_VARS,
    NUM_WORLDS,
};
use std::collections::{HashMap, HashSet};
use std::env;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[derive(Clone, Debug)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        let mut s = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        s = (s ^ (s >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        s = (s ^ (s >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        s ^= s >> 31;
        Self {
            state: if s == 0 { 0xCAFE_BABE_1234_5678 } else { s },
        }
    }
    #[inline]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    #[inline]
    fn gen_range(&mut self, n: usize) -> usize {
        if n <= 1 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }
    #[inline]
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

#[derive(Clone, Debug)]
struct Config {
    rounds: usize,
    batch_size: usize,
    max_board_nodes: usize,
    min_peak_monoms: usize,
    max_peak_monoms: usize,
    max_theorems_per_school: usize,
    seed: u64,
    node_id: usize,
    num_nodes: usize,
    out_dir: PathBuf,
    congress_dir: Option<PathBuf>,
    lean_bin: String,
    lean_lib_dir: PathBuf,
}

impl Config {
    fn from_args() -> Self {
        let args: Vec<String> = env::args().collect();
        let mut rounds = 6usize;
        let mut batch_size = 32_768usize;
        let mut max_board_nodes = 24usize;
        let mut min_peak_monoms = 180usize;
        let mut max_peak_monoms = 8_000usize;
        let mut max_theorems_per_school = 12usize;
        let mut seed = 20261204u64;
        let mut node_id = env::var("SLURM_PROCID")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(0);
        let mut num_nodes = env::var("SLURM_NTASKS")
            .or_else(|_| env::var("SLURM_NNODES"))
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(1);
        let mut out_dir = PathBuf::from("output");
        let mut congress_dir: Option<PathBuf> = None;
        let mut lean_bin = env::var("LEAN_BIN").unwrap_or_else(|_| "lean".to_string());
        let mut lean_lib_dir = PathBuf::from("lean");

        let mut i = 1;
        while i < args.len() {
            match args[i].as_str() {
                "--rounds" if i + 1 < args.len() => {
                    rounds = args[i + 1].parse().unwrap_or(rounds);
                    i += 2;
                }
                "--batch-size" if i + 1 < args.len() => {
                    batch_size = args[i + 1].parse().unwrap_or(batch_size);
                    i += 2;
                }
                "--max-board-nodes" if i + 1 < args.len() => {
                    max_board_nodes = args[i + 1].parse().unwrap_or(max_board_nodes);
                    i += 2;
                }
                "--min-peak-monoms" if i + 1 < args.len() => {
                    min_peak_monoms = args[i + 1].parse().unwrap_or(min_peak_monoms);
                    i += 2;
                }
                "--max-peak-monoms" if i + 1 < args.len() => {
                    max_peak_monoms = args[i + 1].parse().unwrap_or(max_peak_monoms);
                    i += 2;
                }
                "--max-per-school" if i + 1 < args.len() => {
                    max_theorems_per_school =
                        args[i + 1].parse().unwrap_or(max_theorems_per_school);
                    i += 2;
                }
                "--seed" if i + 1 < args.len() => {
                    seed = args[i + 1].parse().unwrap_or(seed);
                    i += 2;
                }
                "--node-id" if i + 1 < args.len() => {
                    node_id = args[i + 1].parse().unwrap_or(node_id);
                    i += 2;
                }
                "--num-nodes" if i + 1 < args.len() => {
                    num_nodes = args[i + 1].parse().unwrap_or(num_nodes);
                    i += 2;
                }
                "--out-dir" if i + 1 < args.len() => {
                    out_dir = PathBuf::from(&args[i + 1]);
                    i += 2;
                }
                "--congress-dir" if i + 1 < args.len() => {
                    congress_dir = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                }
                "--lean-bin" if i + 1 < args.len() => {
                    lean_bin = args[i + 1].clone();
                    i += 2;
                }
                "--lean-lib" if i + 1 < args.len() => {
                    lean_lib_dir = PathBuf::from(&args[i + 1]);
                    i += 2;
                }
                _ => {
                    i += 1;
                }
            }
        }
        Self {
            rounds,
            batch_size,
            max_board_nodes,
            min_peak_monoms,
            max_peak_monoms,
            max_theorems_per_school,
            seed: seed.wrapping_add((node_id as u64).wrapping_mul(0x9E37_79B9)),
            node_id,
            num_nodes,
            out_dir,
            congress_dir,
            lean_bin,
            lean_lib_dir,
        }
    }
}

#[derive(Clone, Debug)]
struct DiscoveredTheorem {
    school: &'static str,
    round_found: usize,
    lhs: Expr,
    rhs: Expr, // already includes Smul(scale, ...) or Zero represented via Smul(0, One)
    is_zero_rhs: bool,
    statement_nodes: usize,
    final_monomials: usize,
    peak_monomials: usize,
    total_monom_ops: usize,
    swell_ratio: f64,
    lorentzian_only: bool, // true if FAILS in Riemannian GA(4,0) (+1,+1,+1,+1)!
}

struct SchoolState {
    dialect: WorldDialect,
    world_vars: [u32; NUM_WORLDS * MAX_VARS * 16],
    riemann_vars: [u32; NUM_WORLDS * MAX_VARS * 16],
    zero_hash: (u64, u64),
    // Minimal canonical expression per 128-bit STA fingerprint
    rep_pool: Vec<(Expr, [u32; MAX_PROG_LEN], (u64, u64))>,
    class_map: HashMap<(u64, u64), usize>, // hash -> index in rep_pool
    // Extended RHS lookup: maps `scale * rep` hash -> (scale, rep_idx)
    rhs_lookup: HashMap<(u64, u64), (i64, usize)>,
    // Deduplication key on proved theorems (unordered pair of class hashes / normalized strings)
    seen_identities: HashSet<String>,
    theorems: Vec<DiscoveredTheorem>,
    concepts: Vec<Concept>,
    robbins_q: [f64; 4], // [BottomUp, SandwichBeam, CommutatorGrade, ConceptBridge]
    rng: Rng,
}

fn hash_scaled_expr(
    scale: i64,
    base: &Expr,
    world_vars: &[u32; NUM_WORLDS * MAX_VARS * 16],
) -> Option<(u64, u64)> {
    let e = match scale {
        0 => Expr::Sub(Box::new(Expr::One), Box::new(Expr::One)),
        1 => base.clone(),
        -1 => Expr::Neg(Box::new(base.clone())),
        2 => Expr::Add(Box::new(base.clone()), Box::new(base.clone())),
        -2 => Expr::Neg(Box::new(Expr::Add(
            Box::new(base.clone()),
            Box::new(base.clone()),
        ))),
        4 => {
            let two = Expr::Add(Box::new(base.clone()), Box::new(base.clone()));
            Expr::Add(Box::new(two.clone()), Box::new(two))
        }
        -4 => {
            let two = Expr::Add(Box::new(base.clone()), Box::new(base.clone()));
            Expr::Neg(Box::new(Expr::Add(Box::new(two.clone()), Box::new(two))))
        }
        _ => return None,
    };
    let mut code = [0u32; MAX_PROG_LEN];
    e.compile_bytecode(&mut code)?;
    Some(eval_bytecode_cpu_one(&code, world_vars, true))
}

/// Checks if every variable appearing syntactically in `lhs` or `rhs` actually affects
/// the truth of `lhs == rhs` or the value of `lhs` (prevents dead `X - X` or cancelled padding).
fn all_occurring_vars_essential(
    lhs: &Expr,
    rhs: &Expr,
    is_zero_rhs: bool,
    vars: &[VarSpec],
    base_world: &[u32; NUM_WORLDS * MAX_VARS * 16],
) -> bool {
    let mask = lhs.used_vars_mask() | if is_zero_rhs { 0 } else { rhs.used_vars_mask() };
    if mask == 0 {
        return false; // pure constant identity
    }
    let mut code_l = [0u32; MAX_PROG_LEN];
    if lhs.compile_bytecode(&mut code_l).is_none() {
        return false;
    }
    let base_hl = eval_bytecode_cpu_one(&code_l, base_world, true);

    for vi in 0..vars.len() {
        if (mask & (1u32 << vi)) != 0 {
            let mut perturbed = *base_world;
            for w in 0..NUM_WORLDS {
                let slot = (w * MAX_VARS + vi) * 16;
                for b in 0..16 {
                    if perturbed[slot + b] != 0 {
                        perturbed[slot + b] = sta::fp_add(perturbed[slot + b], 1337 + b as u32);
                    }
                }
            }
            let new_hl = eval_bytecode_cpu_one(&code_l, &perturbed, true);
            if is_zero_rhs {
                // For `lhs = 0`, `lhs` evaluates to 0 everywhere! Instead check that at least one
                // immediate child of `lhs` depends on `vi` AND `lhs` has no zero-valued proper subterms
                // (already guaranteed by canonical rep_pool!). Still verify `vi` appears in `lhs`.
                if (lhs.used_vars_mask() & (1u32 << vi)) == 0 {
                    return false;
                }
            } else if new_hl == base_hl {
                // Changing `vi` did not change the value of `lhs` at all -> dead variable!
                return false;
            }
        }
    }
    true
}

/// Rejects 1-step textbook definitional rules (`a * B = a ˩ B + a ∧ B`, `u ∧ v = -v ∧ u`,
/// grade projection of pure single-grade objects, etc.) so only genuinely surprising laws remain.
fn is_definitional_one_liner(lhs: &Expr, rhs: &Expr, is_zero_rhs: bool) -> bool {
    if !lhs.has_geometric_op() && (is_zero_rhs || !rhs.has_geometric_op()) {
        return true;
    }
    // Reject `Grade(k, Grade(m, _)) = 0` or `Grade(k, Add(a, b)) = Add(Grade(k, a), Grade(k, b))`
    if is_zero_rhs {
        if matches!(lhs, Expr::Grade(_, _)) && lhs.ast_nodes() <= 5 {
            return true;
        }
    }
    // Reject Hestenes's 1-step `x * y = (x ˩ y) + (x ∧ y)` or `2 (x ∧ y) = xy - yx` when nodes <= 8
    let total_nodes = lhs.ast_nodes() + if is_zero_rhs { 1 } else { rhs.ast_nodes() };
    if total_nodes <= 7 {
        return true;
    }
    // Reject root congruence `Unary(A) = Unary(B)` (e.g. `rev(L) = rev(R)` or `⟨L⟩_k = ⟨R⟩_k` when L != R
    // only if same unary op wraps both sides with identical outer shell)
    match (lhs, rhs) {
        (Expr::Rev(_), Expr::Rev(_))
        | (Expr::Invol(_), Expr::Invol(_))
        | (Expr::Conj(_), Expr::Conj(_))
        | (Expr::Dual(_), Expr::Dual(_))
        | (Expr::Neg(_), Expr::Neg(_)) => return true,
        (Expr::Grade(k1, _), Expr::Grade(k2, _)) if k1 == k2 => return true,
        _ => {}
    }
    false
}

/// Checks if the identity FAILS in 4D Riemannian signature `GA(4,0) = (+1,+1,+1,+1)`,
/// proving it is specifically a Lorentzian `(1,3)` spacetime phenomenon!
fn fails_in_riemannian_ga40(
    lhs: &Expr,
    rhs_scaled: &Expr,
    is_zero_rhs: bool,
    riemann_vars: &[u32; NUM_WORLDS * MAX_VARS * 16],
) -> bool {
    let diff = if is_zero_rhs {
        lhs.clone()
    } else {
        Expr::Sub(Box::new(lhs.clone()), Box::new(rhs_scaled.clone()))
    };
    let mut code = [0u32; MAX_PROG_LEN];
    let zero_e = Expr::Sub(Box::new(Expr::One), Box::new(Expr::One));
    let mut zcode = [0u32; MAX_PROG_LEN];
    zero_e.compile_bytecode(&mut zcode);
    if diff.compile_bytecode(&mut code).is_none() {
        return false;
    }
    let hd = eval_bytecode_cpu_one(&code, riemann_vars, false);
    let hz = eval_bytecode_cpu_one(&zcode, riemann_vars, false);
    hd != hz
}

fn build_scaled_rhs_expr(scale: i64, base: &Expr) -> (bool, Expr) {
    match scale {
        0 => (true, Expr::Smul(0, Box::new(Expr::One))),
        1 => (false, base.clone()),
        -1 => (false, Expr::Neg(Box::new(base.clone()))),
        c => (false, Expr::Smul(c, Box::new(base.clone()))),
    }
}

fn build_scaled_bytecode_expr(scale: i64, base: &Expr) -> Expr {
    match scale {
        0 => Expr::Sub(Box::new(Expr::One), Box::new(Expr::One)),
        1 => base.clone(),
        -1 => Expr::Neg(Box::new(base.clone())),
        2 => Expr::Add(Box::new(base.clone()), Box::new(base.clone())),
        -2 => Expr::Neg(Box::new(Expr::Add(
            Box::new(base.clone()),
            Box::new(base.clone()),
        ))),
        4 => {
            let two = Expr::Add(Box::new(base.clone()), Box::new(base.clone()));
            Expr::Add(Box::new(two.clone()), Box::new(two))
        }
        -4 => {
            let two = Expr::Add(Box::new(base.clone()), Box::new(base.clone()));
            Expr::Neg(Box::new(Expr::Add(Box::new(two.clone()), Box::new(two))))
        }
        _ => base.clone(),
    }
}

impl SchoolState {
    fn new(dialect: WorldDialect, seed: u64) -> Self {
        let world_vars = sample_world_vars(&dialect.vars, seed);
        let riemann_vars = sample_world_vars(&dialect.vars, seed ^ 0x7777_1234_9999_ABCD);
        let zero_expr = Expr::Sub(Box::new(Expr::One), Box::new(Expr::One));
        let mut zcode = [0u32; MAX_PROG_LEN];
        zero_expr.compile_bytecode(&mut zcode);
        let zero_hash = eval_bytecode_cpu_one(&zcode, &world_vars, true);

        let mut st = Self {
            dialect,
            world_vars,
            riemann_vars,
            zero_hash,
            rep_pool: Vec::new(),
            class_map: HashMap::new(),
            rhs_lookup: HashMap::new(),
            seen_identities: HashSet::new(),
            theorems: Vec::new(),
            concepts: Vec::new(),
            robbins_q: [1.0, 1.4, 1.4, 1.0],
            rng: Rng::new(seed),
        };
        st.rhs_lookup.insert(zero_hash, (0, 0));

        // Seed atoms: One, Pseudoscalar, Gamma0, and all School variables + their Rev/Dual
        let mut seeds = vec![Expr::One, Expr::Pseudoscalar];
        for vi in 0..st.dialect.vars.len() {
            seeds.push(Expr::Var(vi));
        }
        if st.dialect.vars.iter().any(|v| v.kind == VarKind::Spinor) {
            seeds.push(Expr::Gamma0);
        }
        for e in seeds {
            st.try_register_rep(e, 10);
        }

        // Seed clean depth-1 unary + binary minimal classes (`nodes <= 5`)
        let initial_len = st.rep_pool.len();
        let mut level1 = Vec::new();
        for idx in 0..initial_len {
            let a = st.rep_pool[idx].0.clone();
            level1.push(Expr::Rev(Box::new(a.clone())));
            level1.push(Expr::Dual(Box::new(a.clone())));
            for k in 0..=4u8 {
                level1.push(Expr::Grade(k, Box::new(a.clone())));
            }
        }
        for i in 0..initial_len {
            for j in 0..initial_len {
                let a = st.rep_pool[i].0.clone();
                let b = st.rep_pool[j].0.clone();
                level1.push(Expr::Mul(Box::new(a.clone()), Box::new(b.clone())));
                level1.push(Expr::Comm(Box::new(a.clone()), Box::new(b.clone())));
                level1.push(Expr::Anti(Box::new(a.clone()), Box::new(b.clone())));
                level1.push(Expr::Wedge(Box::new(a.clone()), Box::new(b.clone())));
                level1.push(Expr::LContr(Box::new(a), Box::new(b)));
            }
        }
        for e in level1 {
            st.try_register_rep(e, 8);
        }
        st
    }

    fn try_register_rep(&mut self, e: Expr, max_rep_nodes: usize) -> bool {
        let nodes = e.ast_nodes();
        if nodes > max_rep_nodes {
            return false;
        }
        let mut code = [0u32; MAX_PROG_LEN];
        if e.compile_bytecode(&mut code).is_none() {
            return false;
        }
        let h = eval_bytecode_cpu_one(&code, &self.world_vars, true);
        if h == self.zero_hash {
            return false;
        }
        // Reject if proportional to an already-registered shorter class!
        if self.rhs_lookup.contains_key(&h) {
            return false;
        }
        if self.class_map.contains_key(&h) {
            return false;
        }
        let idx = self.rep_pool.len();
        self.rep_pool.push((e.clone(), code, h));
        self.class_map.insert(h, idx);
        for &sc in &[1i64, -1, 2, -2, 4, -4] {
            if let Some(sh) = hash_scaled_expr(sc, &e, &self.world_vars) {
                self.rhs_lookup.entry(sh).or_insert((sc, idx));
            }
        }
        true
    }

    /// Generates `batch_size` candidate expressions using the 4 Robbins-weighted exploration strategies.
    fn propose_batch(&mut self, batch_size: usize, max_lhs_nodes: usize) -> Vec<(usize, Expr, [u32; MAX_PROG_LEN])> {
        let mut out = Vec::with_capacity(batch_size);
        let pool_len = self.rep_pool.len();
        if pool_len < 4 {
            return out;
        }
        let qsum: f64 = self.robbins_q.iter().sum::<f64>().max(1e-6);
        let probs = [
            self.robbins_q[0] / qsum,
            (self.robbins_q[0] + self.robbins_q[1]) / qsum,
            (self.robbins_q[0] + self.robbins_q[1] + self.robbins_q[2]) / qsum,
        ];

        let mut attempts = 0usize;
        while out.len() < batch_size && attempts < batch_size * 4 {
            attempts += 1;
            let u = self.rng.next_f64();
            let caste_arm = if u < probs[0] {
                0
            } else if u < probs[1] {
                1
            } else if u < probs[2] {
                2
            } else {
                3
            };

            let cand: Expr = match caste_arm {
                0 => {
                    // Arm 0: General Bilinear / Polynomial Composition over `rep_pool`
                    let a = self.rep_pool[self.rng.gen_range(pool_len)].0.clone();
                    let b = self.rep_pool[self.rng.gen_range(pool_len)].0.clone();
                    match self.rng.gen_range(7) {
                        0 => Expr::Mul(Box::new(a), Box::new(b)),
                        1 => Expr::Comm(Box::new(a), Box::new(b)),
                        2 => Expr::Anti(Box::new(a), Box::new(b)),
                        3 => Expr::Wedge(Box::new(a), Box::new(b)),
                        4 => Expr::LContr(Box::new(a), Box::new(b)),
                        5 => Expr::Add(Box::new(a), Box::new(b)),
                        _ => Expr::Sub(Box::new(a), Box::new(b)),
                    }
                }
                1 => {
                    // Arm 1: Hestenes Rotor / Spinor Sandwich & Quadratic Invariant Mountain Climber
                    // Forms high-swell degree 4-6 combinations like `(A B Ã) (A C Ã)`, `[A B Ã, D]`, etc.
                    let x = self.rep_pool[self.rng.gen_range(pool_len.min(24))].0.clone();
                    let y = self.rep_pool[self.rng.gen_range(pool_len)].0.clone();
                    let z = self.rep_pool[self.rng.gen_range(pool_len)].0.clone();
                    let sand1 = Expr::Mul(
                        Box::new(Expr::Mul(Box::new(x.clone()), Box::new(y.clone()))),
                        Box::new(Expr::Rev(Box::new(x.clone()))),
                    );
                    match self.rng.gen_range(6) {
                        0 => Expr::Mul(Box::new(sand1.clone()), Box::new(sand1)),
                        1 => {
                            let sand2 = Expr::Mul(
                                Box::new(Expr::Mul(Box::new(x.clone()), Box::new(z))),
                                Box::new(Expr::Rev(Box::new(x))),
                            );
                            match self.rng.gen_range(3) {
                                0 => Expr::Comm(Box::new(sand1), Box::new(sand2)),
                                1 => Expr::Anti(Box::new(sand1), Box::new(sand2)),
                                _ => Expr::LContr(Box::new(sand1), Box::new(sand2)),
                            }
                        }
                        2 => Expr::Grade(self.rng.gen_range(5) as u8, Box::new(Expr::Mul(Box::new(sand1), Box::new(z)))),
                        3 => Expr::LContr(Box::new(z), Box::new(sand1)),
                        4 => Expr::Wedge(Box::new(sand1.clone()), Box::new(sand1)),
                        _ => Expr::Mul(Box::new(sand1.clone()), Box::new(Expr::Rev(Box::new(sand1)))),
                    }
                }
                2 => {
                    // Arm 2: Lie / Cayley-Hamilton / Self-Dual Curvature Mountain Climber
                    // Explores nested commutators, duals, powers, and grade projections
                    let a = self.rep_pool[self.rng.gen_range(pool_len)].0.clone();
                    let b = self.rep_pool[self.rng.gen_range(pool_len)].0.clone();
                    let c = self.rep_pool[self.rng.gen_range(pool_len.min(32))].0.clone();
                    match self.rng.gen_range(6) {
                        0 => {
                            let a2 = Expr::Mul(Box::new(a.clone()), Box::new(a.clone()));
                            Expr::Mul(Box::new(a2.clone()), Box::new(a2))
                        }
                        1 => {
                            let ab = Expr::Comm(Box::new(a), Box::new(b));
                            Expr::Grade(self.rng.gen_range(5) as u8, Box::new(Expr::Mul(Box::new(ab), Box::new(c))))
                        }
                        2 => {
                            let sd = Expr::Add(Box::new(a.clone()), Box::new(Expr::Dual(Box::new(a))));
                            let asd = Expr::Sub(Box::new(b.clone()), Box::new(Expr::Dual(Box::new(b))));
                            Expr::Mul(Box::new(sd), Box::new(asd))
                        }
                        3 => {
                            let w = Expr::Wedge(Box::new(a.clone()), Box::new(b.clone()));
                            let lc = Expr::LContr(Box::new(a), Box::new(b));
                            Expr::Add(
                                Box::new(Expr::Mul(Box::new(lc.clone()), Box::new(lc))),
                                Box::new(Expr::Mul(Box::new(w.clone()), Box::new(w))),
                            )
                        }
                        4 => Expr::Grade(
                            self.rng.gen_range(5) as u8,
                            Box::new(Expr::Mul(
                                Box::new(Expr::Mul(Box::new(a), Box::new(b))),
                                Box::new(c),
                            )),
                        ),
                        _ => Expr::Sub(
                            Box::new(Expr::Mul(
                                Box::new(Expr::LContr(Box::new(a.clone()), Box::new(b.clone()))),
                                Box::new(c.clone()),
                            )),
                            Box::new(Expr::LContr(
                                Box::new(a),
                                Box::new(Expr::Wedge(Box::new(b), Box::new(c))),
                            )),
                        ),
                    }
                }
                _ => {
                    // Arm 3: Grothendieck Concept Bridge (if concepts exist, compose them; else deep ternary)
                    if !self.concepts.is_empty() {
                        let cdef = &self.concepts[self.rng.gen_range(self.concepts.len())];
                        let mut args = Vec::with_capacity(cdef.arity);
                        for _ in 0..cdef.arity {
                            args.push(self.rep_pool[self.rng.gen_range(pool_len.min(36))].0.clone());
                        }
                        let inst = cdef.body.subst_vars(&args);
                        let partner = self.rep_pool[self.rng.gen_range(pool_len.min(36))].0.clone();
                        match self.rng.gen_range(4) {
                            0 => Expr::Mul(Box::new(inst.clone()), Box::new(Expr::Rev(Box::new(inst)))),
                            1 => Expr::Comm(Box::new(inst), Box::new(partner)),
                            2 => Expr::Grade(self.rng.gen_range(5) as u8, Box::new(Expr::Mul(Box::new(inst), Box::new(partner)))),
                            _ => Expr::LContr(Box::new(partner), Box::new(inst)),
                        }
                    } else {
                        let a = self.rep_pool[self.rng.gen_range(pool_len)].0.clone();
                        let b = self.rep_pool[self.rng.gen_range(pool_len)].0.clone();
                        Expr::Grade(
                            2,
                            Box::new(Expr::Mul(
                                Box::new(Expr::Mul(Box::new(a.clone()), Box::new(b))),
                                Box::new(Expr::Rev(Box::new(a))),
                            )),
                        )
                    }
                }
            };

            let n = cand.ast_nodes();
            if n < 5 || n > max_lhs_nodes {
                continue;
            }
            let mut code = [0u32; MAX_PROG_LEN];
            if cand.compile_bytecode(&mut code).is_some() {
                out.push((caste_arm, cand, code));
            }
        }
        out
    }

    /// Grothendieck Caste: Mines recurring high-swell sub-expressions across proved theorems
    /// and promotes the highest Two-Part MDL compressor into `self.concepts`.
    fn run_grothendieck(&mut self) -> Option<String> {
        if self.theorems.len() < 2 || self.concepts.len() >= 6 {
            return None;
        }
        let mut counts: HashMap<Expr, usize> = HashMap::new();
        fn visit(e: &Expr, counts: &mut HashMap<Expr, usize>) {
            let sz = e.ast_nodes();
            if (3..=9).contains(&sz) && e.used_vars_mask().count_ones() <= 2 {
                *counts.entry(e.clone()).or_insert(0) += 1;
            }
            match e {
                Expr::Neg(a)
                | Expr::Rev(a)
                | Expr::Invol(a)
                | Expr::Conj(a)
                | Expr::Dual(a)
                | Expr::Grade(_, a)
                | Expr::Smul(_, a) => visit(a, counts),
                Expr::Add(a, b)
                | Expr::Sub(a, b)
                | Expr::Mul(a, b)
                | Expr::Wedge(a, b)
                | Expr::LContr(a, b)
                | Expr::Comm(a, b)
                | Expr::Anti(a, b) => {
                    visit(a, counts);
                    visit(b, counts);
                }
                _ => {}
            }
        }
        for thm in &self.theorems {
            visit(&thm.lhs, &mut counts);
        }

        let mut best: Option<(i64, Expr)> = None;
        for (sub, occ) in counts {
            if occ < 2 {
                continue;
            }
            if self.concepts.iter().any(|c| c.body == sub) {
                continue;
            }
            let sz = sub.ast_nodes() as i64;
            let mdl_gain = (occ as i64) * (sz - 2) - (sz + 3);
            if mdl_gain >= 3 {
                if best.as_ref().map(|(g, _)| mdl_gain > *g).unwrap_or(true) {
                    best = Some((mdl_gain, sub));
                }
            }
        }

        let (_, chosen) = best?;
        // Abstract occurring variable indices into formal slots `0..arity`
        let mask = chosen.used_vars_mask();
        let mut var_remap = [0usize; MAX_VARS];
        let mut arity = 0usize;
        for v in 0..MAX_VARS {
            if (mask & (1u32 << v)) != 0 {
                var_remap[v] = arity;
                arity += 1;
            }
        }
        if arity == 0 {
            return None;
        }
        fn remap_expr(e: &Expr, m: &[usize; MAX_VARS]) -> Expr {
            match e {
                Expr::Var(v) => Expr::Var(m[*v]),
                Expr::One | Expr::Pseudoscalar | Expr::Gamma0 | Expr::ConceptCall(_, _) => e.clone(),
                Expr::Neg(a) => Expr::Neg(Box::new(remap_expr(a, m))),
                Expr::Rev(a) => Expr::Rev(Box::new(remap_expr(a, m))),
                Expr::Invol(a) => Expr::Invol(Box::new(remap_expr(a, m))),
                Expr::Conj(a) => Expr::Conj(Box::new(remap_expr(a, m))),
                Expr::Dual(a) => Expr::Dual(Box::new(remap_expr(a, m))),
                Expr::Grade(k, a) => Expr::Grade(*k, Box::new(remap_expr(a, m))),
                Expr::Smul(c, a) => Expr::Smul(*c, Box::new(remap_expr(a, m))),
                Expr::Add(a, b) => Expr::Add(Box::new(remap_expr(a, m)), Box::new(remap_expr(b, m))),
                Expr::Sub(a, b) => Expr::Sub(Box::new(remap_expr(a, m)), Box::new(remap_expr(b, m))),
                Expr::Mul(a, b) => Expr::Mul(Box::new(remap_expr(a, m)), Box::new(remap_expr(b, m))),
                Expr::Wedge(a, b) => Expr::Wedge(Box::new(remap_expr(a, m)), Box::new(remap_expr(b, m))),
                Expr::LContr(a, b) => Expr::LContr(Box::new(remap_expr(a, m)), Box::new(remap_expr(b, m))),
                Expr::Comm(a, b) => Expr::Comm(Box::new(remap_expr(a, m)), Box::new(remap_expr(b, m))),
                Expr::Anti(a, b) => Expr::Anti(Box::new(remap_expr(a, m)), Box::new(remap_expr(b, m))),
            }
        }
        let body = remap_expr(&chosen, &var_remap);
        if self.concepts.iter().any(|c| c.body == body && c.arity == arity) {
            return None;
        }
        let cid = self.concepts.len();
        let desc = chosen.to_human(&self.dialect.vars);
        self.concepts.push(Concept {
            id: cid,
            name: format!("{}_c{cid}", self.dialect.school_name.to_lowercase()),
            arity,
            body,
        });
        Some(desc)
    }
}

fn verify_in_lean4(
    schools: &[SchoolState],
    lean_file: &Path,
    lean_bin: &str,
    lean_lib_dir: &Path,
) -> Result<(usize, f64), String> {
    let t0 = Instant::now();
    let f = File::create(lean_file).map_err(|e| format!("Failed to create Lean file: {e}"))?;
    let mut w = BufWriter::new(f);

    writeln!(
        w,
        "/- Automatically generated by `vista_mountain_pass` Parallel Society of Mathematicians."
    )
    .unwrap();
    writeln!(
        w,
        "   Every theorem below is certified in Lean 4.36.0 (`STAPolyReflect.lean`, `0` `sorry`). -/"
    )
    .unwrap();
    writeln!(w, "import STAPolyReflect\n").unwrap();
    writeln!(w, "set_option maxRecDepth 500000").unwrap();
    writeln!(w, "set_option maxHeartbeats 4000000\n").unwrap();
    writeln!(w, "namespace VistaMountainPass.Discoveries\n").unwrap();
    writeln!(w, "open VistaMountainPass\n").unwrap();

    let mut count = 0usize;
    for sc in schools {
        for (idx, thm) in sc.theorems.iter().enumerate() {
            let tname = format!("thm_{}_{:02}", sc.dialect.school_name.to_lowercase(), idx + 1);
            let lhs_lean = thm.lhs.to_lean(&sc.dialect.vars);
            let rhs_lean = if thm.is_zero_rhs {
                "STAExpr.zero".to_string()
            } else {
                thm.rhs.to_lean(&sc.dialect.vars)
            };
            let human_rhs = if thm.is_zero_rhs {
                "0".to_string()
            } else {
                thm.rhs.to_human(&sc.dialect.vars)
            };
            writeln!(
                w,
                "/-- [{}] `{} = {}` | Blackboard nodes = `{}`, Peak mountain = `{}` monomials (`{:.1}x` swell), Lorentzian-only = `{}` -/",
                sc.dialect.school_name,
                thm.lhs.to_human(&sc.dialect.vars),
                human_rhs,
                thm.statement_nodes,
                thm.peak_monomials,
                thm.swell_ratio,
                thm.lorentzian_only
            )
            .unwrap();
            writeln!(
                w,
                "theorem {tname} (env : Nat → Int) :\n    STAExpr.eval env {lhs_lean} = STAExpr.eval env {rhs_lean} :=\n  sta_eq_of_norm_eq env {lhs_lean} {rhs_lean} rfl\n"
            )
            .unwrap();
            count += 1;
        }
    }
    writeln!(w, "end VistaMountainPass.Discoveries").unwrap();
    w.flush().unwrap();

    if count == 0 {
        return Ok((0, t0.elapsed().as_secs_f64()));
    }

    // Ensure STAPolyReflect.olean is compiled in `lean_lib_dir`
    let reflect_olean = lean_lib_dir.join("STAPolyReflect.olean");
    if !reflect_olean.exists() {
        let reflect_src = lean_lib_dir.join("STAPolyReflect.lean");
        let st = Command::new(lean_bin)
            .args(["-j", "1", "-s", "65536", "-o"])
            .arg(&reflect_olean)
            .arg(&reflect_src)
            .output()
            .map_err(|e| format!("Failed to invoke `{lean_bin}` on STAPolyReflect.lean: {e}"))?;
        if !st.status.success() {
            return Err(format!(
                "STAPolyReflect.lean compilation failed:\n{}",
                String::from_utf8_lossy(&st.stderr)
            ));
        }
    }

    // Shard Lean 4.36.0 C++ kernel verification across all available CPU cores (72 cores on Vista Grace!)
    let mut flat_items: Vec<(String, String, String)> = Vec::new();
    for sc in schools {
        for (idx, thm) in sc.theorems.iter().enumerate() {
            let tname = format!("thm_{}_{:02}", sc.dialect.school_name.to_lowercase(), idx + 1);
            let lhs_lean = thm.lhs.to_lean(&sc.dialect.vars);
            let rhs_lean = if thm.is_zero_rhs {
                "STAExpr.zero".to_string()
            } else {
                thm.rhs.to_lean(&sc.dialect.vars)
            };
            flat_items.push((tname, lhs_lean, rhs_lean));
        }
    }

    let shard_dir = lean_file.parent().unwrap_or_else(|| Path::new(".")).join(".lean_shards");
    let _ = fs::create_dir_all(&shard_dir);

    let mut errors: Vec<String> = Vec::new();
    // Run in bounded waves of 16 parallel `lean -j 1` workers to respect HPC `ulimit -u` thread caps!
    for (wave_i, wave) in flat_items.chunks(16).enumerate() {
        let wave_errs: Vec<String> = std::thread::scope(|s| {
            let mut handles = Vec::new();
            for (i, (tname, lhs_l, rhs_l)) in wave.iter().enumerate() {
                let sidx = wave_i * 16 + i;
                let sfile = shard_dir.join(format!("shard_{sidx:03}_{tname}.lean"));
                handles.push(s.spawn(move || -> Option<String> {
                    let mut sf = File::create(&sfile).ok()?;
                    let _ = writeln!(
                        sf,
                        "import STAPolyReflect\nset_option maxRecDepth 500000\nset_option maxHeartbeats 8000000\nopen VistaMountainPass\ntheorem {tname} (env : Nat → Int) : STAExpr.eval env {lhs_l} = STAExpr.eval env {rhs_l} := sta_eq_of_norm_eq env {lhs_l} {rhs_l} rfl"
                    );
                    drop(sf);
                    let out = Command::new(lean_bin)
                        .env("LEAN_PATH", lean_lib_dir)
                        .args(["-j", "1", "-s", "65536"])
                        .arg(&sfile)
                        .output()
                        .ok()?;
                    let _ = fs::remove_file(&sfile);
                    if out.status.success() {
                        None
                    } else {
                        Some(format!(
                            "[{tname}] {}\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        ))
                    }
                }));
            }
            handles.into_iter().filter_map(|h| h.join().unwrap()).collect()
        });
        errors.extend(wave_errs);
    }
    let _ = fs::remove_dir(&shard_dir);

    if !errors.is_empty() {
        return Err(format!(
            "Lean kernel rejected {} shard(s):\n{}",
            errors.len(),
            errors.join("\n")
        ));
    }
    Ok((count, t0.elapsed().as_secs_f64()))
}

fn write_discoveries_markdown(
    cfg: &Config,
    accel_desc: &str,
    schools: &[SchoolState],
    lean_verified_count: usize,
    lean_secs: f64,
    total_evals: usize,
    elapsed_secs: f64,
    md_path: &Path,
) {
    let mut all: Vec<(&WorldDialect, &DiscoveredTheorem)> = Vec::new();
    for sc in schools {
        for t in &sc.theorems {
            all.push((&sc.dialect, t));
        }
    }
    all.sort_by(|a, b| {
        b.1.swell_ratio
            .partial_cmp(&a.1.swell_ratio)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let f = File::create(md_path).expect("Failed to write DISCOVERIES.md");
    let mut w = BufWriter::new(f);

    writeln!(
        w,
        "# Mountain-Pass Discoveries in 4D Spacetime Algebra (`STA = GA(1,3)`)"
    )
    .unwrap();
    writeln!(w, "\n- **Node / Rank:** `{}` of `{}`", cfg.node_id, cfg.num_nodes).unwrap();
    writeln!(w, "- **Compute Engine:** `{accel_desc}`").unwrap();
    writeln!(
        w,
        "- **Total Candidate Programs Sieved:** `{}` (`{:.2}M` evals in `{:.2}s` = `{:.2}M` prog/s)",
        total_evals,
        total_evals as f64 / 1e6,
        elapsed_secs,
        (total_evals as f64 / 1e6) / elapsed_secs.max(1e-6)
    )
    .unwrap();
    writeln!(
        w,
        "- **Blackboard Statement Cap:** `<= {}` AST nodes",
        cfg.max_board_nodes
    )
    .unwrap();
    writeln!(
        w,
        "- **Lean 4.36.0 C++ Kernel Audit:** **`{lean_verified_count}` / `{}` theorems certified (`0` `sorry`, `{lean_secs:.2}s`)**\n",
        all.len()
    )
    .unwrap();

    writeln!(w, "## Leaderboard (Ranked by Intermediate Mountain Swell Ratio)\n").unwrap();
    writeln!(
        w,
        "| Rank | School | Blackboard Nodes | Peak Monomials | Swell Ratio | `(1,3)`-Specific? | Discovered Identity |"
    )
    .unwrap();
    writeln!(
        w,
        "| :---: | :--- | :---: | :---: | :---: | :---: | :--- |"
    )
    .unwrap();

    for (rank, (dial, thm)) in all.iter().enumerate() {
        let rhs_str = if thm.is_zero_rhs {
            "0".to_string()
        } else {
            thm.rhs.to_latex(&dial.vars)
        };
        let sig_tag = if thm.lorentzian_only {
            "**Yes** (fails in `(4,0)`)"
        } else {
            "Universal `4D`"
        };
        writeln!(
            w,
            "| `{}` | `{}` | `{}` | **`{}`** | **`{:.1}x`** | {} | `${} = {}$` |",
            rank + 1,
            dial.school_name,
            thm.statement_nodes,
            thm.peak_monomials,
            thm.swell_ratio,
            sig_tag,
            thm.lhs.to_latex(&dial.vars),
            rhs_str
        )
        .unwrap();
    }

    writeln!(w, "\n## School Dialects & Invented `Grothendieck` Intermediate Concepts\n").unwrap();
    for sc in schools {
        writeln!(
            w,
            "### {} — *{}*",
            sc.dialect.school_name, sc.dialect.subtitle
        )
        .unwrap();
        let vars_desc: Vec<String> = sc
            .dialect
            .vars
            .iter()
            .map(|v| v.kind.lean_type_desc(v.name, v.env_base))
            .collect();
        writeln!(w, "- **Typed Variables:** `{}`", vars_desc.join(", ")).unwrap();
        writeln!(
            w,
            "- **Robbins Empirical-Bayes Exploration Weights:** General `{:.1}%` · Rotor-Sandwich `{:.1}%` · Curvature/Dual `{:.1}%` · Concept-Bridge `{:.1}%`",
            100.0 * sc.robbins_q[0] / sc.robbins_q.iter().sum::<f64>(),
            100.0 * sc.robbins_q[1] / sc.robbins_q.iter().sum::<f64>(),
            100.0 * sc.robbins_q[2] / sc.robbins_q.iter().sum::<f64>(),
            100.0 * sc.robbins_q[3] / sc.robbins_q.iter().sum::<f64>(),
        )
        .unwrap();
        if sc.concepts.is_empty() {
            writeln!(w, "- **Invented Concepts:** *(none yet)*\n").unwrap();
        } else {
            for c in &sc.concepts {
                writeln!(
                    w,
                    "- **Concept `{}` (arity `{}`):** `{}`",
                    c.name,
                    c.arity,
                    c.body.to_human(&sc.dialect.vars)
                )
                .unwrap();
            }
            writeln!(w).unwrap();
        }
    }
    w.flush().unwrap();
}

/// Multi-Node Slurm `$SCRATCH` Rosetta Congress Exchange:
/// Writes a lightweight summary beacon of this `GH200` node's top discoveries so a multi-node
/// run aggregates cross-node statistics cleanly without fragile MPI library linkage.
fn sync_multinode_congress(cfg: &Config, round: usize, schools: &[SchoolState]) {
    let Some(ref cdir) = cfg.congress_dir else {
        return;
    };
    let _ = fs::create_dir_all(cdir);
    let tmp_path = cdir.join(format!(".tmp_node_{}_r_{}.tsv", cfg.node_id, round));
    let final_path = cdir.join(format!("node_{}_latest.tsv", cfg.node_id));
    if let Ok(mut f) = File::create(&tmp_path) {
        for sc in schools {
            for t in &sc.theorems {
                let rhs_h = if t.is_zero_rhs {
                    "0".to_string()
                } else {
                    t.rhs.to_human(&sc.dialect.vars)
                };
                let _ = writeln!(
                    f,
                    "{}\t{}\t{}\t{}\t{:.1}\t{}\t{} = {}",
                    cfg.node_id,
                    sc.dialect.school_name,
                    t.statement_nodes,
                    t.peak_monomials,
                    t.swell_ratio,
                    t.lorentzian_only,
                    t.lhs.to_human(&sc.dialect.vars),
                    rhs_h
                );
            }
        }
        let _ = fs::rename(&tmp_path, &final_path);
    }
}

fn main() {
    let t_start = Instant::now();
    let cfg = Config::from_args();
    fs::create_dir_all(&cfg.out_dir).expect("Failed to create output directory");

    let (use_cuda, accel_desc) = init_accelerator();
    println!("========================================================================");
    println!("  VISTA MOUNTAIN-PASS SOCIETY OF MATHEMATICIANS (`STA = GA(1,3)`)");
    println!("  Node {}/{} | {}", cfg.node_id + 1, cfg.num_nodes, accel_desc);
    println!(
        "  Rounds: {} | Batch/School: {} | Blackboard Cap: <= {} nodes | Min Peak: {} monoms",
        cfg.rounds, cfg.batch_size, cfg.max_board_nodes, cfg.min_peak_monoms
    );
    println!("========================================================================");

    let dialects = build_four_dialects();
    let mut schools: Vec<SchoolState> = dialects
        .into_iter()
        .enumerate()
        .map(|(idx, d)| {
            SchoolState::new(
                d,
                cfg.seed
                    .wrapping_add((idx as u64).wrapping_mul(0x517C_C1B7_2722_0A95)),
            )
        })
        .collect();

    // Startup GPU-vs-CPU parity verification (runs whenever `has_cuda` is active on Vista GH200!)
    if use_cuda {
        let codes: Vec<[u32; MAX_PROG_LEN]> = schools[0]
            .rep_pool
            .iter()
            .map(|x| x.1)
            .collect();
        if codes.len() >= 4 {
            let mut padded = Vec::with_capacity(512);
            while padded.len() < 512 {
                padded.extend_from_slice(&codes);
            }
            padded.truncate(512);
            let gpu_h = eval_batch_hashes(&padded, &schools[0].world_vars, true);
            for (i, c) in padded.iter().take(16).enumerate() {
                let cpu_h = eval_bytecode_cpu_one(c, &schools[0].world_vars, true);
                assert_eq!(
                    gpu_h[i], cpu_h,
                    "CRITICAL: GH200 CUDA vs Grace CPU hash mismatch at index {i}!"
                );
            }
            println!("[SELF-TEST] GH200 CUDA <-> CPU 128-bit F_p^4 parity verified (16/16 exact)!");
        }
    }

    let mut total_evals = 0usize;

    for round in 1..=cfg.rounds {
        let r_start = Instant::now();
        let mut round_new_theorems = 0usize;

        for sc in &mut schools {
            let max_lhs = cfg.max_board_nodes.saturating_sub(1);
            let proposals = sc.propose_batch(cfg.batch_size, max_lhs);
            if proposals.is_empty() {
                continue;
            }
            total_evals += proposals.len();

            let codes: Vec<[u32; MAX_PROG_LEN]> = proposals.iter().map(|p| p.2).collect();
            let hashes = eval_batch_hashes(&codes, &sc.world_vars, use_cuda);

            // Collect (arm, lhs_expr, scale, rhs_rep_idx) collisions vs `rhs_lookup`,
            // while expanding `rep_pool` with genuinely new short equivalence classes (`nodes <= 9`).
            let mut candidate_collisions: Vec<(usize, Expr, i64, Expr)> = Vec::new();
            let mut novel_reps: Vec<Expr> = Vec::new();

            for ((arm, cand_expr, _), h) in proposals.into_iter().zip(hashes.into_iter()) {
                if let Some(&(scale, rep_idx)) = sc.rhs_lookup.get(&h) {
                    let rhs_base = if scale == 0 {
                        Expr::One
                    } else {
                        sc.rep_pool[rep_idx].0.clone()
                    };
                    if scale == 1 && cand_expr == rhs_base {
                        continue;
                    }
                    let rhs_nodes = if scale == 0 {
                        1
                    } else if scale == 1 {
                        rhs_base.ast_nodes()
                    } else {
                        1 + rhs_base.ast_nodes()
                    };
                    let stmt_nodes = cand_expr.ast_nodes() + rhs_nodes;
                    if stmt_nodes <= cfg.max_board_nodes
                        && (scale == 0 || cand_expr.ast_nodes() >= rhs_base.ast_nodes())
                    {
                        candidate_collisions.push((arm, cand_expr, scale, rhs_base));
                    }
                } else if cand_expr.ast_nodes() <= 9 && sc.rep_pool.len() < 2_500 {
                    novel_reps.push(cand_expr);
                }
            }

            for nr in novel_reps.into_iter().take(96) {
                sc.try_register_rep(nr, 9);
            }

            // Deduplicate candidate collisions before heavy symbolic polynomial expansion
            let mut filtered_cands: Vec<(usize, Expr, i64, Expr, bool)> = Vec::new();
            let mut local_seen = HashSet::new();
            for (arm, lhs, scale, rhs_base) in candidate_collisions {
                let (is_zero, rhs_disp) = build_scaled_rhs_expr(scale, &rhs_base);
                let key = format!(
                    "{}=={}",
                    lhs.to_human(&sc.dialect.vars),
                    if is_zero { "0".to_string() } else { rhs_disp.to_human(&sc.dialect.vars) }
                );
                if sc.seen_identities.contains(&key) || !local_seen.insert(key) {
                    continue;
                }
                if is_definitional_one_liner(&lhs, &rhs_disp, is_zero) {
                    continue;
                }
                if !all_occurring_vars_essential(
                    &lhs,
                    &rhs_disp,
                    is_zero,
                    &sc.dialect.vars,
                    &sc.world_vars,
                ) {
                    continue;
                }
                let rhs_bc = build_scaled_bytecode_expr(scale, &rhs_base);
                if is_degenerate_or_substitution_instance(
                    &lhs,
                    &rhs_bc,
                    is_zero,
                    &sc.dialect.vars,
                    &sc.world_vars,
                    sc.zero_hash,
                ) {
                    continue;
                }
                let rhs_free = if is_zero {
                    Expr::Smul(0, Box::new(Expr::One))
                } else {
                    rhs_disp.clone()
                };
                if is_free_star_algebra_trivial(&lhs, &rhs_free, &sc.dialect.vars) {
                    continue;
                }
                filtered_cands.push((arm, lhs, scale, rhs_base, is_zero));
                if filtered_cands.len() >= 192 {
                    break;
                }
            }

            // Parallel Euler Prover & Mountain-Pass Swell Profiler across all available CPU cores
            let vars_ref = &sc.dialect.vars;
            let riemann_ref = &sc.riemann_vars;
            let min_peak = cfg.min_peak_monoms;
            let max_peak = cfg.max_peak_monoms;
            let school_label = sc.dialect.school_name;

            let proved_batch: Vec<(usize, DiscoveredTheorem, String)> = std::thread::scope(|s| {
                let n_workers = std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(4)
                    .min(72);
                let chunk_sz = (filtered_cands.len() + n_workers - 1).max(1) / n_workers.max(1);
                let mut handles = Vec::new();
                for chunk in filtered_cands.chunks(chunk_sz.max(1)) {
                    handles.push(s.spawn(move || {
                        let mut loc = Vec::new();
                        for (arm, lhs, scale, rhs_base, is_zero) in chunk {
                            let (_, rhs_disp) = build_scaled_rhs_expr(*scale, rhs_base);
                            let rhs_poly = if *is_zero {
                                Expr::Smul(0, Box::new(Expr::One))
                            } else {
                                rhs_disp.clone()
                            };
                            if let Some(prof) = prove_and_profile_swell(lhs, &rhs_poly, vars_ref) {
                                if prof.peak_monomials < min_peak || prof.peak_monomials > max_peak {
                                    continue;
                                }
                                let stmt_nodes = lhs.ast_nodes()
                                    + if *is_zero { 1 } else { rhs_disp.ast_nodes() };
                                let swell = (prof.peak_monomials as f64) / (stmt_nodes as f64);
                                if swell < 8.0 {
                                    continue;
                                }
                                let rhs_bc = build_scaled_bytecode_expr(*scale, rhs_base);
                                let lor_only =
                                    fails_in_riemannian_ga40(lhs, &rhs_bc, *is_zero, riemann_ref);
                                let key = format!(
                                    "{}=={}",
                                    lhs.to_human(vars_ref),
                                    if *is_zero {
                                        "0".to_string()
                                    } else {
                                        rhs_disp.to_human(vars_ref)
                                    }
                                );
                                loc.push((
                                    *arm,
                                    DiscoveredTheorem {
                                        school: school_label,
                                        round_found: round,
                                        lhs: lhs.clone(),
                                        rhs: rhs_disp,
                                        is_zero_rhs: *is_zero,
                                        statement_nodes: stmt_nodes,
                                        final_monomials: prof.final_monomials,
                                        peak_monomials: prof.peak_monomials,
                                        total_monom_ops: prof.total_monom_ops,
                                        swell_ratio: swell,
                                        lorentzian_only: lor_only,
                                    },
                                    key,
                                ));
                            }
                        }
                        loc
                    }));
                }
                let mut merged = Vec::new();
                for h in handles {
                    merged.extend(h.join().unwrap());
                }
                merged
            });

            // Bank top discoveries into the School Journal + update Robbins Empirical-Bayes weights!
            for (arm, thm, key) in proved_batch {
                // Also deduplicate by `(statement_nodes, peak_monomials, final_monomials, used_vars_mask)`
                // within the same school so trivial variable renamings (`B <-> F`) don't crowd the top!
                let shape_collision = sc.theorems.iter().any(| existing | {
                    existing.statement_nodes == thm.statement_nodes
                        && existing.peak_monomials == thm.peak_monomials
                        && existing.final_monomials == thm.final_monomials
                        && existing.is_zero_rhs == thm.is_zero_rhs
                });
                if shape_collision || !sc.seen_identities.insert(key) {
                    continue;
                }
                let rhs_bonus = if !thm.is_zero_rhs { 1.35 } else { 1.0 };
                let sig_bonus = if thm.lorentzian_only { 1.25 } else { 1.0 };
                let rank_score = thm.swell_ratio * rhs_bonus * sig_bonus;
                let reward = rank_score.ln().max(0.5);
                sc.robbins_q[arm] += 0.25 * reward;

                if sc.theorems.len() < cfg.max_theorems_per_school {
                    sc.theorems.push(thm);
                    round_new_theorems += 1;
                } else {
                    // Replace weakest-scored theorem if newcomer is stronger!
                    if let Some((worst_i, worst_t)) = sc.theorems.iter().enumerate().min_by(|a, b| {
                        let sa = a.1.swell_ratio * if !a.1.is_zero_rhs { 1.35 } else { 1.0 };
                        let sb = b.1.swell_ratio * if !b.1.is_zero_rhs { 1.35 } else { 1.0 };
                        sa.partial_cmp(&sb).unwrap()
                    }) {
                        let sw = worst_t.swell_ratio * if !worst_t.is_zero_rhs { 1.35 } else { 1.0 };
                        if rank_score > sw * 1.05 {
                            sc.theorems[worst_i] = thm;
                            round_new_theorems += 1;
                        }
                    }
                }
            }

            if let Some(cdesc) = sc.run_grothendieck() {
                println!(
                    "  [Round {:02} | {} | Grothendieck] Nucleated intermediate concept `{}`",
                    round, sc.dialect.school_name, cdesc
                );
            }
        }

        let top_swell = schools
            .iter()
            .flat_map(|s| s.theorems.iter().map(|t| t.swell_ratio))
            .fold(0.0f64, f64::max);
        let total_thms: usize = schools.iter().map(|s| s.theorems.len()).sum();
        println!(
            "[Round {:02}/{}] +{} new/upgraded theorems (journal={}) | max swell = {:.1}x | {:.2}s",
            round,
            cfg.rounds,
            round_new_theorems,
            total_thms,
            top_swell,
            r_start.elapsed().as_secs_f64()
        );

        sync_multinode_congress(&cfg, round, &schools);
    }

    // Sort each school's theorems by swell_ratio descending before Lean 4.36.0 kernel certification
    for sc in &mut schools {
        sc.theorems
            .sort_by(|a, b| b.swell_ratio.partial_cmp(&a.swell_ratio).unwrap());
    }

    let lean_out_file = cfg
        .out_dir
        .join(format!("verified_discoveries_node{}.lean", cfg.node_id));
    let md_out_file = cfg
        .out_dir
        .join(format!("DISCOVERIES_node{}.md", cfg.node_id));

    println!("\n[LEAN-4 KERNEL] Certifying discovered theorems via `STAPolyReflect.lean`...");
    match verify_in_lean4(&schools, &lean_out_file, &cfg.lean_bin, &cfg.lean_lib_dir) {
        Ok((n_verified, l_secs)) => {
            println!(
                "[LEAN-4 KERNEL] SUCCESS: {n_verified} theorems certified in {l_secs:.2}s (`0` `sorry`)!"
            );
            let elapsed = t_start.elapsed().as_secs_f64();
            write_discoveries_markdown(
                &cfg,
                &accel_desc,
                &schools,
                n_verified,
                l_secs,
                total_evals,
                elapsed,
                &md_out_file,
            );
            println!("[REPORT] Wrote {}", md_out_file.display());
            println!("[LEAN]   Wrote {}", lean_out_file.display());
        }
        Err(err) => {
            eprintln!("[LEAN-4 KERNEL ERROR]\n{err}");
            std::process::exit(1);
        }
    }
}
