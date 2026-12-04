#![allow(dead_code)]
// src/sta.rs
// Exact 4D Spacetime Algebra `STA = GA(1,3)` Symbolic, Modular (GH200 CUDA + Multi-Core CPU),
// Free Star-Algebra Anti-Slop Filter, and Lean 4.36.0 Reflective Proof Emitter.

use std::collections::HashMap;
use std::sync::OnceLock;

pub const MOD_P: u32 = 2_147_483_647; // 2^31 - 1
pub const NUM_WORLDS: usize = 4;
pub const MAX_PROG_LEN: usize = 32;
pub const MAX_VARS: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum VarKind {
    Spinor,      // STA^+ (8 coords: blades 0,3,5,6,9,10,12,15)
    Bivector,    // STA^2 (6 coords: blades 3,5,6,9,10,12)
    Vector,      // STA^1 (4 coords: blades 1,2,4,8)
    Paravector,  // Herm(2) (4 coords: t*1 - x*e01 - y*e02 - z*e03)
    Multivector, // Full STA (16 coords)
}

impl VarKind {
    pub fn coord_count(self) -> usize {
        match self {
            VarKind::Spinor => 8,
            VarKind::Bivector => 6,
            VarKind::Vector => 4,
            VarKind::Paravector => 4,
            VarKind::Multivector => 16,
        }
    }

    pub fn lean_type_desc(self, sym: &str, base: usize) -> String {
        match self {
            VarKind::Spinor => format!("{sym} ∈ STA⁺ (slots {base}..{})", base + 7),
            VarKind::Bivector => format!("{sym} ∈ STA² (slots {base}..{})", base + 5),
            VarKind::Vector => format!("{sym} ∈ STA¹ (slots {base}..{})", base + 3),
            VarKind::Paravector => format!("{sym} ∈ Herm(2) (slots {base}..{})", base + 3),
            VarKind::Multivector => format!("{sym} ∈ STA (slots {base}..{})", base + 15),
        }
    }
}

#[derive(Clone, Debug)]
pub struct VarSpec {
    pub name: &'static str,
    pub latex: &'static str,
    pub kind: VarKind,
    pub env_base: usize,
}

#[derive(Clone, Debug)]
pub struct WorldDialect {
    pub school_name: &'static str,
    pub subtitle: &'static str,
    pub vars: Vec<VarSpec>,
}

pub fn build_four_dialects() -> Vec<WorldDialect> {
    vec![
        // School 0: Göttingen — Hestenes Spinor-Bivector Interaction World
        WorldDialect {
            school_name: "Gottingen",
            subtitle: "Spinor-Bivector Electrodynamics & Torsion (Ψ ∈ STA⁺, B, F ∈ STA²)",
            vars: vec![
                VarSpec { name: "Ψ", latex: r"\Psi", kind: VarKind::Spinor, env_base: 0 },
                VarSpec { name: "B", latex: "B", kind: VarKind::Bivector, env_base: 8 },
                VarSpec { name: "F", latex: "F", kind: VarKind::Bivector, env_base: 14 },
            ],
        },
        // School 1: Kerala — Spacetime Rotor-Vector-Bivector World
        WorldDialect {
            school_name: "Kerala",
            subtitle: "Lorentz Rotor, 4-Vector & Bivector Geometry (Ψ ∈ STA⁺, u, v ∈ STA¹, B ∈ STA²)",
            vars: vec![
                VarSpec { name: "Ψ", latex: r"\Psi", kind: VarKind::Spinor, env_base: 0 },
                VarSpec { name: "u", latex: "u", kind: VarKind::Vector, env_base: 8 },
                VarSpec { name: "v", latex: "v", kind: VarKind::Vector, env_base: 12 },
                VarSpec { name: "B", latex: "B", kind: VarKind::Bivector, env_base: 16 },
            ],
        },
        // School 2: Paris — Pure Gauge Bivector Curvature World (so(1,3) ~ sl(2,C))
        WorldDialect {
            school_name: "Paris",
            subtitle: "4D Gauge Bivector Algebra (A, B, C ∈ STA²)",
            vars: vec![
                VarSpec { name: "A", latex: "A", kind: VarKind::Bivector, env_base: 0 },
                VarSpec { name: "B", latex: "B", kind: VarKind::Bivector, env_base: 6 },
                VarSpec { name: "C", latex: "C", kind: VarKind::Bivector, env_base: 12 },
            ],
        },
        // School 3: Moscow — Hermitian Paravector & Spinor Cone World
        WorldDialect {
            school_name: "Moscow",
            subtitle: "Herm(2) Paravectors & General Multivectors (X, Y ∈ Herm(2), M ∈ STA)",
            vars: vec![
                VarSpec { name: "X", latex: "X", kind: VarKind::Paravector, env_base: 0 },
                VarSpec { name: "Y", latex: "Y", kind: VarKind::Paravector, env_base: 4 },
                VarSpec { name: "M", latex: "M", kind: VarKind::Multivector, env_base: 8 },
            ],
        },
    ]
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Expr {
    One,
    Pseudoscalar,
    Gamma0,
    Var(usize),
    ConceptCall(usize, Vec<Expr>),
    Neg(Box<Expr>),
    Rev(Box<Expr>),
    Invol(Box<Expr>),
    Conj(Box<Expr>),
    Dual(Box<Expr>),
    Grade(u8, Box<Expr>),
    Smul(i64, Box<Expr>),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Wedge(Box<Expr>, Box<Expr>),
    LContr(Box<Expr>, Box<Expr>),
    Comm(Box<Expr>, Box<Expr>),
    Anti(Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug)]
pub struct Concept {
    pub id: usize,
    pub name: String,
    pub arity: usize,
    pub body: Expr, // uses Var(0..arity) as formal slots
}

impl Expr {
    pub fn ast_nodes(&self) -> usize {
        match self {
            Expr::One | Expr::Pseudoscalar | Expr::Gamma0 | Expr::Var(_) => 1,
            Expr::ConceptCall(_, args) => 1 + args.iter().map(|a| a.ast_nodes()).sum::<usize>(),
            Expr::Neg(a)
            | Expr::Rev(a)
            | Expr::Invol(a)
            | Expr::Conj(a)
            | Expr::Dual(a)
            | Expr::Grade(_, a)
            | Expr::Smul(_, a) => 1 + a.ast_nodes(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Wedge(a, b)
            | Expr::LContr(a, b)
            | Expr::Comm(a, b)
            | Expr::Anti(a, b) => 1 + a.ast_nodes() + b.ast_nodes(),
        }
    }

    pub fn unfold_concepts(&self, concepts: &[Concept]) -> Expr {
        match self {
            Expr::One | Expr::Pseudoscalar | Expr::Gamma0 | Expr::Var(_) => self.clone(),
            Expr::ConceptCall(cid, args) => {
                let uargs: Vec<Expr> = args.iter().map(|a| a.unfold_concepts(concepts)).collect();
                if let Some(c) = concepts.iter().find(|c| c.id == *cid) {
                    c.body.subst_vars(&uargs).unfold_concepts(concepts)
                } else {
                    Expr::One
                }
            }
            Expr::Neg(a) => Expr::Neg(Box::new(a.unfold_concepts(concepts))),
            Expr::Rev(a) => Expr::Rev(Box::new(a.unfold_concepts(concepts))),
            Expr::Invol(a) => Expr::Invol(Box::new(a.unfold_concepts(concepts))),
            Expr::Conj(a) => Expr::Conj(Box::new(a.unfold_concepts(concepts))),
            Expr::Dual(a) => Expr::Dual(Box::new(a.unfold_concepts(concepts))),
            Expr::Grade(k, a) => Expr::Grade(*k, Box::new(a.unfold_concepts(concepts))),
            Expr::Smul(c, a) => Expr::Smul(*c, Box::new(a.unfold_concepts(concepts))),
            Expr::Add(a, b) => Expr::Add(
                Box::new(a.unfold_concepts(concepts)),
                Box::new(b.unfold_concepts(concepts)),
            ),
            Expr::Sub(a, b) => Expr::Sub(
                Box::new(a.unfold_concepts(concepts)),
                Box::new(b.unfold_concepts(concepts)),
            ),
            Expr::Mul(a, b) => Expr::Mul(
                Box::new(a.unfold_concepts(concepts)),
                Box::new(b.unfold_concepts(concepts)),
            ),
            Expr::Wedge(a, b) => Expr::Wedge(
                Box::new(a.unfold_concepts(concepts)),
                Box::new(b.unfold_concepts(concepts)),
            ),
            Expr::LContr(a, b) => Expr::LContr(
                Box::new(a.unfold_concepts(concepts)),
                Box::new(b.unfold_concepts(concepts)),
            ),
            Expr::Comm(a, b) => Expr::Comm(
                Box::new(a.unfold_concepts(concepts)),
                Box::new(b.unfold_concepts(concepts)),
            ),
            Expr::Anti(a, b) => Expr::Anti(
                Box::new(a.unfold_concepts(concepts)),
                Box::new(b.unfold_concepts(concepts)),
            ),
        }
    }

    pub fn subst_vars(&self, args: &[Expr]) -> Expr {
        match self {
            Expr::Var(i) => args.get(*i).cloned().unwrap_or(Expr::Var(*i)),
            Expr::One | Expr::Pseudoscalar | Expr::Gamma0 => self.clone(),
            Expr::ConceptCall(cid, xs) => {
                Expr::ConceptCall(*cid, xs.iter().map(|x| x.subst_vars(args)).collect())
            }
            Expr::Neg(a) => Expr::Neg(Box::new(a.subst_vars(args))),
            Expr::Rev(a) => Expr::Rev(Box::new(a.subst_vars(args))),
            Expr::Invol(a) => Expr::Invol(Box::new(a.subst_vars(args))),
            Expr::Conj(a) => Expr::Conj(Box::new(a.subst_vars(args))),
            Expr::Dual(a) => Expr::Dual(Box::new(a.subst_vars(args))),
            Expr::Grade(k, a) => Expr::Grade(*k, Box::new(a.subst_vars(args))),
            Expr::Smul(c, a) => Expr::Smul(*c, Box::new(a.subst_vars(args))),
            Expr::Add(a, b) => Expr::Add(Box::new(a.subst_vars(args)), Box::new(b.subst_vars(args))),
            Expr::Sub(a, b) => Expr::Sub(Box::new(a.subst_vars(args)), Box::new(b.subst_vars(args))),
            Expr::Mul(a, b) => Expr::Mul(Box::new(a.subst_vars(args)), Box::new(b.subst_vars(args))),
            Expr::Wedge(a, b) => {
                Expr::Wedge(Box::new(a.subst_vars(args)), Box::new(b.subst_vars(args)))
            }
            Expr::LContr(a, b) => {
                Expr::LContr(Box::new(a.subst_vars(args)), Box::new(b.subst_vars(args)))
            }
            Expr::Comm(a, b) => {
                Expr::Comm(Box::new(a.subst_vars(args)), Box::new(b.subst_vars(args)))
            }
            Expr::Anti(a, b) => {
                Expr::Anti(Box::new(a.subst_vars(args)), Box::new(b.subst_vars(args)))
            }
        }
    }

    pub fn used_vars_mask(&self) -> u32 {
        match self {
            Expr::Var(i) => 1u32 << (*i as u32),
            Expr::One | Expr::Pseudoscalar | Expr::Gamma0 => 0,
            Expr::ConceptCall(_, xs) => xs.iter().fold(0, |acc, x| acc | x.used_vars_mask()),
            Expr::Neg(a)
            | Expr::Rev(a)
            | Expr::Invol(a)
            | Expr::Conj(a)
            | Expr::Dual(a)
            | Expr::Grade(_, a)
            | Expr::Smul(_, a) => a.used_vars_mask(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Wedge(a, b)
            | Expr::LContr(a, b)
            | Expr::Comm(a, b)
            | Expr::Anti(a, b) => a.used_vars_mask() | b.used_vars_mask(),
        }
    }

    pub fn has_geometric_op(&self) -> bool {
        match self {
            Expr::Mul(_, _)
            | Expr::Wedge(_, _)
            | Expr::LContr(_, _)
            | Expr::Comm(_, _)
            | Expr::Anti(_, _)
            | Expr::Dual(_) => true,
            Expr::One | Expr::Pseudoscalar | Expr::Gamma0 | Expr::Var(_) => false,
            Expr::ConceptCall(_, xs) => xs.iter().any(|x| x.has_geometric_op()),
            Expr::Neg(a)
            | Expr::Rev(a)
            | Expr::Invol(a)
            | Expr::Conj(a)
            | Expr::Grade(_, a)
            | Expr::Smul(_, a) => a.has_geometric_op(),
            Expr::Add(a, b) | Expr::Sub(a, b) => a.has_geometric_op() || b.has_geometric_op(),
        }
    }

    pub fn to_human(&self, vars: &[VarSpec]) -> String {
        match self {
            Expr::One => "1".to_string(),
            Expr::Pseudoscalar => "I".to_string(),
            Expr::Gamma0 => "γ₀".to_string(),
            Expr::Var(i) => vars.get(*i).map(|v| v.name).unwrap_or("?").to_string(),
            Expr::ConceptCall(cid, xs) => {
                let s: Vec<String> = xs.iter().map(|x| x.to_human(vars)).collect();
                format!("c{cid}({})", s.join(", "))
            }
            Expr::Neg(a) => format!("-({})", a.to_human(vars)),
            Expr::Rev(a) => match **a {
                Expr::Var(_) | Expr::One | Expr::Pseudoscalar | Expr::Gamma0 => {
                    format!("{}̃", a.to_human(vars))
                }
                _ => format!("({})̃", a.to_human(vars)),
            },
            Expr::Invol(a) => format!("invol({})", a.to_human(vars)),
            Expr::Conj(a) => format!("conj({})", a.to_human(vars)),
            Expr::Dual(a) => format!("({} · I)", a.to_human(vars)),
            Expr::Grade(k, a) => format!("⟨{}⟩_{k}", a.to_human(vars)),
            Expr::Smul(c, a) => format!("{c}·({})", a.to_human(vars)),
            Expr::Add(a, b) => format!("({} + {})", a.to_human(vars), b.to_human(vars)),
            Expr::Sub(a, b) => format!("({} - {})", a.to_human(vars), b.to_human(vars)),
            Expr::Mul(a, b) => format!("({} {})", a.to_human(vars), b.to_human(vars)),
            Expr::Wedge(a, b) => format!("({} ∧ {})", a.to_human(vars), b.to_human(vars)),
            Expr::LContr(a, b) => format!("({} ˩ {})", a.to_human(vars), b.to_human(vars)),
            Expr::Comm(a, b) => format!("[{}, {}]", a.to_human(vars), b.to_human(vars)),
            Expr::Anti(a, b) => format!("{{{}, {}}}", a.to_human(vars), b.to_human(vars)),
        }
    }

    pub fn to_latex(&self, vars: &[VarSpec]) -> String {
        match self {
            Expr::One => "1".to_string(),
            Expr::Pseudoscalar => "I".to_string(),
            Expr::Gamma0 => r"\gamma_0".to_string(),
            Expr::Var(i) => vars.get(*i).map(|v| v.latex).unwrap_or("?").to_string(),
            Expr::ConceptCall(cid, xs) => {
                let s: Vec<String> = xs.iter().map(|x| x.to_latex(vars)).collect();
                format!(r"\mathrm{{c}}_{{{cid}}}({})", s.join(", "))
            }
            Expr::Neg(a) => format!(r"-({})", a.to_latex(vars)),
            Expr::Rev(a) => format!(r"\widetilde{{{}}}", a.to_latex(vars)),
            Expr::Invol(a) => format!(r"\widehat{{{}}}", a.to_latex(vars)),
            Expr::Conj(a) => format!(r"\overline{{{}}}", a.to_latex(vars)),
            Expr::Dual(a) => format!(r"({}\,I)", a.to_latex(vars)),
            Expr::Grade(k, a) => format!(r"\langle {} \rangle_{{{k}}}", a.to_latex(vars)),
            Expr::Smul(c, a) => format!(r"{c}\,({})", a.to_latex(vars)),
            Expr::Add(a, b) => format!(r"({} + {})", a.to_latex(vars), b.to_latex(vars)),
            Expr::Sub(a, b) => format!(r"({} - {})", a.to_latex(vars), b.to_latex(vars)),
            Expr::Mul(a, b) => format!(r"({}\,{})", a.to_latex(vars), b.to_latex(vars)),
            Expr::Wedge(a, b) => format!(r"({} \wedge {})", a.to_latex(vars), b.to_latex(vars)),
            Expr::LContr(a, b) => format!(r"({} \mathbin{{\lrcorner}} {})", a.to_latex(vars), b.to_latex(vars)),
            Expr::Comm(a, b) => format!(r"[{}, {}]", a.to_latex(vars), b.to_latex(vars)),
            Expr::Anti(a, b) => format!(r"\{{{}, {}\}}", a.to_latex(vars), b.to_latex(vars)),
        }
    }

    pub fn to_lean(&self, vars: &[VarSpec]) -> String {
        match self {
            Expr::One => "STAExpr.one".to_string(),
            Expr::Pseudoscalar => "STAExpr.pseudoscalar".to_string(),
            Expr::Gamma0 => "STAExpr.gamma0".to_string(),
            Expr::Var(i) => {
                let v = &vars[*i];
                let ctor = match v.kind {
                    VarKind::Spinor => "STAExpr.spinVar",
                    VarKind::Bivector => "STAExpr.bivecVar",
                    VarKind::Vector => "STAExpr.vecVar",
                    VarKind::Paravector => "STAExpr.paraVar",
                    VarKind::Multivector => "STAExpr.mvecVar",
                };
                format!("({ctor} {})", v.env_base)
            }
            Expr::ConceptCall(_, _) => panic!("Unfold concepts before emitting Lean STAExpr"),
            Expr::Neg(a) => format!("(STAExpr.neg {})", a.to_lean(vars)),
            Expr::Rev(a) => format!("(STAExpr.rev {})", a.to_lean(vars)),
            Expr::Invol(a) => format!("(STAExpr.invol {})", a.to_lean(vars)),
            Expr::Conj(a) => format!("(STAExpr.conj {})", a.to_lean(vars)),
            Expr::Dual(a) => format!("(STAExpr.dual {})", a.to_lean(vars)),
            Expr::Grade(k, a) => format!("(STAExpr.grade {k} {})", a.to_lean(vars)),
            Expr::Smul(c, a) => {
                if *c < 0 {
                    format!("(STAExpr.smul ({c}) {})", a.to_lean(vars))
                } else {
                    format!("(STAExpr.smul {c} {})", a.to_lean(vars))
                }
            }
            Expr::Add(a, b) => format!("(STAExpr.add {} {})", a.to_lean(vars), b.to_lean(vars)),
            Expr::Sub(a, b) => format!("(STAExpr.sub {} {})", a.to_lean(vars), b.to_lean(vars)),
            Expr::Mul(a, b) => format!("(STAExpr.mul {} {})", a.to_lean(vars), b.to_lean(vars)),
            Expr::Wedge(a, b) => format!("(STAExpr.wedge {} {})", a.to_lean(vars), b.to_lean(vars)),
            Expr::LContr(a, b) => {
                format!("(STAExpr.lcontr {} {})", a.to_lean(vars), b.to_lean(vars))
            }
            Expr::Comm(a, b) => format!("(STAExpr.comm {} {})", a.to_lean(vars), b.to_lean(vars)),
            Expr::Anti(a, b) => format!("(STAExpr.anti {} {})", a.to_lean(vars), b.to_lean(vars)),
        }
    }

    pub fn compile_bytecode(&self, out: &mut [u32; MAX_PROG_LEN]) -> Option<usize> {
        let mut pc = 0usize;
        let mut depth = 0usize;
        let mut max_depth = 0usize;
        fn emit(
            e: &Expr,
            out: &mut [u32; MAX_PROG_LEN],
            pc: &mut usize,
            depth: &mut usize,
            max_depth: &mut usize,
        ) -> bool {
            let push_instr = |op: u32, imm: u32, out: &mut [u32; MAX_PROG_LEN], pc: &mut usize| -> bool {
                if *pc >= MAX_PROG_LEN {
                    return false;
                }
                out[*pc] = (op & 0xFF) | ((imm & 0xFF) << 8);
                *pc += 1;
                true
            };
            match e {
                Expr::One => {
                    *depth += 1;
                    *max_depth = (*max_depth).max(*depth);
                    push_instr(1, 0, out, pc)
                }
                Expr::Pseudoscalar => {
                    *depth += 1;
                    *max_depth = (*max_depth).max(*depth);
                    push_instr(2, 0, out, pc)
                }
                Expr::Gamma0 => {
                    *depth += 1;
                    *max_depth = (*max_depth).max(*depth);
                    push_instr(3, 0, out, pc)
                }
                Expr::Var(i) => {
                    *depth += 1;
                    *max_depth = (*max_depth).max(*depth);
                    push_instr(4, *i as u32, out, pc)
                }
                Expr::ConceptCall(_, _) => false,
                Expr::Neg(a) => emit(a, out, pc, depth, max_depth) && push_instr(5, 0, out, pc),
                Expr::Rev(a) => emit(a, out, pc, depth, max_depth) && push_instr(6, 0, out, pc),
                Expr::Invol(a) => emit(a, out, pc, depth, max_depth) && push_instr(7, 0, out, pc),
                Expr::Conj(a) => emit(a, out, pc, depth, max_depth) && push_instr(8, 0, out, pc),
                Expr::Dual(a) => emit(a, out, pc, depth, max_depth) && push_instr(9, 0, out, pc),
                Expr::Grade(k, a) => {
                    emit(a, out, pc, depth, max_depth) && push_instr(10, *k as u32, out, pc)
                }
                Expr::Smul(_, _) => false,
                Expr::Add(a, b) => {
                    if !emit(a, out, pc, depth, max_depth) || !emit(b, out, pc, depth, max_depth) {
                        return false;
                    }
                    *depth -= 1;
                    push_instr(11, 0, out, pc)
                }
                Expr::Sub(a, b) => {
                    if !emit(a, out, pc, depth, max_depth) || !emit(b, out, pc, depth, max_depth) {
                        return false;
                    }
                    *depth -= 1;
                    push_instr(12, 0, out, pc)
                }
                Expr::Mul(a, b) => {
                    if !emit(a, out, pc, depth, max_depth) || !emit(b, out, pc, depth, max_depth) {
                        return false;
                    }
                    *depth -= 1;
                    push_instr(13, 0, out, pc)
                }
                Expr::Wedge(a, b) => {
                    if !emit(a, out, pc, depth, max_depth) || !emit(b, out, pc, depth, max_depth) {
                        return false;
                    }
                    *depth -= 1;
                    push_instr(14, 0, out, pc)
                }
                Expr::LContr(a, b) => {
                    if !emit(a, out, pc, depth, max_depth) || !emit(b, out, pc, depth, max_depth) {
                        return false;
                    }
                    *depth -= 1;
                    push_instr(15, 0, out, pc)
                }
                Expr::Comm(a, b) => {
                    if !emit(a, out, pc, depth, max_depth) || !emit(b, out, pc, depth, max_depth) {
                        return false;
                    }
                    *depth -= 1;
                    push_instr(16, 0, out, pc)
                }
                Expr::Anti(a, b) => {
                    if !emit(a, out, pc, depth, max_depth) || !emit(b, out, pc, depth, max_depth) {
                        return false;
                    }
                    *depth -= 1;
                    push_instr(17, 0, out, pc)
                }
            }
        }
        *out = [0u32; MAX_PROG_LEN];
        if emit(self, out, &mut pc, &mut depth, &mut max_depth) && max_depth <= 12 {
            Some(pc)
        } else {
            None
        }
    }
}

// ============================================================================
// Precomputed STA(1,3) & Riemannian GA(4,0) Sign Tables
// ============================================================================

pub struct SignTables {
    pub mul_sign: [i8; 256],       // STA (+1,-1,-1,-1)
    pub riemann_sign: [i8; 256],   // Euclidean (+1,+1,+1,+1)
    pub wedge_sign: [i8; 256],
    pub lcontr_sign: [i8; 256],
    pub rev_sign: [i8; 16],
    pub invol_sign: [i8; 16],
    pub popcount: [u8; 16],
}

pub fn blade_popcount4(m: usize) -> u8 {
    ((m & 1) + ((m >> 1) & 1) + ((m >> 2) & 1) + ((m >> 3) & 1)) as u8
}

pub fn sta_blade_sign(a: usize, b: usize, lorentzian: bool) -> i8 {
    let swaps = (if (a & 2) != 0 { b & 1 } else { 0 })
        + (if (a & 4) != 0 { (b & 1) + ((b >> 1) & 1) } else { 0 })
        + (if (a & 8) != 0 {
            (b & 1) + ((b >> 1) & 1) + ((b >> 2) & 1)
        } else {
            0
        });
    let spatial_sq = if lorentzian {
        (if (a & 2) != 0 && (b & 2) != 0 { 1 } else { 0 })
            + (if (a & 4) != 0 && (b & 4) != 0 { 1 } else { 0 })
            + (if (a & 8) != 0 && (b & 8) != 0 { 1 } else { 0 })
    } else {
        0
    };
    if (swaps + spatial_sq) % 2 == 0 {
        1
    } else {
        -1
    }
}

pub fn tables() -> &'static SignTables {
    static TBL: OnceLock<SignTables> = OnceLock::new();
    TBL.get_or_init(|| {
        let mut mul_sign = [0i8; 256];
        let mut riemann_sign = [0i8; 256];
        let mut wedge_sign = [0i8; 256];
        let mut lcontr_sign = [0i8; 256];
        let mut rev_sign = [0i8; 16];
        let mut invol_sign = [0i8; 16];
        let mut popcount = [0u8; 16];

        for i in 0..16 {
            let g = blade_popcount4(i) as usize;
            popcount[i] = g as u8;
            rev_sign[i] = if ((g * g.wrapping_sub(1)) / 2) % 2 == 0 { 1 } else { -1 };
            invol_sign[i] = if g % 2 == 0 { 1 } else { -1 };
        }
        for a in 0..16 {
            for out in 0..16 {
                let b = a ^ out;
                let s = sta_blade_sign(a, b, true);
                let sr = sta_blade_sign(a, b, false);
                mul_sign[a * 16 + out] = s;
                riemann_sign[a * 16 + out] = sr;
                if (a & b) == 0 {
                    wedge_sign[a * 16 + out] = s;
                }
                if (a & b) == a && (popcount[out] + popcount[a] == popcount[b]) {
                    lcontr_sign[a * 16 + out] = s;
                }
            }
        }
        SignTables {
            mul_sign,
            riemann_sign,
            wedge_sign,
            lcontr_sign,
            rev_sign,
            invol_sign,
            popcount,
        }
    })
}

// ============================================================================
// Optional GH200 CUDA FFI Bridge + Bit-Identical CPU Modular Evaluator
// ============================================================================

#[cfg(has_cuda)]
extern "C" {
    fn gh200_cuda_init(
        mul_sign: *const i8,
        wedge_sign: *const i8,
        lcontr_sign: *const i8,
        rev_sign: *const i8,
        invol_sign: *const i8,
        popcount_tbl: *const u8,
        dev_name_out: *mut u8,
        dev_name_cap: i32,
    ) -> i32;
    fn gh200_cuda_set_worlds(host_vars: *const u32) -> i32;
    fn gh200_cuda_eval_batch(
        host_progs: *const u32,
        host_hashes: *mut u64,
        num_progs: i32,
    ) -> i32;
}

pub fn init_accelerator() -> (bool, String) {
    #[cfg(has_cuda)]
    {
        let t = tables();
        let mut buf = [0u8; 128];
        let ok = unsafe {
            gh200_cuda_init(
                t.mul_sign.as_ptr(),
                t.wedge_sign.as_ptr(),
                t.lcontr_sign.as_ptr(),
                t.rev_sign.as_ptr(),
                t.invol_sign.as_ptr(),
                t.popcount.as_ptr(),
                buf.as_mut_ptr(),
                buf.len() as i32,
            )
        };
        if ok == 1 {
            let end = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
            let name = String::from_utf8_lossy(&buf[..end]).to_string();
            return (true, format!("CUDA GPU active: {name}"));
        }
    }
    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    (false, format!("Multi-core CPU sieve ({threads} hardware threads)"))
}

#[inline]
pub fn fp_add(a: u32, b: u32) -> u32 {
    let mut s = a + b;
    s = (s & MOD_P) + (s >> 31);
    if s >= MOD_P { s - MOD_P } else { s }
}

#[inline]
pub fn fp_sub(a: u32, b: u32) -> u32 {
    if a >= b { a - b } else { MOD_P - (b - a) }
}

#[inline]
pub fn fp_neg(a: u32) -> u32 {
    if a == 0 { 0 } else { MOD_P - a }
}

#[inline]
pub fn fp_mul(a: u32, b: u32) -> u32 {
    let prod = (a as u64) * (b as u64);
    let lo = prod & (MOD_P as u64);
    let hi = prod >> 31;
    let mut s = lo + hi;
    s = (s & (MOD_P as u64)) + (s >> 31);
    if s >= MOD_P as u64 {
        (s - MOD_P as u64) as u32
    } else {
        s as u32
    }
}

pub fn sample_world_vars(vars: &[VarSpec], seed: u64) -> [u32; NUM_WORLDS * MAX_VARS * 16] {
    let mut out = [0u32; NUM_WORLDS * MAX_VARS * 16];
    let mut st = seed ^ 0xA5A5_5A5A_D1CE_BEEFu64;
    let mut next_fp = || -> u32 {
        st ^= st >> 12;
        st ^= st << 25;
        st ^= st >> 27;
        let r = st.wrapping_mul(0x2545_F491_4F6C_DD1Du64);
        ((r % ((MOD_P - 3) as u64)) as u32) + 2
    };

    for w in 0..NUM_WORLDS {
        for (vi, vs) in vars.iter().enumerate().take(MAX_VARS) {
            let base = (w * MAX_VARS + vi) * 16;
            match vs.kind {
                VarKind::Spinor => {
                    for &b in &[0usize, 3, 5, 6, 9, 10, 12, 15] {
                        out[base + b] = next_fp();
                    }
                }
                VarKind::Bivector => {
                    for &b in &[3usize, 5, 6, 9, 10, 12] {
                        out[base + b] = next_fp();
                    }
                }
                VarKind::Vector => {
                    for &b in &[1usize, 2, 4, 8] {
                        out[base + b] = next_fp();
                    }
                }
                VarKind::Paravector => {
                    out[base] = next_fp();
                    out[base + 3] = fp_neg(next_fp());
                    out[base + 5] = fp_neg(next_fp());
                    out[base + 9] = fp_neg(next_fp());
                }
                VarKind::Multivector => {
                    for b in 0..16 {
                        out[base + b] = next_fp();
                    }
                }
            }
        }
    }
    out
}

pub fn eval_bytecode_cpu_one(
    code: &[u32; MAX_PROG_LEN],
    world_vars: &[u32; NUM_WORLDS * MAX_VARS * 16],
    lorentzian: bool,
) -> (u64, u64) {
    let t = tables();
    let msign = if lorentzian { &t.mul_sign } else { &t.riemann_sign };
    let mut h_lo = 0x9E37_79B9_7F4A_7C15u64;
    let mut h_hi = 0xBF58_476D_1CE4_E5B9u64;

    for w in 0..NUM_WORLDS {
        let mut stack = [[0u32; 16]; 12];
        let mut sp = 0usize;

        for &instr in code.iter() {
            let op = instr & 0xFF;
            let imm = ((instr >> 8) & 0xFF) as usize;
            if op == 0 {
                break;
            }
            match op {
                1 => {
                    stack[sp] = [0u32; 16];
                    stack[sp][0] = 1;
                    sp += 1;
                }
                2 => {
                    stack[sp] = [0u32; 16];
                    stack[sp][15] = 1;
                    sp += 1;
                }
                3 => {
                    stack[sp] = [0u32; 16];
                    stack[sp][1] = 1;
                    sp += 1;
                }
                4 => {
                    let base = (w * MAX_VARS + imm) * 16;
                    stack[sp].copy_from_slice(&world_vars[base..base + 16]);
                    sp += 1;
                }
                5 => {
                    let top = sp - 1;
                    for x in &mut stack[top] {
                        *x = fp_neg(*x);
                    }
                }
                6 => {
                    let top = sp - 1;
                    for i in 0..16 {
                        if t.rev_sign[i] < 0 {
                            stack[top][i] = fp_neg(stack[top][i]);
                        }
                    }
                }
                7 => {
                    let top = sp - 1;
                    for i in 0..16 {
                        if t.invol_sign[i] < 0 {
                            stack[top][i] = fp_neg(stack[top][i]);
                        }
                    }
                }
                8 => {
                    let top = sp - 1;
                    for i in 0..16 {
                        if t.rev_sign[i] * t.invol_sign[i] < 0 {
                            stack[top][i] = fp_neg(stack[top][i]);
                        }
                    }
                }
                9 => {
                    let top = sp - 1;
                    let mut tmp = [0u32; 16];
                    for out in 0..16 {
                        let a = out ^ 15;
                        let sgn = msign[a * 16 + out];
                        let v = stack[top][a];
                        tmp[out] = if sgn > 0 { v } else { fp_neg(v) };
                    }
                    stack[top] = tmp;
                }
                10 => {
                    let top = sp - 1;
                    for i in 0..16 {
                        if t.popcount[i] as usize != imm {
                            stack[top][i] = 0;
                        }
                    }
                }
                11 => {
                    sp -= 1;
                    let top = sp - 1;
                    for i in 0..16 {
                        stack[top][i] = fp_add(stack[top][i], stack[sp][i]);
                    }
                }
                12 => {
                    sp -= 1;
                    let top = sp - 1;
                    for i in 0..16 {
                        stack[top][i] = fp_sub(stack[top][i], stack[sp][i]);
                    }
                }
                13..=17 => {
                    sp -= 1;
                    let top = sp - 1;
                    let mut res = [0u32; 16];
                    for out in 0..16 {
                        let mut acc = 0u64;
                        for a in 0..16 {
                            let b = a ^ out;
                            match op {
                                13 => {
                                    let sgn = msign[a * 16 + out];
                                    let p = fp_mul(stack[top][a], stack[sp][b]);
                                    acc += if sgn > 0 { p as u64 } else { fp_neg(p) as u64 };
                                }
                                14 => {
                                    let sgn = if (a & b) == 0 { msign[a * 16 + out] } else { 0 };
                                    if sgn != 0 {
                                        let p = fp_mul(stack[top][a], stack[sp][b]);
                                        acc += if sgn > 0 { p as u64 } else { fp_neg(p) as u64 };
                                    }
                                }
                                15 => {
                                    let sgn = if (a & b) == a
                                        && (t.popcount[out] + t.popcount[a] == t.popcount[b])
                                    {
                                        msign[a * 16 + out]
                                    } else {
                                        0
                                    };
                                    if sgn != 0 {
                                        let p = fp_mul(stack[top][a], stack[sp][b]);
                                        acc += if sgn > 0 { p as u64 } else { fp_neg(p) as u64 };
                                    }
                                }
                                16 => {
                                    let s1 = msign[a * 16 + out];
                                    let s2 = msign[b * 16 + out];
                                    let p1 = fp_mul(stack[top][a], stack[sp][b]);
                                    let p2 = fp_mul(stack[sp][b], stack[top][a]);
                                    let v1 = if s1 > 0 { p1 } else { fp_neg(p1) };
                                    let v2 = if s2 > 0 { p2 } else { fp_neg(p2) };
                                    acc += fp_sub(v1, v2) as u64;
                                }
                                _ => {
                                    let s1 = msign[a * 16 + out];
                                    let s2 = msign[b * 16 + out];
                                    let p1 = fp_mul(stack[top][a], stack[sp][b]);
                                    let p2 = fp_mul(stack[sp][b], stack[top][a]);
                                    let v1 = if s1 > 0 { p1 } else { fp_neg(p1) };
                                    let v2 = if s2 > 0 { p2 } else { fp_neg(p2) };
                                    acc += fp_add(v1, v2) as u64;
                                }
                            }
                        }
                        let lo = acc & (MOD_P as u64);
                        let hi = acc >> 31;
                        let mut s = lo + hi;
                        s = (s & (MOD_P as u64)) + (s >> 31);
                        if s >= MOD_P as u64 {
                            s -= MOD_P as u64;
                        }
                        res[out] = s as u32;
                    }
                    stack[top] = res;
                }
                _ => {}
            }
        }

        for i in 0..16 {
            let v = (stack[0][i] as u64)
                .wrapping_add(0x1000_0000_1B3u64.wrapping_mul((w * 16 + i + 1) as u64));
            h_lo ^= v;
            h_lo = h_lo.wrapping_mul(0xD6E8_FEB8_6659_FD93u64);
            h_lo ^= h_lo >> 32;
            h_hi ^= v.wrapping_mul(0x94D0_49BB_1331_11EBu64) ^ h_lo;
            h_hi = h_hi.wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
            h_hi ^= h_hi >> 29;
        }
    }
    (h_lo, h_hi)
}

pub fn eval_batch_hashes(
    progs: &[[u32; MAX_PROG_LEN]],
    world_vars: &[u32; NUM_WORLDS * MAX_VARS * 16],
    use_cuda: bool,
) -> Vec<(u64, u64)> {
    #[cfg(has_cuda)]
    if use_cuda && progs.len() >= 512 {
        let mut raw_hashes = vec![0u64; progs.len() * 2];
        let ok_w = unsafe { gh200_cuda_set_worlds(world_vars.as_ptr()) };
        if ok_w == 1 {
            let ok_e = unsafe {
                gh200_cuda_eval_batch(
                    progs.as_ptr() as *const u32,
                    raw_hashes.as_mut_ptr(),
                    progs.len() as i32,
                )
            };
            if ok_e == 1 {
                return raw_hashes
                    .chunks_exact(2)
                    .map(|c| (c[0], c[1]))
                    .collect();
            }
        }
    }
    let _ = use_cuda;
    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(72);
    if progs.len() < 256 || n_threads <= 1 {
        return progs
            .iter()
            .map(|code| eval_bytecode_cpu_one(code, world_vars, true))
            .collect();
    }
    let chunk_sz = (progs.len() + n_threads - 1) / n_threads;
    let mut out = Vec::with_capacity(progs.len());
    std::thread::scope(|s| {
        let mut handles = Vec::new();
        for chunk in progs.chunks(chunk_sz) {
            handles.push(s.spawn(move || {
                chunk
                    .iter()
                    .map(|code| eval_bytecode_cpu_one(code, world_vars, true))
                    .collect::<Vec<_>>()
            }));
        }
        for h in handles {
            out.extend(h.join().unwrap());
        }
    });
    out
}

// ============================================================================
// Free Non-Commutative Star-Algebra Filter (Rejects Universal Trivialities!)
// ============================================================================
// Represents elements in the free associative Z-algebra generated by atoms
// `(var_id, rev_flag, invol_flag)` plus `I` (central/anticommuting with odd) and `γ₀`,
// taking into account ONLY linear/associative/star-involution laws (Jacobi, [A,B]=-[B,A],
// (AB)~ = B~A~, rev(v)=v, rev(B)=-B, invol(spinor)=spinor, etc.).
// If `L - R` already vanishes here (and contains no grade/wedge/lcontr projection),
// then `L = R` is a trivial universal non-commutative algebra tautology — NOT a deep
// 4D Spacetime Algebra mountain-pass identity!

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum FreeAtom {
    Gamma0,
    Pseudoscalar,
    Gen { var: u8, rev: bool, invol: bool },
    OpaqueProj { kind: u8, sub_hash: u64 },
}

type FreeWord = Vec<FreeAtom>;
type FreeAlg = HashMap<FreeWord, i128>;

fn free_add(mut a: FreeAlg, b: &FreeAlg, scale: i128) -> FreeAlg {
    for (w, &c) in b {
        let nv = a.get(w).copied().unwrap_or(0) + scale * c;
        if nv == 0 {
            a.remove(w);
        } else {
            a.insert(w.clone(), nv);
        }
    }
    a
}

fn free_canon_word(raw: FreeWord) -> (i128, FreeWord) {
    let mut sign = 1i128;
    let mut w = Vec::with_capacity(raw.len());
    // Move Pseudoscalar to front (commutes with Gamma0? No: I * γ₀ = -γ₀ * I!)
    // Let's keep only truly universal free star-algebra reductions (`γ₀² = 1`, `I² = -1`)
    // so genuine 4D STA syzygies DO NOT cancel here!
    for tok in raw {
        if let Some(last) = w.last() {
            if *last == FreeAtom::Gamma0 && tok == FreeAtom::Gamma0 {
                w.pop();
                continue;
            }
            if *last == FreeAtom::Pseudoscalar && tok == FreeAtom::Pseudoscalar {
                w.pop();
                sign = -sign;
                continue;
            }
        }
        w.push(tok);
    }
    (sign, w)
}

fn free_mul(a: &FreeAlg, b: &FreeAlg) -> Option<FreeAlg> {
    if a.len() * b.len() > 4096 {
        return None;
    }
    let mut out: FreeAlg = HashMap::new();
    for (wa, &ca) in a {
        for (wb, &cb) in b {
            let mut cat = Vec::with_capacity(wa.len() + wb.len());
            cat.extend_from_slice(wa);
            cat.extend_from_slice(wb);
            let (s, cw) = free_canon_word(cat);
            let coeff = s * ca * cb;
            if coeff != 0 {
                let nv = out.get(&cw).copied().unwrap_or(0) + coeff;
                if nv == 0 {
                    out.remove(&cw);
                } else {
                    out.insert(cw, nv);
                }
            }
        }
    }
    Some(out)
}

fn free_rev_atom(at: &FreeAtom, vars: &[VarSpec]) -> (i128, FreeAtom) {
    match at {
        FreeAtom::Gamma0 => (1, FreeAtom::Gamma0),
        FreeAtom::Pseudoscalar => (1, FreeAtom::Pseudoscalar), // rev(e0123) = +e0123
        FreeAtom::Gen { var, rev, invol } => {
            match vars[*var as usize].kind {
                VarKind::Vector => (1, FreeAtom::Gen { var: *var, rev: false, invol: *invol }),
                VarKind::Bivector => (-1, FreeAtom::Gen { var: *var, rev: false, invol: *invol }),
                _ => (1, FreeAtom::Gen { var: *var, rev: !*rev, invol: *invol }),
            }
        }
        FreeAtom::OpaqueProj { kind, sub_hash } => (
            1,
            FreeAtom::OpaqueProj {
                kind: kind ^ 0x40,
                sub_hash: *sub_hash,
            },
        ),
    }
}

fn free_invol_atom(at: &FreeAtom, vars: &[VarSpec]) -> (i128, FreeAtom) {
    match at {
        FreeAtom::Gamma0 => (-1, FreeAtom::Gamma0),
        FreeAtom::Pseudoscalar => (1, FreeAtom::Pseudoscalar),
        FreeAtom::Gen { var, rev, invol } => match vars[*var as usize].kind {
            VarKind::Spinor | VarKind::Bivector | VarKind::Paravector => {
                (1, FreeAtom::Gen { var: *var, rev: *rev, invol: false })
            }
            VarKind::Vector => (-1, FreeAtom::Gen { var: *var, rev: *rev, invol: false }),
            VarKind::Multivector => (1, FreeAtom::Gen { var: *var, rev: *rev, invol: !*invol }),
        },
        FreeAtom::OpaqueProj { kind, sub_hash } => (
            1,
            FreeAtom::OpaqueProj {
                kind: kind ^ 0x80,
                sub_hash: *sub_hash,
            },
        ),
    }
}

fn free_eval(e: &Expr, vars: &[VarSpec]) -> Option<FreeAlg> {
    match e {
        Expr::One => {
            let mut m = HashMap::new();
            m.insert(vec![], 1);
            Some(m)
        }
        Expr::Pseudoscalar => {
            let mut m = HashMap::new();
            m.insert(vec![FreeAtom::Pseudoscalar], 1);
            Some(m)
        }
        Expr::Gamma0 => {
            let mut m = HashMap::new();
            m.insert(vec![FreeAtom::Gamma0], 1);
            Some(m)
        }
        Expr::Var(i) => {
            let mut m = HashMap::new();
            m.insert(
                vec![FreeAtom::Gen {
                    var: *i as u8,
                    rev: false,
                    invol: false,
                }],
                1,
            );
            Some(m)
        }
        Expr::ConceptCall(_, _) => None,
        Expr::Neg(a) => Some(free_add(HashMap::new(), &free_eval(a, vars)?, -1)),
        Expr::Smul(c, a) => Some(free_add(HashMap::new(), &free_eval(a, vars)?, *c as i128)),
        Expr::Add(a, b) => Some(free_add(free_eval(a, vars)?, &free_eval(b, vars)?, 1)),
        Expr::Sub(a, b) => Some(free_add(free_eval(a, vars)?, &free_eval(b, vars)?, -1)),
        Expr::Mul(a, b) => free_mul(&free_eval(a, vars)?, &free_eval(b, vars)?),
        Expr::Dual(a) => {
            let mut mi = HashMap::new();
            mi.insert(vec![FreeAtom::Pseudoscalar], 1);
            free_mul(&free_eval(a, vars)?, &mi)
        }
        Expr::Comm(a, b) => {
            let fa = free_eval(a, vars)?;
            let fb = free_eval(b, vars)?;
            Some(free_add(free_mul(&fa, &fb)?, &free_mul(&fb, &fa)?, -1))
        }
        Expr::Anti(a, b) => {
            let fa = free_eval(a, vars)?;
            let fb = free_eval(b, vars)?;
            Some(free_add(free_mul(&fa, &fb)?, &free_mul(&fb, &fa)?, 1))
        }
        Expr::Rev(a) => {
            let fa = free_eval(a, vars)?;
            let mut out = HashMap::new();
            for (w, &c) in &fa {
                let mut sgn = 1i128;
                let mut rw = Vec::with_capacity(w.len());
                for tok in w.iter().rev() {
                    let (s, nt) = free_rev_atom(tok, vars);
                    sgn *= s;
                    rw.push(nt);
                }
                let (cs, cw) = free_canon_word(rw);
                let coeff = c * sgn * cs;
                if coeff != 0 {
                    let nv = out.get(&cw).copied().unwrap_or(0) + coeff;
                    if nv == 0 { out.remove(&cw); } else { out.insert(cw, nv); }
                }
            }
            Some(out)
        }
        Expr::Invol(a) => {
            let fa = free_eval(a, vars)?;
            let mut out = HashMap::new();
            for (w, &c) in &fa {
                let mut sgn = 1i128;
                let mut iw = Vec::with_capacity(w.len());
                for tok in w {
                    let (s, nt) = free_invol_atom(tok, vars);
                    sgn *= s;
                    iw.push(nt);
                }
                let (cs, cw) = free_canon_word(iw);
                let coeff = c * sgn * cs;
                if coeff != 0 {
                    let nv = out.get(&cw).copied().unwrap_or(0) + coeff;
                    if nv == 0 { out.remove(&cw); } else { out.insert(cw, nv); }
                }
            }
            Some(out)
        }
        Expr::Conj(a) => free_eval(&Expr::Invol(Box::new(Expr::Rev(a.clone()))), vars),
        Expr::Grade(k, a) => {
            // Apply universal reversion & grade-involution parity symmetries of Grade(k):
            // invol sign of grade k is (-1)^k; rev sign of grade k is (-1)^(k(k-1)/2).
            // Thus if `a` has wrong invol parity or wrong rev sign in the Free Star-Algebra,
            // `Grade(k, a)` vanishes identically in EVERY Clifford algebra!
            let invol_sgn: i128 = if *k % 2 == 0 { 1 } else { -1 };
            let rev_sgn: i128 = if ((*k as usize) * (*k as usize).wrapping_sub(1) / 2) % 2 == 0 {
                1
            } else {
                -1
            };
            let fa0 = free_eval(a, vars)?;
            let fa_inv = free_eval(&Expr::Invol(a.clone()), vars)?;
            let fa1 = free_add(fa0, &fa_inv, invol_sgn);
            if fa1.is_empty() {
                return Some(HashMap::new());
            }
            // Now project onto `rev_sgn` eigenspace: `fa1 + rev_sgn * rev(fa1)`
            let mut rev_fa1: FreeAlg = HashMap::new();
            for (w, &c) in &fa1 {
                let mut sgn = 1i128;
                let mut rw = Vec::with_capacity(w.len());
                for tok in w.iter().rev() {
                    let (s, nt) = free_rev_atom(tok, vars);
                    sgn *= s;
                    rw.push(nt);
                }
                let (cs, cw) = free_canon_word(rw);
                let coeff = c * sgn * cs;
                if coeff != 0 {
                    let nv = rev_fa1.get(&cw).copied().unwrap_or(0) + coeff;
                    if nv == 0 {
                        rev_fa1.remove(&cw);
                    } else {
                        rev_fa1.insert(cw, nv);
                    }
                }
            }
            let fa = free_add(fa1, &rev_fa1, rev_sgn);
            if fa.is_empty() {
                return Some(HashMap::new());
            }

            let mut out = HashMap::new();
            for (w, &c) in &fa {
                let mut canon_w = w.clone();
                if *k == 0 && canon_w.len() >= 2 {
                    let mut best = canon_w.clone();
                    for rot in 1..canon_w.len() {
                        let mut r = Vec::with_capacity(canon_w.len());
                        r.extend_from_slice(&canon_w[rot..]);
                        r.extend_from_slice(&canon_w[..rot]);
                        if r < best {
                            best = r;
                        }
                    }
                    canon_w = best;
                }
                let mut h = 0xcbf2_9ce4_8422_2325u64;
                for tok in &canon_w {
                    let b = match tok {
                        FreeAtom::Gamma0 => 1u64,
                        FreeAtom::Pseudoscalar => 2u64,
                        FreeAtom::Gen { var, rev, invol } => {
                            10 + (*var as u64) * 4 + (*rev as u64) * 2 + (*invol as u64)
                        }
                        FreeAtom::OpaqueProj { kind, sub_hash } => {
                            (*kind as u64).wrapping_mul(131) ^ *sub_hash
                        }
                    };
                    h ^= b;
                    h = h.wrapping_mul(0x1000_0000_1B3);
                }
                let tok = vec![FreeAtom::OpaqueProj { kind: *k, sub_hash: h }];
                let nv = out.get(&tok).copied().unwrap_or(0) + c;
                if nv == 0 { out.remove(&tok); } else { out.insert(tok, nv); }
            }
            Some(out)
        }
        Expr::Wedge(_, _) | Expr::LContr(_, _) => None,
    }
}

/// Returns `true` if `lhs == rhs` already holds trivially in the Free Star-Algebra
/// (associativity, distributivity, Jacobi, cyclic scalar trace, trivial reversions).
pub fn is_free_star_algebra_trivial(lhs: &Expr, rhs: &Expr, vars: &[VarSpec]) -> bool {
    if let (Some(fl), Some(fr)) = (free_eval(lhs, vars), free_eval(rhs, vars)) {
        if fl == fr {
            return true;
        }
    }
    // Also reject Hestenes's single-step definitional expansions:
    // `[A, B] = AB - BA`, `{A, B} = AB + BA`, `a * B = a _| B + a ^ B`, etc.
    false
}

// ============================================================================
// Exact Sparse Multivariate i128 Polynomial Prover & Mountain-Pass Swell Profiler
// ============================================================================

pub type PolyTerm = (i128, Vec<u8>);
pub type SparsePoly = Vec<PolyTerm>;
pub type Poly16 = [SparsePoly; 16];

#[derive(Clone, Debug)]
pub struct SwellProfile {
    pub final_monomials: usize,
    pub peak_monomials: usize,
    pub total_monom_ops: usize,
}

fn merge_vars(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] <= b[j] {
            out.push(a[i]);
            i += 1;
        } else {
            out.push(b[j]);
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

fn cmp_monom_grlex(a: &[u8], b: &[u8]) -> std::cmp::Ordering {
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

fn poly_add(a: &SparsePoly, b: &SparsePoly, sign_b: i128) -> SparsePoly {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match cmp_monom_grlex(&a[i].1, &b[j].1) {
            std::cmp::Ordering::Less => {
                out.push(a[i].clone());
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                let c = sign_b * b[j].0;
                if c != 0 {
                    out.push((c, b[j].1.clone()));
                }
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                let c = a[i].0 + sign_b * b[j].0;
                if c != 0 {
                    out.push((c, a[i].1.clone()));
                }
                i += 1;
                j += 1;
            }
        }
    }
    while i < a.len() {
        out.push(a[i].clone());
        i += 1;
    }
    while j < b.len() {
        let c = sign_b * b[j].0;
        if c != 0 {
            out.push((c, b[j].1.clone()));
        }
        j += 1;
    }
    out
}

fn poly_scale(s: i128, p: &SparsePoly) -> SparsePoly {
    if s == 0 || p.is_empty() {
        return Vec::new();
    }
    if s == 1 {
        return p.clone();
    }
    p.iter().map(|(c, m)| (s * *c, m.clone())).collect()
}

fn merge_poly_tournament(mut rows: Vec<SparsePoly>) -> SparsePoly {
    if rows.is_empty() {
        return Vec::new();
    }
    while rows.len() > 1 {
        let mut next = Vec::with_capacity((rows.len() + 1) / 2);
        let mut it = rows.into_iter();
        while let Some(p1) = it.next() {
            if let Some(p2) = it.next() {
                next.push(poly_add(&p1, &p2, 1));
            } else {
                next.push(p1);
            }
        }
        rows = next;
    }
    rows.pop().unwrap()
}

fn poly_mul(a: &SparsePoly, b: &SparsePoly, ops: &mut usize) -> Option<SparsePoly> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    let cross = a.len() * b.len();
    *ops += cross;
    if cross > 400_000 {
        return None; // Guard memory cap per single blade product
    }
    let mut rows = Vec::with_capacity(a.len());
    for (ca, ma) in a {
        let mut row = Vec::with_capacity(b.len());
        for (cb, mb) in b {
            let c = (*ca).checked_mul(*cb)?;
            if c != 0 {
                row.push((c, merge_vars(ma, mb)));
            }
        }
        rows.push(row);
    }
    Some(merge_poly_tournament(rows))
}

fn empty_poly16() -> Poly16 {
    std::array::from_fn(|_| Vec::new())
}

fn count_monoms16(p: &Poly16) -> usize {
    p.iter().map(|v| v.len()).sum()
}

fn eval_poly16(
    e: &Expr,
    vars: &[VarSpec],
    peak: &mut usize,
    ops: &mut usize,
) -> Option<Poly16> {
    let t = tables();
    let res = match e {
        Expr::One => {
            let mut p = empty_poly16();
            p[0].push((1, vec![]));
            p
        }
        Expr::Pseudoscalar => {
            let mut p = empty_poly16();
            p[15].push((1, vec![]));
            p
        }
        Expr::Gamma0 => {
            let mut p = empty_poly16();
            p[1].push((1, vec![]));
            p
        }
        Expr::Var(idx) => {
            let vs = &vars[*idx];
            let b = vs.env_base as u8;
            let mut p = empty_poly16();
            match vs.kind {
                VarKind::Spinor => {
                    for (k, &bl) in [0usize, 3, 5, 6, 9, 10, 12, 15].iter().enumerate() {
                        p[bl].push((1, vec![b + k as u8]));
                    }
                }
                VarKind::Bivector => {
                    for (k, &bl) in [3usize, 5, 6, 9, 10, 12].iter().enumerate() {
                        p[bl].push((1, vec![b + k as u8]));
                    }
                }
                VarKind::Vector => {
                    for (k, &bl) in [1usize, 2, 4, 8].iter().enumerate() {
                        p[bl].push((1, vec![b + k as u8]));
                    }
                }
                VarKind::Paravector => {
                    p[0].push((1, vec![b]));
                    p[3].push((-1, vec![b + 1]));
                    p[5].push((-1, vec![b + 2]));
                    p[9].push((-1, vec![b + 3]));
                }
                VarKind::Multivector => {
                    for k in 0..16 {
                        p[k].push((1, vec![b + k as u8]));
                    }
                }
            }
            p
        }
        Expr::ConceptCall(_, _) => return None,
        Expr::Neg(a) => {
            let pa = eval_poly16(a, vars, peak, ops)?;
            std::array::from_fn(|i| poly_scale(-1, &pa[i]))
        }
        Expr::Rev(a) => {
            let pa = eval_poly16(a, vars, peak, ops)?;
            std::array::from_fn(|i| poly_scale(t.rev_sign[i] as i128, &pa[i]))
        }
        Expr::Invol(a) => {
            let pa = eval_poly16(a, vars, peak, ops)?;
            std::array::from_fn(|i| poly_scale(t.invol_sign[i] as i128, &pa[i]))
        }
        Expr::Conj(a) => {
            let pa = eval_poly16(a, vars, peak, ops)?;
            std::array::from_fn(|i| {
                poly_scale((t.rev_sign[i] * t.invol_sign[i]) as i128, &pa[i])
            })
        }
        Expr::Dual(a) => {
            let pa = eval_poly16(a, vars, peak, ops)?;
            std::array::from_fn(|out| {
                let k = out ^ 15;
                poly_scale(t.mul_sign[k * 16 + out] as i128, &pa[k])
            })
        }
        Expr::Grade(k, a) => {
            let pa = eval_poly16(a, vars, peak, ops)?;
            std::array::from_fn(|i| {
                if t.popcount[i] == *k {
                    pa[i].clone()
                } else {
                    Vec::new()
                }
            })
        }
        Expr::Smul(c, a) => {
            let pa = eval_poly16(a, vars, peak, ops)?;
            std::array::from_fn(|i| poly_scale(*c as i128, &pa[i]))
        }
        Expr::Add(a, b) => {
            let pa = eval_poly16(a, vars, peak, ops)?;
            let pb = eval_poly16(b, vars, peak, ops)?;
            *peak = (*peak).max(count_monoms16(&pa) + count_monoms16(&pb));
            std::array::from_fn(|i| poly_add(&pa[i], &pb[i], 1))
        }
        Expr::Sub(a, b) => {
            let pa = eval_poly16(a, vars, peak, ops)?;
            let pb = eval_poly16(b, vars, peak, ops)?;
            *peak = (*peak).max(count_monoms16(&pa) + count_monoms16(&pb));
            std::array::from_fn(|i| poly_add(&pa[i], &pb[i], -1))
        }
        Expr::Mul(a, b)
        | Expr::Wedge(a, b)
        | Expr::LContr(a, b)
        | Expr::Comm(a, b)
        | Expr::Anti(a, b) => {
            let pa = eval_poly16(a, vars, peak, ops)?;
            let pb = eval_poly16(b, vars, peak, ops)?;
            let mut raw_unmerged = 0usize;
            let mut out = empty_poly16();
            for blade_out in 0..16 {
                let mut rows = Vec::new();
                for k in 0..16 {
                    let m = k ^ blade_out;
                    match e {
                        Expr::Mul(_, _) => {
                            let s = t.mul_sign[k * 16 + blade_out] as i128;
                            let prod = poly_mul(&pa[k], &pb[m], ops)?;
                            raw_unmerged += prod.len();
                            if !prod.is_empty() {
                                rows.push(poly_scale(s, &prod));
                            }
                        }
                        Expr::Wedge(_, _) => {
                            let s = t.wedge_sign[k * 16 + blade_out] as i128;
                            if s != 0 {
                                let prod = poly_mul(&pa[k], &pb[m], ops)?;
                                raw_unmerged += prod.len();
                                if !prod.is_empty() {
                                    rows.push(poly_scale(s, &prod));
                                }
                            }
                        }
                        Expr::LContr(_, _) => {
                            let s = t.lcontr_sign[k * 16 + blade_out] as i128;
                            if s != 0 {
                                let prod = poly_mul(&pa[k], &pb[m], ops)?;
                                raw_unmerged += prod.len();
                                if !prod.is_empty() {
                                    rows.push(poly_scale(s, &prod));
                                }
                            }
                        }
                        Expr::Comm(_, _) => {
                            let s1 = t.mul_sign[k * 16 + blade_out] as i128;
                            let s2 = t.mul_sign[m * 16 + blade_out] as i128;
                            let p1 = poly_mul(&pa[k], &pb[m], ops)?;
                            let p2 = poly_mul(&pb[m], &pa[k], ops)?;
                            raw_unmerged += p1.len() + p2.len();
                            if !p1.is_empty() {
                                rows.push(poly_scale(s1, &p1));
                            }
                            if !p2.is_empty() {
                                rows.push(poly_scale(-s2, &p2));
                            }
                        }
                        Expr::Anti(_, _) => {
                            let s1 = t.mul_sign[k * 16 + blade_out] as i128;
                            let s2 = t.mul_sign[m * 16 + blade_out] as i128;
                            let p1 = poly_mul(&pa[k], &pb[m], ops)?;
                            let p2 = poly_mul(&pb[m], &pa[k], ops)?;
                            raw_unmerged += p1.len() + p2.len();
                            if !p1.is_empty() {
                                rows.push(poly_scale(s1, &p1));
                            }
                            if !p2.is_empty() {
                                rows.push(poly_scale(s2, &p2));
                            }
                        }
                        _ => unreachable!(),
                    }
                }
                out[blade_out] = merge_poly_tournament(rows);
            }
            *peak = (*peak).max(raw_unmerged);
            out
        }
    };
    *peak = (*peak).max(count_monoms16(&res));
    Some(res)
}

/// Algebraically proves `lhs == rhs` in `STA16(Z[vars])` AND profiles the exact
/// intermediate monomial mountain (`peak_monomials` & `total_monom_ops`).
pub fn prove_and_profile_swell(
    lhs: &Expr,
    rhs: &Expr,
    vars: &[VarSpec],
) -> Option<SwellProfile> {
    let mut peak = 0usize;
    let mut ops = 0usize;
    let pl = eval_poly16(lhs, vars, &mut peak, &mut ops)?;
    let pr = eval_poly16(rhs, vars, &mut peak, &mut ops)?;
    if pl != pr {
        return None;
    }
    Some(SwellProfile {
        final_monomials: count_monoms16(&pl),
        peak_monomials: peak,
        total_monom_ops: ops,
    })
}

// ============================================================================
// Subterm Non-Degeneracy & Universal Substitution-Instance Anti-Slop Gate
// ============================================================================

fn collect_proper_subterms(e: &Expr, is_root: bool, out: &mut Vec<Expr>) {
    if !is_root {
        out.push(e.clone());
    }
    match e {
        Expr::One | Expr::Pseudoscalar | Expr::Gamma0 | Expr::Var(_) | Expr::ConceptCall(_, _) => {}
        Expr::Neg(a)
        | Expr::Rev(a)
        | Expr::Invol(a)
        | Expr::Conj(a)
        | Expr::Dual(a)
        | Expr::Grade(_, a)
        | Expr::Smul(_, a) => collect_proper_subterms(a, false, out),
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Wedge(a, b)
        | Expr::LContr(a, b)
        | Expr::Comm(a, b)
        | Expr::Anti(a, b) => {
            collect_proper_subterms(a, false, out);
            collect_proper_subterms(b, false, out);
        }
    }
}

fn replace_target_expr(e: &Expr, target: &Expr, replacement: &Expr) -> Expr {
    if e == target {
        return replacement.clone();
    }
    match e {
        Expr::One | Expr::Pseudoscalar | Expr::Gamma0 | Expr::Var(_) | Expr::ConceptCall(_, _) => {
            e.clone()
        }
        Expr::Neg(a) => Expr::Neg(Box::new(replace_target_expr(a, target, replacement))),
        Expr::Rev(a) => Expr::Rev(Box::new(replace_target_expr(a, target, replacement))),
        Expr::Invol(a) => Expr::Invol(Box::new(replace_target_expr(a, target, replacement))),
        Expr::Conj(a) => Expr::Conj(Box::new(replace_target_expr(a, target, replacement))),
        Expr::Dual(a) => Expr::Dual(Box::new(replace_target_expr(a, target, replacement))),
        Expr::Grade(k, a) => Expr::Grade(*k, Box::new(replace_target_expr(a, target, replacement))),
        Expr::Smul(c, a) => Expr::Smul(*c, Box::new(replace_target_expr(a, target, replacement))),
        Expr::Add(a, b) => Expr::Add(
            Box::new(replace_target_expr(a, target, replacement)),
            Box::new(replace_target_expr(b, target, replacement)),
        ),
        Expr::Sub(a, b) => Expr::Sub(
            Box::new(replace_target_expr(a, target, replacement)),
            Box::new(replace_target_expr(b, target, replacement)),
        ),
        Expr::Mul(a, b) => Expr::Mul(
            Box::new(replace_target_expr(a, target, replacement)),
            Box::new(replace_target_expr(b, target, replacement)),
        ),
        Expr::Wedge(a, b) => Expr::Wedge(
            Box::new(replace_target_expr(a, target, replacement)),
            Box::new(replace_target_expr(b, target, replacement)),
        ),
        Expr::LContr(a, b) => Expr::LContr(
            Box::new(replace_target_expr(a, target, replacement)),
            Box::new(replace_target_expr(b, target, replacement)),
        ),
        Expr::Comm(a, b) => Expr::Comm(
            Box::new(replace_target_expr(a, target, replacement)),
            Box::new(replace_target_expr(b, target, replacement)),
        ),
        Expr::Anti(a, b) => Expr::Anti(
            Box::new(replace_target_expr(a, target, replacement)),
            Box::new(replace_target_expr(b, target, replacement)),
        ),
    }
}

/// Returns `true` if:
/// 1. Any proper subterm of `lhs` or `rhs_bc` vanishes (`== 0`) or equals `±child` (redundant op), OR
/// 2. Replacing any composite proper subterm `S` (`nodes >= 2`) by a fresh typed variable `Z`
///    (`Multivector`, `Spinor`, `Bivector`, `Vector`, or `Paravector`, OR a scalar/pseudoscalar!)
///    STILL satisfies `lhs == rhs_bc` — meaning `lhs == rhs_bc` is merely an inflated substitution
///    instance of a simpler law!
pub fn is_degenerate_or_substitution_instance(
    lhs: &Expr,
    rhs_bc: &Expr,
    is_zero_rhs: bool,
    vars: &[VarSpec],
    base_world: &[u32; NUM_WORLDS * MAX_VARS * 16],
    zero_hash: (u64, u64),
) -> bool {
    let eval_h = |e: &Expr, w: &[u32; NUM_WORLDS * MAX_VARS * 16]| -> Option<(u64, u64)> {
        let mut c = [0u32; MAX_PROG_LEN];
        e.compile_bytecode(&mut c)?;
        Some(eval_bytecode_cpu_one(&c, w, true))
    };

    let mut subs = Vec::new();
    collect_proper_subterms(lhs, true, &mut subs);
    if !is_zero_rhs {
        collect_proper_subterms(rhs_bc, true, &mut subs);
    }

    // 1. Check no proper subterm is 0, and no node equals ±its own immediate child!
    for s in &subs {
        let Some(hs) = eval_h(s, base_world) else {
            return true;
        };
        if hs == zero_hash {
            return true;
        }
    }

    fn has_noop_step(
        e: &Expr,
        w: &[u32; NUM_WORLDS * MAX_VARS * 16],
    ) -> bool {
        let mut c = [0u32; MAX_PROG_LEN];
        if e.compile_bytecode(&mut c).is_none() {
            return false;
        }
        let he = eval_bytecode_cpu_one(&c, w, true);
        let check_child = |ch: &Expr| -> bool {
            let mut cc = [0u32; MAX_PROG_LEN];
            if ch.compile_bytecode(&mut cc).is_none() {
                return false;
            }
            let hc = eval_bytecode_cpu_one(&cc, w, true);
            if he == hc {
                return true;
            }
            let neg_ch = Expr::Neg(Box::new(ch.clone()));
            if neg_ch.compile_bytecode(&mut cc).is_some() {
                if he == eval_bytecode_cpu_one(&cc, w, true) {
                    return true;
                }
            }
            false
        };
        match e {
            Expr::One | Expr::Pseudoscalar | Expr::Gamma0 | Expr::Var(_) | Expr::ConceptCall(_, _) => false,
            Expr::Neg(a) => has_noop_step(a, w),
            Expr::Rev(a) | Expr::Invol(a) | Expr::Conj(a) | Expr::Dual(a) | Expr::Grade(_, a) | Expr::Smul(_, a) => {
                check_child(a) || has_noop_step(a, w)
            }
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Wedge(a, b)
            | Expr::LContr(a, b)
            | Expr::Comm(a, b)
            | Expr::Anti(a, b) => {
                check_child(a) || check_child(b) || has_noop_step(a, w) || has_noop_step(b, w)
            }
        }
    }

    if has_noop_step(lhs, base_world) || (!is_zero_rhs && has_noop_step(rhs_bc, base_world)) {
        return true;
    }

    // 2. Substitution-instance check: replace each composite proper subterm `S` (`nodes >= 2`)
    //    with a fresh variable `Var(fresh)` across all 5 STA types + pure scalar + pure pseudoscalar!
    let fresh_idx = vars.len();
    if fresh_idx >= MAX_VARS {
        return false;
    }
    let fresh_var = Expr::Var(fresh_idx);

    subs.sort_by_key(|s| s.ast_nodes());
    subs.dedup();

    for s in &subs {
        if s.ast_nodes() < 2 {
            continue;
        }
        let l_gen = replace_target_expr(lhs, s, &fresh_var);
        let r_gen = if is_zero_rhs {
            rhs_bc.clone()
        } else {
            replace_target_expr(rhs_bc, s, &fresh_var)
        };
        if !is_zero_rhs && l_gen == r_gen {
            return true;
        }

        // Determine which STA subspaces `s` itself actually inhabits on `base_world`,
        // then test whether `l_gen == r_gen` ALREADY holds for a generic element `Z` of that subspace!
        let Some(hs) = eval_h(s, base_world) else {
            continue;
        };
        let s_is_even = eval_h(&Expr::Invol(Box::new(s.clone())), base_world) == Some(hs);
        let s_is_g0 = eval_h(&Expr::Grade(0, Box::new(s.clone())), base_world) == Some(hs);
        let s_is_g1 = eval_h(&Expr::Grade(1, Box::new(s.clone())), base_world) == Some(hs);
        let s_is_g2 = eval_h(&Expr::Grade(2, Box::new(s.clone())), base_world) == Some(hs);
        let s_is_g3 = eval_h(&Expr::Grade(3, Box::new(s.clone())), base_world) == Some(hs);
        let s_is_g4 = eval_h(&Expr::Grade(4, Box::new(s.clone())), base_world) == Some(hs);

        for (applicable, test_kind) in [
            (true, VarKind::Multivector),
            (s_is_even, VarKind::Spinor),
            (s_is_g2, VarKind::Bivector),
            (s_is_g1, VarKind::Vector),
        ] {
            if !applicable {
                continue;
            }
            let mut ext_vars = vars.to_vec();
            ext_vars.push(VarSpec {
                name: "_Z",
                latex: "Z",
                kind: test_kind,
                env_base: 48,
            });
            let mut test_w = *base_world;
            let fresh_sample = sample_world_vars(&ext_vars, 0xFACE_CAFE_9876_5432);
            for w in 0..NUM_WORLDS {
                let dst = (w * MAX_VARS + fresh_idx) * 16;
                test_w[dst..dst + 16].copy_from_slice(&fresh_sample[dst..dst + 16]);
            }
            if let (Some(hl), Some(hr)) = (eval_h(&l_gen, &test_w), eval_h(&r_gen, &test_w)) {
                if hl == hr {
                    return true;
                }
            }
        }

        // Also test pure scalar (`blade 0`), pure pseudoscalar (`blade 15`), and pure trivector (`grades 3`)
        // ONLY when `s` itself lies in that pure grade!
        if s_is_g0 {
            let mut test_w = *base_world;
            for w in 0..NUM_WORLDS {
                let dst = (w * MAX_VARS + fresh_idx) * 16;
                test_w[dst..dst + 16].fill(0);
                test_w[dst] = 17 + (w as u32) * 31;
            }
            if let (Some(hl), Some(hr)) = (eval_h(&l_gen, &test_w), eval_h(&r_gen, &test_w)) {
                if hl == hr {
                    return true;
                }
            }
        }
        if s_is_g4 {
            let mut test_w = *base_world;
            for w in 0..NUM_WORLDS {
                let dst = (w * MAX_VARS + fresh_idx) * 16;
                test_w[dst..dst + 16].fill(0);
                test_w[dst + 15] = 19 + (w as u32) * 37;
            }
            if let (Some(hl), Some(hr)) = (eval_h(&l_gen, &test_w), eval_h(&r_gen, &test_w)) {
                if hl == hr {
                    return true;
                }
            }
        }
        if s_is_g3 {
            let mut test_w = *base_world;
            for w in 0..NUM_WORLDS {
                let dst = (w * MAX_VARS + fresh_idx) * 16;
                test_w[dst..dst + 16].fill(0);
                for (bi, &bl) in [7usize, 11, 13, 14].iter().enumerate() {
                    test_w[dst + bl] = 23 + (w * 7 + bi * 13) as u32;
                }
            }
            if let (Some(hl), Some(hr)) = (eval_h(&l_gen, &test_w), eval_h(&r_gen, &test_w)) {
                if hl == hr {
                    return true;
                }
            }
        }
    }

    false
}

