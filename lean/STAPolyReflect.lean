/-
  STAPolyReflect.lean — Certified Reflective Polynomial & Spacetime Algebra (`STA = GA(1,3)`)
  Prover in Standalone Lean 4.36.0 (`Init` only, `0` `sorry`, `0` `Classical.choice`, `[propext]` only).

  Purpose:
  Enables Lean 4's C++ kernel to certify universally quantified non-commutative identities
  over 4D Spacetime Algebra `STA` (general multivectors, 8-component Hestenes even spinors,
  6-component bivectors, 4-vectors, and `Herm(2)` paravectors) whose intermediate algebraic
  expansions swell to thousands or tens of thousands of multivariate monomials before
  collapsing back to a short human-blackboard statement.

  Terminology: strictly "the Information Metric" throughout.
-/

namespace VistaMountainPass

/-! ## 1. Structurally Recursive O(M log M) Reflective Sparse Polynomial Normalizer -/

/-- Signed integer represented as `(neg : Bool, mag : Nat)` so ALL polynomial arithmetic
    executes via Lean 4's C++ kernel GMP `Nat.add` / `Nat.sub` / `Nat.mul` / `Nat.beq` primitives
    (100x faster than `Int.subNatNat` unary recursion inside `rfl`!). -/
structure SInt where
  neg : Bool
  mag : Nat
  deriving Repr, DecidableEq

def SInt.toInt (s : SInt) : Int :=
  match s.neg with
  | false => Int.ofNat s.mag
  | true  => - Int.ofNat s.mag

def SInt.isZero (s : SInt) : Bool :=
  Nat.beq s.mag 0

def SInt.negate : SInt → SInt
  | ⟨_, 0⟩        => ⟨false, 0⟩
  | ⟨false, m+1⟩  => ⟨true, m+1⟩
  | ⟨true,  m+1⟩  => ⟨false, m+1⟩

def SInt.mkNorm (neg : Bool) (m : Nat) : SInt :=
  match Nat.beq m 0 with
  | true  => ⟨false, 0⟩
  | false => ⟨neg, m⟩

def SInt.add (a b : SInt) : SInt :=
  match a.neg, b.neg with
  | false, false => SInt.mkNorm false (Nat.add a.mag b.mag)
  | true,  true  => SInt.mkNorm true  (Nat.add a.mag b.mag)
  | false, true  =>
      match Nat.blt a.mag b.mag with
      | true  => ⟨true, Nat.sub b.mag a.mag⟩
      | false => SInt.mkNorm false (Nat.sub a.mag b.mag)
  | true,  false =>
      match Nat.blt a.mag b.mag with
      | true  => ⟨false, Nat.sub b.mag a.mag⟩
      | false => SInt.mkNorm true (Nat.sub a.mag b.mag)

def SInt.mul (a b : SInt) : SInt :=
  match a.neg, b.neg with
  | false, false => SInt.mkNorm false (Nat.mul a.mag b.mag)
  | true,  true  => SInt.mkNorm false (Nat.mul a.mag b.mag)
  | false, true  => SInt.mkNorm true  (Nat.mul a.mag b.mag)
  | true,  false => SInt.mkNorm true  (Nat.mul a.mag b.mag)

def SInt.ofInt (z : Int) : SInt :=
  match z with
  | .ofNat n   => ⟨false, n⟩
  | .negSucc n => ⟨true, n + 1⟩

theorem SInt.toInt_mkNorm (neg : Bool) (m : Nat) :
    (SInt.mkNorm neg m).toInt = (SInt.mk neg m).toInt := by
  unfold SInt.mkNorm
  cases hz : Nat.beq m 0 with
  | true =>
      have hm : m = 0 := Nat.eq_of_beq_eq_true hz
      subst hm
      cases neg <;> rfl
  | false => rfl

theorem blt_false_imp_le : (a b : Nat) → Nat.blt a b = false → b ≤ a
  | _, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => by cases h
  | a + 1, b + 1, h => Nat.succ_le_succ (blt_false_imp_le a b h)

theorem SInt.isZero_iff (s : SInt) : s.isZero = true ↔ s.toInt = 0 := by
  rcases s with ⟨neg, mag⟩
  unfold SInt.isZero SInt.toInt
  cases neg
  · cases mag with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k =>
        change Nat.beq (k + 1) 0 = true ↔ Int.ofNat (k + 1) = Int.ofNat 0
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · cases mag with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k =>
        change Nat.beq (k + 1) 0 = true ↔ Int.negSucc k = Int.ofNat 0
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem SInt.toInt_negate (s : SInt) : s.negate.toInt = - s.toInt := by
  rcases s with ⟨neg, mag⟩
  cases mag with
  | zero => cases neg <;> rfl
  | succ m =>
      cases neg <;> dsimp [SInt.negate, SInt.toInt] <;> omega

theorem SInt.toInt_add (a b : SInt) : (SInt.add a b).toInt = a.toInt + b.toInt := by
  rcases a with ⟨na, ma⟩
  rcases b with ⟨nb, mb⟩
  cases na <;> cases nb <;> dsimp [SInt.add]
  · rw [SInt.toInt_mkNorm]; rfl
  · cases hlt : Nat.blt ma mb with
    | true =>
        have hlt' : ma < mb := by simpa [Nat.blt_eq] using hlt
        dsimp [SInt.toInt]; omega
    | false =>
        have hge : mb ≤ ma := blt_false_imp_le ma mb hlt
        dsimp; rw [SInt.toInt_mkNorm]; dsimp [SInt.toInt]; omega
  · cases hlt : Nat.blt ma mb with
    | true =>
        have hlt' : ma < mb := by simpa [Nat.blt_eq] using hlt
        dsimp [SInt.toInt]; omega
    | false =>
        have hge : mb ≤ ma := blt_false_imp_le ma mb hlt
        dsimp; rw [SInt.toInt_mkNorm]; dsimp [SInt.toInt]; omega
  · rw [SInt.toInt_mkNorm]; dsimp [SInt.toInt]; omega

theorem SInt.toInt_mul (a b : SInt) : (SInt.mul a b).toInt = a.toInt * b.toInt := by
  rcases a with ⟨na, ma⟩
  rcases b with ⟨nb, mb⟩
  cases na <;> cases nb <;> dsimp [SInt.mul] <;> rw [SInt.toInt_mkNorm] <;> simp [SInt.toInt, Int.mul_neg, Int.neg_mul]

theorem SInt.toInt_ofInt (z : Int) : (SInt.ofInt z).toInt = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n => dsimp [SInt.ofInt, SInt.toInt]; omega

abbrev Monom := List Nat
abbrev Poly  := List (SInt × Monom)

def evalMonom (env : Nat → Int) : Monom → Int
  | []      => 1
  | v :: vs => env v * evalMonom env vs

def evalPoly (env : Nat → Int) : Poly → Int
  | []             => 0
  | (c, m) :: rest => c.toInt * evalMonom env m + evalPoly env rest

def isZeroInt : Int → Bool
  | .ofNat 0 => true
  | _        => false

theorem isZeroInt_eq_true_iff (z : Int) : isZeroInt z = true ↔ z = 0 := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | succ _ =>
          dsimp [isZeroInt]
          exact ⟨fun h => (by cases h), fun h => (by omega)⟩
  | negSucc _ =>
      dsimp [isZeroInt]
      exact ⟨fun h => (by cases h), fun h => (by omega)⟩

/-- Pure `List.rec` inner loop for `mergeVars` (`0` `Acc.rec`, `0` `Decidable` wrappers!). -/
def mergeVarsGo (x : Nat) (xs : Monom) (rec_xs : Monom → Monom) : Monom → Monom
  | [] => x :: xs
  | y :: ys' =>
      match Nat.ble x y with
      | true  => x :: rec_xs (y :: ys')
      | false => y :: mergeVarsGo x xs rec_xs ys'

def mergeVars : Monom → Monom → Monom
  | [], ys => ys
  | x :: xs, ys => mergeVarsGo x xs (mergeVars xs) ys

theorem evalMonom_mergeVarsGo (env : Nat → Int) (x : Nat) (xs : Monom) (rec_xs : Monom → Monom)
    (h_rec : ∀ zs, evalMonom env (rec_xs zs) = evalMonom env xs * evalMonom env zs) :
    (ys : Monom) → evalMonom env (mergeVarsGo x xs rec_xs ys) = (env x * evalMonom env xs) * evalMonom env ys
  | [] => by simp [mergeVarsGo, evalMonom, Int.mul_one]
  | y :: ys' => by
      unfold mergeVarsGo
      cases hble : Nat.ble x y with
      | true =>
          dsimp [evalMonom]
          rw [h_rec (y :: ys')]
          dsimp [evalMonom]
          rw [Int.mul_assoc]
      | false =>
          dsimp [evalMonom]
          rw [evalMonom_mergeVarsGo env x xs rec_xs h_rec ys']
          calc env y * ((env x * evalMonom env xs) * evalMonom env ys')
              = (env y * (env x * evalMonom env xs)) * evalMonom env ys' := by
                  rw [← Int.mul_assoc]
            _ = ((env x * evalMonom env xs) * env y) * evalMonom env ys' := by
                  rw [Int.mul_comm (env y)]
            _ = (env x * evalMonom env xs) * (env y * evalMonom env ys') := by
                  rw [Int.mul_assoc]

theorem evalMonom_mergeVars (env : Nat → Int) :
    (xs ys : Monom) → evalMonom env (mergeVars xs ys) = evalMonom env xs * evalMonom env ys
  | [], ys => by simp [mergeVars, evalMonom, Int.one_mul]
  | x :: xs, ys => by
      dsimp [mergeVars, evalMonom]
      exact evalMonom_mergeVarsGo env x xs (mergeVars xs) (fun zs => evalMonom_mergeVars env xs zs) ys

def cmpLex : Monom → Monom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match Nat.blt x y with
      | true  => .lt
      | false =>
          match Nat.blt y x with
          | true  => .gt
          | false => cmpLex xs ys

/-- Graded lexicographic order (`length` first, then `lex`): pure `Bool` match, `0` `Decidable`! -/
def cmpMonom (m1 m2 : Monom) : Ordering :=
  match Nat.blt m1.length m2.length with
  | true  => .lt
  | false =>
      match Nat.blt m2.length m1.length with
      | true  => .gt
      | false => cmpLex m1 m2

theorem blt_false_antisymm : (x y : Nat) → Nat.blt x y = false → Nat.blt y x = false → x = y
  | 0, 0, _, _ => rfl
  | 0, _ + 1, h1, _ => by cases h1
  | _ + 1, 0, _, h2 => by cases h2
  | x + 1, y + 1, h1, h2 => congrArg Nat.succ (blt_false_antisymm x y h1 h2)

theorem cmpLex_eq_imp_eq : {m1 m2 : Monom} → cmpLex m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      unfold cmpLex at h
      cases h1 : Nat.blt x y with
      | true => rw [h1] at h; cases h
      | false =>
          rw [h1] at h
          cases h2 : Nat.blt y x with
          | true => rw [h2] at h; cases h
          | false =>
              rw [h2] at h
              dsimp at h
              rw [blt_false_antisymm x y h1 h2, cmpLex_eq_imp_eq h]

theorem cmpMonom_eq_imp_eq {m1 m2 : Monom} (h : cmpMonom m1 m2 = .eq) : m1 = m2 := by
  unfold cmpMonom at h
  cases h1 : Nat.blt m1.length m2.length with
  | true => rw [h1] at h; cases h
  | false =>
      rw [h1] at h
      cases h2 : Nat.blt m2.length m1.length with
      | true => rw [h2] at h; cases h
      | false =>
          rw [h2] at h
          dsimp at h
          exact cmpLex_eq_imp_eq h

/-- Pure `List.rec` O(|p1| + |p2|) sparse polynomial merge (`0` `Acc.rec`, `SInt` C++ GMP). -/
def mergePolyGo (c1 : SInt) (m1 : Monom) (p1 : Poly) (rec_p1 : Poly → Poly) : Poly → Poly
  | [] => (c1, m1) :: p1
  | (c2, m2) :: p2' =>
      match cmpMonom m1 m2 with
      | .lt => (c1, m1) :: rec_p1 ((c2, m2) :: p2')
      | .gt => (c2, m2) :: mergePolyGo c1 m1 p1 rec_p1 p2'
      | .eq =>
          let c := SInt.add c1 c2
          match c.isZero with
          | true  => rec_p1 p2'
          | false => (c, m1) :: rec_p1 p2'

def mergePoly : Poly → Poly → Poly
  | [], p2 => p2
  | (c1, m1) :: p1, p2 => mergePolyGo c1 m1 p1 (mergePoly p1) p2

theorem evalPoly_mergePolyGo (env : Nat → Int) (c1 : SInt) (m1 : Monom) (p1 : Poly) (rec_p1 : Poly → Poly)
    (h_rec : ∀ q, evalPoly env (rec_p1 q) = evalPoly env p1 + evalPoly env q) :
    (q : Poly) → evalPoly env (mergePolyGo c1 m1 p1 rec_p1 q) =
      (c1.toInt * evalMonom env m1 + evalPoly env p1) + evalPoly env q
  | [] => by simp [mergePolyGo, evalPoly, Int.add_zero]
  | (c2, m2) :: p2' => by
      unfold mergePolyGo
      cases hcmp : cmpMonom m1 m2 with
      | lt =>
          dsimp [evalPoly]
          rw [h_rec ((c2, m2) :: p2')]
          dsimp [evalPoly]
          omega
      | gt =>
          dsimp [evalPoly]
          rw [evalPoly_mergePolyGo env c1 m1 p1 rec_p1 h_rec p2']
          omega
      | eq =>
          dsimp
          have hm : m1 = m2 := cmpMonom_eq_imp_eq hcmp
          subst hm
          cases hc : (SInt.add c1 c2).isZero with
          | true =>
              dsimp
              rw [h_rec p2']
              have hc0 : (SInt.add c1 c2).toInt = 0 := (SInt.isZero_iff _).mp hc
              rw [SInt.toInt_add] at hc0
              dsimp [evalPoly]
              have hcancel : c1.toInt * evalMonom env m1 + c2.toInt * evalMonom env m1 = 0 := by
                rw [← Int.add_mul, hc0, Int.zero_mul]
              omega
          | false =>
              dsimp [evalPoly]
              rw [h_rec p2', SInt.toInt_add, Int.add_mul]
              omega

theorem evalPoly_mergePoly (env : Nat → Int) :
    (p1 p2 : Poly) → evalPoly env (mergePoly p1 p2) = evalPoly env p1 + evalPoly env p2
  | [], p2 => by simp [mergePoly, evalPoly, Int.zero_add]
  | (c1, m1) :: p1, p2 => by
      dsimp [mergePoly, evalPoly]
      exact evalPoly_mergePolyGo env c1 m1 p1 (mergePoly p1) (fun q => evalPoly_mergePoly env p1 q) p2

def negPoly : Poly → Poly
  | [] => []
  | (c, m) :: rest => (c.negate, m) :: negPoly rest

theorem evalPoly_negPoly (env : Nat → Int) :
    (p : Poly) → evalPoly env (negPoly p) = - evalPoly env p
  | [] => by simp [negPoly, evalPoly]
  | (c, m) :: rest => by
      dsimp [negPoly, evalPoly]
      rw [evalPoly_negPoly env rest, SInt.toInt_negate, Int.neg_mul]
      omega

def mulTerm (c : SInt) (m : Monom) : Poly → Poly
  | [] => []
  | (c2, m2) :: rest =>
      let prod := SInt.mul c c2
      match prod.isZero with
      | true  => mulTerm c m rest
      | false => (prod, mergeVars m m2) :: mulTerm c m rest

theorem evalPoly_mulTerm (env : Nat → Int) (c : SInt) (m : Monom) :
    (p : Poly) → evalPoly env (mulTerm c m p) = (c.toInt * evalMonom env m) * evalPoly env p
  | [] => by simp [mulTerm, evalPoly, Int.mul_zero]
  | (c2, m2) :: rest => by
      unfold mulTerm
      dsimp
      cases hp : (SInt.mul c c2).isZero with
      | true =>
          dsimp
          rw [evalPoly_mulTerm env c m rest]
          have hp0 : (SInt.mul c c2).toInt = 0 := (SInt.isZero_iff _).mp hp
          rw [SInt.toInt_mul] at hp0
          dsimp [evalPoly]
          rw [Int.mul_add]
          have hzero : (c.toInt * evalMonom env m) * (c2.toInt * evalMonom env m2) = 0 := by
            calc (c.toInt * evalMonom env m) * (c2.toInt * evalMonom env m2)
                = (c.toInt * c2.toInt) * (evalMonom env m * evalMonom env m2) := by
                    rw [Int.mul_assoc c.toInt (evalMonom env m),
                        ← Int.mul_assoc (evalMonom env m) c2.toInt,
                        Int.mul_comm (evalMonom env m) c2.toInt,
                        Int.mul_assoc c2.toInt (evalMonom env m),
                        ← Int.mul_assoc c.toInt c2.toInt]
              _ = 0 := by rw [hp0, Int.zero_mul]
          rw [hzero, Int.zero_add]
      | false =>
          dsimp [evalPoly]
          rw [evalPoly_mulTerm env c m rest, SInt.toInt_mul, evalMonom_mergeVars, Int.mul_add]
          have hassoc : (c.toInt * c2.toInt) * (evalMonom env m * evalMonom env m2) =
              (c.toInt * evalMonom env m) * (c2.toInt * evalMonom env m2) := by
            rw [Int.mul_assoc c.toInt (evalMonom env m),
                ← Int.mul_assoc (evalMonom env m) c2.toInt,
                Int.mul_comm (evalMonom env m) c2.toInt,
                Int.mul_assoc c2.toInt (evalMonom env m),
                ← Int.mul_assoc c.toInt c2.toInt]
          rw [hassoc]

def mergePairs : List Poly → List Poly
  | [] => []
  | [p] => [p]
  | p1 :: p2 :: rest => mergePoly p1 p2 :: mergePairs rest

def sumEvalList (env : Nat → Int) : List Poly → Int
  | [] => 0
  | p :: ps => evalPoly env p + sumEvalList env ps

theorem sumEvalList_mergePairs (env : Nat → Int) :
    (ps : List Poly) → sumEvalList env (mergePairs ps) = sumEvalList env ps
  | [] => rfl
  | [_] => rfl
  | p1 :: p2 :: rest => by
      dsimp [mergePairs, sumEvalList]
      rw [evalPoly_mergePoly, sumEvalList_mergePairs env rest, Int.add_assoc]

def mergeAll0 : List Poly → Poly
  | [] => []
  | p :: ps => mergePoly p (mergeAll0 ps)

theorem evalPoly_mergeAll0 (env : Nat → Int) :
    (ps : List Poly) → evalPoly env (mergeAll0 ps) = sumEvalList env ps
  | [] => rfl
  | p :: ps => by
      dsimp [mergeAll0, sumEvalList]
      rw [evalPoly_mergePoly, evalPoly_mergeAll0 env ps]

/-- Structurally recursive tournament tree merge (`O(M log k)` without `WellFounded`). -/
def mergeAllFuel : Nat → List Poly → Poly
  | 0, ps => mergeAll0 ps
  | fuel + 1, ps =>
      match ps with
      | [] => []
      | [p] => p
      | p1 :: p2 :: rest => mergeAllFuel fuel (mergePairs (p1 :: p2 :: rest))

theorem evalPoly_mergeAllFuel (env : Nat → Int) :
    (fuel : Nat) → (ps : List Poly) → evalPoly env (mergeAllFuel fuel ps) = sumEvalList env ps
  | 0, ps => evalPoly_mergeAll0 env ps
  | _ + 1, [] => rfl
  | _ + 1, [p] => by simp [mergeAllFuel, sumEvalList, Int.add_zero]
  | fuel + 1, p1 :: p2 :: rest => by
      dsimp [mergeAllFuel]
      rw [evalPoly_mergeAllFuel env fuel (mergePairs (p1 :: p2 :: rest)), sumEvalList_mergePairs]

def mergeAll (ps : List Poly) : Poly :=
  mergeAllFuel ps.length ps

theorem evalPoly_mergeAll (env : Nat → Int) (ps : List Poly) :
    evalPoly env (mergeAll ps) = sumEvalList env ps :=
  evalPoly_mergeAllFuel env ps.length ps

def mulPolyRows (p2 : Poly) : Poly → List Poly
  | [] => []
  | (c, m) :: rest => mulTerm c m p2 :: mulPolyRows p2 rest

theorem sumEvalList_mulPolyRows (env : Nat → Int) (p2 : Poly) :
    (p1 : Poly) → sumEvalList env (mulPolyRows p2 p1) = evalPoly env p1 * evalPoly env p2
  | [] => by simp [mulPolyRows, sumEvalList, evalPoly, Int.zero_mul]
  | (c, m) :: rest => by
      dsimp [mulPolyRows, sumEvalList, evalPoly]
      rw [evalPoly_mulTerm, sumEvalList_mulPolyRows env p2 rest, Int.add_mul]

def mulPoly (p1 p2 : Poly) : Poly :=
  mergeAll (mulPolyRows p2 p1)

theorem evalPoly_mulPoly (env : Nat → Int) (p1 p2 : Poly) :
    evalPoly env (mulPoly p1 p2) = evalPoly env p1 * evalPoly env p2 := by
  unfold mulPoly
  rw [evalPoly_mergeAll, sumEvalList_mulPolyRows]

def isOneInt : Int → Bool
  | .ofNat 1 => true
  | _        => false

def isNegOneInt : Int → Bool
  | .negSucc 0 => true
  | _          => false

def scalePoly (s : Int) (p : Poly) : Poly :=
  match isZeroInt s with
  | true => []
  | false =>
      match isOneInt s with
      | true => p
      | false =>
          match isNegOneInt s with
          | true => negPoly p
          | false => mulTerm (SInt.ofInt s) [] p

theorem evalPoly_scalePoly (env : Nat → Int) (s : Int) (p : Poly) :
    evalPoly env (scalePoly s p) = s * evalPoly env p := by
  unfold scalePoly
  cases h0 : isZeroInt s with
  | true =>
      have hs : s = 0 := (isZeroInt_eq_true_iff s).mp h0
      simp [evalPoly, hs]
  | false =>
      cases h1 : isOneInt s with
      | true =>
          have hs : s = 1 := by
            cases s with
            | ofNat n => cases n with | zero => cases h1 | succ n1 => cases n1 with | zero => rfl | succ _ => cases h1
            | negSucc _ => cases h1
          simp [hs]
      | false =>
          cases hm1 : isNegOneInt s with
          | true =>
              dsimp
              rw [evalPoly_negPoly]
              have hs : s = -1 := by
                cases s with
                | ofNat _ => cases hm1
                | negSucc n => cases n with | zero => rfl | succ _ => cases hm1
              rw [hs]
              omega
          | false =>
              dsimp
              rw [evalPoly_mulTerm, SInt.toInt_ofInt]
              simp [evalMonom]

/-! ## 2. 4D Spacetime Algebra `STA16 = GA(1,3)` & Certified Reflective Prover -/

structure STA16 (α : Type) where
  c0  : α
  c1  : α
  c2  : α
  c3  : α
  c4  : α
  c5  : α
  c6  : α
  c7  : α
  c8  : α
  c9  : α
  c10 : α
  c11 : α
  c12 : α
  c13 : α
  c14 : α
  c15 : α
  deriving Repr, DecidableEq

def STA16.get {α : Type} (x : STA16 α) : Nat → α
  | 0 => x.c0  | 1 => x.c1  | 2 => x.c2  | 3 => x.c3
  | 4 => x.c4  | 5 => x.c5  | 6 => x.c6  | 7 => x.c7
  | 8 => x.c8  | 9 => x.c9  | 10 => x.c10 | 11 => x.c11
  | 12 => x.c12 | 13 => x.c13 | 14 => x.c14 | _ => x.c15

def STA16.ofFn {α : Type} (f : Nat → α) : STA16 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7,
   f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15⟩

def STA16.map {α β : Type} (f : α → β) (x : STA16 α) : STA16 β :=
  ⟨f x.c0, f x.c1, f x.c2, f x.c3, f x.c4, f x.c5, f x.c6, f x.c7,
   f x.c8, f x.c9, f x.c10, f x.c11, f x.c12, f x.c13, f x.c14, f x.c15⟩

def STA16.zipWith {α β γ : Type} (f : α → β → γ) (x : STA16 α) (y : STA16 β) : STA16 γ :=
  ⟨f x.c0 y.c0, f x.c1 y.c1, f x.c2 y.c2, f x.c3 y.c3,
   f x.c4 y.c4, f x.c5 y.c5, f x.c6 y.c6, f x.c7 y.c7,
   f x.c8 y.c8, f x.c9 y.c9, f x.c10 y.c10, f x.c11 y.c11,
   f x.c12 y.c12, f x.c13 y.c13, f x.c14 y.c14, f x.c15 y.c15⟩

def bladePopcount4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def staBladeSign (a b : Nat) : Int :=
  let swaps :=
    (match Nat.beq (a &&& 2) 0 with | true => 0 | false => b &&& 1) +
    (match Nat.beq (a &&& 4) 0 with | true => 0 | false => (b &&& 1) + ((b >>> 1) &&& 1)) +
    (match Nat.beq (a &&& 8) 0 with | true => 0 | false => (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1))
  let spatialSq :=
    (match Nat.beq (a &&& 2) 0, Nat.beq (b &&& 2) 0 with | false, false => 1 | _, _ => 0) +
    (match Nat.beq (a &&& 4) 0, Nat.beq (b &&& 4) 0 with | false, false => 1 | _, _ => 0) +
    (match Nat.beq (a &&& 8) 0, Nat.beq (b &&& 8) 0 with | false, false => 1 | _, _ => 0)
  match Nat.beq ((swaps + spatialSq) % 2) 0 with
  | true  => 1
  | false => -1

def revSign4 (m : Nat) : Int :=
  let g := bladePopcount4 m
  match Nat.beq (((g * (g - 1)) / 2) % 2) 0 with
  | true  => 1
  | false => -1

def involSign4 (m : Nat) : Int :=
  match Nat.beq ((bladePopcount4 m) % 2) 0 with
  | true  => 1
  | false => -1

def staZero : STA16 Int := STA16.ofFn (fun _ => 0)
def staOne  : STA16 Int := STA16.ofFn (fun i => match Nat.beq i 0 with | true => 1 | false => 0)
def staI    : STA16 Int := STA16.ofFn (fun i => match Nat.beq i 15 with | true => 1 | false => 0)
def staGamma0 : STA16 Int := STA16.ofFn (fun i => match Nat.beq i 1 with | true => 1 | false => 0)

def staAdd (x y : STA16 Int) : STA16 Int := STA16.zipWith (· + ·) x y
def staSub (x y : STA16 Int) : STA16 Int := STA16.zipWith (· - ·) x y
def staNeg (x : STA16 Int) : STA16 Int := x.map (- ·)
def staSmul (k : Int) (x : STA16 Int) : STA16 Int := x.map (k * ·)
def staRev (x : STA16 Int) : STA16 Int := STA16.ofFn (fun i => revSign4 i * x.get i)
def staInvol (x : STA16 Int) : STA16 Int := STA16.ofFn (fun i => involSign4 i * x.get i)
def staConj (x : STA16 Int) : STA16 Int := STA16.ofFn (fun i => (revSign4 i * involSign4 i) * x.get i)
def staGrade (k : Nat) (x : STA16 Int) : STA16 Int :=
  STA16.ofFn (fun i => match Nat.beq (bladePopcount4 i) k with | true => x.get i | false => 0)

def sum16Int (f : Nat → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

theorem sum16Int_congr (f g : Nat → Int) (h : ∀ k, k < 16 → f k = g k) :
    sum16Int f = sum16Int g := by
  unfold sum16Int
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
      h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
      h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]

def staMul (x y : STA16 Int) : STA16 Int :=
  STA16.ofFn (fun out =>
    sum16Int (fun a => staBladeSign a (a ^^^ out) * (x.get a * y.get (a ^^^ out))))

def staWedge (x y : STA16 Int) : STA16 Int :=
  STA16.ofFn (fun out =>
    sum16Int (fun a =>
      match Nat.beq (a &&& (a ^^^ out)) 0 with
      | true  => staBladeSign a (a ^^^ out) * (x.get a * y.get (a ^^^ out))
      | false => 0))

def staLContr (x y : STA16 Int) : STA16 Int :=
  STA16.ofFn (fun out =>
    sum16Int (fun a =>
      match Nat.beq (a &&& (a ^^^ out)) a && Nat.beq (bladePopcount4 out + bladePopcount4 a) (bladePopcount4 (a ^^^ out)) with
      | true  => staBladeSign a (a ^^^ out) * (x.get a * y.get (a ^^^ out))
      | false => 0))

def staComm (x y : STA16 Int) : STA16 Int := staSub (staMul x y) (staMul y x)
def staAnti (x y : STA16 Int) : STA16 Int := staAdd (staMul x y) (staMul y x)
def staDual (x : STA16 Int) : STA16 Int := staMul x staI

def mkSpinor (s0 s1 s2 s3 s4 s5 s6 s7 : Int) : STA16 Int :=
  ⟨s0, 0, 0, s1, 0, s2, s3, 0, 0, s4, s5, 0, s6, 0, 0, s7⟩

def mkBivector (b0 b1 b2 b3 b4 b5 : Int) : STA16 Int :=
  ⟨0, 0, 0, b0, 0, b1, b2, 0, 0, b3, b4, 0, b5, 0, 0, 0⟩

def mkVector (v0 v1 v2 v3 : Int) : STA16 Int :=
  ⟨0, v0, v1, 0, v2, 0, 0, 0, v3, 0, 0, 0, 0, 0, 0, 0⟩

def mkParavector (t x y z : Int) : STA16 Int :=
  ⟨t, 0, 0, -x, 0, -y, 0, 0, 0, -z, 0, 0, 0, 0, 0, 0⟩

inductive STAExpr : Type where
  | zero     : STAExpr
  | one      : STAExpr
  | pseudoscalar : STAExpr
  | gamma0   : STAExpr
  | mvecVar  : Nat → STAExpr
  | spinVar  : Nat → STAExpr
  | bivecVar : Nat → STAExpr
  | vecVar   : Nat → STAExpr
  | paraVar  : Nat → STAExpr
  | neg      : STAExpr → STAExpr
  | rev      : STAExpr → STAExpr
  | invol    : STAExpr → STAExpr
  | conj     : STAExpr → STAExpr
  | dual     : STAExpr → STAExpr
  | grade    : Nat → STAExpr → STAExpr
  | smul     : Int → STAExpr → STAExpr
  | add      : STAExpr → STAExpr → STAExpr
  | sub      : STAExpr → STAExpr → STAExpr
  | mul      : STAExpr → STAExpr → STAExpr
  | wedge    : STAExpr → STAExpr → STAExpr
  | lcontr   : STAExpr → STAExpr → STAExpr
  | comm     : STAExpr → STAExpr → STAExpr
  | anti     : STAExpr → STAExpr → STAExpr
  deriving Repr, DecidableEq

def STAExpr.eval (env : Nat → Int) : STAExpr → STA16 Int
  | .zero => staZero
  | .one => staOne
  | .pseudoscalar => staI
  | .gamma0 => staGamma0
  | .mvecVar b =>
      ⟨env b, env (b+1), env (b+2), env (b+3), env (b+4), env (b+5), env (b+6), env (b+7),
       env (b+8), env (b+9), env (b+10), env (b+11), env (b+12), env (b+13), env (b+14), env (b+15)⟩
  | .spinVar b =>
      mkSpinor (env b) (env (b+1)) (env (b+2)) (env (b+3))
               (env (b+4)) (env (b+5)) (env (b+6)) (env (b+7))
  | .bivecVar b =>
      mkBivector (env b) (env (b+1)) (env (b+2)) (env (b+3)) (env (b+4)) (env (b+5))
  | .vecVar b =>
      mkVector (env b) (env (b+1)) (env (b+2)) (env (b+3))
  | .paraVar b =>
      mkParavector (env b) (env (b+1)) (env (b+2)) (env (b+3))
  | .neg a => staNeg (a.eval env)
  | .rev a => staRev (a.eval env)
  | .invol a => staInvol (a.eval env)
  | .conj a => staConj (a.eval env)
  | .dual a => staDual (a.eval env)
  | .grade k a => staGrade k (a.eval env)
  | .smul c a => staSmul c (a.eval env)
  | .add a b => staAdd (a.eval env) (b.eval env)
  | .sub a b => staSub (a.eval env) (b.eval env)
  | .mul a b => staMul (a.eval env) (b.eval env)
  | .wedge a b => staWedge (a.eval env) (b.eval env)
  | .lcontr a b => staLContr (a.eval env) (b.eval env)
  | .comm a b => staComm (a.eval env) (b.eval env)
  | .anti a b => staAnti (a.eval env) (b.eval env)

def sintPos1 : SInt := ⟨false, 1⟩
def sintNeg1 : SInt := ⟨true, 1⟩

def zeroPoly16 : STA16 Poly := STA16.ofFn (fun _ => [])
def onePoly16  : STA16 Poly := STA16.ofFn (fun i => match Nat.beq i 0 with | true => [(sintPos1, [])] | false => [])
def iPoly16    : STA16 Poly := STA16.ofFn (fun i => match Nat.beq i 15 with | true => [(sintPos1, [])] | false => [])
def g0Poly16   : STA16 Poly := STA16.ofFn (fun i => match Nat.beq i 1 with | true => [(sintPos1, [])] | false => [])

def varPoly (i : Nat) : Poly := [(sintPos1, [i])]
def negVarPoly (i : Nat) : Poly := [(sintNeg1, [i])]

def sum16Poly (f : Nat → Poly) : Poly :=
  mergeAll [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7,
            f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15]

theorem evalPoly_sum16Poly (env : Nat → Int) (f : Nat → Poly) :
    evalPoly env (sum16Poly f) = sum16Int (fun a => evalPoly env (f a)) := by
  unfold sum16Poly sum16Int
  rw [evalPoly_mergeAll]
  dsimp [sumEvalList]
  omega

theorem get_ofFn {α : Type} (f : Nat → α) (i : Nat) (hi : i < 16) :
    (STA16.ofFn f).get i = f i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | n + 16 => omega

theorem sta16_ext {α : Type} {x y : STA16 α}
    (h : ∀ i, i < 16 → x.get i = y.get i) : x = y := by
  cases x; cases y
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  have h8 := h 8 (by decide); have h9 := h 9 (by decide); have h10 := h 10 (by decide); have h11 := h 11 (by decide)
  have h12 := h 12 (by decide); have h13 := h 13 (by decide); have h14 := h 14 (by decide); have h15 := h 15 (by decide)
  dsimp [STA16.get] at *
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rfl

theorem xor_lt_16 (a b : Nat) (ha : a < 16) (hb : b < 16) : (a ^^^ b) < 16 := by
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10 | 0, 11 | 0, 12 | 0, 13 | 0, 14 | 0, 15 => decide
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10 | 1, 11 | 1, 12 | 1, 13 | 1, 14 | 1, 15 => decide
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 | 2, 10 | 2, 11 | 2, 12 | 2, 13 | 2, 14 | 2, 15 => decide
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10 | 3, 11 | 3, 12 | 3, 13 | 3, 14 | 3, 15 => decide
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, 9 | 4, 10 | 4, 11 | 4, 12 | 4, 13 | 4, 14 | 4, 15 => decide
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, 10 | 5, 11 | 5, 12 | 5, 13 | 5, 14 | 5, 15 => decide
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7 | 6, 8 | 6, 9 | 6, 10 | 6, 11 | 6, 12 | 6, 13 | 6, 14 | 6, 15 => decide
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 7 | 7, 8 | 7, 9 | 7, 10 | 7, 11 | 7, 12 | 7, 13 | 7, 14 | 7, 15 => decide
  | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 8 | 8, 9 | 8, 10 | 8, 11 | 8, 12 | 8, 13 | 8, 14 | 8, 15 => decide
  | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 9 | 9, 10 | 9, 11 | 9, 12 | 9, 13 | 9, 14 | 9, 15 => decide
  | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9 | 10, 10 | 10, 11 | 10, 12 | 10, 13 | 10, 14 | 10, 15 => decide
  | 11, 0 | 11, 1 | 11, 2 | 11, 3 | 11, 4 | 11, 5 | 11, 6 | 11, 7 | 11, 8 | 11, 9 | 11, 10 | 11, 11 | 11, 12 | 11, 13 | 11, 14 | 11, 15 => decide
  | 12, 0 | 12, 1 | 12, 2 | 12, 3 | 12, 4 | 12, 5 | 12, 6 | 12, 7 | 12, 8 | 12, 9 | 12, 10 | 12, 11 | 12, 12 | 12, 13 | 12, 14 | 12, 15 => decide
  | 13, 0 | 13, 1 | 13, 2 | 13, 3 | 13, 4 | 13, 5 | 13, 6 | 13, 7 | 13, 8 | 13, 9 | 13, 10 | 13, 11 | 13, 12 | 13, 13 | 13, 14 | 13, 15 => decide
  | 14, 0 | 14, 1 | 14, 2 | 14, 3 | 14, 4 | 14, 5 | 14, 6 | 14, 7 | 14, 8 | 14, 9 | 14, 10 | 14, 11 | 14, 12 | 14, 13 | 14, 14 | 14, 15 => decide
  | 15, 0 | 15, 1 | 15, 2 | 15, 3 | 15, 4 | 15, 5 | 15, 6 | 15, 7 | 15, 8 | 15, 9 | 15, 10 | 15, 11 | 15, 12 | 15, 13 | 15, 14 | 15, 15 => decide
  | _ + 16, _ => omega
  | _, _ + 16 => omega

def evalSTA16Poly (env : Nat → Int) (p : STA16 Poly) : STA16 Int :=
  p.map (evalPoly env)

theorem get_map {α β : Type} (f : α → β) (x : STA16 α) (i : Nat) (hi : i < 16) :
    (x.map f).get i = f (x.get i) := by
  cases x
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | n + 16 => omega

theorem get_zipWith {α β γ : Type} (f : α → β → γ) (x : STA16 α) (y : STA16 β) (i : Nat) (hi : i < 16) :
    (STA16.zipWith f x y).get i = f (x.get i) (y.get i) := by
  cases x; cases y
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | n + 16 => omega

def poly16Add (pa pb : STA16 Poly) : STA16 Poly :=
  STA16.zipWith mergePoly pa pb

def poly16Sub (pa pb : STA16 Poly) : STA16 Poly :=
  STA16.zipWith (fun p q => mergePoly p (negPoly q)) pa pb

def poly16Mul (pa pb : STA16 Poly) : STA16 Poly :=
  STA16.ofFn (fun out =>
    sum16Poly (fun k =>
      scalePoly (staBladeSign k (k ^^^ out)) (mulPoly (pa.get k) (pb.get (k ^^^ out)))))

theorem evalSTA16Poly_poly16Add (env : Nat → Int) (pa pb : STA16 Poly) :
    evalSTA16Poly env (poly16Add pa pb) = staAdd (evalSTA16Poly env pa) (evalSTA16Poly env pb) := by
  apply sta16_ext; intro i hi
  rw [evalSTA16Poly, get_map _ _ i hi, poly16Add, get_zipWith _ _ _ i hi, evalPoly_mergePoly,
      staAdd, get_zipWith _ _ _ i hi, evalSTA16Poly, evalSTA16Poly, get_map _ _ i hi, get_map _ _ i hi]

theorem evalSTA16Poly_poly16Sub (env : Nat → Int) (pa pb : STA16 Poly) :
    evalSTA16Poly env (poly16Sub pa pb) = staSub (evalSTA16Poly env pa) (evalSTA16Poly env pb) := by
  apply sta16_ext; intro i hi
  rw [evalSTA16Poly, get_map _ _ i hi, poly16Sub, get_zipWith _ _ _ i hi, evalPoly_mergePoly, evalPoly_negPoly,
      staSub, get_zipWith _ _ _ i hi, evalSTA16Poly, evalSTA16Poly, get_map _ _ i hi, get_map _ _ i hi]
  omega

theorem evalSTA16Poly_poly16Mul (env : Nat → Int) (pa pb : STA16 Poly) :
    evalSTA16Poly env (poly16Mul pa pb) = staMul (evalSTA16Poly env pa) (evalSTA16Poly env pb) := by
  apply sta16_ext; intro i hi
  rw [evalSTA16Poly, get_map _ _ i hi, poly16Mul, get_ofFn _ i hi, evalPoly_sum16Poly,
      staMul, get_ofFn _ i hi]
  apply sum16Int_congr
  intro k hk
  have hxi := xor_lt_16 k i hk hi
  rw [evalPoly_scalePoly, evalPoly_mulPoly, evalSTA16Poly, evalSTA16Poly,
      get_map _ _ k hk, get_map _ _ (k ^^^ i) hxi]

theorem evalSTA16Poly_iPoly16 (env : Nat → Int) :
    evalSTA16Poly env iPoly16 = staI := by
  apply sta16_ext; intro i hi
  rw [evalSTA16Poly, get_map _ _ i hi, iPoly16, get_ofFn _ i hi, staI, get_ofFn _ i hi]
  cases h : Nat.beq i 15 <;> simp [evalPoly, evalMonom, sintPos1, SInt.toInt]

def normSTA : STAExpr → STA16 Poly
  | .zero => zeroPoly16
  | .one => onePoly16
  | .pseudoscalar => iPoly16
  | .gamma0 => g0Poly16
  | .mvecVar b =>
      ⟨varPoly b, varPoly (b+1), varPoly (b+2), varPoly (b+3),
       varPoly (b+4), varPoly (b+5), varPoly (b+6), varPoly (b+7),
       varPoly (b+8), varPoly (b+9), varPoly (b+10), varPoly (b+11),
       varPoly (b+12), varPoly (b+13), varPoly (b+14), varPoly (b+15)⟩
  | .spinVar b =>
      ⟨varPoly b, [], [], varPoly (b+1), [], varPoly (b+2), varPoly (b+3), [],
       [], varPoly (b+4), varPoly (b+5), [], varPoly (b+6), [], [], varPoly (b+7)⟩
  | .bivecVar b =>
      ⟨[], [], [], varPoly b, [], varPoly (b+1), varPoly (b+2), [],
       [], varPoly (b+3), varPoly (b+4), [], varPoly (b+5), [], [], []⟩
  | .vecVar b =>
      ⟨[], varPoly b, varPoly (b+1), [], varPoly (b+2), [], [], [],
       varPoly (b+3), [], [], [], [], [], [], []⟩
  | .paraVar b =>
      ⟨varPoly b, [], [], negVarPoly (b+1), [], negVarPoly (b+2), [], [],
       [], negVarPoly (b+3), [], [], [], [], [], []⟩
  | .neg a => (normSTA a).map negPoly
  | .rev a =>
      let pa := normSTA a
      STA16.ofFn (fun i => scalePoly (revSign4 i) (pa.get i))
  | .invol a =>
      let pa := normSTA a
      STA16.ofFn (fun i => scalePoly (involSign4 i) (pa.get i))
  | .conj a =>
      let pa := normSTA a
      STA16.ofFn (fun i => scalePoly (revSign4 i * involSign4 i) (pa.get i))
  | .dual a => poly16Mul (normSTA a) iPoly16
  | .grade k a =>
      let pa := normSTA a
      STA16.ofFn (fun i => match Nat.beq (bladePopcount4 i) k with | true => pa.get i | false => [])
  | .smul c a => (normSTA a).map (scalePoly c)
  | .add a b => poly16Add (normSTA a) (normSTA b)
  | .sub a b => poly16Sub (normSTA a) (normSTA b)
  | .mul a b => poly16Mul (normSTA a) (normSTA b)
  | .wedge a b =>
      let pa := normSTA a
      let pb := normSTA b
      STA16.ofFn (fun out =>
        sum16Poly (fun k =>
          match Nat.beq (k &&& (k ^^^ out)) 0 with
          | true  => scalePoly (staBladeSign k (k ^^^ out)) (mulPoly (pa.get k) (pb.get (k ^^^ out)))
          | false => []))
  | .lcontr a b =>
      let pa := normSTA a
      let pb := normSTA b
      STA16.ofFn (fun out =>
        sum16Poly (fun k =>
          match Nat.beq (k &&& (k ^^^ out)) k && Nat.beq (bladePopcount4 out + bladePopcount4 k) (bladePopcount4 (k ^^^ out)) with
          | true  => scalePoly (staBladeSign k (k ^^^ out)) (mulPoly (pa.get k) (pb.get (k ^^^ out)))
          | false => []))
  | .comm a b =>
      let pa := normSTA a
      let pb := normSTA b
      poly16Sub (poly16Mul pa pb) (poly16Mul pb pa)
  | .anti a b =>
      let pa := normSTA a
      let pb := normSTA b
      poly16Add (poly16Mul pa pb) (poly16Mul pb pa)

theorem evalPoly_varPoly (env : Nat → Int) (k : Nat) : evalPoly env (varPoly k) = env k := by
  simp [varPoly, evalPoly, evalMonom, sintPos1, SInt.toInt]

theorem evalPoly_negVarPoly (env : Nat → Int) (k : Nat) : evalPoly env (negVarPoly k) = - env k := by
  simp [negVarPoly, evalPoly, evalMonom, sintNeg1, SInt.toInt]

theorem evalSTA16Poly_normSTA (env : Nat → Int) :
    (e : STAExpr) → evalSTA16Poly env (normSTA e) = e.eval env
  | .zero => by
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, zeroPoly16, get_ofFn _ i hi, STAExpr.eval, staZero, get_ofFn _ i hi]
      rfl
  | .one => by
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, onePoly16, get_ofFn _ i hi, STAExpr.eval, staOne, get_ofFn _ i hi]
      cases h : Nat.beq i 0 <;> simp [evalPoly, evalMonom, sintPos1, SInt.toInt]
  | .pseudoscalar => evalSTA16Poly_iPoly16 env
  | .gamma0 => by
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, g0Poly16, get_ofFn _ i hi, STAExpr.eval, staGamma0, get_ofFn _ i hi]
      cases h : Nat.beq i 1 <;> simp [evalPoly, evalMonom, sintPos1, SInt.toInt]
  | .mvecVar b => by
      simp [evalSTA16Poly, STA16.map, normSTA, STAExpr.eval, evalPoly_varPoly]
  | .spinVar b => by
      simp [evalSTA16Poly, STA16.map, normSTA, STAExpr.eval, mkSpinor, evalPoly_varPoly, evalPoly]
  | .bivecVar b => by
      simp [evalSTA16Poly, STA16.map, normSTA, STAExpr.eval, mkBivector, evalPoly_varPoly, evalPoly]
  | .vecVar b => by
      simp [evalSTA16Poly, STA16.map, normSTA, STAExpr.eval, mkVector, evalPoly_varPoly, evalPoly]
  | .paraVar b => by
      simp [evalSTA16Poly, STA16.map, normSTA, STAExpr.eval, mkParavector, evalPoly_varPoly, evalPoly_negVarPoly, evalPoly]
  | .neg a => by
      have ih := evalSTA16Poly_normSTA env a
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, get_map _ _ i hi, evalPoly_negPoly,
          STAExpr.eval, staNeg, get_map _ _ i hi, ← ih, evalSTA16Poly, get_map _ _ i hi]
  | .rev a => by
      have ih := evalSTA16Poly_normSTA env a
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, get_ofFn _ i hi, evalPoly_scalePoly,
          STAExpr.eval, staRev, get_ofFn _ i hi, ← ih, evalSTA16Poly, get_map _ _ i hi]
  | .invol a => by
      have ih := evalSTA16Poly_normSTA env a
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, get_ofFn _ i hi, evalPoly_scalePoly,
          STAExpr.eval, staInvol, get_ofFn _ i hi, ← ih, evalSTA16Poly, get_map _ _ i hi]
  | .conj a => by
      have ih := evalSTA16Poly_normSTA env a
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, get_ofFn _ i hi, evalPoly_scalePoly,
          STAExpr.eval, staConj, get_ofFn _ i hi, ← ih, evalSTA16Poly, get_map _ _ i hi]
  | .dual a => by
      dsimp [normSTA, STAExpr.eval, staDual]
      rw [evalSTA16Poly_poly16Mul, evalSTA16Poly_normSTA env a, evalSTA16Poly_iPoly16]
  | .grade k a => by
      have ih := evalSTA16Poly_normSTA env a
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, get_ofFn _ i hi,
          STAExpr.eval, staGrade, get_ofFn _ i hi, ← ih, evalSTA16Poly]
      cases h : Nat.beq (bladePopcount4 i) k
      · rfl
      · dsimp; rw [get_map _ _ i hi]
  | .smul c a => by
      have ih := evalSTA16Poly_normSTA env a
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, get_map _ _ i hi, evalPoly_scalePoly,
          STAExpr.eval, staSmul, get_map _ _ i hi, ← ih, evalSTA16Poly, get_map _ _ i hi]
  | .add a b => by
      dsimp [normSTA, STAExpr.eval]
      rw [evalSTA16Poly_poly16Add, evalSTA16Poly_normSTA env a, evalSTA16Poly_normSTA env b]
  | .sub a b => by
      dsimp [normSTA, STAExpr.eval]
      rw [evalSTA16Poly_poly16Sub, evalSTA16Poly_normSTA env a, evalSTA16Poly_normSTA env b]
  | .mul a b => by
      dsimp [normSTA, STAExpr.eval]
      rw [evalSTA16Poly_poly16Mul, evalSTA16Poly_normSTA env a, evalSTA16Poly_normSTA env b]
  | .wedge a b => by
      have iha := evalSTA16Poly_normSTA env a
      have ihb := evalSTA16Poly_normSTA env b
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, get_ofFn _ i hi, evalPoly_sum16Poly,
          STAExpr.eval, staWedge, get_ofFn _ i hi]
      apply sum16Int_congr
      intro k hk
      have hxi := xor_lt_16 k i hk hi
      cases h : Nat.beq (k &&& (k ^^^ i)) 0
      · rfl
      · dsimp
        rw [evalPoly_scalePoly, evalPoly_mulPoly, ← iha, ← ihb,
            evalSTA16Poly, evalSTA16Poly, get_map _ _ k hk, get_map _ _ (k ^^^ i) hxi]
  | .lcontr a b => by
      have iha := evalSTA16Poly_normSTA env a
      have ihb := evalSTA16Poly_normSTA env b
      apply sta16_ext; intro i hi
      rw [evalSTA16Poly, get_map _ _ i hi, normSTA, get_ofFn _ i hi, evalPoly_sum16Poly,
          STAExpr.eval, staLContr, get_ofFn _ i hi]
      apply sum16Int_congr
      intro k hk
      have hxi := xor_lt_16 k i hk hi
      cases h : (Nat.beq (k &&& (k ^^^ i)) k && Nat.beq (bladePopcount4 i + bladePopcount4 k) (bladePopcount4 (k ^^^ i)))
      · rfl
      · dsimp
        rw [evalPoly_scalePoly, evalPoly_mulPoly, ← iha, ← ihb,
            evalSTA16Poly, evalSTA16Poly, get_map _ _ k hk, get_map _ _ (k ^^^ i) hxi]
  | .comm a b => by
      dsimp [normSTA, STAExpr.eval, staComm]
      rw [evalSTA16Poly_poly16Sub, evalSTA16Poly_poly16Mul, evalSTA16Poly_poly16Mul,
          evalSTA16Poly_normSTA env a, evalSTA16Poly_normSTA env b]
  | .anti a b => by
      dsimp [normSTA, STAExpr.eval, staAnti]
      rw [evalSTA16Poly_poly16Add, evalSTA16Poly_poly16Mul, evalSTA16Poly_poly16Mul,
          evalSTA16Poly_normSTA env a, evalSTA16Poly_normSTA env b]

/-- **MASTER KERNEL REFLECTION THEOREM (`sta_eq_of_norm_eq`)**:
    For ANY coordinate environment `env : Nat → Int` and ANY two `STAExpr` expressions `L` and `R`,
    if their sparse canonical polynomial normal forms coincide (`normSTA L = normSTA R`),
    then `L.eval env = R.eval env` holds unconditionally in `STA16 Int`! -/
theorem sta_eq_of_norm_eq (env : Nat → Int) (L R : STAExpr)
    (h : normSTA L = normSTA R) : L.eval env = R.eval env := by
  rw [← evalSTA16Poly_normSTA env L, h, evalSTA16Poly_normSTA env R]

#print axioms sta_eq_of_norm_eq

end VistaMountainPass
