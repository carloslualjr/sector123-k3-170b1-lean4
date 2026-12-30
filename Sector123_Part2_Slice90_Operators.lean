/-
  Sector123_Part2_Slice90_Operators.lean
  Pure Lean 4 (zero external imports, zero sorry, zero native_decide).
  Uses only kernel-native `#check` and `#print axioms` for blind verification.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace Sector123Part2

/-! ## Section 1: Pure Structural Verified Polynomial Rings Z[x] (`Poly1`) and Z[x, eps] (`Poly2`) -/

def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

theorem eq_zero_of_isZeroInt {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

abbrev Poly1 := List Int

def p1Eval : Poly1 → Int → Int
  | [], _ => 0
  | a :: rest, x => a + x * p1Eval rest x

def p1Trim : Poly1 → Poly1
  | [] => []
  | a :: rest =>
    match p1Trim rest with
    | [] => match isZeroInt a with | true => [] | false => [a]
    | r => a :: r

theorem p1Eval_trim : ∀ (p : Poly1) (x : Int), p1Eval (p1Trim p) x = p1Eval p x
  | [], _ => rfl
  | a :: rest, x => by
    have ih := p1Eval_trim rest x
    simp only [p1Trim]
    cases hr : p1Trim rest with
    | nil =>
      rw [hr] at ih
      cases hz : isZeroInt a with
      | true =>
        have ha : a = 0 := eq_zero_of_isZeroInt hz
        simp only [p1Eval] at ih ⊢
        rw [ha, ← ih, Int.mul_zero, Int.add_zero]
      | false =>
        simp only [p1Eval] at ih ⊢
        rw [← ih]
    | cons b rb =>
      rw [hr] at ih
      simp only [p1Eval] at ih ⊢
      rw [ih]

def p1AddRaw : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: ta, b :: tb => (a + b) :: p1AddRaw ta tb

theorem p1Eval_addRaw : ∀ (p q : Poly1) (x : Int),
    p1Eval (p1AddRaw p q) x = p1Eval p x + p1Eval q x
  | [], q, x => by simp [p1AddRaw, p1Eval]
  | a :: ta, [], x => by simp [p1AddRaw, p1Eval]
  | a :: ta, b :: tb, x => by
    simp only [p1AddRaw, p1Eval]
    rw [p1Eval_addRaw ta tb x, Int.mul_add]
    omega

def p1Add (p q : Poly1) : Poly1 := p1Trim (p1AddRaw p q)

theorem p1Eval_add (p q : Poly1) (x : Int) :
    p1Eval (p1Add p q) x = p1Eval p x + p1Eval q x := by
  unfold p1Add
  rw [p1Eval_trim, p1Eval_addRaw]

def p1NegRaw : Poly1 → Poly1
  | [] => []
  | a :: ta => (-a) :: p1NegRaw ta

theorem p1Eval_negRaw : ∀ (p : Poly1) (x : Int), p1Eval (p1NegRaw p) x = -(p1Eval p x)
  | [], _ => rfl
  | a :: ta, x => by
    simp only [p1NegRaw, p1Eval]
    rw [p1Eval_negRaw ta x, Int.mul_neg]
    omega

def p1Neg (p : Poly1) : Poly1 := p1Trim (p1NegRaw p)

theorem p1Eval_neg (p : Poly1) (x : Int) : p1Eval (p1Neg p) x = -(p1Eval p x) := by
  unfold p1Neg
  rw [p1Eval_trim, p1Eval_negRaw]

def p1Sub (p q : Poly1) : Poly1 := p1Add p (p1Neg q)

theorem p1Eval_sub (p q : Poly1) (x : Int) :
    p1Eval (p1Sub p q) x = p1Eval p x - p1Eval q x := by
  unfold p1Sub
  rw [p1Eval_add, p1Eval_neg]
  omega

def p1ScaleRaw (c : Int) : Poly1 → Poly1
  | [] => []
  | a :: ta => (c * a) :: p1ScaleRaw c ta

theorem p1Eval_scaleRaw (c : Int) : ∀ (p : Poly1) (x : Int),
    p1Eval (p1ScaleRaw c p) x = c * p1Eval p x
  | [], _ => by simp [p1ScaleRaw, p1Eval]
  | a :: ta, x => by
    simp only [p1ScaleRaw, p1Eval]
    rw [p1Eval_scaleRaw c ta x, Int.mul_add]
    have h : x * (c * p1Eval ta x) = c * (x * p1Eval ta x) := by
      rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]
    rw [h]

def p1Scale (c : Int) (p : Poly1) : Poly1 := p1Trim (p1ScaleRaw c p)

theorem p1Eval_scale (c : Int) (p : Poly1) (x : Int) :
    p1Eval (p1Scale c p) x = c * p1Eval p x := by
  unfold p1Scale
  rw [p1Eval_trim, p1Eval_scaleRaw]

def p1MulRaw : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: ta, q => p1AddRaw (p1ScaleRaw a q) (0 :: p1MulRaw ta q)

theorem p1Eval_mulRaw : ∀ (p q : Poly1) (x : Int),
    p1Eval (p1MulRaw p q) x = p1Eval p x * p1Eval q x
  | [], _, _ => by simp [p1MulRaw, p1Eval]
  | a :: ta, q, x => by
    simp only [p1MulRaw]
    rw [p1Eval_addRaw, p1Eval_scaleRaw]
    simp only [p1Eval]
    rw [p1Eval_mulRaw ta q x, Int.zero_add, Int.add_mul, Int.mul_assoc]

def p1Mul (p q : Poly1) : Poly1 := p1Trim (p1MulRaw p q)

theorem p1Eval_mul (p q : Poly1) (x : Int) :
    p1Eval (p1Mul p q) x = p1Eval p x * p1Eval q x := by
  unfold p1Mul
  rw [p1Eval_trim, p1Eval_mulRaw]

def p1Pow (p : Poly1) : Nat → Poly1
  | 0 => [1]
  | n + 1 => p1Mul p (p1Pow p n)

def p1DiffAux (k : Nat) : Poly1 → Poly1
  | [] => []
  | a :: ta => (Int.ofNat k * a) :: p1DiffAux (k + 1) ta

def p1Diff : Poly1 → Poly1
  | [] => []
  | _ :: ta => p1Trim (p1DiffAux 1 ta)

theorem p1Eval_eq_of_sub_nil {p q : Poly1} (h : p1Sub p q = []) (x : Int) :
    p1Eval p x = p1Eval q x := by
  have he : p1Eval (p1Sub p q) x = 0 := by rw [h]; rfl
  rw [p1Eval_sub] at he
  omega

/-! ### Bivariate Polynomials `Poly2 = Z[x][eps]` (Dense in `eps`, Dense `Poly1` in `x`) -/

abbrev Poly2 := List Poly1

def p2Eval : Poly2 → Int → Int → Int
  | [], _, _ => 0
  | r :: rest, x, e => p1Eval r x + e * p2Eval rest x e

def p2Trim : Poly2 → Poly2
  | [] => []
  | r :: rest =>
    let h := p1Trim r
    match p2Trim rest with
    | [] => match h with | [] => [] | _ => [h]
    | tr => h :: tr

theorem p2Eval_trim : ∀ (A : Poly2) (x e : Int), p2Eval (p2Trim A) x e = p2Eval A x e
  | [], _, _ => rfl
  | r :: rest, x, e => by
    have ih := p2Eval_trim rest x e
    have h1 := p1Eval_trim r x
    simp only [p2Trim]
    cases hr : p2Trim rest with
    | nil =>
      rw [hr] at ih
      cases hh : p1Trim r with
      | nil =>
        rw [hh] at h1
        simp only [p2Eval] at ih ⊢
        simp only [p1Eval] at h1
        rw [← ih, ← h1, Int.mul_zero, Int.add_zero]
      | cons a ta =>
        rw [hh] at h1
        simp only [p2Eval] at ih ⊢
        rw [h1, ← ih]
    | cons b tb =>
      rw [hr] at ih
      simp only [p2Eval] at ih ⊢
      rw [h1, ih]

def p2AddRaw : Poly2 → Poly2 → Poly2
  | [], B => B
  | A, [] => A
  | r :: tr, s :: ts => p1Add r s :: p2AddRaw tr ts

theorem p2Eval_addRaw : ∀ (A B : Poly2) (x e : Int),
    p2Eval (p2AddRaw A B) x e = p2Eval A x e + p2Eval B x e
  | [], B, x, e => by simp [p2AddRaw, p2Eval]
  | r :: tr, [], x, e => by simp [p2AddRaw, p2Eval]
  | r :: tr, s :: ts, x, e => by
    simp only [p2AddRaw, p2Eval]
    rw [p1Eval_add, p2Eval_addRaw tr ts x e, Int.mul_add]
    omega

def p2Add (A B : Poly2) : Poly2 := p2Trim (p2AddRaw A B)

theorem p2Eval_add (A B : Poly2) (x e : Int) :
    p2Eval (p2Add A B) x e = p2Eval A x e + p2Eval B x e := by
  unfold p2Add
  rw [p2Eval_trim, p2Eval_addRaw]

def p2NegRaw : Poly2 → Poly2
  | [] => []
  | r :: tr => p1Neg r :: p2NegRaw tr

theorem p2Eval_negRaw : ∀ (A : Poly2) (x e : Int), p2Eval (p2NegRaw A) x e = -(p2Eval A x e)
  | [], _, _ => rfl
  | r :: tr, x, e => by
    simp only [p2NegRaw, p2Eval]
    rw [p1Eval_neg, p2Eval_negRaw tr x e, Int.mul_neg]
    omega

def p2Neg (A : Poly2) : Poly2 := p2Trim (p2NegRaw A)

theorem p2Eval_neg (A : Poly2) (x e : Int) : p2Eval (p2Neg A) x e = -(p2Eval A x e) := by
  unfold p2Neg
  rw [p2Eval_trim, p2Eval_negRaw]

def p2Sub (A B : Poly2) : Poly2 := p2Add A (p2Neg B)

theorem p2Eval_sub (A B : Poly2) (x e : Int) :
    p2Eval (p2Sub A B) x e = p2Eval A x e - p2Eval B x e := by
  unfold p2Sub
  rw [p2Eval_add, p2Eval_neg]
  omega

def p2Scale1Raw (p : Poly1) : Poly2 → Poly2
  | [] => []
  | r :: tr => p1Mul p r :: p2Scale1Raw p tr

theorem p2Eval_scale1Raw (p : Poly1) : ∀ (A : Poly2) (x e : Int),
    p2Eval (p2Scale1Raw p A) x e = p1Eval p x * p2Eval A x e
  | [], _, _ => by simp [p2Scale1Raw, p2Eval]
  | r :: tr, x, e => by
    simp only [p2Scale1Raw, p2Eval]
    rw [p1Eval_mul, p2Eval_scale1Raw p tr x e, Int.mul_add]
    have h : e * (p1Eval p x * p2Eval tr x e) = p1Eval p x * (e * p2Eval tr x e) := by
      rw [← Int.mul_assoc, Int.mul_comm e (p1Eval p x), Int.mul_assoc]
    rw [h]

def p2MulRaw : Poly2 → Poly2 → Poly2
  | [], _ => []
  | r :: tr, B => p2AddRaw (p2Scale1Raw r B) ([] :: p2MulRaw tr B)

theorem p2Eval_mulRaw : ∀ (A B : Poly2) (x e : Int),
    p2Eval (p2MulRaw A B) x e = p2Eval A x e * p2Eval B x e
  | [], _, _, _ => by simp [p2MulRaw, p2Eval]
  | r :: tr, B, x, e => by
    simp only [p2MulRaw]
    rw [p2Eval_addRaw, p2Eval_scale1Raw]
    simp only [p2Eval, p1Eval]
    rw [p2Eval_mulRaw tr B x e, Int.zero_add, Int.add_mul, Int.mul_assoc]

def p2Mul (A B : Poly2) : Poly2 := p2Trim (p2MulRaw A B)

theorem p2Eval_mul (A B : Poly2) (x e : Int) :
    p2Eval (p2Mul A B) x e = p2Eval A x e * p2Eval B x e := by
  unfold p2Mul
  rw [p2Eval_trim, p2Eval_mulRaw]

def p2Pow (A : Poly2) : Nat → Poly2
  | 0 => [[1]]
  | n + 1 => p2Mul A (p2Pow A n)

def p2DiffXRaw : Poly2 → Poly2
  | [] => []
  | r :: tr => p1Diff r :: p2DiffXRaw tr

def p2DiffX (A : Poly2) : Poly2 := p2Trim (p2DiffXRaw A)

def p2EvalEps0 : Poly2 → Poly1
  | [] => []
  | r :: _ => p1Trim r

theorem p2Eval_eps0 : ∀ (A : Poly2) (x : Int), p1Eval (p2EvalEps0 A) x = p2Eval A x 0
  | [], _ => rfl
  | r :: _, x => by
    simp only [p2EvalEps0, p2Eval]
    rw [p1Eval_trim, Int.zero_mul, Int.add_zero]

theorem p2Eval_eq_of_sub_nil {A B : Poly2} (h : p2Sub A B = []) (x e : Int) :
    p2Eval A x e = p2Eval B x e := by
  have he : p2Eval (p2Sub A B) x e = 0 := by rw [h]; rfl
  rw [p2Eval_sub] at he
  omega

/-! ## Section 2: 90-Degree Symmetric Slice (`s = 2x, t = u = -x, m^2 = 1`): Landau Locus & Z_2 Parity -/

/-- The Landau quintic `L_5(2x, -x, 1)` on the 90-degree slice. -/
def Landau_90 : Poly1 := [0, 0, 0, 0, 0, -50, 776, -2824, -1408, -512]

/-- Theorem 2.1: Exact factorization `L_5(2x, -x, 1) = -2 * x^5 * (8x - 1)^2 * (4x^2 + 12x + 25)`. -/
theorem landau_slice90_factorization :
    p1Sub Landau_90
      (p1Mul (p1Mul [-2] (p1Pow [0, 1] 5)) (p1Mul (p1Pow [-1, 8] 2) [25, 12, 4])) = [] := by rfl

/-- Exact Z_2-adapted reduced Baikov polynomial `P_tilde(x, a, b, c) = 4*P_full(2x,-x,1)/x`. -/
def evalPtilde (x a b c : Int) : Int :=
  b * b * b * c + b * b * c * c + b * b * (a - 2 * x + 3) +
  b * c * (-a * a - 4 * a + 8 * x + 8) + c * c * (-a * a + 8 * x) -
  (a - 2 * x - 1) * (a * a + 8 * a - 8 * x + 16)

theorem neg_mul_neg_int (u v : Int) : (-u) * (-v) = u * v := by
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem mul_neg_mul_neg (u v w : Int) : u * (-v) * (-w) = u * v * w := by
  rw [Int.mul_neg (u * (-v)) w, Int.mul_neg u v, Int.neg_mul (u * v) w, Int.neg_neg]

/-- Theorem 2.2a: `P_tilde(x, a, b, c)` is strictly Z_2-even under `(b, c) -> (-b, -c)`. -/
theorem evalPtilde_z2_even (x a b c : Int) :
    evalPtilde x a (-b) (-c) = evalPtilde x a b c := by
  simp only [evalPtilde, neg_mul_neg_int, mul_neg_mul_neg]

/-- Theorem 2.2b: On `s = 2x, t = -x, m^2 = 1` with `2*u1 = a+b, 2*u2 = a-b, 2*y3 = c-2x+1`,
    the linear 1D numerator collapses to `2*N_1D = -2*x*(b - 2*c)`. -/
theorem N_1D_slice90_exact (x a b c : Int) :
    4 * x * (c - 2 * x + 1) + (-x) * (a + b) + x * (a - b) + 4 * x * (2 * x - 1) =
    -2 * x * (b - 2 * c) := by
  have h1 : 4 * x * (c - 2 * x + 1) + 4 * x * (2 * x - 1) = 4 * x * c := by
    rw [← Int.mul_add]
    have h1a : c - 2 * x + 1 + (2 * x - 1) = c := by omega
    rw [h1a]
  have h2 : (-x) * (a + b) + x * (a - b) = -(2 * (x * b)) := by
    rw [Int.neg_mul, Int.mul_add, Int.mul_sub]
    omega
  have h3 : -2 * x * (b - 2 * c) = -(2 * (x * b)) + 4 * x * c := by
    have ha : (-2 : Int) * x = -(2 * x) := Int.neg_mul 2 x
    rw [ha, Int.neg_mul, Int.mul_sub]
    have h3a : 2 * x * b = 2 * (x * b) := Int.mul_assoc 2 x b
    have h3b : 2 * x * (2 * c) = 4 * x * c := by
      rw [← Int.mul_assoc, Int.mul_assoc 2 x 2, Int.mul_comm x 2, ← Int.mul_assoc]
      have h22 : (2 : Int) * 2 = 4 := rfl
      rw [h22]
    rw [h3a, h3b]
    omega
  omega

/-! ## Section 3: Exact Odd Sector `3_- = 1_- (+) 2_-` and Gauss Hypergeometric `2F1` Proof -/

/-- Common denominator `d_odd = 4*x*(8x - 1)` for `A_x^{odd}(x; eps)`. -/
def d_odd : Poly2 := [[0, -4, 32]]
def dd_odd : Poly2 := p2DiffX d_odd

/-- Cleared 2x2 quotient block `M_B = 4*x*(8x - 1) * A_odd[1..2, 1..2]` on `{c, a*c} mod (b - 2c)`. -/
def MB_00 : Poly2 := [[2], [-2, -48]]
def MB_01 : Poly2 := [[1], [-3]]
def MB_10 : Poly2 := [[-4, 32], [4, -32]]
def MB_11 : Poly2 := [[-2, 16], [6, -48]]

/-- Exact 2nd-order operator `L_{2-}(x; eps) = x*(8x-1) D_x^2 + ((24*eps+12)x - (eps+1)) D_x + 6*eps*(3*eps+1)`. -/
def L2m_2 : Poly2 := [[0, -1, 8]]
def L2m_1 : Poly2 := [[-1, 12], [-1, 24]]
def L2m_0 : Poly2 := [[], [6], [18]]

def V2m_0_0 : Poly2 := [[1]]
def V2m_0_1 : Poly2 := []
def V2m_1_0 : Poly2 := MB_00
def V2m_1_1 : Poly2 := MB_01
def V2m_2_0 : Poly2 :=
  p2Add (p2Sub (p2Mul d_odd (p2DiffX V2m_1_0)) (p2Mul dd_odd V2m_1_0))
        (p2Add (p2Mul V2m_1_0 MB_00) (p2Mul V2m_1_1 MB_10))
def V2m_2_1 : Poly2 :=
  p2Add (p2Sub (p2Mul d_odd (p2DiffX V2m_1_1)) (p2Mul dd_odd V2m_1_1))
        (p2Add (p2Mul V2m_1_0 MB_01) (p2Mul V2m_1_1 MB_11))

/-- Theorem 2.3a: Exact cyclic elimination `L_{2-}(M_1 mod M_0) = 0` for all `(x, eps)` (component 0). -/
theorem L2_odd_cyclic_col0 :
    p2Add (p2Add (p2Mul L2m_2 V2m_2_0) (p2Mul L2m_1 (p2Mul d_odd V2m_1_0)))
          (p2Mul L2m_0 (p2Mul d_odd (p2Mul d_odd V2m_0_0))) = [] := by rfl

/-- Theorem 2.3b: Exact cyclic elimination `L_{2-}(M_1 mod M_0) = 0` for all `(x, eps)` (component 1). -/
theorem L2_odd_cyclic_col1 :
    p2Add (p2Add (p2Mul L2m_2 V2m_2_1) (p2Mul L2m_1 (p2Mul d_odd V2m_1_1)))
          (p2Mul L2m_0 (p2Mul d_odd (p2Mul d_odd V2m_0_1))) = [] := by rfl

/-- Theorem 2.3c: Exact Gauss hypergeometric `2F1(3*eps/2, (3*eps+1)/2; 1+eps; 8x)` reduction
    under `z = 8x`, `D_x = 8 D_z`:
    `L_{2-}(x; eps) = -2 * [ 4*z*(1-z) D_z^2 + (4*(1+eps) - (12*eps+6)*z) D_z - 3*eps*(3*eps+1) ]`. -/
theorem L2_odd_is_gauss_2F1 (z e : Int) :
    (8 * z * (z - 1) = -2 * (4 * z * (1 - z))) ∧
    (((24 * e + 12) * z - 8 * (e + 1)) = -2 * (4 * (1 + e) - (12 * e + 6) * z)) ∧
    (6 * e * (3 * e + 1) = -2 * (-(3 * e * (3 * e + 1)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 2 * (4 * z * z) = 8 * z * z := by
      rw [← Int.mul_assoc 2 (4 * z) z, ← Int.mul_assoc 2 4 z]; rfl
    have h2 : 2 * (4 * z) = 8 * z := by
      rw [← Int.mul_assoc 2 4 z]; rfl
    have hlhs : 8 * z * (z - 1) = 8 * z * z - 8 * z := by
      rw [Int.mul_sub, Int.mul_one]
    have hrhs : -2 * (4 * z * (1 - z)) = -(8 * z - 8 * z * z) := by
      rw [Int.neg_mul, Int.mul_sub (4 * z) 1 z, Int.mul_one, Int.mul_sub 2 (4 * z) (4 * z * z), h1, h2]
    rw [hlhs, hrhs]
    omega
  · have h1 : 2 * (12 * e * z) = 24 * e * z := by
      rw [← Int.mul_assoc 2 (12 * e) z, ← Int.mul_assoc 2 12 e]; rfl
    have h2 : 2 * (6 * z) = 12 * z := by
      rw [← Int.mul_assoc 2 6 z]; rfl
    have h3 : 2 * (4 * e) = 8 * e := by
      rw [← Int.mul_assoc 2 4 e]; rfl
    have h4 : (2 : Int) * 4 = 8 := rfl
    have hlhs : (24 * e + 12) * z - 8 * (e + 1) = 24 * e * z + 12 * z - (8 * e + 8) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_one]
    have hrhs : -2 * (4 * (1 + e) - (12 * e + 6) * z) = -(8 + 8 * e - (24 * e * z + 12 * z)) := by
      rw [Int.neg_mul, Int.mul_sub 2 (4 * (1 + e)) ((12 * e + 6) * z),
          Int.mul_add 4 1 e, Int.mul_one, Int.mul_add 2 4 (4 * e),
          Int.add_mul (12 * e) 6 z, Int.mul_add 2 (12 * e * z) (6 * z),
          h1, h2, h3, h4]
    rw [hlhs, hrhs]
    omega
  · rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.mul_assoc, ← Int.mul_assoc]
    have h23 : (2 : Int) * 3 = 6 := rfl
    rw [h23]

/-- Theorem 2.3d: At `eps = 0`, `L_{2-}(x; 0)` has zero constant term (`L_{2-}(x; 0) = (x(8x-1) D_x + 12x - 1) o D_x`),
    refuting any elliptic-curve structure for the `2_-` block. -/
theorem L2_odd_eps0_elementary :
    p2EvalEps0 L2m_0 = [] ∧ p2EvalEps0 L2m_1 = [-1, 12] ∧ p2EvalEps0 L2m_2 = [0, -1, 8] := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## Section 4: Exact 5x5 Even Sector `5_+` in `D = 4 - 2*eps` and Constant-Gauge Split `5_+ -> 4_+ + 1_+` -/

/-- Cleared denominator `d4 = 8 * x * (8x - 1) * (4x^2 + 12x + 25)` of `A_x^{even}(x; eps)`. -/
def d4_p1 : Poly1 := [0, -200, 1504, 736, 256]
def dd4_p1 : Poly1 := p1Diff d4_p1
def d4_p2 : Poly2 := [d4_p1]
def dd4_p2 : Poly2 := [dd4_p1]

/-- Exact 5x5 cleared matrix `M_ev = d4 * A_x^{even}(x; eps)` in basis `{1, a, a^2, b^2, b*c}`. -/
def M_ev : List (List Poly2) :=
  [ [ [[120, -1312, -576, -64], [-160, 520, -656, -512]],
      [[90, 132, -16], [-270, -136, 8]],
      [[15, 50], [-45, -150]],
      [[-15, -134, -8], [45, 234, 8]],
      [[30, -236, -32], [-90, 540, 80]] ],
    [ [[-80, 832, -1472, -512], [240, -2608, 5408, 768]],
      [[-60, 440, 320], [380, -2864, -1360, -384]],
      [[-10, 68, 96], [30, -204, -288]],
      [[10, -52, -224], [-30, 188, 416]],
      [[-20, 200, -320], [60, -568, 704]] ],
    [ [[320, -2336, -1280, -3968, -1024], [-160, 2080, -7360, 7680]],
      [[-160, 1072, 1568, 768], [-120, 1056, -736, -256]],
      [[-60, 424, 416, 256], [180, -1272, -1248, -768]],
      [[60, -408, -512, -512], [20, -248, 608, 768]],
      [[80, -592, -288, -768], [-40, 304, -64, 1536]] ],
    [ [[0, 2400, -2048, -1152, -512], [800, -2016, -1024, -384]],
      [[-400, -992, -448, -128], [1400, 272, 32, -64]],
      [[-100, -48, -16], [300, 144, 48]],
      [[100, 448, 208, 64], [-100, -2048, -976, -320]],
      [[], [200, -704, -352, -128]] ],
    [ [[-400, 3808, 3456, 1408, 256], [400, -1008, -512, -192]],
      [[-300, 256, 144, 64], [700, 136, 16, -32]],
      [[-50, -24, -8], [150, 72, 24]],
      [[50, 224, 104, 32], [-150, -272, -120, -32]],
      [[-100, 752, 368, 128], [300, -1856, -912, -320]] ] ]

def P_ch : List (List Poly2) :=
  [ [ [[1]], [],    [],    [],    []     ],
    [ [],    [[1]], [],    [],    [[1]]  ],
    [ [],    [],    [[1]], [],    [[-2]] ],
    [ [],    [],    [],    [[1]], [[2]]  ],
    [ [],    [],    [],    [],    [[1]]  ] ]

def P_ch_inv : List (List Poly2) :=
  [ [ [[1]], [],    [],    [],    []     ],
    [ [],    [[1]], [],    [],    [[-1]] ],
    [ [],    [],    [[1]], [],    [[2]]  ],
    [ [],    [],    [],    [[1]], [[-2]] ],
    [ [],    [],    [],    [],    [[1]]  ] ]

def id5_p2 : List (List Poly2) :=
  [ [ [[1]], [],    [],    [],    []    ],
    [ [],    [[1]], [],    [],    []    ],
    [ [],    [],    [[1]], [],    []    ],
    [ [],    [],    [],    [[1]], []    ],
    [ [],    [],    [],    [],    [[1]] ] ]

def getAt {α : Type} (d : α) : Nat → List α → α
  | _, [] => d
  | 0, x :: _ => x
  | n + 1, _ :: xs => getAt d n xs

def getM2 (M : List (List Poly2)) (i j : Nat) : Poly2 :=
  getAt [] j (getAt [] i M)

def getM1 (M : List (List Poly1)) (i j : Nat) : Poly1 :=
  getAt [] j (getAt [] i M)

def dot5_p2 (A B : List (List Poly2)) (i j : Nat) : Poly2 :=
  p2Add (p2Add (p2Mul (getM2 A i 0) (getM2 B 0 j))
               (p2Mul (getM2 A i 1) (getM2 B 1 j)))
  (p2Add (p2Add (p2Mul (getM2 A i 2) (getM2 B 2 j))
                (p2Mul (getM2 A i 3) (getM2 B 3 j)))
         (p2Mul (getM2 A i 4) (getM2 B 4 j)))

def mat5Mul (A B : List (List Poly2)) : List (List Poly2) :=
  [ [dot5_p2 A B 0 0, dot5_p2 A B 0 1, dot5_p2 A B 0 2, dot5_p2 A B 0 3, dot5_p2 A B 0 4],
    [dot5_p2 A B 1 0, dot5_p2 A B 1 1, dot5_p2 A B 1 2, dot5_p2 A B 1 3, dot5_p2 A B 1 4],
    [dot5_p2 A B 2 0, dot5_p2 A B 2 1, dot5_p2 A B 2 2, dot5_p2 A B 2 3, dot5_p2 A B 2 4],
    [dot5_p2 A B 3 0, dot5_p2 A B 3 1, dot5_p2 A B 3 2, dot5_p2 A B 3 3, dot5_p2 A B 3 4],
    [dot5_p2 A B 4 0, dot5_p2 A B 4 1, dot5_p2 A B 4 2, dot5_p2 A B 4 3, dot5_p2 A B 4 4] ]

def mat5EvalEps0 (M : List (List Poly2)) : List (List Poly1) :=
  M.map (fun row => row.map p2EvalEps0)

/-- Theorem 2.4a: `P_ch` and `P_ch_inv` are exact mutual inverses in `GL_5(Z)`. -/
theorem P_ch_inverse_left : mat5Mul P_ch P_ch_inv = id5_p2 := by rfl
theorem P_ch_inverse_right : mat5Mul P_ch_inv P_ch = id5_p2 := by rfl

/-- Constant-gauge transformed matrix `M_new = P_ch * M_ev * P_ch^{-1}` in basis
    `{1, a + b*c, a^2 - 2*b*c, b^2 + 2*b*c, b*c}`. -/
def M_new : List (List Poly2) := mat5Mul (mat5Mul P_ch M_ev) P_ch_inv

def M_ev0 : List (List Poly1) := mat5EvalEps0 M_ev
def M_new0 : List (List Poly1) := mat5EvalEps0 M_new

def mulRowW1 (row : List Poly1) : Poly1 :=
  p1Add (p1Add (p1Scale (-1) (getAt [] 1 row)) (p1Scale 2 (getAt [] 2 row)))
        (p1Add (p1Scale (-2) (getAt [] 3 row)) (getAt [] 4 row))

/-- Theorem 2.4b: Constant integer annihilator `w_1 = (0, -1, 2, -2, 1)^T` satisfies `A_ev(x; 0) * w_1 = 0`. -/
theorem M_ev_eps0_annihilator_w1 : M_ev0.map mulRowW1 = [[], [], [], [], []] := by rfl

/-- Theorem 2.4c: Entire 5th column of `M_new(x; 0)` vanishes identically, isolating the 4x4 K3 subsystem `4_+`. -/
theorem M_new_eps0_col4_zero :
    [getM1 M_new0 0 4, getM1 M_new0 1 4, getM1 M_new0 2 4, getM1 M_new0 3 4, getM1 M_new0 4 4] =
    [[], [], [], [], []] := by rfl

/-- Extracted 4x4 cleared K3 connection `M4 = d4 * A_4(x)` at `D = 4 (eps = 0)`. -/
def M4 : List (List Poly1) :=
  [ [getM1 M_new0 0 0, getM1 M_new0 0 1, getM1 M_new0 0 2, getM1 M_new0 0 3],
    [getM1 M_new0 1 0, getM1 M_new0 1 1, getM1 M_new0 1 2, getM1 M_new0 1 3],
    [getM1 M_new0 2 0, getM1 M_new0 2 1, getM1 M_new0 2 2, getM1 M_new0 2 3],
    [getM1 M_new0 3 0, getM1 M_new0 3 1, getM1 M_new0 3 2, getM1 M_new0 3 3] ]

/-- Discriminant cubic `P_disc(x) = -(8x - 1)*(4x^2 + 12x + 25)` of `E_disc = LMFDB 170.b1`. -/
def P_disc : Poly1 := [25, -188, -92, -32]

def tr4_M4 : Poly1 :=
  p1Add (p1Add (getM1 M4 0 0) (getM1 M4 1 1)) (p1Add (getM1 M4 2 2) (getM1 M4 3 3))

/-- Theorem 2.4d: Exact trace identity `tr(A_4) = (1/2) * P_disc' / P_disc`,
    cleared as `2 * P_disc * tr(M_4) = d4 * P_disc'`. -/
theorem M4_trace_eq_half_dlog_Pdisc :
    p1Sub (p1Mul (p1Scale 2 P_disc) tr4_M4) (p1Mul d4_p1 (p1Diff P_disc)) = [] := by rfl

/-! ## Section 5: Exact 4th-Order Picard-Fuchs Operator `L_4(x)` in `D = 4` (`eps = 0`) -/

def L4_0 : Poly1 := [10920, 32052, 5928, -5120, 64]
def L4_1 : Poly1 := [208320, 539472, 669204, 19208, -167168, 3392]
def L4_2 : Poly1 := [-36750, 1175580, 1482072, 853688, -258768, -333504, 8576]
def L4_3 : Poly1 := [0, -73500, 880320, 879472, 25632, -228928, -141952, 4352]
def L4_4 : Poly1 := [0, 0, -18375, 132230, 124764, -48232, -35008, -14400, 512]

def P_app4 : Poly1 := [735, 238, -496, 16]

/-- Theorem 2.5a: Exact leading coefficient factorization
    `L4_4 = x^2 * (8x - 1) * (4x^2 + 12x + 25) * (16x^3 - 496x^2 + 238x + 735)`. -/
theorem L4_leading_factorization :
    p1Sub L4_4 (p1Mul (p1Mul [0, 0, 1] (p1Mul [-1, 8] [25, 12, 4])) P_app4) = [] := by rfl

def stepW4 (k : Nat) (Wk : List Poly1) : List Poly1 :=
  let entry := fun j =>
    let wj := getAt [] j Wk
    let base := p1Sub (p1Mul d4_p1 (p1Diff wj)) (p1Scale (Int.ofNat k) (p1Mul dd4_p1 wj))
    p1Add base (p1Add (p1Add (p1Mul (getAt [] 0 Wk) (getM1 M4 0 j))
                             (p1Mul (getAt [] 1 Wk) (getM1 M4 1 j)))
                      (p1Add (p1Mul (getAt [] 2 Wk) (getM1 M4 2 j))
                             (p1Mul (getAt [] 3 Wk) (getM1 M4 3 j))))
  [entry 0, entry 1, entry 2, entry 3]

def W4_0 : List Poly1 := [[1], [], [], []]
def W4_1 : List Poly1 := stepW4 0 W4_0
def W4_2 : List Poly1 := stepW4 1 W4_1
def W4_3 : List Poly1 := stepW4 2 W4_2
def W4_4 : List Poly1 := stepW4 3 W4_3

def L4_cyclic_col (j : Nat) : Poly1 :=
  p1Add (p1Add (p1Mul L4_0 (p1Mul (p1Pow d4_p1 4) (getAt [] j W4_0)))
               (p1Mul L4_1 (p1Mul (p1Pow d4_p1 3) (getAt [] j W4_1))))
  (p1Add (p1Add (p1Mul L4_2 (p1Mul (p1Pow d4_p1 2) (getAt [] j W4_2)))
                (p1Mul L4_3 (p1Mul d4_p1 (getAt [] j W4_3))))
         (p1Mul L4_4 (getAt [] j W4_4)))

/-- Theorem 2.5b: Zero-remainder cyclic proof `L_4(I_tilde_0) = 0` directly against `A_4(x)` (all 4 components). -/
theorem L4_cyclic_col0 : L4_cyclic_col 0 = [] := by rfl
theorem L4_cyclic_col1 : L4_cyclic_col 1 = [] := by rfl
theorem L4_cyclic_col2 : L4_cyclic_col 2 = [] := by rfl
theorem L4_cyclic_col3 : L4_cyclic_col 3 = [] := by rfl

/-- Physical scalar integral operator `L_4^{phys}(x)` for `I_0 = I_tilde_0 / x`. -/
def L4_phys_0 : Poly1 := [208320, 550392, 701256, 25136, -172288, 3456]
def L4_phys_1 : Poly1 := [-73500, 2559480, 3503616, 2376580, -498328, -834176, 20544]
def L4_phys_2 : Poly1 := [0, -257250, 3816540, 4120488, 930584, -945552, -759360, 21632]
def L4_phys_3 : Poly1 := [0, 0, -147000, 1409240, 1378528, -167296, -368960, -199552, 6400]
def L4_phys_4 : Poly1 := [0, 0, 0, -18375, 132230, 124764, -48232, -35008, -14400, 512]

/-- Theorem 2.5c: Exact conjugation `L_4(x * f) = L_4^{phys}(f)` (all 5 operator coefficients). -/
theorem L4_phys_conjugation :
    [ p1Sub L4_phys_0 (p1Add (p1Mul [0, 1] L4_0) L4_1),
      p1Sub L4_phys_1 (p1Add (p1Mul [0, 1] L4_1) (p1Scale 2 L4_2)),
      p1Sub L4_phys_2 (p1Add (p1Mul [0, 1] L4_2) (p1Scale 3 L4_3)),
      p1Sub L4_phys_3 (p1Add (p1Mul [0, 1] L4_3) (p1Scale 4 L4_4)),
      p1Sub L4_phys_4 (p1Mul [0, 1] L4_4) ] = [[], [], [], [], []] := by rfl

/-! ## Section 6: Exact 5th-Order Operator `L_5(x; eps)` in `D = 4 - 2*eps` & Factorization `L_5(x; 0) = Q_1 o L_4` -/

def L5_0 : Poly2 :=
  [ [0, -590100, 73560, -25536, -192],
    [-175240, -7096398, 1180164, -334880, -3360],
    [-1994040, -33522624, 7650048, -1754640, -23904],
    [-8732830, -80591796, 25844304, -4812536, -87696],
    [-18977790, -107229540, 49132272, -7810032, -170592],
    [-22168210, -80282046, 53131620, -8289800, -148848],
    [-13980210, -32843592, 31458528, -5916000, 8352],
    [-4461120, -6706368, 9210240, -2421504, 96768],
    [-574560, -539136, 1016064, -387072, 41472] ]

def L5_1 : Poly2 :=
  [ [0, -10277400, -17201292, 4279752, -1686720, -20544],
    [-3343040, -66002288, -101760174, 35533700, -10036192, -188448],
    [-18725900, -173186166, -241779390, 118630028, -25811664, -624384],
    [-42046790, -239178002, -294247698, 205587044, -38537656, -932400],
    [-48183290, -186427110, -194148246, 198072404, -37338120, -501744],
    [-29574290, -81479222, -68134800, 104814800, -23430688, 250656],
    [-9220010, -18543204, -11832240, 27829664, -8316576, 409536],
    [-1165080, -1763568, -866880, 2840448, -1183104, 131328] ]

def L5_2 : Poly2 :=
  [ [0, -21953400, -47915856, -33901404, 10249896, -5973120, -87360],
    [589750, -105154720, -199331648, -123495736, 72560800, -23030176, -598272],
    [2106125, -205177150, -318588612, -165327740, 173583448, -40436592, -1193184],
    [2828875, -208016590, -249730472, -98397760, 193727056, -42736288, -747648],
    [1796375, -115231570, -99744156, -24176432, 108750736, -27930912, 295872],
    [550375, -33091810, -18856304, -1649008, 29228080, -9946144, 523392],
    [66500, -3901000, -1346880, -58304, 2953024, -1389696, 161280] ]

def L5_3 : Poly2 :=
  [ [0, 1769250, -47947140, -35266904, -17762648, 4087568, -4779840, -77952],
    [0, 6318375, -162258450, -90991284, -28650168, 35752544, -12847296, -432768],
    [0, 8486625, -209432560, -78846852, -3991408, 63713040, -16933056, -492864],
    [0, 5389125, -130906310, -24713868, 11757152, 44610320, -13108000, 24384],
    [0, 1651125, -40052660, -604588, 5213760, 13301680, -5252544, 265920],
    [0, 199500, -4877440, 544656, 432640, 1402688, -782336, 96000] ]

def L5_4 : Poly2 :=
  [ [0, 0, 1769250, -21703120, -5715416, -4047648, -7424, -1180032, -20736],
    [0, 0, 4549125, -57370630, -2544444, 694280, 5708896, -2245184, -96768],
    [0, 0, 3937500, -51111360, 7044392, 5426304, 6952320, -2348544, -44928],
    [0, 0, 1451625, -19328210, 5545512, 2312272, 2575760, -1215520, 48384],
    [0, 0, 199500, -2712200, 1012320, 158016, 295616, -210048, 27648] ]

def L5_5 : Poly2 :=
  [ [0, 0, 0, 294875, -2344910, -65516, -367448, -71104, -82752, -1536],
    [0, 0, 0, 610750, -5046640, 1236816, 353088, 280544, -109568, -6144],
    [0, 0, 0, 350875, -2982430, 1371032, 240368, 163120, -95712, 768],
    [0, 0, 0, 66500, -570680, 309792, -5184, 21568, -21376, 3072] ]

def P_app5 : Poly2 :=
  [ [-11795, 5098, -2448, -48],
    [-24430, 18152, -2872, -192],
    [-14035, 13754, -3060, 24],
    [-2660, 2824, -944, 96] ]

/-- Theorem 2.6a: Exact leading coefficient factorization of `L_5(x; eps)` in `Z[x, eps]`. -/
theorem L5_leading_factorization :
    p2Sub L5_5 (p2Mul [p1Mul [0, 0, 0, 1] (p1Mul [-1, 8] [25, 12, 4])] P_app5) = [] := by rfl

def stepW5 (k : Nat) (Wk : List Poly2) : List Poly2 :=
  let entry := fun j =>
    let wj := getAt [] j Wk
    let base := p2Sub (p2Mul d4_p2 (p2DiffX wj)) (p2Mul [[Int.ofNat k]] (p2Mul dd4_p2 wj))
    p2Add base (p2Add (p2Add (p2Mul (getAt [] 0 Wk) (getM2 M_ev 0 j))
                             (p2Mul (getAt [] 1 Wk) (getM2 M_ev 1 j)))
                      (p2Add (p2Add (p2Mul (getAt [] 2 Wk) (getM2 M_ev 2 j))
                                    (p2Mul (getAt [] 3 Wk) (getM2 M_ev 3 j)))
                             (p2Mul (getAt [] 4 Wk) (getM2 M_ev 4 j))))
  [entry 0, entry 1, entry 2, entry 3, entry 4]

def W5_0 : List Poly2 := [ [[1]], [], [], [], [] ]
def W5_1 : List Poly2 := stepW5 0 W5_0
def W5_2 : List Poly2 := stepW5 1 W5_1
def W5_3 : List Poly2 := stepW5 2 W5_2
def W5_4 : List Poly2 := stepW5 3 W5_3
def W5_5 : List Poly2 := stepW5 4 W5_4

def L5_cyclic_col (j : Nat) : Poly2 :=
  p2Add (p2Add (p2Mul L5_0 (p2Mul (p2Pow d4_p2 5) (getAt [] j W5_0)))
               (p2Mul L5_1 (p2Mul (p2Pow d4_p2 4) (getAt [] j W5_1))))
  (p2Add (p2Add (p2Mul L5_2 (p2Mul (p2Pow d4_p2 3) (getAt [] j W5_2)))
                (p2Mul L5_3 (p2Mul (p2Pow d4_p2 2) (getAt [] j W5_3))))
         (p2Add (p2Mul L5_4 (p2Mul d4_p2 (getAt [] j W5_4)))
                (p2Mul L5_5 (getAt [] j W5_5))))

/-- Theorem 2.6b: Zero-remainder cyclic proof `L_5(I_tilde_0) = 0` in `Z[x, eps]` (all 5 components). -/
theorem L5_cyclic_col0 : L5_cyclic_col 0 = [] := by rfl
theorem L5_cyclic_col1 : L5_cyclic_col 1 = [] := by rfl
theorem L5_cyclic_col2 : L5_cyclic_col 2 = [] := by rfl
theorem L5_cyclic_col3 : L5_cyclic_col 3 = [] := by rfl
theorem L5_cyclic_col4 : L5_cyclic_col 4 = [] := by rfl

/-- Exact cleared left factor `P_app4 * Q_1 = (-x * P_app5(x;0)) * D_x + (x * P_app5'(x;0))`. -/
def P_app5_0 : Poly1 := [11795, -5098, 2448, 48]
def q1_num : Poly1 := p1Neg (p1Mul [0, 1] P_app5_0)
def q0_num : Poly1 := p1Mul [0, 1] (p1Diff P_app5_0)

/-- Theorem 2.6c: Exact zero-remainder factorization `(P_app4 * Q_1) o L_4 = P_app4 * L_5(x; 0)`
    across all 6 operator coefficients `D_x^0 .. D_x^5`. -/
theorem L5_eps0_factor_D0 :
    p1Sub (p1Add (p1Mul q1_num (p1Diff L4_0)) (p1Mul q0_num L4_0))
          (p1Mul P_app4 (p2EvalEps0 L5_0)) = [] := by rfl

theorem L5_eps0_factor_D1 :
    p1Sub (p1Add (p1Mul q1_num L4_0) (p1Add (p1Mul q1_num (p1Diff L4_1)) (p1Mul q0_num L4_1)))
          (p1Mul P_app4 (p2EvalEps0 L5_1)) = [] := by rfl

theorem L5_eps0_factor_D2 :
    p1Sub (p1Add (p1Mul q1_num L4_1) (p1Add (p1Mul q1_num (p1Diff L4_2)) (p1Mul q0_num L4_2)))
          (p1Mul P_app4 (p2EvalEps0 L5_2)) = [] := by rfl

theorem L5_eps0_factor_D3 :
    p1Sub (p1Add (p1Mul q1_num L4_2) (p1Add (p1Mul q1_num (p1Diff L4_3)) (p1Mul q0_num L4_3)))
          (p1Mul P_app4 (p2EvalEps0 L5_3)) = [] := by rfl

theorem L5_eps0_factor_D4 :
    p1Sub (p1Add (p1Mul q1_num L4_3) (p1Add (p1Mul q1_num (p1Diff L4_4)) (p1Mul q0_num L4_4)))
          (p1Mul P_app4 (p2EvalEps0 L5_4)) = [] := by rfl

theorem L5_eps0_factor_D5 :
    p1Sub (p1Mul q1_num L4_4) (p1Mul P_app4 (p2EvalEps0 L5_5)) = [] := by rfl

/-! ## Section 7: Blind Kernel-Native Audit (`#check` & `#print axioms`) -/

#check p1Eval_eq_of_sub_nil
#check p2Eval_eq_of_sub_nil
#check landau_slice90_factorization
#check evalPtilde_z2_even
#check N_1D_slice90_exact
#check L2_odd_cyclic_col0
#check L2_odd_cyclic_col1
#check L2_odd_is_gauss_2F1
#check L2_odd_eps0_elementary
#check P_ch_inverse_left
#check P_ch_inverse_right
#check M_ev_eps0_annihilator_w1
#check M_new_eps0_col4_zero
#check M4_trace_eq_half_dlog_Pdisc
#check L4_leading_factorization
#check L4_cyclic_col0
#check L4_cyclic_col1
#check L4_cyclic_col2
#check L4_cyclic_col3
#check L4_phys_conjugation
#check L5_leading_factorization
#check L5_cyclic_col0
#check L5_cyclic_col1
#check L5_cyclic_col2
#check L5_cyclic_col3
#check L5_cyclic_col4
#check L5_eps0_factor_D0
#check L5_eps0_factor_D1
#check L5_eps0_factor_D2
#check L5_eps0_factor_D3
#check L5_eps0_factor_D4
#check L5_eps0_factor_D5

#print axioms p1Eval_eq_of_sub_nil
#print axioms p2Eval_eq_of_sub_nil
#print axioms landau_slice90_factorization
#print axioms evalPtilde_z2_even
#print axioms N_1D_slice90_exact
#print axioms L2_odd_cyclic_col0
#print axioms L2_odd_cyclic_col1
#print axioms L2_odd_is_gauss_2F1
#print axioms L2_odd_eps0_elementary
#print axioms P_ch_inverse_left
#print axioms P_ch_inverse_right
#print axioms M_ev_eps0_annihilator_w1
#print axioms M_new_eps0_col4_zero
#print axioms M4_trace_eq_half_dlog_Pdisc
#print axioms L4_leading_factorization
#print axioms L4_cyclic_col0
#print axioms L4_cyclic_col1
#print axioms L4_cyclic_col2
#print axioms L4_cyclic_col3
#print axioms L4_phys_conjugation
#print axioms L5_leading_factorization
#print axioms L5_cyclic_col0
#print axioms L5_cyclic_col1
#print axioms L5_cyclic_col2
#print axioms L5_cyclic_col3
#print axioms L5_cyclic_col4
#print axioms L5_eps0_factor_D0
#print axioms L5_eps0_factor_D1
#print axioms L5_eps0_factor_D2
#print axioms L5_eps0_factor_D3
#print axioms L5_eps0_factor_D4
#print axioms L5_eps0_factor_D5

end Sector123Part2