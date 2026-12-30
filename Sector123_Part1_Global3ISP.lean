/-
  Sector123_Part1_Global3ISP.lean
  Pure Lean 4 (zero external imports, zero sorry, zero native_decide).
  Uses only kernel-native `#check` and `#print axioms` for blind verification.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace Sector123Part1

/-! ## Section 1: Pure Structural Multivariate Polynomial Kernel Z[s, t, m2, u1, u2, y3] -/

def ipow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * ipow a n

theorem ipow_add (a : Int) : ∀ m n : Nat, ipow a (m + n) = ipow a m * ipow a n
  | 0, n => by simp [ipow]
  | m + 1, n => by
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h]
    simp only [ipow]
    rw [ipow_add a m n, Int.mul_assoc]

theorem mul_interchange (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

theorem mul6_interleave (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Int) :
    (a0 * b0) * (a1 * b1) * (a2 * b2) * (a3 * b3) * (a4 * b4) * (a5 * b5) =
    (a0 * a1 * a2 * a3 * a4 * a5) * (b0 * b1 * b2 * b3 * b4 * b5) := by
  rw [mul_interchange a0 b0 a1 b1]
  rw [mul_interchange (a0 * a1) (b0 * b1) a2 b2]
  rw [mul_interchange (a0 * a1 * a2) (b0 * b1 * b2) a3 b3]
  rw [mul_interchange (a0 * a1 * a2 * a3) (b0 * b1 * b2 * b3) a4 b4]
  rw [mul_interchange (a0 * a1 * a2 * a3 * a4) (b0 * b1 * b2 * b3 * b4) a5 b5]

structure Mon6 where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  e5 : Nat
  deriving DecidableEq, Repr

structure Env6 where
  vs : Int
  vt : Int
  vm2 : Int
  vu1 : Int
  vu2 : Int
  vy3 : Int

def cmpNat : Nat → Nat → Ordering
  | 0, 0 => Ordering.eq
  | 0, _ + 1 => Ordering.lt
  | _ + 1, 0 => Ordering.gt
  | a + 1, b + 1 => cmpNat a b

theorem eq_of_cmpNat_eq : ∀ {a b : Nat}, cmpNat a b = Ordering.eq → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    have ih : a = b := eq_of_cmpNat_eq h
    rw [ih]

def ordThen : Ordering → Ordering → Ordering
  | Ordering.eq, o => o
  | o, _ => o

theorem ordThen_eq_iff {o1 o2 : Ordering} (h : ordThen o1 o2 = Ordering.eq) :
    o1 = Ordering.eq ∧ o2 = Ordering.eq := by
  cases o1 <;> cases o2 <;> simp [ordThen] at h ⊢

def cmpMon (a b : Mon6) : Ordering :=
  ordThen (cmpNat a.e0 b.e0) <|
  ordThen (cmpNat a.e1 b.e1) <|
  ordThen (cmpNat a.e2 b.e2) <|
  ordThen (cmpNat a.e3 b.e3) <|
  ordThen (cmpNat a.e4 b.e4) (cmpNat a.e5 b.e5)

theorem eq_of_cmpMon_eq {a b : Mon6} (h : cmpMon a b = Ordering.eq) : a = b := by
  cases a; cases b
  simp only [cmpMon] at h
  have ⟨h0, h⟩ := ordThen_eq_iff h
  have ⟨h1, h⟩ := ordThen_eq_iff h
  have ⟨h2, h⟩ := ordThen_eq_iff h
  have ⟨h3, h⟩ := ordThen_eq_iff h
  have ⟨h4, h5⟩ := ordThen_eq_iff h
  rw [eq_of_cmpNat_eq h0, eq_of_cmpNat_eq h1, eq_of_cmpNat_eq h2,
      eq_of_cmpNat_eq h3, eq_of_cmpNat_eq h4, eq_of_cmpNat_eq h5]

def monAdd (a b : Mon6) : Mon6 :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3, a.e4 + b.e4, a.e5 + b.e5⟩

def evalMon (m : Mon6) (v : Env6) : Int :=
  ipow v.vs m.e0 * ipow v.vt m.e1 * ipow v.vm2 m.e2 *
  ipow v.vu1 m.e3 * ipow v.vu2 m.e4 * ipow v.vy3 m.e5

theorem evalMon_add (a b : Mon6) (v : Env6) :
    evalMon (monAdd a b) v = evalMon a v * evalMon b v := by
  simp only [evalMon, monAdd, ipow_add]
  exact mul6_interleave _ _ _ _ _ _ _ _ _ _ _ _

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

abbrev MPolyRaw := List (Mon6 × Int)

def evalRaw : MPolyRaw → Env6 → Int
  | [], _ => 0
  | (m, c) :: rest, v => c * evalMon m v + evalRaw rest v

theorem evalRaw_append : ∀ (p q : MPolyRaw) (v : Env6),
    evalRaw (p ++ q) v = evalRaw p v + evalRaw q v
  | [], q, v => by simp [evalRaw]
  | (m, c) :: rest, q, v => by
    simp only [List.cons_append, evalRaw]
    rw [evalRaw_append rest q v]
    omega

def addRawFuel : Nat → MPolyRaw → MPolyRaw → MPolyRaw
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (m1, c1) :: t1, (m2, c2) :: t2 =>
    match cmpMon m1 m2 with
    | Ordering.lt => (m1, c1) :: addRawFuel fuel t1 ((m2, c2) :: t2)
    | Ordering.gt => (m2, c2) :: addRawFuel fuel ((m1, c1) :: t1) t2
    | Ordering.eq =>
      match isZeroInt (c1 + c2) with
      | true => addRawFuel fuel t1 t2
      | false => (m1, c1 + c2) :: addRawFuel fuel t1 t2

theorem evalRaw_addFuel : ∀ (fuel : Nat) (p q : MPolyRaw) (v : Env6),
    evalRaw (addRawFuel fuel p q) v = evalRaw p v + evalRaw q v
  | 0, p, q, v => evalRaw_append p q v
  | _ + 1, [], q, v => by simp [addRawFuel, evalRaw]
  | _ + 1, (m1, c1) :: t1, [], v => by simp [addRawFuel, evalRaw]
  | fuel + 1, (m1, c1) :: t1, (m2, c2) :: t2, v => by
    simp only [addRawFuel]
    cases hcmp : cmpMon m1 m2 with
    | lt =>
      simp only [evalRaw]
      rw [evalRaw_addFuel fuel t1 ((m2, c2) :: t2) v]
      simp only [evalRaw]
      omega
    | gt =>
      simp only [evalRaw]
      rw [evalRaw_addFuel fuel ((m1, c1) :: t1) t2 v]
      simp only [evalRaw]
      omega
    | eq =>
      have hm : m1 = m2 := eq_of_cmpMon_eq hcmp
      subst hm
      cases hz : isZeroInt (c1 + c2) with
      | true =>
        rw [evalRaw_addFuel fuel t1 t2 v]
        have hc : c1 + c2 = 0 := eq_zero_of_isZeroInt hz
        simp only [evalRaw]
        have hdist : c1 * evalMon m1 v + c2 * evalMon m1 v = (c1 + c2) * evalMon m1 v :=
          (Int.add_mul c1 c2 (evalMon m1 v)).symm
        rw [hc, Int.zero_mul] at hdist
        omega
      | false =>
        simp only [evalRaw]
        rw [evalRaw_addFuel fuel t1 t2 v]
        have hdist : (c1 + c2) * evalMon m1 v = c1 * evalMon m1 v + c2 * evalMon m1 v :=
          Int.add_mul c1 c2 (evalMon m1 v)
        omega

def addRaw (p q : MPolyRaw) : MPolyRaw :=
  addRawFuel (p.length + q.length + 1) p q

theorem evalRaw_add (p q : MPolyRaw) (v : Env6) :
    evalRaw (addRaw p q) v = evalRaw p v + evalRaw q v :=
  evalRaw_addFuel (p.length + q.length + 1) p q v

def negRaw : MPolyRaw → MPolyRaw
  | [] => []
  | (m, c) :: rest => (m, -c) :: negRaw rest

theorem evalRaw_neg : ∀ (p : MPolyRaw) (v : Env6), evalRaw (negRaw p) v = -(evalRaw p v)
  | [], _ => rfl
  | (m, c) :: rest, v => by
    simp only [negRaw, evalRaw]
    rw [evalRaw_neg rest v, Int.neg_mul]
    omega

def subRaw (p q : MPolyRaw) : MPolyRaw := addRaw p (negRaw q)

theorem evalRaw_sub (p q : MPolyRaw) (v : Env6) :
    evalRaw (subRaw p q) v = evalRaw p v - evalRaw q v := by
  unfold subRaw
  rw [evalRaw_add, evalRaw_neg]
  omega

def mulTermRaw (m1 : Mon6) (c1 : Int) : MPolyRaw → MPolyRaw
  | [] => []
  | (m2, c2) :: rest =>
    match isZeroInt (c1 * c2) with
    | true => mulTermRaw m1 c1 rest
    | false => (monAdd m1 m2, c1 * c2) :: mulTermRaw m1 c1 rest

theorem evalRaw_mulTerm (m1 : Mon6) (c1 : Int) :
    ∀ (q : MPolyRaw) (v : Env6),
      evalRaw (mulTermRaw m1 c1 q) v = (c1 * evalMon m1 v) * evalRaw q v
  | [], v => by simp [mulTermRaw, evalRaw]
  | (m2, c2) :: rest, v => by
    simp only [mulTermRaw]
    cases hz : isZeroInt (c1 * c2) with
    | true =>
      rw [evalRaw_mulTerm m1 c1 rest v]
      have hc : c1 * c2 = 0 := eq_zero_of_isZeroInt hz
      simp only [evalRaw]
      rw [Int.mul_add]
      have h0 : (c1 * evalMon m1 v) * (c2 * evalMon m2 v) = 0 := by
        rw [← mul_interchange, hc, Int.zero_mul]
      omega
    | false =>
      simp only [evalRaw]
      rw [evalRaw_mulTerm m1 c1 rest v, evalMon_add, Int.mul_add,
          mul_interchange c1 c2 (evalMon m1 v) (evalMon m2 v)]

def evalRawList : List MPolyRaw → Env6 → Int
  | [], _ => 0
  | p :: rest, v => evalRaw p v + evalRawList rest v

def foldAddRaw : MPolyRaw → List MPolyRaw → MPolyRaw
  | acc, [] => acc
  | acc, p :: rest => foldAddRaw (addRaw acc p) rest

theorem evalRaw_foldAdd : ∀ (ps : List MPolyRaw) (acc : MPolyRaw) (v : Env6),
    evalRaw (foldAddRaw acc ps) v = evalRaw acc v + evalRawList ps v
  | [], acc, v => by simp [foldAddRaw, evalRawList]
  | p :: rest, acc, v => by
    simp only [foldAddRaw, evalRawList]
    rw [evalRaw_foldAdd rest (addRaw acc p) v, evalRaw_add]
    omega

def mergePairsRaw : List MPolyRaw → List MPolyRaw
  | [] => []
  | [p] => [p]
  | p :: q :: rest => addRaw p q :: mergePairsRaw rest

theorem evalRawList_mergePairs : ∀ (ps : List MPolyRaw) (v : Env6),
    evalRawList (mergePairsRaw ps) v = evalRawList ps v
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: rest, v => by
    simp only [mergePairsRaw, evalRawList]
    rw [evalRaw_add, evalRawList_mergePairs rest v]
    omega

def sumRawAux : Nat → List MPolyRaw → MPolyRaw
  | 0, ps => foldAddRaw [] ps
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | fuel + 1, p :: q :: rest => sumRawAux fuel (mergePairsRaw (p :: q :: rest))

theorem evalRaw_sumAux : ∀ (fuel : Nat) (ps : List MPolyRaw) (v : Env6),
    evalRaw (sumRawAux fuel ps) v = evalRawList ps v
  | 0, ps, v => by
    simp only [sumRawAux]
    rw [evalRaw_foldAdd]
    simp [evalRaw]
  | _ + 1, [], _ => rfl
  | _ + 1, [p], v => by simp [sumRawAux, evalRawList]
  | fuel + 1, p :: q :: rest, v => by
    simp only [sumRawAux]
    rw [evalRaw_sumAux fuel (mergePairsRaw (p :: q :: rest)) v, evalRawList_mergePairs]

def mapMulTerm (q : MPolyRaw) : MPolyRaw → List MPolyRaw
  | [] => []
  | (m, c) :: rest => mulTermRaw m c q :: mapMulTerm q rest

theorem evalRawList_mapMulTerm (q : MPolyRaw) :
    ∀ (p : MPolyRaw) (v : Env6),
      evalRawList (mapMulTerm q p) v = evalRaw p v * evalRaw q v
  | [], _ => by simp [mapMulTerm, evalRawList, evalRaw]
  | (m, c) :: rest, v => by
    simp only [mapMulTerm, evalRawList, evalRaw]
    rw [evalRaw_mulTerm, evalRawList_mapMulTerm q rest v, Int.add_mul]

def mulRaw (p q : MPolyRaw) : MPolyRaw :=
  let rows := mapMulTerm q p
  sumRawAux rows.length rows

theorem evalRaw_mul (p q : MPolyRaw) (v : Env6) :
    evalRaw (mulRaw p q) v = evalRaw p v * evalRaw q v := by
  simp only [mulRaw]
  rw [evalRaw_sumAux, evalRawList_mapMulTerm]

/-! ### Wrapper Type `MPoly` with Standard Arithmetic Notation -/

structure MPoly where
  terms : MPolyRaw
  deriving DecidableEq, Repr

def MPoly.eval (p : MPoly) (v : Env6) : Int := evalRaw p.terms v

def MPoly.const (c : Int) : MPoly :=
  match isZeroInt c with
  | true => ⟨[]⟩
  | false => ⟨[(⟨0, 0, 0, 0, 0, 0⟩, c)]⟩

theorem MPoly.eval_const (c : Int) (v : Env6) : (MPoly.const c).eval v = c := by
  unfold MPoly.eval MPoly.const
  cases hz : isZeroInt c with
  | true =>
    have hc := eq_zero_of_isZeroInt hz
    rw [hc]; rfl
  | false =>
    simp [evalRaw, evalMon, ipow]

def MPoly.add (p q : MPoly) : MPoly := ⟨addRaw p.terms q.terms⟩
def MPoly.neg (p : MPoly) : MPoly := ⟨negRaw p.terms⟩
def MPoly.sub (p q : MPoly) : MPoly := ⟨subRaw p.terms q.terms⟩
def MPoly.mul (p q : MPoly) : MPoly := ⟨mulRaw p.terms q.terms⟩

def MPoly.pow (p : MPoly) : Nat → MPoly
  | 0 => MPoly.const 1
  | n + 1 => MPoly.mul p (MPoly.pow p n)

instance : Add MPoly := ⟨MPoly.add⟩
instance : Neg MPoly := ⟨MPoly.neg⟩
instance : Sub MPoly := ⟨MPoly.sub⟩
instance : Mul MPoly := ⟨MPoly.mul⟩
instance : HPow MPoly Nat MPoly := ⟨MPoly.pow⟩
instance (n : Nat) : OfNat MPoly n := ⟨MPoly.const (Int.ofNat n)⟩

theorem MPoly.eval_add (p q : MPoly) (v : Env6) : (p + q).eval v = p.eval v + q.eval v :=
  evalRaw_add p.terms q.terms v

theorem MPoly.eval_neg (p : MPoly) (v : Env6) : (-p).eval v = -(p.eval v) :=
  evalRaw_neg p.terms v

theorem MPoly.eval_sub (p q : MPoly) (v : Env6) : (p - q).eval v = p.eval v - q.eval v :=
  evalRaw_sub p.terms q.terms v

theorem MPoly.eval_mul (p q : MPoly) (v : Env6) : (p * q).eval v = p.eval v * q.eval v :=
  evalRaw_mul p.terms q.terms v

theorem MPoly.eval_pow (p : MPoly) : ∀ (n : Nat) (v : Env6), (p ^ n).eval v = ipow (p.eval v) n
  | 0, v => by simp [HPow.hPow, MPoly.pow, MPoly.eval_const, ipow]
  | n + 1, v => by
    change (p * p ^ n).eval v = p.eval v * ipow (p.eval v) n
    rw [MPoly.eval_mul, MPoly.eval_pow p n v]

theorem MPoly.eval_eq_of_sub_nil {p q : MPoly} (h : (p - q).terms = []) (v : Env6) :
    p.eval v = q.eval v := by
  have he : (p - q).eval v = 0 := by unfold MPoly.eval; rw [h]; rfl
  rw [MPoly.eval_sub] at he
  omega

def substTermRaw (m : Mon6) (c : Int) (e0 e1 e2 e3 e4 e5 : MPoly) : MPolyRaw :=
  (MPoly.const c * (e0 ^ m.e0 * (e1 ^ m.e1 * (e2 ^ m.e2 * (e3 ^ m.e3 * (e4 ^ m.e4 * e5 ^ m.e5)))))).terms

theorem evalRaw_substTerm (m : Mon6) (c : Int) (e0 e1 e2 e3 e4 e5 : MPoly) (v : Env6) :
    evalRaw (substTermRaw m c e0 e1 e2 e3 e4 e5) v =
    c * evalMon m ⟨e0.eval v, e1.eval v, e2.eval v, e3.eval v, e4.eval v, e5.eval v⟩ := by
  change (MPoly.const c * (e0 ^ m.e0 * (e1 ^ m.e1 * (e2 ^ m.e2 *
          (e3 ^ m.e3 * (e4 ^ m.e4 * e5 ^ m.e5)))))).eval v = _
  simp only [MPoly.eval_mul, MPoly.eval_const, MPoly.eval_pow, evalMon, Int.mul_assoc]

def mapSubstTerm (e0 e1 e2 e3 e4 e5 : MPoly) : MPolyRaw → List MPolyRaw
  | [] => []
  | (m, c) :: rest => substTermRaw m c e0 e1 e2 e3 e4 e5 :: mapSubstTerm e0 e1 e2 e3 e4 e5 rest

theorem evalRawList_mapSubstTerm (e0 e1 e2 e3 e4 e5 : MPoly) :
    ∀ (ts : MPolyRaw) (v : Env6),
      evalRawList (mapSubstTerm e0 e1 e2 e3 e4 e5 ts) v =
      evalRaw ts ⟨e0.eval v, e1.eval v, e2.eval v, e3.eval v, e4.eval v, e5.eval v⟩
  | [], _ => rfl
  | (m, c) :: rest, v => by
    simp only [mapSubstTerm, evalRawList, evalRaw]
    rw [evalRaw_substTerm, evalRawList_mapSubstTerm e0 e1 e2 e3 e4 e5 rest v]

def MPoly.subst (p e0 e1 e2 e3 e4 e5 : MPoly) : MPoly :=
  let rows := mapSubstTerm e0 e1 e2 e3 e4 e5 p.terms
  ⟨sumRawAux rows.length rows⟩

theorem MPoly.eval_subst (p e0 e1 e2 e3 e4 e5 : MPoly) (v : Env6) :
    (p.subst e0 e1 e2 e3 e4 e5).eval v =
    p.eval ⟨e0.eval v, e1.eval v, e2.eval v, e3.eval v, e4.eval v, e5.eval v⟩ := by
  change evalRaw (sumRawAux (mapSubstTerm e0 e1 e2 e3 e4 e5 p.terms).length
                            (mapSubstTerm e0 e1 e2 e3 e4 e5 p.terms)) v =
         evalRaw p.terms ⟨e0.eval v, e1.eval v, e2.eval v, e3.eval v, e4.eval v, e5.eval v⟩
  rw [evalRaw_sumAux, evalRawList_mapSubstTerm]

inductive Var6 where | s | t | m2 | u1 | u2 | y3

def diffRaw (v : Var6) : MPolyRaw → MPolyRaw
  | [] => []
  | (m, c) :: rest =>
    match v with
    | Var6.s =>
      match m.e0 with
      | 0 => diffRaw v rest
      | k + 1 => (⟨k, m.e1, m.e2, m.e3, m.e4, m.e5⟩, c * Int.ofNat (k + 1)) :: diffRaw v rest
    | Var6.t =>
      match m.e1 with
      | 0 => diffRaw v rest
      | k + 1 => (⟨m.e0, k, m.e2, m.e3, m.e4, m.e5⟩, c * Int.ofNat (k + 1)) :: diffRaw v rest
    | Var6.m2 =>
      match m.e2 with
      | 0 => diffRaw v rest
      | k + 1 => (⟨m.e0, m.e1, k, m.e3, m.e4, m.e5⟩, c * Int.ofNat (k + 1)) :: diffRaw v rest
    | Var6.u1 =>
      match m.e3 with
      | 0 => diffRaw v rest
      | k + 1 => (⟨m.e0, m.e1, m.e2, k, m.e4, m.e5⟩, c * Int.ofNat (k + 1)) :: diffRaw v rest
    | Var6.u2 =>
      match m.e4 with
      | 0 => diffRaw v rest
      | k + 1 => (⟨m.e0, m.e1, m.e2, m.e3, k, m.e5⟩, c * Int.ofNat (k + 1)) :: diffRaw v rest
    | Var6.y3 =>
      match m.e5 with
      | 0 => diffRaw v rest
      | k + 1 => (⟨m.e0, m.e1, m.e2, m.e3, m.e4, k⟩, c * Int.ofNat (k + 1)) :: diffRaw v rest

def MPoly.diff (v : Var6) (p : MPoly) : MPoly := ⟨diffRaw v p.terms⟩

def coeffY3Raw (k : Nat) : MPolyRaw → MPolyRaw
  | [] => []
  | (m, c) :: rest =>
    match cmpNat m.e5 k with
    | Ordering.eq => (⟨m.e0, m.e1, m.e2, m.e3, m.e4, 0⟩, c) :: coeffY3Raw k rest
    | _ => coeffY3Raw k rest

def MPoly.coeffY3 (p : MPoly) (k : Nat) : MPoly := ⟨coeffY3Raw k p.terms⟩

/-! ### Coordinate Generators & Pure Structural Determinant Engine -/

def vs  : MPoly := ⟨[(⟨1, 0, 0, 0, 0, 0⟩, 1)]⟩
def vt  : MPoly := ⟨[(⟨0, 1, 0, 0, 0, 0⟩, 1)]⟩
def vm2 : MPoly := ⟨[(⟨0, 0, 1, 0, 0, 0⟩, 1)]⟩
def vu1 : MPoly := ⟨[(⟨0, 0, 0, 1, 0, 0⟩, 1)]⟩
def vu2 : MPoly := ⟨[(⟨0, 0, 0, 0, 1, 0⟩, 1)]⟩
def vy3 : MPoly := ⟨[(⟨0, 0, 0, 0, 0, 1⟩, 1)]⟩

theorem eval_vs  (v : Env6) : vs.eval v  = v.vs  := by simp [vs,  MPoly.eval, evalRaw, evalMon, ipow]
theorem eval_vt  (v : Env6) : vt.eval v  = v.vt  := by simp [vt,  MPoly.eval, evalRaw, evalMon, ipow]
theorem eval_vm2 (v : Env6) : vm2.eval v = v.vm2 := by simp [vm2, MPoly.eval, evalRaw, evalMon, ipow]
theorem eval_vu1 (v : Env6) : vu1.eval v = v.vu1 := by simp [vu1, MPoly.eval, evalRaw, evalMon, ipow]
theorem eval_vu2 (v : Env6) : vu2.eval v = v.vu2 := by simp [vu2, MPoly.eval, evalRaw, evalMon, ipow]
theorem eval_vy3 (v : Env6) : vy3.eval v = v.vy3 := by simp [vy3, MPoly.eval, evalRaw, evalMon, ipow]

def removeAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: removeAt n xs

def mapRemoveAt (j : Nat) : List (List MPoly) → List (List MPoly)
  | [] => []
  | row :: more => removeAt j row :: mapRemoveAt j more

def detRow (minorAt : Nat → MPoly) : Nat → Bool → List MPoly → MPoly → MPoly
  | _, _, [], acc => acc
  | j, sign, c :: more, acc =>
    let nextAcc :=
      match c.terms with
      | [] => acc
      | _ =>
        let term := c * minorAt j
        match sign with
        | true  => acc + term
        | false => acc - term
    detRow minorAt (j + 1) (!sign) more nextAcc

def detAux : Nat → List (List MPoly) → MPoly
  | 0, _ => 1
  | _, [] => 1
  | _, [[a]] => a
  | fuel + 1, row0 :: rest =>
    detRow (fun j => detAux fuel (mapRemoveAt j rest)) 0 true row0 0

/-! ## Section 2: Sector 123 (Pinch e0 / BMW 2612.37484 Eq. 6) Exact Baikov Polynomial -/

/-- Twice the 5x5 full Baikov Gram matrix `2 * G_full(k1, k2, p1, p2, p3)` on the maximal cut
    of Sector 123 (`Pinch e0`), so `det(G2_full) = 32 * det(G_full)`. -/
def G2_full : List (List MPoly) :=
  [ [0,                      vy3 + vu1 - vm2,   vm2 - vu1 - vu2 + vs, -vm2,       vu1 - vs - vt],
    [vy3 + vu1 - vm2,        2 * vm2,           vu2 - vs - vy3,        vy3,       vm2          ],
    [vm2 - vu1 - vu2 + vs,   vu2 - vs - vy3,    0,                     vs,        vt           ],
    [-vm2,                   vy3,               vs,                    0,        -vs - vt      ],
    [vu1 - vs - vt,          vm2,               vt,                   -vs - vt,   0            ] ]

/-- Canonical 61-term polynomial `P_full` (certified equal to `det(G2_full)` below). -/
def P_full : MPoly := ⟨
  [ (⟨0,1,0,1,2,1⟩, 2), (⟨0,1,0,2,1,1⟩, 2), (⟨0,1,1,0,2,1⟩, 2),
    (⟨0,1,1,1,1,1⟩, 4), (⟨0,1,1,1,2,0⟩, -2), (⟨0,1,1,2,0,1⟩, 2),
    (⟨0,1,2,0,2,0⟩, -2), (⟨0,1,2,1,1,0⟩, -2), (⟨0,2,0,1,2,0⟩, 2),
    (⟨0,2,0,2,1,0⟩, 2), (⟨0,2,1,0,2,0⟩, 2), (⟨0,2,1,1,1,0⟩, 2),
    (⟨0,2,1,2,0,0⟩, 2), (⟨1,0,0,1,1,2⟩, -2), (⟨1,0,0,1,2,1⟩, 2),
    (⟨1,0,1,0,2,1⟩, 2), (⟨1,0,1,1,1,1⟩, 4), (⟨1,0,1,1,2,0⟩, -2),
    (⟨1,0,2,0,1,1⟩, -2), (⟨1,0,2,0,2,0⟩, -2), (⟨1,0,2,1,0,1⟩, 2),
    (⟨1,0,2,1,1,0⟩, -4), (⟨1,0,3,1,0,0⟩, -2), (⟨1,0,4,0,0,0⟩, 2),
    (⟨1,1,0,1,1,1⟩, -4), (⟨1,1,0,1,2,0⟩, 4), (⟨1,1,0,2,1,0⟩, 2),
    (⟨1,1,1,0,1,1⟩, -2), (⟨1,1,1,0,2,0⟩, 4), (⟨1,1,1,1,0,1⟩, -2),
    (⟨1,1,1,1,1,0⟩, 6), (⟨1,1,1,2,0,0⟩, 2), (⟨1,1,2,0,0,1⟩, -8),
    (⟨1,1,2,0,1,0⟩, 2), (⟨1,1,3,0,0,0⟩, 4), (⟨1,2,0,1,1,0⟩, -2),
    (⟨1,2,1,0,1,0⟩, -2), (⟨1,2,1,1,0,0⟩, -2), (⟨1,2,2,0,0,0⟩, -6),
    (⟨2,0,0,1,1,1⟩, -4), (⟨2,0,0,1,2,0⟩, 2), (⟨2,0,1,0,0,2⟩, 2),
    (⟨2,0,1,0,1,1⟩, -2), (⟨2,0,1,0,2,0⟩, 2), (⟨2,0,1,1,1,0⟩, 4),
    (⟨2,0,2,0,0,1⟩, -6), (⟨2,0,2,0,1,0⟩, 2), (⟨2,0,2,1,0,0⟩, 2),
    (⟨2,0,3,0,0,0⟩, 4), (⟨2,1,0,1,1,0⟩, -4), (⟨2,1,1,0,0,1⟩, 4),
    (⟨2,1,1,0,1,0⟩, -4), (⟨2,1,1,1,0,0⟩, -2), (⟨2,1,2,0,0,0⟩, -12),
    (⟨2,2,1,0,0,0⟩, 2), (⟨3,0,0,1,1,0⟩, -2), (⟨3,0,1,0,0,1⟩, 4),
    (⟨3,0,1,0,1,0⟩, -2), (⟨3,0,2,0,0,0⟩, -6), (⟨3,1,1,0,0,0⟩, 4),
    (⟨4,0,1,0,0,0⟩, 2) ]⟩

/-- Theorem 1.0a: Exact 5x5 Gram determinant certificate `det(2 * G_full) = P_full`. -/
theorem det_G2_full_eq_P_full :
    (detAux 5 G2_full - P_full).terms = [] := by rfl

/-- Exact BMW Sector 123 Gram matrix (arXiv:2612.37484v1, eq. 6, dropping sigma_3),
    where `vs = s_BMW = (p1+p2)^2`, `vt = t_BMW = (p2+p3)^2 = (p1+p4)^2`, `u_BMW = -s_BMW - t_BMW`. -/
def G2_BMW : List (List MPoly) :=
  let sB := vs
  let tB := vt
  let uB := -sB - tB
  [ [0,                      vy3 + vu1 - vm2,   vm2 - vu1 - vu2 + tB, -vm2,       vu1 - tB - uB],
    [vy3 + vu1 - vm2,        2 * vm2,           vu2 - tB - vy3,        vy3,       vm2          ],
    [vm2 - vu1 - vu2 + tB,   vu2 - tB - vy3,    0,                     tB,        uB           ],
    [-vm2,                   vy3,               tB,                    0,        -tB - uB      ],
    [vu1 - tB - uB,          vm2,               uB,                   -tB - uB,   0            ] ]

def P_BMW : MPoly := detAux 5 G2_BMW

/-- Theorem 1.0b: Exact isomorphism between BMW Sector 123 (arXiv:2612.37484v1 Eq. 6)
    and our `Pinch e0` under `(s, t, u)_ours = (t, u, s)_BMW`. -/
theorem bmw_sector123_isomorphism :
    (P_BMW - P_full.subst vt (-vs - vt) vm2 vu1 vu2 vy3).terms = [] := by rfl

theorem bmw_sector123_isomorphism_pointwise (sB tB m2 u1 u2 y3 : Int) :
    P_BMW.eval ⟨sB, tB, m2, u1, u2, y3⟩ = P_full.eval ⟨tB, -sB - tB, m2, u1, u2, y3⟩ := by
  have h := MPoly.eval_eq_of_sub_nil bmw_sector123_isomorphism ⟨sB, tB, m2, u1, u2, y3⟩
  rw [MPoly.eval_subst] at h
  simpa [eval_vs, eval_vt, eval_vm2, eval_vu1, eval_vu2, eval_vy3,
         MPoly.eval_neg, MPoly.eval_sub] using h

/-! ## Section 3: Exact 3-ISP Baikov -> K3 Sextic Bridge -/

def Pw   : MPoly := vu1 * vu2 - vm2 * vs
def Pk1p : MPoly := (vt * vu1 - (vs + vt) * vu2 + vm2 * vs) ^ 2 + 4 * vt * (vs + vt) * Pw
def Pk2w : MPoly := (Pw + vm2 * (vu1 + vu2)) ^ 2 - 4 * vm2 ^ 3 * vs

def a2_y3 : MPoly := P_full.coeffY3 2
def a1_y3 : MPoly := P_full.coeffY3 1
def a0_y3 : MPoly := P_full.coeffY3 0

/-- Theorem 1.1a: `P_full` is strictly quadratic in `y3`: `P_full = a2*y3^2 + a1*y3 + a0`. -/
theorem P_full_quadratic_in_y3 :
    (P_full - (a2_y3 * vy3 ^ 2 + a1_y3 * vy3 + a0_y3)).terms = [] := by rfl

/-- Theorem 1.1b: Leading `y3^2` coefficient is exactly `-2 * s * P_w`. -/
theorem P_full_coeff_y3_sq :
    (a2_y3 + 2 * vs * Pw).terms = [] := by rfl

/-- Theorem 1.1c: Exact discriminant bridge `Disc_{y3}(P_full) = 4 * P_k1p * P_k2w`. -/
theorem disc_y3_eq_4_k3_sextic :
    ((a1_y3 ^ 2 - 4 * a2_y3 * a0_y3) - 4 * Pk1p * Pk2w).terms = [] := by rfl

theorem disc_y3_pointwise (s t m2 u1 u2 y3 : Int) :
    let v : Env6 := ⟨s, t, m2, u1, u2, y3⟩
    (a1_y3.eval v) * (a1_y3.eval v) - 4 * (a2_y3.eval v) * (a0_y3.eval v) =
    4 * (Pk1p.eval v) * (Pk2w.eval v) := by
  have h := MPoly.eval_eq_of_sub_nil disc_y3_eq_4_k3_sextic ⟨s, t, m2, u1, u2, y3⟩
  have h4 : (4 : MPoly).eval ⟨s, t, m2, u1, u2, y3⟩ = 4 := MPoly.eval_const 4 _
  simpa [MPoly.eval_sub, MPoly.eval_mul, MPoly.eval_pow, h4, ipow] using h

/-- Theorem 1.1d: Exact factorization `P_k2w(sqs^2, m^2) = Q_+ * Q_-`
    (reusing `vs` for `sqrt(s)` and `vm2` for `m`). -/
def Q_plus  : MPoly := (vu1 + vm2 ^ 2) * (vu2 + vm2 ^ 2) - vm2 ^ 2 * (vs - vm2) ^ 2
def Q_minus : MPoly := (vu1 + vm2 ^ 2) * (vu2 + vm2 ^ 2) - vm2 ^ 2 * (vs + vm2) ^ 2

theorem Pk2w_factors_over_sqrt_s :
    (Q_plus * Q_minus - Pk2w.subst (vs ^ 2) vt (vm2 ^ 2) vu1 vu2 vy3).terms = [] := by rfl

/-! ## Section 4: Exact Graph Automorphism `sigma_34` (`p3 <-> p4`) & Linear Block `N_1D` -/

/-- Exact linear numerator generating the decoupled 1D block in `8 = 7 (+) 1`. -/
def N_1D : MPoly :=
  2 * vs * vy3 + vt * vu1 + (vs + vt) * vu2 + vs * (2 * vs + 2 * vt - vm2)

def applySigma34 (p : MPoly) : MPoly :=
  p.subst vs (-vs - vt) vm2 vu2 vu1 (vm2 - vs - vy3)

/-- Theorem 1.2a: `P_full` is strictly invariant under `sigma_34`. -/
theorem P_full_sigma34_invariant :
    (applySigma34 P_full - P_full).terms = [] := by rfl

/-- Theorem 1.2b: `N_1D` is strictly anti-invariant (odd) under `sigma_34`. -/
theorem N_1D_sigma34_odd :
    (applySigma34 N_1D - (-N_1D)).terms = [] := by rfl

theorem P_full_sigma34_pointwise (s t m2 u1 u2 y3 : Int) :
    P_full.eval ⟨s, -s - t, m2, u2, u1, m2 - s - y3⟩ =
    P_full.eval ⟨s, t, m2, u1, u2, y3⟩ := by
  have h := MPoly.eval_eq_of_sub_nil P_full_sigma34_invariant ⟨s, t, m2, u1, u2, y3⟩
  unfold applySigma34 at h
  rw [MPoly.eval_subst] at h
  simpa [eval_vs, eval_vt, eval_vm2, eval_vu1, eval_vu2, eval_vy3,
         MPoly.eval_neg, MPoly.eval_sub] using h

theorem N_1D_sigma34_pointwise (s t m2 u1 u2 y3 : Int) :
    N_1D.eval ⟨s, -s - t, m2, u2, u1, m2 - s - y3⟩ =
    -(N_1D.eval ⟨s, t, m2, u1, u2, y3⟩) := by
  have h := MPoly.eval_eq_of_sub_nil N_1D_sigma34_odd ⟨s, t, m2, u1, u2, y3⟩
  unfold applySigma34 at h
  rw [MPoly.eval_subst, MPoly.eval_neg] at h
  simpa [eval_vs, eval_vt, eval_vm2, eval_vu1, eval_vu2, eval_vy3,
         MPoly.eval_neg, MPoly.eval_sub] using h

/-! ## Section 5: Global Zero-Remainder Vector Field Certificates for `8 = 7 (+) 1` (All `eps`) -/

/-- Cleared integer vector field `(s + t) * f^(s)` certifying `d_s J_1D = -eps/(s+t) * J_1D`. -/
def Fs1 : MPoly :=
  -vm2 ^ 2 * vt + vm2 * vs ^ 2 + 2 * vm2 * vs * vt + vm2 * vt ^ 2 + vt * vu1 ^ 2
  + vu1 * (-vm2 * vs - vm2 * vt + vs ^ 2 + 2 * vs * vt + vt ^ 2 + vu2 * (vs + vt) + vy3 * (vs + vt))
  + vu2 * (vm2 * vs + vm2 * vt)

def Fs2 : MPoly :=
  vm2 ^ 2 * vt + vm2 * vs * vt + vm2 * vt ^ 2 + vu1 * (-vm2 * vt - vt * vu2)
  + vu2 ^ 2 * (-vs - vt) + vu2 * (-vm2 * vs + vs ^ 2 + 2 * vs * vt + vt ^ 2 + vy3 * (vs + vt))

def Fs3 : MPoly :=
  -vm2 ^ 2 * vs + 3 * vm2 * vs ^ 2 + 5 * vm2 * vs * vt + 2 * vm2 * vt ^ 2
  - 3 * vs ^ 3 - 8 * vs ^ 2 * vt - 7 * vs * vt ^ 2 - 2 * vt ^ 3
  + vu1 * (-vs * vt - vt ^ 2) + vu2 * (-vm2 * vs - vm2 * vt + vy3 * (vs + vt))
  + vy3 ^ 2 * (-vs - 2 * vt) + vy3 * (2 * vm2 * vs + 2 * vm2 * vt - 4 * vs ^ 2 - 8 * vs * vt - 4 * vt ^ 2)

/-- Cleared integer vector field `m2 * f^(m2)` certifying `d_m2 J_1D = -3*eps/m2 * J_1D`. -/
def Fm1 : MPoly :=
  -vm2 ^ 2 * vs - vm2 * vs ^ 2 - vm2 * vs * vt + vt * vu1 ^ 2
  + vu1 * (-vm2 * vs + vs ^ 2 + vs * vt + vs * vy3 + vu2 * (vs + vt))

def Fm2 : MPoly :=
  vm2 ^ 2 * vs - vm2 * vs * vt + vt * vu1 * vu2 + vu2 ^ 2 * (vs + vt)
  + vu2 * (vs ^ 2 + vs * vt + vs * vy3)

def Fm3 : MPoly :=
  vm2 ^ 2 * vs - vm2 * vs ^ 2 - vm2 * vs * vt + 2 * vs ^ 3 + 4 * vs ^ 2 * vt + 2 * vs * vt ^ 2
  + 2 * vs * vy3 ^ 2 + vu2 * (vm2 * vs + vm2 * vt) + vy3 * (-vm2 * vs + 4 * vs ^ 2 + 4 * vs * vt)

/-- Cleared integer vector field `t*(s + t) * f^(t)` certifying `d_t J_1D = -eps*(1/t + 1/(s+t)) * J_1D`. -/
def Ft1 : MPoly :=
  vm2 ^ 2 * vs ^ 2 + 2 * vm2 ^ 2 * vs * vt - vs * vt * vu1 ^ 2
  + vu1 * (vm2 * vs ^ 2 + vm2 * vs * vt + vu2 * (-vs ^ 2 - vs * vt))
  + vu2 * (-vm2 * vs ^ 2 - vm2 * vs * vt)

def Ft2 : MPoly :=
  -vm2 ^ 2 * vs ^ 2 - 2 * vm2 ^ 2 * vs * vt - vm2 * vs * vt * vu2
  + vu1 * (vm2 * vs * vt + vs * vt * vu2) + vu2 ^ 2 * (vs ^ 2 + vs * vt)

def Ft3 : MPoly :=
  -vm2 ^ 2 * vs * vt - 2 * vm2 * vs ^ 3 - 3 * vm2 * vs ^ 2 * vt - vm2 * vs * vt ^ 2
  + vs ^ 4 + 2 * vs ^ 3 * vt + vs ^ 2 * vt ^ 2
  + vu1 * (vs ^ 2 * vt + vs * vt ^ 2 + vy3 * (vs * vt + vt ^ 2))
  + vu2 * (-vm2 * vs * vt - vm2 * vt ^ 2 + vy3 * (vs * vt + vt ^ 2))
  + vy3 ^ 2 * (vs ^ 2 + 2 * vs * vt)
  + vy3 * (-2 * vm2 * vs ^ 2 - 2 * vm2 * vs * vt + 2 * vs ^ 3 + 4 * vs ^ 2 * vt + 2 * vs * vt ^ 2)

def dP_u1 : MPoly := P_full.diff Var6.u1
def dP_u2 : MPoly := P_full.diff Var6.u2
def dP_y3 : MPoly := P_full.diff Var6.y3

/-- Theorem 1.3a (s-PDE, eps^1 identity):
    `F^(s) . grad(P_full) - N_1D * P_full + (s + t) * N_1D * d_s P_full = 0`. -/
theorem pde_s_syzygy :
    (Fs1 * dP_u1 + Fs2 * dP_u2 + Fs3 * dP_y3
     - N_1D * P_full + (vs + vt) * N_1D * P_full.diff Var6.s).terms = [] := by rfl

/-- Theorem 1.3b (s-PDE, eps^0 identity):
    `(s + t) * d_s N_1D + div(F^(s)) - N_1D = 0`. -/
theorem pde_s_divergence :
    ((vs + vt) * N_1D.diff Var6.s
     + Fs1.diff Var6.u1 + Fs2.diff Var6.u2 + Fs3.diff Var6.y3 - N_1D).terms = [] := by rfl

/-- Theorem 1.3c (m2-PDE, eps^1 identity):
    `F^(m2) . grad(P_full) - 3 * N_1D * P_full + m2 * N_1D * d_m2 P_full = 0`. -/
theorem pde_m2_syzygy :
    (Fm1 * dP_u1 + Fm2 * dP_u2 + Fm3 * dP_y3
     - 3 * N_1D * P_full + vm2 * N_1D * P_full.diff Var6.m2).terms = [] := by rfl

/-- Theorem 1.3d (m2-PDE, eps^0 identity):
    `m2 * d_m2 N_1D + div(F^(m2)) - 3 * N_1D = 0`. -/
theorem pde_m2_divergence :
    (vm2 * N_1D.diff Var6.m2
     + Fm1.diff Var6.u1 + Fm2.diff Var6.u2 + Fm3.diff Var6.y3 - 3 * N_1D).terms = [] := by rfl

/-- Theorem 1.3e (t-PDE, eps^1 identity):
    `F^(t) . grad(P_full) - (s + 2*t) * N_1D * P_full + t*(s + t) * N_1D * d_t P_full = 0`. -/
theorem pde_t_syzygy :
    (Ft1 * dP_u1 + Ft2 * dP_u2 + Ft3 * dP_y3
     - (vs + 2 * vt) * N_1D * P_full + vt * (vs + vt) * N_1D * P_full.diff Var6.t).terms = [] := by rfl

/-- Theorem 1.3f (t-PDE, eps^0 identity):
    `t*(s + t) * d_t N_1D + div(F^(t)) - (s + 2*t) * N_1D = 0`. -/
theorem pde_t_divergence :
    (vt * (vs + vt) * N_1D.diff Var6.t
     + Ft1.diff Var6.u1 + Ft2.diff Var6.u2 + Ft3.diff Var6.y3 - (vs + 2 * vt) * N_1D).terms = [] := by rfl

/-- Theorem 1.4 (Exact Euler Homogeneity of the 3 Vector Fields):
    `s * F^(s) + F^(t) + (s + t) * F^(m2) = (s + t) * x_i * N_1D` for `x_i in {u1, u2, y3}`. -/
theorem euler_vf_u1 :
    (vs * Fs1 + Ft1 + (vs + vt) * Fm1 - (vs + vt) * vu1 * N_1D).terms = [] := by rfl

theorem euler_vf_u2 :
    (vs * Fs2 + Ft2 + (vs + vt) * Fm2 - (vs + vt) * vu2 * N_1D).terms = [] := by rfl

theorem euler_vf_y3 :
    (vs * Fs3 + Ft3 + (vs + vt) * Fm3 - (vs + vt) * vy3 * N_1D).terms = [] := by rfl

/-! ## Section 6: Blind Kernel-Native Audit (`#check` & `#print axioms`) -/

#check MPoly.eval_eq_of_sub_nil
#check det_G2_full_eq_P_full
#check bmw_sector123_isomorphism
#check bmw_sector123_isomorphism_pointwise
#check P_full_quadratic_in_y3
#check P_full_coeff_y3_sq
#check disc_y3_eq_4_k3_sextic
#check disc_y3_pointwise
#check Pk2w_factors_over_sqrt_s
#check P_full_sigma34_invariant
#check N_1D_sigma34_odd
#check P_full_sigma34_pointwise
#check N_1D_sigma34_pointwise
#check pde_s_syzygy
#check pde_s_divergence
#check pde_m2_syzygy
#check pde_m2_divergence
#check pde_t_syzygy
#check pde_t_divergence
#check euler_vf_u1
#check euler_vf_u2
#check euler_vf_y3

#print axioms MPoly.eval_eq_of_sub_nil
#print axioms det_G2_full_eq_P_full
#print axioms bmw_sector123_isomorphism
#print axioms bmw_sector123_isomorphism_pointwise
#print axioms P_full_quadratic_in_y3
#print axioms P_full_coeff_y3_sq
#print axioms disc_y3_eq_4_k3_sextic
#print axioms disc_y3_pointwise
#print axioms Pk2w_factors_over_sqrt_s
#print axioms P_full_sigma34_invariant
#print axioms N_1D_sigma34_odd
#print axioms P_full_sigma34_pointwise
#print axioms N_1D_sigma34_pointwise
#print axioms pde_s_syzygy
#print axioms pde_s_divergence
#print axioms pde_m2_syzygy
#print axioms pde_m2_divergence
#print axioms pde_t_syzygy
#print axioms pde_t_divergence
#print axioms euler_vf_u1
#print axioms euler_vf_u2
#print axioms euler_vf_y3

end Sector123Part1