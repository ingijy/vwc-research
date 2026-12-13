import Std

/-!
VWC Research, arithmetic layer for the 72 / 76 lower-bound argument.
Lean 4.19.0, standard library only.

This file checks the finite numerical statements, NOT the graph-theoretic
inequalities that motivate them. All signed formulas use unbounded Int;
the natural numbers only index finite rows. Fractions are compared by
cross multiplication, and the positive denominators are part of the claim.
-/
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace VWCArithmetic

def q (m k : Nat) : Int := (m : Int) - (k : Int) + 1
def r (k : Nat) : Int := (k : Int) - 1
def M (m k : Nat) : Int := r k + 2 * q m k - 2

def lcSlack (m k : Nat) : Int :=
  let Q := q m k
  let D := M m k
  let K := (k : Int)
  8 * Q * (K+1) * D * (D-1) - K * (Q-1) * (3*D-2)^2

def uSlack (m k : Nat) : Int :=
  let Q := q m k
  let D := M m k
  let K := (k : Int)
  let n := (m : Int)
  D * (6*K*K - (7*n+1)*K + 2*n*(n+1)) + 2*(Q-1)*(K-Q)

/-- M times the affine expression in the unimodality argument. -/
def uEndpoint (m k : Nat) (mu : Int) : Int :=
  let Q := q m k
  let D := M m k
  D * ((Q-1)*(3*mu-2*Q) - ((k:Int)+1)*mu) - 2*(Q-1)*(mu-Q)

/-- All interior ranks up to and including m = top. -/
def rows (top : Nat) : List (Nat × Nat) :=
  (List.range (top-1)).flatMap fun i =>
    (List.range (i+1)).map fun j => (i+2, j+1)

def uRows (top : Nat) : List (Nat × Nat) :=
  (rows top).filter fun p => decide (q p.1 p.2 ≤ (p.2 : Int))

theorem mem_rows {top m k : Nat} :
    (m,k) ∈ rows top ↔ 2 ≤ m ∧ m ≤ top ∧ 1 ≤ k ∧ k < m := by
  simp only [rows, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩
    cases top with
    | zero => exact False.elim (Nat.not_lt_zero i hi)
    | succ t =>
        exact ⟨Nat.le_add_left 2 i, Nat.succ_le_succ hi,
          Nat.le_add_left 1 j, Nat.succ_lt_succ hj⟩
  · rintro ⟨hm,ht,hk,hi⟩
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hm)
    | succ a =>
      cases a with
      | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hm))
      | succ i =>
        cases k with
        | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
        | succ j =>
          exact ⟨i, Nat.sub_le_sub_right ht 1, j, Nat.lt_of_succ_lt_succ hi, rfl, rfl⟩

theorem mem_uRows {top m k : Nat} :
    (m,k) ∈ uRows top ↔
    (2 ≤ m ∧ m ≤ top ∧ 1 ≤ k ∧ k < m) ∧ q m k ≤ (k : Int) := by
  simp only [uRows, List.mem_filter, mem_rows, decide_eq_true_eq]

theorem row_counts :
    (rows 34).length = 561 ∧ (uRows 36).length = 306 ∧
    (rows 35).length = 595 ∧ (uRows 37).length = 324 := by
  decide +kernel

/-- The minima, their attaining ranks, and the two extra-row exceptions. -/
def LCRow (m k : Nat) : Prop :=
  let s := lcSlack m k
  1 < M m k ∧ 1 < q m k ∧
  (m ≤ 34 → (48 ≤ s ∧ (s = 48 ↔ m = 2 ∧ k = 1))) ∧
  (m = 34 → (20144 ≤ s ∧ (s = 20144 ↔ k = 17))) ∧
  (s ≤ 0 ↔ m = 35 ∧ (k = 17 ∨ k = 18))

instance (m k : Nat) : Decidable (LCRow m k) := by
  unfold LCRow
  infer_instance

/-- Endpoints, sign, unique zero in the base range, and the extra exception. -/
def URow (m k : Nat) : Prop :=
  let s := uSlack m k
  0 < M m k ∧ 1 < q m k ∧
  uEndpoint m k (q m k) < 0 ∧ uEndpoint m k (k : Int) = -s ∧
  (m ≤ 36 → (0 ≤ s ∧ (s = 0 ↔ m = 36 ∧ k = 21))) ∧
  (s < 0 ↔ m = 37 ∧ k = 22)

instance (m k : Nat) : Decidable (URow m k) := by
  unfold URow
  infer_instance

def checkLC : Bool := (rows 35).all fun p => decide (LCRow p.1 p.2)
def checkU : Bool := (uRows 37).all fun p => decide (URow p.1 p.2)

theorem checkLC_verified : checkLC = true := by decide +kernel
theorem checkU_verified : checkU = true := by decide +kernel

theorem lc_row (m k : Nat) (hm : 2 ≤ m) (ht : m ≤ 35)
    (hk : 1 ≤ k) (hi : k < m) : LCRow m k := by
  have h : (m,k) ∈ rows 35 := mem_rows.mpr ⟨hm,ht,hk,hi⟩
  exact of_decide_eq_true ((List.all_eq_true.mp checkLC_verified) (m,k) h)

theorem u_row (m k : Nat) (hm : 2 ≤ m) (ht : m ≤ 37)
    (hk : 1 ≤ k) (hi : k < m) (hq : q m k ≤ (k : Int)) : URow m k := by
  have h : (m,k) ∈ uRows 37 := mem_uRows.mpr ⟨⟨hm,ht,hk,hi⟩,hq⟩
  exact of_decide_eq_true ((List.all_eq_true.mp checkU_verified) (m,k) h)

/-! Exact fractions without division or normalization. The operators below
use signed integer numerators and denominators. All denominators used as
divisors are checked positive in the corresponding finite theorem. -/
structure Frac where
  num : Int
  den : Int
  deriving Repr

def Z (x : Int) : Frac := ⟨x,1⟩

instance : Add Frac := ⟨fun a b =>
  ⟨a.num*b.den + b.num*a.den, a.den*b.den⟩⟩
instance : Sub Frac := ⟨fun a b =>
  ⟨a.num*b.den - b.num*a.den, a.den*b.den⟩⟩
instance : Mul Frac := ⟨fun a b =>
  ⟨a.num*b.num, a.den*b.den⟩⟩
instance : Div Frac := ⟨fun a b =>
  ⟨a.num*b.den, a.den*b.num⟩⟩

/-- Value x equals n/d, with both denominators positive. -/
def Exact (x : Frac) (n d : Int) : Prop :=
  0 < x.den ∧ 0 < d ∧ x.num*d = n*x.den

instance (x : Frac) (n d : Int) : Decidable (Exact x n d) := by
  unfold Exact
  infer_instance

def larger (x y : Frac) : Frac :=
  if x.num*y.den < y.num*x.den then y else x

def w₁ (m k : Nat) : Frac := ⟨3*M m k + 4, 4⟩
def w₂ (m k : Nat) : Frac :=
  Z 1 + ⟨(M m k - 1)*(q m k + 2), 2*(q m k - 1)⟩
def w₃ (m k : Nat) : Frac := ⟨M m k, 2⟩
def wMax (m k : Nat) : Frac := larger (larger (w₁ m k) (w₂ m k)) (w₃ m k)
def pA (m k : Nat) : Frac := Z (2*(q m k - 1)) / wMax m k

def H (m k : Nat) : Frac := ⟨2*(q m k - 1)*(q m k - 2), r k⟩
def dB (m k : Nat) : Frac := H m k / (H m k + Z (q m k))

/-- Keys to clearing the denominators in the two exceptional branches.
Also verifies directly that W1 is at least the other two candidates. -/
def ParamsOK (m k : Nat) : Prop :=
  let x := w₁ m k
  let y := w₂ m k
  let z := w₃ m k
  2 < q m k ∧ 0 < r k ∧
  0 < x.den ∧ 0 < y.den ∧ 0 < z.den ∧
  y.num*x.den ≤ x.num*y.den ∧ z.num*x.den ≤ x.num*z.den ∧
  Exact (wMax m k) (3*M m k + 4) 4 ∧ 0 < (wMax m k).num ∧
  0 < (pA m k).den ∧ 0 < (H m k).den ∧
  0 < (H m k + Z (q m k)).num ∧ 0 < (dB m k).den

instance (m k : Nat) : Decidable (ParamsOK m k) := by
  unfold ParamsOK
  infer_instance

structure Line where
  a : Frac
  b : Frac
  deriving Repr

/-- Each line means a*mu-b. -/
def caseA (m k : Nat) : Line :=
  let Q := q m k
  let p := pA m k
  ⟨Z (3*(Q-1)) - p, Z (2*Q*(Q-1)) - Z Q*p⟩

def caseB (m k : Nat) : Line :=
  let Q := q m k
  let d := dB m k
  ⟨Z (3*(Q-1)) + d, Z (2*Q*(Q-1)) + (⟨17*Q,9⟩ : Frac)*d⟩

/-- (k/(k+1)) * a^2/(4*b). -/
def ratio (k : Nat) (c : Line) : Frac :=
  let K := (k : Int)
  (⟨K,K+1⟩ : Frac) * c.a * c.a / (Z 4 * c.b)

/-- Endpoint value at mu=k, namely a*k-b-k*(k+1). -/
def gap (k : Nat) (c : Line) : Frac :=
  let K := (k : Int)
  c.a * Z K - c.b - Z (K*(K+1))

def ratioOK (k : Nat) (c : Line) : Prop :=
  0 < c.a.den ∧ 0 < c.b.den ∧ 0 < c.b.num ∧
  0 < (ratio k c).den ∧ (ratio k c).num < (ratio k c).den

def gapOK (k : Nat) (c : Line) : Prop :=
  0 < c.a.den ∧ 0 < c.b.den ∧ 0 < c.b.num ∧
  ((k:Int)+1)*c.a.den < c.a.num ∧
  0 < (gap k c).den ∧ (gap k c).num < 0

instance (k : Nat) (c : Line) : Decidable (ratioOK k c) := by
  unfold ratioOK
  infer_instance

instance (k : Nat) (c : Line) : Decidable (gapOK k c) := by
  unfold gapOK
  infer_instance

def LCExtra (m k : Nat) : Prop :=
  ParamsOK m k ∧ ratioOK k (caseA m k) ∧ ratioOK k (caseB m k)

def UExtra (m k : Nat) : Prop :=
  ParamsOK m k ∧ gapOK k (caseA m k) ∧ gapOK k (caseB m k)

instance (m k : Nat) : Decidable (LCExtra m k) := by
  unfold LCExtra
  infer_instance

instance (m k : Nat) : Decidable (UExtra m k) := by
  unfold UExtra
  infer_instance

theorem lc_35_17 :
    lcSlack 35 17 = -1224 ∧ LCExtra 35 17 ∧
    Exact (ratio 17 (caseA 35 17)) 59177 59280 ∧
    Exact (ratio 17 (caseB 35 17)) 296036793 297016664 := by
  decide +kernel

theorem lc_35_18 :
    lcSlack 35 18 = -306 ∧ LCExtra 35 18 ∧
    Exact (ratio 18 (caseA 35 18)) 214369 214776 ∧
    Exact (ratio 18 (caseB 35 18)) 15000129 15051800 := by
  decide +kernel

theorem u_37_22 :
    uSlack 37 22 = -24 ∧ UExtra 37 22 ∧
    Exact (gap 22 (caseA 37 22)) (-92) 157 ∧
    Exact (gap 22 (caseB 37 22)) (-46) 81 := by
  decide +kernel

/-- Executable sign/denominator test. The exact values are separately
certified in lc_35_17, lc_35_18 and u_37_22 above. -/
def checkExtras : Bool :=
  decide (LCExtra 35 17 ∧ LCExtra 35 18 ∧ UExtra 37 22)

def checkAll : Bool := checkLC && checkU && checkExtras

theorem checkAll_verified : checkAll = true := by
  have hx : checkExtras = true :=
    decide_eq_true ⟨lc_35_17.2.1, lc_35_18.2.1, u_37_22.2.1⟩
  exact (congrArg (fun b => b && checkU && checkExtras) checkLC_verified).trans
    ((congrArg (fun b => true && b && checkExtras) checkU_verified).trans
      (congrArg (fun b => true && true && b) hx))

/-- The original strict-LC range, before the exceptional cases. -/
theorem lc_base (m k : Nat) (hm : 2 ≤ m) (ht : m ≤ 34)
    (hk : 1 ≤ k) (hi : k < m) : 0 < lcSlack m k := by
  have row := lc_row m k hm (Nat.le_trans ht (by decide)) hk hi
  exact Int.lt_of_lt_of_le (by decide : (0:Int) < 48) (row.2.2.1 ht).1

/-- The original unimodality range, including ties at the k endpoint. -/
theorem u_base (m k : Nat) (hm : 2 ≤ m) (ht : m ≤ 36)
    (hk : 1 ≤ k) (hi : k < m) (hq : q m k ≤ (k : Int)) :
    uEndpoint m k (q m k) < 0 ∧ uEndpoint m k (k:Int) ≤ 0 ∧
    (uSlack m k = 0 ↔ m = 36 ∧ k = 21) := by
  have row := u_row m k hm (Nat.le_trans ht (by decide)) hk hi hq
  obtain ⟨_, _, neg, atK, base, _⟩ := row
  exact ⟨neg, atK.symm ▸ Int.neg_nonpos_of_nonneg (base ht).1, (base ht).2⟩

/-- Every legal LC rank either passes the base test or passes both
exceptional tests. This disjunction does not assert a graph theorem. -/
theorem lc_arithmetic_through_35 (m k : Nat) (hm : 2 ≤ m) (ht : m ≤ 35)
    (hk : 1 ≤ k) (hi : k < m) :
    0 < lcSlack m k ∨ LCExtra m k := by
  have row := lc_row m k hm ht hk hi
  by_cases h : lcSlack m k ≤ 0
  · obtain ⟨rfl, e | e⟩ := row.2.2.2.2.mp h
    · subst k
      exact Or.inr lc_35_17.2.1
    · subst k
      exact Or.inr lc_35_18.2.1
  · exact Or.inl (Int.lt_of_not_ge h)

/-- Every legal U rank with q ≤ k passes both endpoints of the base
test or passes both exceptional tests with positive slopes. -/
theorem u_arithmetic_through_37 (m k : Nat) (hm : 2 ≤ m) (ht : m ≤ 37)
    (hk : 1 ≤ k) (hi : k < m) (hq : q m k ≤ (k : Int)) :
    (uEndpoint m k (q m k) < 0 ∧ uEndpoint m k (k:Int) ≤ 0) ∨ UExtra m k := by
  obtain ⟨_, _, neg, atK, _, exc⟩ := u_row m k hm ht hk hi hq
  by_cases h : uSlack m k < 0
  · obtain ⟨rfl, rfl⟩ := exc.mp h
    exact Or.inr u_37_22.2.1
  · have hs : 0 ≤ uSlack m k := Int.le_of_not_gt h
    exact Or.inl ⟨neg, atK.symm ▸ Int.neg_nonpos_of_nonneg hs⟩

#eval checkAll
#print axioms checkAll_verified
#print axioms row_counts
#print axioms checkLC_verified
#print axioms checkU_verified
#print axioms lc_35_17
#print axioms lc_35_18
#print axioms u_37_22
#print axioms lc_base
#print axioms u_base
#print axioms lc_arithmetic_through_35
#print axioms u_arithmetic_through_37

end VWCArithmetic
