import Std
set_option warningAsError true

/-! Natural-number bookkeeping for the fixed-neighbor VWC exchange argument.
This module does not assume that any list of rows actually comes from a graph. -/

namespace VWCCharge

structure Row where
  u : Nat -- double-available pairs
  b : Nat -- bad double-available pairs
  a : Nat -- conflict incidences from good pairs
  A : Nat -- available nonmatching edges

def total {α : Type} (rows : List α) (f : α → Nat) := (rows.map f).sum

theorem total_add {α : Type} (rows : List α) (f g : α → Nat) :
    total rows (fun x => f x + g x) = total rows f + total rows g := by
  induction rows with
  | nil => simp [total]
  | cons x xs ih =>
    change (f x + g x) + total xs (fun y => f y + g y) =
      (f x + total xs f) + (g x + total xs g)
    rw [ih]
    omega

theorem total_mul {α : Type} (rows : List α) (f : α → Nat) (z : Nat) :
    total rows (fun x => z * f x) = z * total rows f := by
  induction rows with
  | nil => simp [total]
  | cons x xs ih =>
    change z * f x + total xs (fun y => z * f y) = z * (f x + total xs f)
    rw [ih, Nat.mul_add]

theorem total_le {α : Type} (rows : List α) (f g : α → Nat)
    (le : ∀ x ∈ rows, f x ≤ g x) : total rows f ≤ total rows g := by
  induction rows with
  | nil => simp [total]
  | cons x xs ih =>
    exact Nat.add_le_add (le x (by simp))
      (ih (fun y hy => le y (List.mem_cons_of_mem x hy)))

def loss (q : Nat) (x : Row) := x.u * (q - x.u) + 2 * x.A
def out (q : Nat) (x : Row) := (x.u - x.b) * (q + x.u - 2)
def bound (r : Nat) (x : Row) := r * x.b + x.a

theorem unpack (q r : Nat) (hq : 2 ≤ q) (x : Row)
    (hu : x.u ≤ q) (hb : x.b ≤ x.u) :
    (2*q - 2) * x.u + bound r x =
      out q x + (x.u * (q - x.u) + (r + (2*q-2) - (q-x.u)) * x.b + x.a) := by
  let v := q - x.u
  let m := r + (2*q-2)
  have hv : v ≤ m := by dsimp [v, m]; omega
  have hd : (q + x.u - 2) + v = 2*q-2 := by dsimp [v]; omega
  have hmu : x.u - x.b + x.b = x.u := Nat.sub_add_cancel hb
  have hm : m - v + v = m := Nat.sub_add_cancel hv
  calc
    (2*q-2) * x.u + bound r x =
        out q x + (v * (x.u - x.b) + m * x.b + x.a) := by
      have aux : (2*q-2) * x.u =
          out q x + v * (x.u - x.b) + (2*q-2) * x.b := by
        rw [← hmu, Nat.mul_add]
        -- Expand only the first multiplicand; x.b remains unchanged.
        have hh : (2*q-2) * (x.u-x.b) =
            (q+x.u-2) * (x.u-x.b) + v * (x.u-x.b) := by
          rw [← hd, Nat.add_mul]
        rw [hh]
        simp only [out, Nat.add_sub_cancel, Nat.mul_comm (x.u-x.b) (q+x.u-2)]
      have hmb : m * x.b = r*x.b + (2*q-2)*x.b := by dsimp [m]; rw [Nat.add_mul]
      rw [aux, hmb]
      simp only [bound]
      omega
    _ = out q x + (x.u * (q-x.u) + (m-v)*x.b + x.a) := by
      have hleft : m * x.b = (m-v)*x.b + v*x.b := by
        conv => lhs; rw [← hm, Nat.add_mul]
      have hright : v*x.u = v*(x.u-x.b)+v*x.b := by
        conv => lhs; rw [← hmu, Nat.mul_add]
      rw [hleft, Nat.mul_comm x.u (q-x.u)]
      change out q x + (v*(x.u-x.b) + ((m-v)*x.b+v*x.b) + x.a) =
          out q x + (v*x.u + (m-v)*x.b + x.a)
      rw [hright]
      omega

theorem pointwise_budget (u v b a A M : Nat) (hM : 1 ≤ M) (hbu : b ≤ u)
    (ha : a ≤ 2*A) (hs : v = 0 → b+a ≤ 2*A) :
    u*v + (M-v)*b + a ≤ M*(u*v+2*A) := by
  by_cases hz : v = 0
  · subst v
    have hap : a ≤ M*a := by
      simpa using (Nat.mul_le_mul_right a hM)
    calc
      u*0 + (M-0)*b + a ≤ M*b+M*a := by simp; omega
      _ = M*(b+a) := (Nat.mul_add M b a).symm
      _ ≤ M*(u*0+2*A) := by simpa using Nat.mul_le_mul_left M (hs rfl)
  · have hv : 1 ≤ v := by omega
    have hub : u ≤ u*v := by simpa using Nat.mul_le_mul_left u hv
    have hb : (M-v)*b ≤ (M-1)*(u*v) :=
      Nat.mul_le_mul (by omega) (Nat.le_trans hbu hub)
    have hMA : 2*A ≤ M*(2*A) := by simpa using Nat.mul_le_mul_right (2*A) hM
    calc
      u*v + (M-v)*b + a ≤ u*v + (M-1)*(u*v) + M*(2*A) :=
        Nat.add_le_add (Nat.add_le_add_left hb _) (Nat.le_trans ha hMA)
      _ = M*(u*v+2*A) := by
        have h : u*v + (M-1)*(u*v) = M*(u*v) := by
          calc
            u*v + (M-1)*(u*v) = ((M-1)+1)*(u*v) := by rw [Nat.add_mul]; simp [Nat.add_comm]
            _ = M*(u*v) := by rw [Nat.sub_add_cancel hM]
        rw [h, Nat.mul_add]

/-- Weighted conclusion once the finite exchange count supplies the aggregate
inequality. All arithmetic here is exact and includes the v=0 budget branch. -/
theorem weighted (q r : Nat) (hq : 2 ≤ q) (rows : List Row)
    (hu : ∀ x ∈ rows, x.u ≤ q)
    (hb : ∀ x ∈ rows, x.b ≤ x.u)
    (ha : ∀ x ∈ rows, x.a ≤ 2*x.A)
    (hs : ∀ x ∈ rows, q-x.u = 0 → x.b+x.a ≤ 2*x.A)
    (swap_count : total rows (out q) ≤ total rows (bound r)) :
    (2*q-2)*total rows Row.u ≤ (r+(2*q-2))*total rows (loss q) := by
  let M := r+(2*q-2)
  have hM : 1 ≤ M := by dsimp [M]; omega
  have fees : (2*q-2)*total rows Row.u + total rows (bound r) ≤
      total rows (out q) + M*total rows (loss q) := by
    rw [← total_mul, ← total_mul, ← total_add, ← total_add]
    apply total_le
    intro x hx
    rw [unpack q r hq x (hu x hx) (hb x hx)]
    exact Nat.add_le_add_left
      (pointwise_budget x.u (q-x.u) x.b x.a x.A M hM
        (hb x hx) (ha x hx) (hs x hx)) _
  change (2*q-2)*total rows Row.u ≤ M*total rows (loss q)
  omega

#print axioms weighted

end VWCCharge
