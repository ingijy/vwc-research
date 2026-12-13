import VWCCharge
set_option warningAsError true

namespace VWCExtension
open VWCCharge

/-- Exact slack identity for ordered two-point extensions. The premise says
that from all ordered distinct available pairs we omit two orders of each
available matching or nonmatching edge. -/
theorem identity (q u A C : Nat) (hq : 1 ≤ q) (hu : u ≤ q)
    (count : C + 2*u + 2*A = (q+u)*(q+u-1)) :
    C + (u*(q-u)+2*A) = (q-1)*(q+3*u) := by
  have eh1 : q+u-1 = q-1+u := by omega
  have eq1 : q*u = (q-1)*u+u := by
    conv => lhs; rw [← Nat.sub_add_cancel hq, Nat.add_mul, Nat.one_mul]
  have eq2 : u*(q-u)+u*u=q*u := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hu, Nat.mul_comm u q]
  have eq3 : (q+u)*(q+u-1) = q*(q-1)+u*(q-1)+q*u+u*u := by
    rw [eh1, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    omega
  have eq4 : (q-1)*(q+3*u)=q*(q-1)+3*((q-1)*u) := by
    rw [Nat.mul_add, Nat.mul_comm (q-1) q]
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (q-1) 3, Nat.mul_assoc]
  rw [eq3, Nat.mul_comm u (q-1)] at count
  rw [eq4]
  omega

/-- Clear denominators in the strengthened extension-count bound, combining
the two-point identity and the formalized weighted exchange arithmetic.
This statement stays valid even for an empty population of source sets. -/
theorem corrected_bound (q r : Nat) (hq : 2 ≤ q) (rows : List Row)
    (C : Row → Nat)
    (hu : ∀ x ∈ rows, x.u ≤ q)
    (hb : ∀ x ∈ rows, x.b ≤ x.u)
    (ha : ∀ x ∈ rows, x.a ≤ 2*x.A)
    (hs : ∀ x ∈ rows, q-x.u = 0 → x.b+x.a ≤ 2*x.A)
    (swap_count : total rows (out q) ≤ total rows (bound r))
    (counts : ∀ x ∈ rows, C x+2*x.u+2*x.A = (q+x.u)*(q+x.u-1)) :
    (r+(2*q-2))*total rows C + (2*q-2)*total rows Row.u ≤
      (r+(2*q-2))*total rows (fun x => (q-1)*(q+3*x.u)) := by
  have hc : total rows (fun x => C x + loss q x) ≤
      total rows (fun x => (q-1)*(q+3*x.u)) := by
    apply total_le
    intro x hx
    exact Nat.le_of_eq (identity q x.u x.A (C x) (by omega) (hu x hx) (counts x hx))
  rw [total_add] at hc
  let M := r+(2*q-2)
  have hmul := Nat.mul_le_mul_left M hc
  rw [Nat.mul_add] at hmul
  have h := weighted q r hq rows hu hb ha hs swap_count
  change (2*q-2)*total rows Row.u ≤ M*total rows (loss q) at h
  change M*total rows C + (2*q-2)*total rows Row.u ≤
      M*total rows (fun x => (q-1)*(q+3*x.u))
  omega

#print axioms corrected_bound

end VWCExtension
