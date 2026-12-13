import VWCCharge
set_option warningAsError true
set_option maxHeartbeats 1000000

/-!
Case A of the strengthened VWC bound. All weights are integer frequencies
over the SAME finite nonempty list K of neighbor selectors, independent of
the source S. A directed incidence with degree d has N/d hits among N choices.
No random variables or division by truncated naturals are used.

For q >= 7 the three structural cases give the simpler single inequality
4 sum_K b <= 3 N L. Combining it with the fixed-selector exchange count
gives W = (3M+4)/4. The hypotheses Paired and Singles describe the required
edge and singleton incidence lists; constructing these lists from a given
matching is a separate graph-theoretic obligation.
-/

namespace VWCStructuralA
open VWCCharge

structure Arrow where
  degree : Nat
  hits : Nat

def Uniform (N : Nat) (x : Arrow) := 1 ≤ x.degree ∧ x.degree * x.hits = N

theorem hits_le {N : Nat} {x : Arrow} (h : Uniform N x) : x.hits ≤ N := by
  have hle := Nat.mul_le_mul_right x.hits h.1
  rw [Nat.one_mul, h.2] at hle
  exact hle

theorem nonleaf_hits {N : Nat} {x : Arrow} (h : Uniform N x)
    (hd : 2 ≤ x.degree) : 2 * x.hits ≤ N := by
  have le := Nat.mul_le_mul_right x.hits hd
  rw [h.2] at le
  exact le

/-- An edge not joining two leaves has weight at most 3/2. -/
theorem edge_weight {N : Nat} {x y : Arrow} (hx : Uniform N x) (hy : Uniform N y)
    (sep : 2 ≤ x.degree ∨ 2 ≤ y.degree) :
    2 * (x.hits + y.hits) ≤ 3 * N := by
  rcases sep with h | h
  · have a := nonleaf_hits hx h
    have b := hits_le hy
    omega
  · have a := nonleaf_hits hy h
    have b := hits_le hx
    omega

def both (e : Arrow × Arrow) := e.1.hits + e.2.hits
def edgeOK (N : Nat) (e : Arrow × Arrow) :=
  Uniform N e.1 ∧ Uniform N e.2 ∧ (2 ≤ e.1.degree ∨ 2 ≤ e.2.degree)

/-- B incidences are covered by at most A pairs of directed edge entries. -/
def Paired (N A B : Nat) : Prop :=
  ∃ es : List (Arrow × Arrow), es.length ≤ A ∧ B ≤ total es both ∧
    ∀ e ∈ es, edgeOK N e

def isLeaf (x : Arrow) : Bool := decide (x.degree = 1)

/-- The only one-available pair receives hits from at most u directed
neighbors, including at most three leaves. -/
def Singles (N u B : Nat) : Prop :=
  ∃ xs : List Arrow, xs.length ≤ u ∧ B ≤ total xs Arrow.hits ∧
    xs.countP isLeaf ≤ 3 ∧ ∀ x ∈ xs, Uniform N x

theorem paired_bound {N A B : Nat} (h : Paired N A B) : 2*B ≤ 3*(N*A) := by
  obtain ⟨es, hlen, hB, ok⟩ := h
  have hh : 2 * total es both ≤ 3 * (N * es.length) := by
    clear hlen hB
    induction es with
    | nil => simp [total]
    | cons e es ih =>
      have he := ok e (by simp)
      have h₁ := edge_weight he.1 he.2.1 he.2.2
      have h₂ := ih (fun z hz => ok z (List.mem_cons_of_mem e hz))
      change 2 * (e.1.hits + e.2.hits + total es both) ≤ 3 * (N * (es.length+1))
      rw [Nat.mul_succ]
      omega
  have aux := Nat.mul_le_mul_left N hlen
  omega

theorem singles_bound {N u B : Nat} (h : Singles N u B) :
    2*B ≤ N*u + 3*N := by
  obtain ⟨xs, hlen, hB, hleaf, ok⟩ := h
  have hh : 2 * total xs Arrow.hits ≤ N*xs.length + N*xs.countP isLeaf := by
    clear hlen hB hleaf
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      have h₁ := ok x (by simp)
      have h₂ := ih (fun z hz => ok z (List.mem_cons_of_mem x hz))
      change 2 * (x.hits + total xs Arrow.hits) ≤
        N * (xs.length+1) + N * (x :: xs).countP isLeaf
      rw [Nat.mul_succ, List.countP_cons, Nat.mul_add N]
      by_cases h : x.degree = 1
      · have a := hits_le h₁
        have hleaf : isLeaf x = true := by simp [isLeaf,h]
        rw [if_pos hleaf, Nat.mul_one]
        omega
      · have a := h₁.1
        have b := nonleaf_hits h₁ (by omega)
        have hleaf : ¬ isLeaf x = true := by simp [isLeaf,h]
        rw [if_neg hleaf, Nat.mul_zero]
        omega
  have aux := Nat.mul_le_mul_left N hlen
  have aux₂ := Nat.mul_le_mul_left N hleaf
  rw [Nat.mul_comm N 3] at aux₂
  omega

/-- q >= 7 implies u >= 6 when v = 1. This absorbs the three exceptional
leaf neighbors and avoids fractions throughout the proof. -/
theorem three_cases {N A B u v : Nat} (hq : 7 ≤ u+v) (hb : B ≤ N*u)
    (zero : v = 0 → Paired N A B)
    (one : v = 1 → ∃ E F, B ≤ E+F ∧ Paired N A E ∧ Singles N u F) :
    4*B ≤ 3*(N*(u*v + 2*A)) := by
  rw [Nat.mul_add N, Nat.mul_left_comm N 2]
  by_cases hv : v = 0
  · have h := paired_bound (zero hv)
    omega
  by_cases hv₁ : v = 1
  · obtain ⟨E,F,hl,he,hf⟩ := one hv₁
    have ep := paired_bound he
    have fp := singles_bound hf
    have n := Nat.mul_le_mul_left N (show 6 ≤ u by omega)
    rw [Nat.mul_comm N 6] at n
    rw [hv₁, Nat.mul_one]
    omega
  · have n := Nat.mul_le_mul_left (N*u) (show 2 ≤ v by omega)
    rw [Nat.mul_comm (N*u) 2, Nat.mul_assoc N u v] at n
    omega

theorem sum_constant {S : Type} (ss : List S) (c : Nat) :
    total ss (fun _ => c) = ss.length * c := by
  induction ss with
  | nil => simp [total]
  | cons s ss ih =>
    change c + total ss (fun _ => c) = (ss.length+1)*c
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem transpose {S K : Type} (ss : List S) (ks : List K) (f : S → K → Nat) :
    total ss (fun s => total ks (f s)) =
      total ks (fun k => total ss (fun s => f s k)) := by
  induction ss with
  | nil =>
    change 0 = total ks (fun _ => 0)
    rw [sum_constant, Nat.mul_zero]
  | cons s ss ih =>
    change total ks (f s) + total ss (fun x => total ks (f x)) =
      total ks (fun k => f s k + total ss (fun x => f x k))
    rw [ih, total_add]

def spend (q M : Nat) (x : Row) := x.u*(q-x.u) + M*x.b + x.a

/-- A fixed choice of neighbors. The aggregate swap premise can be obtained
from the tagged-target counting layer. -/
theorem fixed {S : Type} (ss : List S) (row : S → Row)
    (q r : Nat) (hq : 2 ≤ q)
    (bounds : ∀ s ∈ ss, (row s).u ≤ q ∧ (row s).b ≤ (row s).u)
    (swap : total ss (fun s => out q (row s)) ≤ total ss (fun s => bound r (row s))) :
    (2*q-2)*total ss (fun s => (row s).u) ≤
    total ss (fun s => spend q (r+(2*q-2)) (row s)) := by
  let M := r+(2*q-2)
  have h : (2*q-2)*total ss (fun s => (row s).u) +
      total ss (fun s => bound r (row s)) ≤
    total ss (fun s => out q (row s)) + total ss (fun s => spend q M (row s)) := by
    rw [← total_mul, ← total_add, ← total_add]
    apply total_le
    intro s hs
    rw [unpack q r hq (row s) (bounds s hs).1 (bounds s hs).2]
    have le := Nat.mul_le_mul_right (row s).b (Nat.sub_le M (q-(row s).u))
    dsimp [spend, M] at *
    omega
  dsimp [M] at h
  omega

/-- Aggregate one source over all equally weighted neighbor selectors. -/
theorem selector_budget {K : Type} (ks : List K) (row : K → Row)
    (q M u A : Nat) (hq : 7 ≤ q) (hu : u ≤ q)
    (bounds : ∀ k ∈ ks, (row k).u = u ∧ (row k).b ≤ u ∧ (row k).a ≤ 2*A)
    (zero : q-u = 0 → Paired ks.length A (total ks (fun k => (row k).b)))
    (one : q-u = 1 → ∃ E F, total ks (fun k => (row k).b) ≤ E+F ∧
      Paired ks.length A E ∧ Singles ks.length u F) :
    4 * total ks (fun k => spend q M (row k)) ≤
      (3*M+4)*(ks.length*(u*(q-u)+2*A)) := by
  have hb := total_le ks (fun k => (row k).b) (fun _ => u)
    (fun k h => (bounds k h).2.1)
  rw [sum_constant] at hb
  have hB := three_cases (N:=ks.length) (u:=u) (v:=q-u) (A:=A)
    (by omega) hb zero one
  have hA := total_le ks (fun k => (row k).a) (fun _ => 2*A)
    (fun k h => (bounds k h).2.2)
  rw [sum_constant] at hA
  have hT := total_le ks (fun k => spend q M (row k))
    (fun k => (u*(q-u) + M*(row k).b) + (row k).a)
    (fun k h => by simp only [spend, (bounds k h).1, Nat.le_refl])
  rw [total_add, total_add, sum_constant, total_mul] at hT
  have hMB := Nat.mul_le_mul_left M hB
  rw [Nat.mul_left_comm M 4, Nat.mul_left_comm M 3] at hMB
  rw [Nat.add_mul, Nat.mul_assoc 3]
  have hL : ks.length*(u*(q-u)+2*A) = ks.length*(u*(q-u)) + ks.length*(2*A) :=
    Nat.mul_add _ _ _
  have hLinear := congrArg (fun n => 4*n) hL
  omega

/-- Conditional Case A conclusion, including transposition of the selector
and source sums and cancellation of the nonzero number of selectors. The
statistics u and A do not depend on the selector. Here M = r + (2q-2). -/
theorem caseA {S K : Type} (ss : List S) (ks : List K) (row : S → K → Row)
    (q r : Nat) (u A : S → Nat) (hq : 7 ≤ q) (hn : 0 < ks.length)
    (hu : ∀ s ∈ ss, u s ≤ q)
    (bounds : ∀ s ∈ ss, ∀ k ∈ ks, (row s k).u = u s ∧
      (row s k).b ≤ u s ∧ (row s k).a ≤ 2*A s)
    (zero : ∀ s ∈ ss, q-u s = 0 →
      Paired ks.length (A s) (total ks (fun k => (row s k).b)))
    (one : ∀ s ∈ ss, q-u s = 1 →
      ∃ E F, total ks (fun k => (row s k).b) ≤ E+F ∧
        Paired ks.length (A s) E ∧ Singles ks.length (u s) F)
    (swap : ∀ k ∈ ks, total ss (fun s => out q (row s k)) ≤
      total ss (fun s => bound r (row s k))) :
    4*((2*q-2)*total ss u) ≤
      (3*(r+(2*q-2))+4)*total ss (fun s => u s*(q-u s)+2*A s) := by
  let M := r+(2*q-2)
  let F := fun s k => spend q M (row s k)
  let L := fun s => u s*(q-u s)+2*A s
  have h₁ : ks.length*((2*q-2)*total ss u) ≤
      total ks (fun k => total ss (fun s => F s k)) := by
    rw [← sum_constant]
    apply total_le
    intro k hk
    have hu' : total ss u ≤ total ss (fun s => (row s k).u) :=
      total_le ss _ _ (fun s hs => Nat.le_of_eq (bounds s hs k hk).1.symm)
    apply Nat.le_trans (Nat.mul_le_mul_left (2*q-2) hu')
    apply fixed ss (fun s => row s k) q r (by omega) _ (swap k hk)
    intro s hs
    have b := bounds s hs k hk
    rw [b.1]
    exact ⟨hu s hs, b.2.1⟩
  rw [← transpose ss ks F] at h₁
  have h₂ : 4 * total ss (fun s => total ks (F s)) ≤
      (3*M+4)*(ks.length*total ss L) := by
    rw [← total_mul ss L, ← total_mul, ← total_mul]
    apply total_le
    intro s hs
    exact selector_budget ks (row s) q M (u s) (A s) hq (hu s hs)
      (bounds s hs) (zero s hs) (one s hs)
  have h₃ := Nat.le_trans (Nat.mul_le_mul_left 4 h₁) h₂
  rw [Nat.mul_left_comm 4 ks.length, Nat.mul_left_comm (3*M+4) ks.length] at h₃
  exact Nat.le_of_mul_le_mul_left h₃ hn

#print axioms edge_weight
#print axioms singles_bound
#print axioms three_cases
#print axioms selector_budget
#print axioms caseA
end VWCStructuralA
