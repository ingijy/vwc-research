import VWCRankCount
set_option warningAsError true

namespace VWCEdgeCount
open VWCCharge

def directed {V : Type} (vs : List V) (P : V → V → Bool) : Nat :=
  total vs (fun x => vs.countP (P x))

def undirected {V : Type} (P : V → V → Bool) : List V → Nat
  | [] => 0
  | x::xs => xs.countP (P x) + undirected P xs

theorem count_indicator {α : Type} (xs : List α) (p : α → Bool) :
    total xs (fun x => if p x then 1 else 0) = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((if p x then 1 else 0) + total xs (fun x => if p x then 1 else 0)) =
      (x::xs).countP p
    rw [List.countP_cons, ih, Nat.add_comm]

theorem directed_twice {V : Type} (vs : List V) (P : V → V → Bool)
    (sym : ∀ x y, P x y = P y x) (diag : ∀ x, P x x = false) :
    directed vs P = 2*undirected P vs := by
  induction vs with
  | nil => rfl
  | cons a xs ih =>
    have mapFn : (fun x => (a::xs).countP (P x)) =
        (fun x => xs.countP (P x) + if P a x then 1 else 0) := by
      funext x
      rw [List.countP_cons, sym x a]
    unfold directed at *
    change (a::xs).countP (P a) + total xs (fun x => (a::xs).countP (P x)) =
      2*(xs.countP (P a) + undirected P xs)
    rw [List.countP_cons, diag, mapFn, total_add, ih, count_indicator, Nat.mul_add]
    simp
    omega

theorem partition {V : Type} (vs : List V) (P B : V → V → Bool) :
    directed vs (fun x y => P x y && B x y) +
      directed vs (fun x y => P x y && ! B x y) = directed vs P := by
  unfold directed
  rw [← total_add]
  apply congrArg (total vs)
  funext x
  induction vs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.countP_cons]
    cases pp : P x y <;> cases bb : B x y <;> simp_all <;> omega

theorem distinct_count {V : Type} [DecidableEq V] (vs : List V) (nd : vs.Nodup) :
    directed vs (fun x y => decide (y ≠ x)) = vs.length*(vs.length-1) := by
  have each : ∀ x ∈ vs, vs.countP (fun y => decide (y ≠ x)) = vs.length-1 := by
    intro x hm
    rw [List.countP_eq_length_filter, ← List.length_erase_of_mem hm]
    apply List.Perm.length_eq
    apply VWCRankCount.perm_of_unique_members (List.filter_sublist.nodup nd) (nd.erase x)
    intro y
    rw [VWCRankCount.mem_remove nd, List.mem_filter, decide_eq_true_eq]
    exact and_comm
  unfold directed
  have le := VWCCharge.total_le vs
    (fun x => vs.countP (fun y => decide (y ≠ x))) (fun _ => vs.length-1)
    (fun x hx => Nat.le_of_eq (each x hx))
  have ge := VWCCharge.total_le vs (fun _ => vs.length-1)
    (fun x => vs.countP (fun y => decide (y ≠ x)))
    (fun x hx => Nat.le_of_eq (each x hx).symm)
  rw [Nat.le_antisymm le ge, VWCIntegrated.total_const]

/-- Exclude the two orientations of every edge in the available vertex list. -/
theorem ordered_plus_edges {V : Type} [DecidableEq V] (vs : List V) (nd : vs.Nodup)
    (P : V → V → Bool) (sym : ∀ x y, P x y = P y x) (diag : ∀ x, P x x = false) :
    directed vs (fun x y => decide (y ≠ x) && ! P x y) + 2*undirected P vs =
      vs.length*(vs.length-1) := by
  have h := partition vs (fun x y => decide (y ≠ x)) P
  have L : (fun x y => decide (y ≠ x) && P x y) = P := by
    funext x y
    by_cases e : y = x
    · subst y; simp [diag]
    · simp [e]
  rw [L, distinct_count vs nd, directed_twice vs P sym diag, Nat.add_comm] at h
  exact h

/-- Split ordered edge counts into matching edges and nonmatching edges.
If exactly u matching edges have both endpoints in the list, this is the
per-row exact identity consumed by the integrated theorem. -/
theorem matching_identity {V : Type} [DecidableEq V] (vs : List V) (nd : vs.Nodup)
    (P M : V → V → Bool)
    (symP : ∀ x y, P x y = P y x) (diagP : ∀ x, P x x = false)
    (symM : ∀ x y, M x y = M y x)
    (matched : ∀ x y, M x y = true → P x y = true) :
    directed vs (fun x y => decide (y ≠ x) && ! P x y) +
      2*undirected M vs + 2*undirected (fun x y => P x y && !M x y) vs =
      vs.length*(vs.length-1) := by
  have h := partition vs P M
  have hm : (fun x y => P x y && M x y) = M := by
    funext x y
    cases e : M x y with
    | false => simp [e]
    | true => simp [e, matched x y e]
  have mm : ∀ x, M x x = false := by
    intro x
    cases e : M x x with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion ((diagP x).symm.trans (matched x x e)))
  have rr : ∀ x y, (P x y && !M x y) = (P y x && !M y x) := by
    intro x y
    rw [symP x y, symM x y]
  have rd : ∀ x, (P x x && !M x x) = false := by simp [diagP]
  rw [hm, directed_twice vs M symM mm,
      directed_twice vs (fun x y => P x y && !M x y) rr rd,
      directed_twice vs P symP diagP] at h
  have last := ordered_plus_edges vs nd P symP diagP
  omega

#print axioms matching_identity
end VWCEdgeCount
