import VWCGraphTags
set_option warningAsError true

/-!
Assembly of rank enumeration, forward swaps, reverse keys and the incidence
bound. The only remaining numerical premises of graph_bound are local to
one selection. They are *not* estimates for the sum of the exchanges.
-/

namespace VWCGraph
open VWCForward VWCCharge

variable {V : Type} [DecidableEq V] {verts S : List V}
  {pairs : List (V × V)} {j : V × V → V × V}
  {adj : V → V → Prop} [DecidableRel adj] {r : Nat}

/-- Row statistics at the selected set S. A is the number of nonmatching
edges between its available vertices. -/
def stats (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (pairs : List (V × V)) (j : V × V → V × V) (A : List V → Nat) (S : List V) : Row :=
  let D := avail adj verts S
  ⟨(both D pairs).length, (bad D pairs j S).length,
   total (good D pairs j S) (cost adj verts S), A S⟩

theorem good_length (A : List V → Nat) :
    (good (avail adj verts S) pairs j S).length =
      (stats adj verts pairs j A S).u - (stats adj verts pairs j A S).b := by
  simp only [stats]
  rw [← split_tags (avail adj verts S) S pairs j, Nat.add_sub_cancel]

theorem column_length (A : List V → Nat) :
    (columns adj verts pairs j S).length = (stats adj verts pairs j A S).b := by
  rw [columns, List.length_map]; rfl

theorem bad_le_double (A : List V → Nat) :
    (stats adj verts pairs j A S).b ≤ (stats adj verts pairs j A S).u :=
  List.length_filter_le _ _

/-- All forward obligations for a concrete row, including the lower bound
derived by deletion and filtering. -/
theorem row_bound (g : Setup adj verts pairs j) (hs : S ∈ rank adj verts r) :
    (good (avail adj verts S) pairs j S).length * ((avail adj verts S).length - 2) ≤
      ((rank adj verts r).flatMap (columns adj verts pairs j)).countP
        (related adj verts pairs j S) +
      total (good (avail adj verts S) pairs j S) (cost adj verts S) := by
  apply VWCIntegrated.row_budget _ (outputs adj verts j S)
    (cost adj verts S) _ _ _ _ _ (Nat.le_refl _) (row_outputs_nodup g)
  · intro t ht
    have h : related adj verts pairs j S t := decide_eq_true ht
    exact ⟨(incident g hs h).1, h⟩
  · intro i hi
    rw [← output_supply g hs hi, Nat.add_sub_cancel]
    exact Nat.le_refl _

/-- From the actual finite graph to the corrected extension inequality.
No arbitrary swap relation, arrangement of tags, target pool, source counts
or inverse-cardinality premise remains to be supplied. -/
theorem graph_bound (g : Setup adj verts pairs j) (q r : Nat) (hq : 2 ≤ q)
    (A : List V → Nat) (C : Row → Nat)
    (localData : ∀ s ∈ rank adj verts r,
      let x := stats adj verts pairs j A s
      (avail adj verts s).length = q + x.u ∧ x.u ≤ q ∧ x.a ≤ 2*x.A ∧
      (q-x.u = 0 → x.b+x.a ≤ 2*x.A) ∧
      C x + 2*x.u + 2*x.A = (q+x.u)*(q+x.u-1)) :
    let rows := (rank adj verts r).map (stats adj verts pairs j A)
    (r+(2*q-2))*total rows C + (2*q-2)*total rows Row.u ≤
      (r+(2*q-2))*total rows (fun x => (q-1)*(q+3*x.u)) := by
  refine VWCIntegrated.corrected_of_enumeration (rank adj verts r)
    (columns adj verts pairs j) (related adj verts pairs j) (stats adj verts pairs j A)
    (fun s => good (avail adj verts s) pairs j s) (outputs adj verts j)
    (cost adj verts) q r hq (audit g r)
    (fun _ _ => Nat.le_of_eq (column_length A)) (fun _ _ => good_length A)
    ?_ (fun _ _ => Nat.le_refl _) (fun _ _ => row_outputs_nodup g)
    ?_ C ?_ ?_ ?_ ?_ ?_
  · intro s hs i hi
    rw [← (localData s hs).1, ← output_supply g hs hi, Nat.add_sub_cancel]
    exact Nat.le_refl _
  · intro s hs t ht
    have h : related adj verts pairs j s t := decide_eq_true ht
    exact ⟨(incident g hs h).1,h⟩
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact (localData s hs).2.1
  · intro x hx
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    exact bad_le_double A
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact (localData s hs).2.2.1
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact (localData s hs).2.2.2.1
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact (localData s hs).2.2.2.2

#print axioms row_bound
#print axioms graph_bound

end VWCGraph
