import VWCGraphAssembly
import VWCPairStats
set_option warningAsError true

/-! Finite matching counts used by the geometric exchange budget. -/
namespace VWCGraph
open VWCForward VWCCharge VWCMaximal VWCPairStats

variable {V : Type} [DecidableEq V] {verts S D : List V}
  {pairs : List (V × V)} {j : V × V → V × V}
  {adj : V → V → Prop} [DecidableRel adj] {r : Nat} {i : V × V}

/-- Neighbor endpoints can occur in the stored matching in either order. -/
def Neighbors (pairs : List (V × V)) (j : V × V → V × V) : Prop :=
  ∀ i ∈ pairs, j i ∈ pairs ∨ (j i).swap ∈ pairs

def emptyPairs (pairs : List (V × V)) (S : List V) :=
  pairs.filter (fun p => decide (p.1 ∉ S ∧ p.2 ∉ S))

omit [DecidableRel adj] in
theorem mem_empty : i ∈ emptyPairs pairs S ↔
    i ∈ pairs ∧ i.1 ∉ S ∧ i.2 ∉ S := by
  rw [emptyPairs, List.mem_filter, decide_eq_true_eq]

omit [DecidableRel adj] in
theorem mem_both : i ∈ both D pairs ↔ i ∈ pairs ∧ i.1 ∈ D ∧ i.2 ∈ D := by
  rw [both, List.mem_filter, decide_eq_true_eq]

/-- Occupied pairs contribute one selected vertex each, all others zero. -/
theorem empty_length (g : Setup adj verts pairs j)
    (once : ∀ v, pairs.countP (face v) = 1) (hs : S ∈ rank adj verts r) :
    (emptyPairs pairs S).length = pairs.length - r := by
  let test := fun p : V × V => decide (p.1 ∉ S ∧ p.2 ∉ S)
  have aux : ∀ p ∈ pairs, pairCount S p + (if test p then 1 else 0) = 1 := by
    intro p hp
    have cap : pairCount S p ≤ 1 := at_most_one adj (row_nodup g.allVerts hs)
      (mem_rank.mp hs).2.2 (g.tags p hp).matched_i
    by_cases h : p.1 ∉ S ∧ p.2 ∉ S
    · have z : pairCount S p = 0 := List.countP_eq_zero.mpr (by
        intro v hv f
        rcases (face_iff v p).mp f with e | e
        · exact h.1 (e ▸ hv)
        · exact h.2 (e ▸ hv))
      simp [test,h,z]
    · have pos : 0 < pairCount S p := by
        apply List.countP_pos_iff.mpr
        by_cases f : p.1 ∈ S
        · exact ⟨p.1,f,(face_iff _ _).mpr (.inl rfl)⟩
        · have m : p.2 ∈ S := by
            exact Classical.byContradiction (fun miss => h ⟨f,miss⟩)
          exact ⟨p.2,m,(face_iff _ _).mpr (.inr rfl)⟩
      have one : pairCount S p = 1 := by omega
      simp [test,h,one]
  have full : total pairs (fun p => pairCount S p + if test p then 1 else 0) =
      total pairs (fun _ => 1) :=
    Nat.le_antisymm
      (total_le pairs _ _ (fun p h => Nat.le_of_eq (aux p h)))
      (total_le pairs _ _ (fun p h => Nat.le_of_eq (aux p h).symm))
  rw [total_add, total_pair S pairs (fun v _ => once v), VWCEdgeCount.count_indicator,
    List.countP_eq_length_filter, VWCIntegrated.total_const, Nat.mul_one,
    (mem_rank.mp hs).2.1] at full
  change r + (emptyPairs pairs S).length = pairs.length at full
  omega

theorem both_empty (u : Universe verts) :
    both (avail adj verts S) pairs ⊆ emptyPairs pairs S := by
  intro p hp
  obtain ⟨m,x,y⟩ := mem_both.mp hp
  have en : Enumeration adj S (avail adj verts S) := avail_spec u
  exact mem_empty.mpr ⟨m,((en.spec _).mp x).outside,((en.spec _).mp y).outside⟩

theorem double_le (g : Setup adj verts pairs j)
    (once : ∀ v, pairs.countP (face v) = 1) (hs : S ∈ rank adj verts r) :
    (both (avail adj verts S) pairs).length ≤ pairs.length - r := by
  rw [← empty_length g once hs]
  exact VWCInverse.length_le_of_inclusion _ _ (List.filter_sublist.nodup g.distinct)
    (fun _ h => both_empty g.allVerts h)

/-- At saturation every unoccupied matching edge has two available endpoints. -/
theorem saturated (g : Setup adj verts pairs j)
    (once : ∀ v, pairs.countP (face v) = 1) (hs : S ∈ rank adj verts r)
    (full : pairs.length-r-(both (avail adj verts S) pairs).length = 0) :
    emptyPairs pairs S ⊆ both (avail adj verts S) pairs := by
  intro p hp
  by_cases h : p ∈ both (avail adj verts S) pairs
  · exact h
  · have nd := List.nodup_cons.mpr ⟨h,List.filter_sublist.nodup g.distinct⟩
    have le := VWCInverse.length_le_of_inclusion _ (emptyPairs pairs S) nd (by
      intro x hx
      rcases List.mem_cons.mp hx with eq | m
      · exact eq.symm ▸ hp
      · exact both_empty g.allVerts m)
    rw [List.length_cons, empty_length g once hs] at le
    omega

/-- When all empty pairs are double, the neighbor j of a bad tag is
unoccupied and therefore contributes a specific conflict at i. -/
theorem bad_cost (g : Setup adj verts pairs j) (near : Neighbors pairs j)
    (once : ∀ v, pairs.countP (face v) = 1) (hs : S ∈ rank adj verts r)
    (full : pairs.length-r-(both (avail adj verts S) pairs).length = 0)
    (hi : i ∈ bad (avail adj verts S) pairs j S) : 1 ≤ cost adj verts S i := by
  obtain ⟨⟨m,_⟩,n₀,n₁⟩ := mem_bad.mp hi
  have sat := saturated g once hs full
  have d : (j i).2 ∈ avail adj verts S := by
    rcases near i m with hj | hj
    · exact (mem_both.mp (sat (mem_empty.mpr ⟨hj,n₀,n₁⟩))).2.2
    · exact (mem_both.mp (sat (mem_empty.mpr ⟨hj,n₁,n₀⟩))).2.1
  have en : Enumeration adj S (avail adj verts S) := avail_spec g.allVerts
  have tag := g.tags i m
  have w : (j i).2 ∈ conflicts adj (avail adj verts S) i.1 i.2 :=
    (mem_conflicts en).mpr
      ⟨⟨tag.disjoint.2.2.2.symm,tag.disjoint.2.1.symm,(en.spec _).mp d⟩,tag.edge⟩
  exact List.length_pos_of_mem w

#print axioms empty_length
#print axioms double_le
#print axioms saturated
#print axioms bad_cost
end VWCGraph
