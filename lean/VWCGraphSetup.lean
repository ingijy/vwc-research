import VWCGraphCounts
set_option warningAsError true
namespace VWCGraphSetup
open VWCForward VWCGraph
variable {V : Type} [DecidableEq V] {adj : V → V → Prop}
variable {verts : List V} {pairs : List (V × V)} {i : V × V}

theorem vertex_pair (pairs : List (V×V))
    (cover : ∀ v, pairs.countP (VWCMaximal.face v) = 1) (v : V) :
    ∃ p ∈ pairs, v = p.1 ∨ v = p.2 := by
  have h := cover v
  rw [List.countP_eq_length_filter] at h
  have pos : 0 < (pairs.filter (VWCMaximal.face v)).length := by omega
  obtain ⟨p, hp⟩ := List.length_pos_iff_exists_mem.mp pos
  have hpf := List.mem_filter.mp hp
  exact ⟨p,hpf.1,(VWCMaximal.face_iff v p).mp hpf.2⟩

theorem disjoint_of_ne (cover : ∀ v, pairs.countP (VWCMaximal.face v) = 1)
    {p t : V×V} (hp : p ∈ pairs) (ht : t ∈ pairs) (ne : p ≠ t) :
    p.1 ≠ t.1 ∧ p.1 ≠ t.2 ∧ p.2 ≠ t.1 ∧ p.2 ≠ t.2 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e; exact ne (VWCGraphCounts.common_pair pairs cover p.1 p t hp ht (.inl rfl) (.inl e))
  · intro e; exact ne (VWCGraphCounts.common_pair pairs cover p.1 p t hp ht (.inl rfl) (.inr e))
  · intro e; exact ne (VWCGraphCounts.common_pair pairs cover p.2 p t hp ht (.inr rfl) (.inl e))
  · intro e; exact ne (VWCGraphCounts.common_pair pairs cover p.2 p t hp ht (.inr rfl) (.inr e))

theorem oriented_neighbor (g : Simple adj)
    (cover : ∀ v, pairs.countP (VWCMaximal.face v) = 1)
    (matched : ∀ p ∈ pairs, adj p.1 p.2)
    (hi : i ∈ pairs)
    (external : ∃ v, v ≠ i.1 ∧ v ≠ i.2 ∧ (adj v i.1 ∨ adj v i.2)) :
    ∃ p : V×V, (p ∈ pairs ∨ p.swap ∈ pairs) ∧
      Tag adj i.1 i.2 p.1 p.2 := by
  obtain ⟨v, v0,v1, ve⟩ := external
  obtain ⟨p, hp, v_p⟩ := vertex_pair pairs cover v
  have ne : i ≠ p := by
    intro e
    subst p
    exact v_p.elim v0 v1
  obtain ⟨a,b,c,d⟩ := disjoint_of_ne cover hi hp ne
  rcases v_p with e | e
  · subst v
    exact ⟨p.swap,Or.inr (by cases p; exact hp),
      matched i hi,g.symm (matched p hp),⟨b,a,d,c⟩,ve⟩
  · subst v
    exact ⟨p,Or.inl hp,matched i hi,matched p hp,⟨a,b,c,d⟩,ve⟩

/-- Obtain fixed neighboring pairs before the rank set is considered.
The external-edge premise holds after isolated matching edges are removed. -/
theorem exists_setup (uv : Universe verts) (g : Simple adj)
    (nd : pairs.Nodup) (cover : ∀ v, pairs.countP (VWCMaximal.face v) = 1)
    (matched : ∀ p ∈ pairs, adj p.1 p.2)
    (external : ∀ i ∈ pairs, ∃ v, v ≠ i.1 ∧ v ≠ i.2 ∧ (adj v i.1 ∨ adj v i.2)) :
    ∃ j : V×V → V×V, Setup adj verts pairs j ∧
      (∀ i ∈ pairs, j i ∈ pairs ∨ (j i).swap ∈ pairs) := by
  let f := fun i (hi : i ∈ pairs) => oriented_neighbor g cover matched hi (external i hi)
  let j : V×V → V×V := fun i =>
    if h : i ∈ pairs then Classical.choose (f i h) else i
  have spec : ∀ i ∈ pairs, (j i ∈ pairs ∨ (j i).swap ∈ pairs) ∧
      Tag adj i.1 i.2 (j i).1 (j i).2 := by
    intro i h
    simpa [j,h] using Classical.choose_spec (f i h)
  exact ⟨j, ⟨uv,g,nd,fun i hi => (spec i hi).2⟩,fun i hi => (spec i hi).1⟩

#print axioms exists_setup

end VWCGraphSetup
