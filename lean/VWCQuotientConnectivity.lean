import VWCQuotientFan
set_option warningAsError true
namespace VWCQuotientConnectivity
open VWCForward VWCGraph VWCQuotientFan
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V} {pairs : List (V×V)} {j : V×V → V×V}

/-- Standard finite connectivity in cut form, on matching pairs. -/
def Connected (adj : V → V → Prop) [DecidableRel adj] (pairs : List (V×V)) : Prop :=
  ∀ xs : List (V×V), xs.Nodup → xs ⊆ pairs → 0 < xs.length → xs.length < pairs.length →
    ∃ p ∈ xs, ∃ t ∈ ng adj pairs p, t ∉ xs

theorem wide (C : Connected adj pairs) (g : Simple adj) (hsize : 3 ≤ pairs.length)
    {p t : V×V} (hp : p ∈ pairs) (ht : t ∈ ng adj pairs p) :
    2 ≤ (ng adj pairs p).length ∨ 2 ≤ (ng adj pairs t).length := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨tm,ne,join⟩ := mem_ng.mp ht
  have hpN : p ∈ ng adj pairs t := mem_ng.mpr ⟨hp,fun e => ne e.symm,joined_comm g join⟩
  have pp : 0 < (ng adj pairs p).length := List.length_pos_of_mem ht
  have tt : 0 < (ng adj pairs t).length := List.length_pos_of_mem hpN
  have pl : (ng adj pairs p).length = 1 := by omega
  have tl : (ng adj pairs t).length = 1 := by omega
  obtain ⟨p',peq⟩ := List.length_eq_one_iff.mp pl
  obtain ⟨t',teq⟩ := List.length_eq_one_iff.mp tl
  have pe : ng adj pairs p = [t] := by
    have e := List.mem_singleton.mp (peq ▸ ht)
    exact e.symm ▸ peq
  have te : ng adj pairs t = [p] := by
    have e := List.mem_singleton.mp (teq ▸ hpN)
    exact e.symm ▸ teq
  obtain ⟨a,ha,b,hb,out⟩ := C [p,t] (by simp [show p ≠ t from fun e => ne e.symm])
    (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv;
        rcases hv with rfl | rfl <;> assumption)
    (by simp) (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · rw [pe] at hb
    exact out (by simp [List.mem_singleton.mp hb])
  · rw [te] at hb
    exact out (by simp [List.mem_singleton.mp hb])

theorem has_neighbor (g : Setup adj verts pairs j) (near : Neighbors pairs j)
    {p : V×V} (hp : p ∈ pairs) : 0 < (ng adj pairs p).length := by
  have t := g.tags p hp
  have e : joined adj p (j p) := by
    rcases t.edge with e | e
    · exact .inr (.inl (g.graph.symm e))
    · exact .inr (.inr (.inr (g.graph.symm e)))
  rcases near p hp with h | h
  · have ne : j p ≠ p := fun eq => t.disjoint.1 (congrArg Prod.fst eq).symm
    exact List.length_pos_of_mem (mem_ng.mpr ⟨h,ne,e⟩)
  · have ne : (j p).swap ≠ p := fun eq => t.disjoint.2.1 (congrArg Prod.fst eq).symm
    have e' : joined adj p (j p).swap := by
      rcases t.edge with e | e
      · exact .inl (g.graph.symm e)
      · exact .inr (.inr (.inl (g.graph.symm e)))
    exact List.length_pos_of_mem (mem_ng.mpr ⟨h,ne,e'⟩)

/-- The usual cut characterization of vertex connectivity. -/
def VertexConnected (adj : V → V → Prop) (verts : List V) : Prop :=
  ∀ xs : List V, (∃ v ∈ xs, v ∈ verts) → (∃ w ∈ verts, w ∉ xs) →
    ∃ v ∈ xs, ∃ w, w ∉ xs ∧ adj v w

omit [DecidableEq V] in
theorem mem_ends {xs : List (V×V)} {x : V} :
    x ∈ VWCGraph.ends xs ↔ ∃ p ∈ xs, VWCLeafShape.InPair p x := by
  simp [VWCGraph.ends,VWCLeafShape.InPair]

/-- Connectivity of a graph carries over after contracting each matching
edge. Construct the vertex cut from any hypothetical quotient cut. -/
theorem contract_connected (u : Universe verts) (nd : pairs.Nodup)
    (once : ∀ v, pairs.countP (VWCMaximal.face v)=1)
    (h : VertexConnected adj verts) : Connected adj pairs := by
  intro xs _ sub nonempty proper
  obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp nonempty
  have outside : ∃ t ∈ pairs, t ∉ xs := by
    classical
    apply Classical.byContradiction
    intro no
    have incl : ∀ t ∈ pairs, t ∈ xs := by
      intro t ht
      by_cases inside : t ∈ xs
      · exact inside
      · exact False.elim (no ⟨t,ht,inside⟩)
    have bad := VWCInverse.length_le_of_inclusion pairs xs nd incl
    omega
  obtain ⟨t,ht,to⟩ := outside
  have pout : t.1 ∉ VWCGraph.ends xs := by
    intro hm
    obtain ⟨p',hx,he⟩ := mem_ends.mp hm
    have e := VWCGraphCounts.common_pair pairs once t.1 t p' ht (sub hx) (.inl rfl) he
    exact to (e.symm ▸ hx)
  obtain ⟨x,hx,y,hy,e⟩ := h (VWCGraph.ends xs)
    ⟨p.1,mem_ends.mpr ⟨p,hp,.inl rfl⟩,u.full _⟩ ⟨t.1,u.full _,pout⟩
  obtain ⟨px,hpx,xx⟩ := mem_ends.mp hx
  obtain ⟨qy,hqy,yy⟩ := VWCGraphSetup.vertex_pair pairs once y
  have out' : qy ∉ xs := fun m => hy (mem_ends.mpr ⟨qy,m,yy⟩)
  have ne : qy ≠ px := fun eq => out' (eq.symm ▸ hpx)
  exact ⟨px,hpx,qy,mem_ng.mpr ⟨hqy,ne,edge_joins xx yy e⟩,out'⟩

#print axioms contract_connected
#print axioms wide
#print axioms has_neighbor
end VWCQuotientConnectivity
