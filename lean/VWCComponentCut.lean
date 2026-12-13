import VWCQuotientConnectivity
set_option warningAsError true

namespace VWCComponentCut
open VWCForward VWCGraph VWCQuotientConnectivity
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V} {pairs : List (V×V)}

structure Split (adj : V → V → Prop) (verts L R : List V) : Prop where
  lnodup : L.Nodup
  rnodup : R.Nodup
  lpos : 0 < L.length
  rpos : 0 < R.length
  partition : verts.Perm (L++R)
  disjoint : ∀ x ∈ L, x ∉ R
  cross : ∀ x ∈ L, ∀ y ∈ R, ¬adj x y

omit [DecidableRel adj] in
theorem disconnected_cut (verts : List V) (nd : verts.Nodup)
    (notConn : ¬ VertexConnected adj verts) :
    ∃ L R, Split adj verts L R := by
  classical
  obtain ⟨X,Xi,Xo,no⟩ : ∃ X : List V, (∃ x ∈ X, x ∈ verts) ∧
      (∃ y ∈ verts, y ∉ X) ∧ ¬(∃ v ∈ X, ∃ w, w ∉ X ∧ adj v w) := by
    apply Classical.byContradiction
    intro h
    apply notConn
    intro X i o
    apply Classical.byContradiction
    exact fun e => h ⟨X,i,o,e⟩
  let p : V → Bool := fun x => decide (x ∈ X)
  let L := verts.filter p
  let R := verts.filter (fun x => !p x)
  have ml : ∀ x, x∈L ↔ x∈verts ∧ x∈X := by intro x; simp [L,p]
  have mr : ∀ x, x∈R ↔ x∈verts ∧ x∉X := by intro x; simp [R,p]
  obtain ⟨x,hx,hv⟩ := Xi
  obtain ⟨y,hy,ho⟩ := Xo
  refine ⟨L,R,⟨List.filter_sublist.nodup nd,List.filter_sublist.nodup nd,
    List.length_pos_of_mem ((ml x).mpr ⟨hv,hx⟩),
    List.length_pos_of_mem ((mr y).mpr ⟨hy,ho⟩),
    (List.filter_append_perm p verts).symm, ?_, ?_⟩⟩
  · exact fun x xl xr => ((mr x).mp xr).2 ((ml x).mp xl).2
  · exact fun x xl y yr e => no ⟨x,((ml x).mp xl).2,y,((mr y).mp yr).2,e⟩

omit [DecidableEq V] [DecidableRel adj] in
theorem matched_does_not_cross {L R : List V} (g : Simple adj) (sp : Split adj verts L R)
    (uv : Universe verts) {x y : V} (h : adj x y) :
    (x∈L ∧ y∈L) ∨ (x∈R ∧ y∈R) := by
  have hin : ∀ z, z∈L ∨ z∈R := fun z => List.mem_append.mp (sp.partition.mem_iff.mp (uv.full z))
  rcases hin x with xL | xR <;> rcases hin y with yL | yR
  · exact .inl ⟨xL,yL⟩
  · exact False.elim (sp.cross x xL y yR h)
  · exact False.elim (sp.cross y yL x xR (g.symm h))
  · exact .inr ⟨xR,yR⟩

def leftPairs (pairs : List (V×V)) (L : List V) :=
  pairs.filter (fun p => decide (p.1∈L))

def rightPairs (pairs : List (V×V)) (L : List V) :=
  pairs.filter (fun p => !decide (p.1∈L))

omit [DecidableRel adj] in
theorem pair_cut (g : Simple adj) {L R : List V}
    (uv : Universe verts) (sp : Split adj verts L R)
    (matched : ∀ p∈pairs, adj p.1 p.2) :
    (∀ p∈leftPairs pairs L, p.1∈L ∧ p.2∈L) ∧
    (∀ p∈rightPairs pairs L, p.1∈R ∧ p.2∈R) ∧
    pairs.Perm (leftPairs pairs L ++ rightPairs pairs L) := by
  refine ⟨?_,?_,(List.filter_append_perm (fun p : V×V => decide (p.1∈L)) pairs).symm⟩
  · intro p h
    have m : p∈pairs ∧ p.1∈L := by simpa [leftPairs] using h
    exact (matched_does_not_cross g sp uv (matched p m.1)).resolve_right
      (fun hr => sp.disjoint p.1 m.2 hr.1)
  · intro p h
    have m : p∈pairs ∧ p.1∉L := by simpa [rightPairs] using h
    exact (matched_does_not_cross g sp uv (matched p m.1)).resolve_left
      (fun hl => m.2 hl.1)

#print axioms disconnected_cut
#print axioms pair_cut
end VWCComponentCut
