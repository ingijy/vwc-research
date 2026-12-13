import VWCEdgeCount
set_option warningAsError true

namespace VWCEdgeList

def firstEdges {V : Type} (P : V → V → Bool) (a : V) (xs : List V) : List (V×V) :=
  (xs.filter (P a)).map (fun z => (a,z))

def edges {V : Type} (P : V → V → Bool) : List V → List (V × V)
  | [] => []
  | x::xs => firstEdges P x xs ++ edges P xs

theorem head_mem {V : Type} {P : V → V → Bool} {a x y : V} {xs : List V} :
    (x,y) ∈ firstEdges P a xs ↔ x = a ∧ y ∈ xs ∧ P x y := by
  unfold firstEdges
  constructor
  · intro h
    obtain ⟨z,hz,e⟩ := List.mem_map.mp h
    have hxy := Prod.mk.inj e
    obtain ⟨inxs,edge⟩ := List.mem_filter.mp hz
    exact ⟨hxy.1.symm,hxy.2 ▸ inxs,hxy.1 ▸ hxy.2 ▸ edge⟩
  · rintro ⟨rfl,inxs,edge⟩
    exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨inxs,edge⟩,rfl⟩

theorem length {V : Type} (P : V → V → Bool) (vs : List V) :
    (edges P vs).length = VWCEdgeCount.undirected P vs := by
  induction vs with
  | nil => rfl
  | cons a xs ih =>
    rw [edges, List.length_append, ih, VWCEdgeCount.undirected]
    simp [firstEdges, List.countP_eq_length_filter]

theorem mem {V : Type} {P : V → V → Bool} {vs : List V} {x y : V}
    (h : (x,y) ∈ edges P vs) : x ∈ vs ∧ y ∈ vs ∧ P x y := by
  induction vs with
  | nil => simp [edges] at h
  | cons a xs ih =>
    rw [edges, List.mem_append] at h
    rcases h with hd | tl
    · obtain ⟨e,my,hy⟩ := head_mem.mp hd
      exact ⟨List.mem_cons.mpr (.inl e), List.mem_cons_of_mem _ my, hy⟩
    · obtain ⟨mx,my,hy⟩ := ih tl
      exact ⟨List.mem_cons_of_mem _ mx,List.mem_cons_of_mem _ my,hy⟩

theorem nodup {V : Type} {P : V → V → Bool} {vs : List V} (nd : vs.Nodup) :
    (edges P vs).Nodup := by
  induction vs with
  | nil => simp [edges]
  | cons a xs ih =>
    obtain ⟨na,nx⟩ := List.nodup_cons.mp nd
    rw [edges]
    change List.Pairwise (fun x y => x ≠ y) (firstEdges P a xs ++ edges P xs)
    apply List.pairwise_append.mpr
    refine ⟨?_,ih nx,?_⟩
    · exact VWCInverse.nodup_map_on _ _ (List.filter_sublist.nodup nx)
        (fun _ _ _ _ e => congrArg Prod.snd e)
    · rintro ⟨x,y⟩ h p hp e
      subst p
      have ff := head_mem.mp h
      exact na (ff.1 ▸ (mem hp).1)

theorem no_reverse {V : Type} {P : V → V → Bool} {vs : List V} {x y : V}
    (nd : vs.Nodup) (h : (x,y) ∈ edges P vs) : (y,x) ∉ edges P vs := by
  intro rev
  induction vs with
  | nil => simp [edges] at h
  | cons a xs ih =>
    obtain ⟨not_a,nx⟩ := List.nodup_cons.mp nd
    rw [edges, List.mem_append] at h rev
    rcases h with h | h <;> rcases rev with rev | rev
    · obtain ⟨eq,_,_⟩ := head_mem.mp h
      obtain ⟨_,mx,_⟩ := head_mem.mp rev
      exact not_a (eq ▸ mx)
    · exact not_a ((head_mem.mp h).1 ▸ (mem rev).2.1)
    · exact not_a ((head_mem.mp rev).1 ▸ (mem h).2.1)
    · exact ih nx h rev

theorem cover {V : Type} {P : V → V → Bool} (sym : ∀ x y, P x y = P y x)
    {vs : List V} {x y : V} (hx : x ∈ vs) (hy : y ∈ vs) (ne : x ≠ y) (hp : P x y) :
    (x,y) ∈ edges P vs ∨ (y,x) ∈ edges P vs := by
  induction vs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with e | hx <;> rcases List.mem_cons.mp hy with f | hy
    · exact False.elim (ne (e.trans f.symm))
    · left
      exact List.mem_append.mpr (.inl (head_mem.mpr ⟨e,hy,hp⟩))
    · right
      exact List.mem_append.mpr (.inl (head_mem.mpr ⟨f,hx,sym x y ▸ hp⟩))
    · rcases ih hx hy with m | m
      · exact .inl (List.mem_append.mpr (.inr m))
      · exact .inr (List.mem_append.mpr (.inr m))

#print axioms length
#print axioms nodup
#print axioms cover
#print axioms no_reverse
end VWCEdgeList
