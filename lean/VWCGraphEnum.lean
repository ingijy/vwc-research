import VWCIntegrated
set_option warningAsError true

/-!
Canonical enumeration of independent sets of a finite simple graph.
The vertex list contains every vertex exactly once. All generated selections
respect its order; extensional equality therefore suffices for equality of
row indices. Neither a graph cardinality bound nor a coefficient inequality
is given as input. There is no reliance on finiteness type classes.
-/

namespace VWCGraph

open VWCForward
variable {V : Type} {verts S T : List V} {x : V}

/-- Every sublist, in original vertex order. -/
def subsets {V : Type} : List V → List (List V)
  | [] => [[]]
  | v :: vs => subsets vs ++ (subsets vs).map (List.cons v)

theorem subsets_cons {v : V} :
    S ∈ subsets (v :: verts) ↔ S ∈ subsets verts ∨
      ∃ U ∈ subsets verts, v :: U = S := by
  rw [subsets, List.mem_append, List.mem_map]

theorem subsets_incl (h : S ∈ subsets verts) : S ⊆ verts := by
  induction verts generalizing S with
  | nil => simp [subsets] at h; subst S; exact fun _ m => m
  | cons v vs ih =>
    rcases subsets_cons.mp h with h | ⟨t,ht,rfl⟩
    · exact fun _ m => List.mem_cons_of_mem v (ih h m)
    · intro a m
      rcases List.mem_cons.mp m with e | m
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons_of_mem v (ih ht m)

theorem subsets_nodup (nd : verts.Nodup) : (subsets verts).Nodup := by
  induction verts with
  | nil => simp [subsets]
  | cons v vs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    rw [subsets]
    apply List.pairwise_append.mpr
    refine ⟨ih rest, VWCInverse.nodup_map_on _ _ (ih rest) ?_, ?_⟩
    · intro _ _ _ _ e
      exact (List.cons.inj e).2
    · intro a ha b hb eq
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
      subst a
      exact no (subsets_incl ha List.mem_cons_self)

theorem subset_row_nodup (nd : verts.Nodup) (h : S ∈ subsets verts) : S.Nodup := by
  induction verts generalizing S with
  | nil => simp [subsets] at h; subst S; exact List.nodup_nil
  | cons v vs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    rcases subsets_cons.mp h with h | ⟨t,ht,rfl⟩
    · exact ih rest h
    · exact List.nodup_cons.mpr ⟨fun m => no (subsets_incl ht m), ih rest ht⟩

/-- Each extensional selection has at most one ordered representative. -/
theorem subsets_ext (nd : verts.Nodup) (hs : S ∈ subsets verts)
    (ht : T ∈ subsets verts) (e : SameMembers S T) : S = T := by
  induction verts generalizing S T with
  | nil => simp [subsets] at hs ht; exact hs.trans ht.symm
  | cons v vs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    rcases subsets_cons.mp hs with hs | ⟨s,hs',rfl⟩ <;>
      rcases subsets_cons.mp ht with ht | ⟨t,ht',rfl⟩
    · exact ih rest hs ht e
    · exact False.elim (no (subsets_incl hs ((e v).mpr List.mem_cons_self)))
    · exact False.elim (no (subsets_incl ht ((e v).mp List.mem_cons_self)))
    · apply congrArg (List.cons v)
      apply ih rest hs' ht'
      intro a
      by_cases eq : a = v
      · subst a
        exact ⟨fun h => False.elim (no (subsets_incl hs' h)),
               fun h => False.elim (no (subsets_incl ht' h))⟩
      · simpa only [List.mem_cons, eq, false_or] using e a

/-- The input contains every vertex of its type, once. -/
structure Universe (verts : List V) : Prop where
  nodup : verts.Nodup
  full : ∀ v : V, v ∈ verts

variable [DecidableEq V]

def canon (verts S : List V) : List V := verts.filter (fun v => decide (v ∈ S))

theorem canon_mem (u : Universe verts) : SameMembers (canon verts S) S := by
  intro v
  simp [canon, u.full v]

theorem canon_subset (verts S : List V) : canon verts S ∈ subsets verts := by
  induction verts with
  | nil => simp [canon, subsets]
  | cons v vs ih =>
    rw [subsets_cons, canon, List.filter_cons]
    split
    · exact .inr ⟨_,ih,rfl⟩
    · exact .inl ih

theorem canon_nodup (u : Universe verts) : (canon verts S).Nodup :=
  List.filter_sublist.nodup u.nodup

theorem canon_length (u : Universe verts) (nd : S.Nodup) :
    (canon verts S).length = S.length := by
  have same : SameMembers (canon verts S) S := canon_mem u
  exact Nat.le_antisymm
    (VWCInverse.length_le_of_inclusion _ _ (canon_nodup u) (fun v => (same v).mp))
    (VWCInverse.length_le_of_inclusion _ _ nd (fun v => (same v).mpr))

theorem canon_eq (u : Universe verts) (h : S ∈ subsets verts) : canon verts S = S :=
  subsets_ext u.nodup (canon_subset _ _) h (canon_mem u)

variable {adj : V → V → Prop} [DecidableRel adj] {r : Nat}

/-- Independent sets in layer r, once each. -/
def rank (adj : V → V → Prop) [DecidableRel adj] (verts : List V) (r : Nat) :=
  (subsets verts).filter
    (fun s => decide (s.length = r ∧ ∀ a ∈ s, ∀ b ∈ s, ¬ adj a b))

omit [DecidableEq V] in
theorem mem_rank : S ∈ rank adj verts r ↔
    S ∈ subsets verts ∧ S.length = r ∧ Independent adj S := by
  rw [rank, List.mem_filter, decide_eq_true_eq]; rfl

omit [DecidableEq V] in
theorem rank_nodup (u : Universe verts) : (rank adj verts r).Nodup :=
  List.filter_sublist.nodup (subsets_nodup u.nodup)

omit [DecidableEq V] in
theorem rank_ext (u : Universe verts) (a : S ∈ rank adj verts r)
    (b : T ∈ rank adj verts r) (h : SameMembers S T) : S = T :=
  subsets_ext u.nodup (mem_rank.mp a).1 (mem_rank.mp b).1 h

omit [DecidableEq V] in
theorem row_nodup (u : Universe verts) (a : S ∈ rank adj verts r) : S.Nodup :=
  subset_row_nodup u.nodup (mem_rank.mp a).1

theorem rank_covers (u : Universe verts) (nd : S.Nodup)
    (size : S.length = r) (ind : Independent adj S) : canon verts S ∈ rank adj verts r := by
  refine mem_rank.mpr ⟨canon_subset _ _, (canon_length u nd).trans size, ?_⟩
  have eq : SameMembers (canon verts S) S := canon_mem u
  exact fun a ha b hb => ind a ((eq a).mp ha) b ((eq b).mp hb)

/-- Enumerate all available vertices in the same order as the graph. -/
def avail (adj : V → V → Prop) [DecidableRel adj] (verts S : List V) :=
  verts.filter (fun x => decide (x ∉ S ∧ ∀ a ∈ S, ¬ adj a x))

theorem avail_spec (u : Universe verts) :
    Enumeration adj S (avail adj verts S) := by
  refine ⟨List.filter_sublist.nodup u.nodup, ?_⟩
  intro x
  rw [avail, List.mem_filter, decide_eq_true_eq, and_iff_right (u.full x)]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.outside,h.free⟩⟩

#print axioms rank_nodup
#print axioms rank_ext
#print axioms rank_covers
#print axioms avail_spec

end VWCGraph
