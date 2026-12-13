import VWCPairStats
import VWCEdgeList
set_option warningAsError true

namespace VWCGraphCounts
open VWCForward VWCGraph VWCPairStats VWCEdgeList
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts S : List V} {pairs : List (V × V)} {j : V × V → V × V}

omit [DecidableEq V] [DecidableRel adj] in
theorem unordered_mem_tag (g : Setup adj verts pairs j) (p : V×V) (hp : p ∈ pairs) :
    p.1 ≠ p.2 := by
  intro e
  exact g.graph.loopless p.1 (e.symm ▸ (g.tags p hp).matched_i)

theorem matched_sym (pairs : List (V×V)) (x y : V) :
    isMatched pairs x y = isMatched pairs y x := by
  simp only [isMatched, or_comm]

omit [DecidableRel adj] in
theorem matched_edge (g : Setup adj verts pairs j) (x y : V)
    (m : isMatched pairs x y = true) : adj x y := by
  have h : (x,y) ∈ pairs ∨ (y,x) ∈ pairs := of_decide_eq_true m
  exact h.elim (fun p => (g.tags _ p).matched_i)
    (fun p => g.graph.symm (g.tags _ p).matched_i)

theorem common_pair (pairs : List (V×V))
    (once : ∀ x, pairs.countP (VWCMaximal.face x) = 1)
    (x : V) (a b : V×V) (ha : a ∈ pairs) (hb : b ∈ pairs)
    (hx : x = a.1 ∨ x = a.2) (hy : x = b.1 ∨ x = b.2) : a = b := by
  have len := once x
  rw [List.countP_eq_length_filter] at len
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp len
  have ap : a ∈ [p] := hp ▸ List.mem_filter.mpr ⟨ha,(VWCMaximal.face_iff x a).mpr hx⟩
  have bp : b ∈ [p] := hp ▸ List.mem_filter.mpr ⟨hb,(VWCMaximal.face_iff x b).mpr hy⟩
  exact (List.mem_singleton.mp ap).trans (List.mem_singleton.mp bp).symm

def orient (D : List V) (pairs : List (V×V)) (p : V×V) : V×V :=
  if p ∈ edges (isMatched pairs) D then p else p.swap

theorem first_is_endpoint (D : List V) (pairs : List (V×V)) (p : V×V) :
    (orient D pairs p).1 = p.1 ∨ (orient D pairs p).1 = p.2 := by
  unfold orient
  split <;> simp [Prod.swap]

omit [DecidableRel adj] in
theorem match_edges_card (g : Setup adj verts pairs j)
    (once : ∀ x, pairs.countP (VWCMaximal.face x) = 1)
    (D : List V) (nd : D.Nodup) :
    VWCEdgeCount.undirected (isMatched pairs) D = (both D pairs).length := by
  let E := edges (isMatched pairs) D
  let B := both D pairs
  have match_nd : B.Nodup := List.filter_sublist.nodup g.distinct
  have mapped_nd : (B.map (orient D pairs)).Nodup := by
    apply VWCInverse.nodup_map_on _ _ match_nd
    intro a ha b hb he
    exact common_pair pairs once (orient D pairs a).1 a b
      (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
      (first_is_endpoint D pairs a) (he.symm ▸ first_is_endpoint D pairs b)
  have same : SameMembers E (B.map (orient D pairs)) := by
    rintro ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨h₁,h₂,hm⟩ := mem h
      have ep : (x,y) ∈ pairs ∨ (y,x) ∈ pairs := of_decide_eq_true hm
      rcases ep with sameO | flipO
      · have hB : (x,y) ∈ B := List.mem_filter.mpr ⟨sameO,by simp [h₁,h₂]⟩
        exact List.mem_map.mpr ⟨(x,y),hB, by exact if_pos (show (x,y) ∈ edges (isMatched pairs) D from h)⟩
      · have hB : (y,x) ∈ B := List.mem_filter.mpr ⟨flipO,by simp [h₁,h₂]⟩
        have no := no_reverse nd h
        exact List.mem_map.mpr ⟨(y,x),hB, by simp [orient, Prod.swap, no]⟩
    · intro h
      obtain ⟨p, pb, he⟩ := List.mem_map.mp h
      rw [← he]
      obtain ⟨hp, hd⟩ := List.mem_filter.mp pb
      have pD : p.1 ∈ D ∧ p.2 ∈ D := of_decide_eq_true hd
      have pM : isMatched pairs p.1 p.2 := by
        rcases p with ⟨a,b⟩
        simp [isMatched, hp]
      unfold orient
      split
      · assumption
      · rename_i not_mem
        have hpc := cover (matched_sym pairs) pD.1 pD.2 (unordered_mem_tag g p hp) pM
        exact hpc.resolve_left (by cases p; exact not_mem)
  have h := (VWCRankCount.perm_of_unique_members (nodup nd) mapped_nd same).length_eq
  rw [List.length_map] at h
  exact (length _ _).symm.trans h

def adjBool (adj : V → V → Prop) [DecidableRel adj] (x y : V) : Bool :=
  decide (adj x y)

def nonmatch (adj : V → V → Prop) [DecidableRel adj]
    (pairs : List (V×V)) (x y : V) : Bool :=
  adjBool adj x y && ! isMatched pairs x y

def A (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (pairs : List (V×V)) (S : List V) : Nat :=
  VWCEdgeCount.undirected (nonmatch adj pairs) (avail adj verts S)

theorem ordered_identity (g : Setup adj verts pairs j)
    (once : ∀ x, pairs.countP (VWCMaximal.face x) = 1) (S : List V) :
    VWCRankCount.orderedCount adj verts S +
      2*(both (avail adj verts S) pairs).length + 2*A adj verts pairs S =
      (avail adj verts S).length*((avail adj verts S).length-1) := by
  let D := avail adj verts S
  have nd : D.Nodup := (avail_spec g.allVerts).nodup
  have symP : ∀ x y, adjBool adj x y = adjBool adj y x := by
    intro x y
    simp only [adjBool, decide_eq_decide]
    exact ⟨g.graph.symm,g.graph.symm⟩
  have diagP : ∀ x, adjBool adj x x = false := by simp [adjBool,g.graph.loopless]
  have ni := VWCEdgeCount.matching_identity D nd (adjBool adj) (isMatched pairs)
    symP diagP (matched_sym pairs)
    (fun x y h => decide_eq_true (matched_edge g x y h))
  rw [match_edges_card g once D nd] at ni
  unfold A nonmatch
  have be : (fun x y => decide (y ≠ x) && ! adjBool adj x y) =
      (fun x y => decide (y ≠ x ∧ ¬ adj x y)) := by
    funext x y
    by_cases e : y = x <;> by_cases f : adj x y <;> simp [adjBool,e,f]
  rw [be] at ni
  exact ni

#print axioms match_edges_card
#print axioms ordered_identity

end VWCGraphCounts
