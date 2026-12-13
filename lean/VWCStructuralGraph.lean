import VWCStructuralSelectors
import VWCGraphSetup
import VWCGraphSaturation
set_option warningAsError true
set_option maxHeartbeats 1400000

/-!
Concrete Case A neighbor and edge accounting. A vertex is mapped to its
unique matching pair. Each actual available nonmatching edge pays for
at most the two directed choices between its endpoint pairs. The same
pair-pair interaction can have more than one actual edge; this only enlarges
the ledger. No source-dependent selector or probability axiom is used.
-/

namespace VWCStructuralGraph

open VWCGraph VWCForward VWCStructuralSelectors VWCCharge
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  {verts D S : List V} {pairs : List (V×V)} {j f : V×V → V×V} {i t : V×V} {r : Nat}

def ng (adj : V → V → Prop) [DecidableRel adj] (pairs : List (V×V)) (i : V×V) :=
  pairs.filter (fun t => decide (t ≠ i ∧
    (adj i.1 t.1 ∨ adj i.1 t.2 ∨ adj i.2 t.1 ∨ adj i.2 t.2)))

def side (x : V) (p : V×V) := x = p.1 ∨ x = p.2

theorem ng_mem : t ∈ ng adj pairs i ↔ t ∈ pairs ∧ t ≠ i ∧
    (adj i.1 t.1 ∨ adj i.1 t.2 ∨ adj i.2 t.1 ∨ adj i.2 t.2) := by
  rw [ng, List.mem_filter, decide_eq_true_eq]

theorem ng_witness (ht : t ∈ ng adj pairs i) :
    ∃ x y, side x i ∧ side y t ∧ adj x y := by
  rcases (ng_mem.mp ht).2.2 with h | h | h | h
  · exact ⟨_,_,.inl rfl,.inl rfl,h⟩
  · exact ⟨_,_,.inl rfl,.inr rfl,h⟩
  · exact ⟨_,_,.inr rfl,.inl rfl,h⟩
  · exact ⟨_,_,.inr rfl,.inr rfl,h⟩

theorem ng_from {x y : V} (ht : t ∈ pairs) (hne : t ≠ i) (hx : side x i)
    (hy : side y t) (hxy : adj x y) : t ∈ ng adj pairs i := by
  apply ng_mem.mpr
  refine ⟨ht,hne,?_⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
  · exact .inl hxy
  · exact .inr (.inl hxy)
  · exact .inr (.inr (.inl hxy))
  · exact .inr (.inr (.inr hxy))

theorem ng_sym (g : Simple adj) (hi : i ∈ pairs) (ht : t ∈ ng adj pairs i) :
    i ∈ ng adj pairs t := by
  obtain ⟨x,y,hx,hy,h⟩ := ng_witness ht
  exact ng_from hi (Ne.symm (ng_mem.mp ht).2.1) hy hx (g.symm h)

structure Sparse (adj : V → V → Prop) [DecidableRel adj] (pairs : List (V×V)) : Prop where
  sep : ∀ i ∈ pairs, ∀ t ∈ ng adj pairs i,
    2 ≤ (ng adj pairs i).length ∨ 2 ≤ (ng adj pairs t).length
  few : ∀ t ∈ pairs, (ng adj pairs t).countP
    (fun i => decide ((ng adj pairs i).length = 1)) ≤ 3

theorem ng_pos (g : Setup adj verts pairs j) (near : Neighbors pairs j) (hi : i ∈ pairs) :
    0 < (ng adj pairs i).length := by
  have h := g.tags i hi
  apply List.length_pos_iff_exists_mem.mpr
  rcases near i hi with hj | hj
  · refine ⟨j i,ng_mem.mpr ⟨hj,?_,?_⟩⟩
    · intro e
      exact h.disjoint.1 (congrArg Prod.fst e.symm)
    · rcases h.edge with a | b
      · exact .inr (.inl (g.graph.symm a))
      · exact .inr (.inr (.inr (g.graph.symm b)))
  · refine ⟨(j i).swap,ng_mem.mpr ⟨hj,?_,?_⟩⟩
    · intro e
      exact h.disjoint.2.1 (congrArg Prod.fst e.symm)
    · rcases h.edge with a | b
      · exact .inl (g.graph.symm a)
      · exact .inr (.inr (.inl (g.graph.symm b)))

theorem network (g : Setup adj verts pairs j) (near : Neighbors pairs j)
    (sp : Sparse adj pairs) : Networks pairs (ng adj pairs) :=
  ⟨g.distinct, fun _ hi => ng_pos g near hi, fun _ _ => List.filter_sublist.nodup g.distinct,
    fun _ _ _ ht => (ng_mem.mp ht).1, fun _ hi _ ht => ng_sym g.graph hi ht, sp.sep,sp.few⟩

/-- Reorient the chosen neighbor without changing whether it is occupied. -/
def turn (adj : V → V → Prop) [DecidableRel adj] (f : V×V → V×V) (i : V×V) :=
  if adj (f i).2 i.1 ∨ adj (f i).2 i.2 then f i else (f i).swap

theorem selected (g : Setup adj verts pairs j)
    (hf : f ∈ allF pairs (ng adj pairs)) (hi : i ∈ pairs) : f i ∈ ng adj pairs i :=
  VWCUniformChoices.selectors_legal id (ng adj pairs) pairs g.distinct hi hf

theorem oriented (g : Setup adj verts pairs j)
    (once : ∀ x, pairs.countP (VWCMaximal.face x) = 1)
    (hf : f ∈ allF pairs (ng adj pairs)) :
    Setup adj verts pairs (turn adj f) ∧ Neighbors pairs (turn adj f) := by
  constructor
  · refine ⟨g.allVerts,g.graph,g.distinct,?_⟩
    intro i hi
    obtain ⟨ht,ne,h⟩ := ng_mem.mp (selected g hf hi)
    have a := (g.tags i hi).matched_i
    have b := (g.tags _ ht).matched_i
    obtain ⟨d₁,d₂,d₃,d₄⟩ := VWCGraphSetup.disjoint_of_ne once hi ht (Ne.symm ne)
    unfold turn
    split
    · next ok => exact ⟨a,b,⟨d₁,d₂,d₃,d₄⟩,ok⟩
    · next miss =>
      refine ⟨a,g.graph.symm b,⟨d₂,d₁,d₄,d₃⟩,?_⟩
      rcases h with e | e | e | e
      · exact .inl (g.graph.symm e)
      · exact False.elim (miss (.inl (g.graph.symm e)))
      · exact .inr (g.graph.symm e)
      · exact False.elim (miss (.inr (g.graph.symm e)))
  · intro i hi
    have ht := (ng_mem.mp (selected g hf hi)).1
    unfold turn
    split
    · exact .inl ht
    · exact .inr (by simpa using ht)

theorem bad_empty (g : Setup adj verts pairs j) (hf : f ∈ allF pairs (ng adj pairs))
    (hi : i ∈ bad D pairs (turn adj f) S) :
    i ∈ both D pairs ∧ f i ∈ emptyPairs pairs S := by
  obtain ⟨m,a,b⟩ := mem_bad.mp hi
  refine ⟨mem_both.mpr m,mem_empty.mpr ⟨(ng_mem.mp (selected g hf m.1)).1,?_⟩⟩
  unfold turn at a b
  split at a <;> rename_i he
  · rw [if_pos he] at b
    exact ⟨a,b⟩
  · rw [if_neg he] at b
    exact ⟨b,a⟩


def Owner (pairs : List (V×V)) (home : V → V×V) :=
  ∀ v, home v ∈ pairs ∧ side v (home v)

variable {home : V → V×V}

theorem owner_exists (pairs : List (V×V)) (once : ∀ x, pairs.countP (VWCMaximal.face x) = 1) :
    ∃ home, Owner pairs home := by
  let h := VWCGraphSetup.vertex_pair pairs once
  exact ⟨fun x => Classical.choose (h x), fun x => Classical.choose_spec (h x)⟩

theorem own_eq (once : ∀ x, pairs.countP (VWCMaximal.face x) = 1)
    (own : Owner pairs home) {x : V} (hi : i ∈ pairs) (hx : side x i) : home x = i :=
  VWCGraphCounts.common_pair pairs once x _ i (own x).1 hi (own x).2 hx

def ledger (adj : V → V → Prop) [DecidableRel adj] (pairs : List (V×V))
    (D : List V) (home : V → V×V) :=
  (VWCEdgeList.edges (VWCGraphCounts.nonmatch adj pairs) D).map
    (fun e => (home e.1,home e.2))

theorem ledger_length (home : V → V×V) :
    (ledger adj pairs (avail adj verts S) home).length =
    VWCGraphCounts.A adj verts pairs S := by
  rw [ledger,List.length_map,VWCEdgeList.length]
  rfl

theorem ledger_valid (g : Simple adj) (own : Owner pairs home)
    {e : (V×V) × (V×V)} (he : e ∈ ledger adj pairs D home) :
    e.1 ∈ pairs ∧ e.2 ∈ ng adj pairs e.1 := by
  obtain ⟨⟨x,y⟩,mem,rfl⟩ := List.mem_map.mp he
  have hm := (VWCEdgeList.mem mem).2.2
  simp only [VWCGraphCounts.nonmatch, VWCGraphCounts.adjBool, VWCPairStats.isMatched,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hm
  obtain ⟨hx,sx⟩ := own x
  obtain ⟨hy,sy⟩ := own y
  refine ⟨hx, ng_from hy ?_ sx sy hm.1⟩
  intro eq
  change home y = home x at eq
  rw [eq] at sy
  have xy : x ≠ y := fun e => g.loopless y (e ▸ hm.1)
  rcases sx with a | a <;> rcases sy with b | b
  · exact xy (a.trans b.symm)
  · exact hm.2 (.inl ((Prod.ext a b : (x,y) = home x).symm ▸ hx))
  · exact hm.2 (.inr ((Prod.ext b a : (y,x) = home x).symm ▸ hx))
  · exact xy (a.trans b.symm)

theorem double_edge (g : Simple adj) (once : ∀ x, pairs.countP (VWCMaximal.face x) = 1)
    (own : Owner pairs home) (hi : i ∈ both D pairs) (ht : t ∈ both D pairs)
    (hit : t ∈ ng adj pairs i) :
    (i,t) ∈ ledger adj pairs D home ∨ (t,i) ∈ ledger adj pairs D home := by
  obtain ⟨x,y,sx,sy,xy⟩ := ng_witness hit
  obtain ⟨ip,ia,ib⟩ := mem_both.mp hi
  obtain ⟨tp,ta,tb⟩ := mem_both.mp ht
  have xm : x ∈ D := sx.elim (fun a => a.symm ▸ ia) (fun a => a.symm ▸ ib)
  have ym : y ∈ D := sy.elim (fun a => a.symm ▸ ta) (fun a => a.symm ▸ tb)
  have xe := own_eq once own ip sx
  have ye := own_eq once own tp sy
  have ne : x ≠ y := fun e => g.loopless y (e ▸ xy)
  have notmatched : ¬ ((x,y) ∈ pairs ∨ (y,x) ∈ pairs) := by
    intro m
    apply (ng_mem.mp hit).2.1
    rcases m with m | m
    · have a := own_eq once own (x:=x) m (.inl rfl)
      have b := own_eq once own (x:=y) m (.inr rfl)
      exact ye.symm.trans (b.trans (a.symm.trans xe))
    · have a := own_eq once own (x:=x) m (.inr rfl)
      have b := own_eq once own (x:=y) m (.inl rfl)
      exact ye.symm.trans (b.trans (a.symm.trans xe))
  have edge : VWCGraphCounts.nonmatch adj pairs x y := by
    simp only [VWCGraphCounts.nonmatch, VWCGraphCounts.adjBool, VWCPairStats.isMatched,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨xy,notmatched⟩
  have sym : ∀ a b, VWCGraphCounts.nonmatch adj pairs a b =
      VWCGraphCounts.nonmatch adj pairs b a := by
    intro a b
    have ea : adj a b ↔ adj b a := ⟨g.symm,g.symm⟩
    simp only [VWCGraphCounts.nonmatch,VWCGraphCounts.adjBool,ea,
      VWCGraphCounts.matched_sym pairs a b]
  rcases VWCEdgeList.cover sym xm ym ne edge with e | e
  · exact .inl (List.mem_map.mpr ⟨(x,y),e,Prod.ext xe ye⟩)
  · exact .inr (List.mem_map.mpr ⟨(y,x),e,Prod.ext ye xe⟩)

/- A sublist inclusion with cardinality gap one leaves one possible
exception, independently of the list order. -/
omit [DecidableRel adj] in
theorem one_missing {xs ys : List (V×V)} (nx : xs.Nodup) (ny : ys.Nodup)
    (sub : xs ⊆ ys) (diff : ys.length - xs.length = 1) :
    ∃ t ∈ ys, ∀ i ∈ ys, i ∈ xs ∨ i = t := by
  have miss : ∃ t ∈ ys, t ∉ xs := by
    apply Classical.byContradiction
    intro h
    have le := VWCInverse.length_le_of_inclusion ys xs ny (by
      intro t ht
      exact Classical.byContradiction (fun no => h ⟨t,ht,no⟩))
    omega
  obtain ⟨t,ht,no⟩ := miss
  refine ⟨t,ht,?_⟩
  intro i hi
  by_cases hm : i ∈ xs
  · exact .inl hm
  right
  by_cases eq : i = t
  · exact eq
  have nd : (i :: t :: xs).Nodup := by
    rw [List.nodup_cons,List.nodup_cons]
    exact ⟨fun h => (List.mem_cons.mp h).elim eq hm, no,nx⟩
  have le := VWCInverse.length_le_of_inclusion (i :: t :: xs) ys nd (by
    intro p hp
    rcases List.mem_cons.mp hp with e | m
    · exact e.symm ▸ hi
    rcases List.mem_cons.mp m with e | m
    · exact e.symm ▸ ht
    exact sub m)
  simp only [List.length_cons] at le
  omega

def bTally (adj : V → V → Prop) [DecidableRel adj] (pairs : List (V×V)) (D S : List V) :=
  total (allF pairs (ng adj pairs)) (fun f => (bad D pairs (turn adj f) S).length)

theorem graph_zero (g : Setup adj verts pairs j) (near : Neighbors pairs j)
    (sp : Sparse adj pairs) (once : ∀ x, pairs.countP (VWCMaximal.face x) = 1)
    (hs : S ∈ rank adj verts r)
    (zero : pairs.length-r-(both (avail adj verts S) pairs).length = 0) :
    VWCStructuralA.Paired (allF pairs (ng adj pairs)).length
      (VWCGraphCounts.A adj verts pairs S) (bTally adj pairs (avail adj verts S) S) := by
  obtain ⟨home,own⟩ := owner_exists pairs once
  rw [← ledger_length home]
  apply paired_cover (network g near sp) _ (fun _ he => ledger_valid g.graph own he)
    (fun f => bad (avail adj verts S) pairs (turn adj f) S) (fun _ _ => bad_nodup g.distinct)
  intro f hf i hi
  obtain ⟨di,em⟩ := bad_empty g hf hi
  exact double_edge g.graph once own di (saturated g once hs zero em)
    (selected g hf (mem_both.mp di).1)

theorem graph_one (g : Setup adj verts pairs j) (near : Neighbors pairs j)
    (sp : Sparse adj pairs) (once : ∀ x, pairs.countP (VWCMaximal.face x) = 1)
    (hs : S ∈ rank adj verts r)
    (one : pairs.length-r-(both (avail adj verts S) pairs).length = 1) :
    ∃ E F, bTally adj pairs (avail adj verts S) S ≤ E+F ∧
     VWCStructuralA.Paired (allF pairs (ng adj pairs)).length (VWCGraphCounts.A adj verts pairs S) E ∧
     VWCStructuralA.Singles (allF pairs (ng adj pairs)).length
       (both (avail adj verts S) pairs).length F := by
  obtain ⟨home,own⟩ := owner_exists pairs once
  have dn : (both (avail adj verts S) pairs).Nodup := List.filter_sublist.nodup g.distinct
  have en : (emptyPairs pairs S).Nodup := List.filter_sublist.nodup g.distinct
  rw [← empty_length g once hs] at one
  obtain ⟨t,ht,only⟩ := one_missing dn en (both_empty g.allVerts) one
  rw [← ledger_length home]
  apply single_cover (network g near sp) _ (fun _ he => ledger_valid g.graph own he)
    (fun f => bad (avail adj verts S) pairs (turn adj f) S) (fun _ _ => bad_nodup g.distinct)
    dn List.filter_sublist.subset (mem_empty.mp ht).1
  intro f hf i hi
  obtain ⟨di,em⟩ := bad_empty g hf hi
  rcases only _ em with dt | eq
  · exact .inl (double_edge g.graph once own di dt (selected g hf (mem_both.mp di).1))
  · exact .inr ⟨di,eq⟩

#print axioms oriented
#print axioms double_edge
#print axioms graph_zero
#print axioms graph_one
end VWCStructuralGraph
