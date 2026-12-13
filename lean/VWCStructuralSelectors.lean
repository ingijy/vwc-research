import VWCStructuralA
import VWCUniformChoices
set_option warningAsError true
set_option maxHeartbeats 1400000

/-!
Construct the two frequency ledgers in Case A from the full product of
neighbor choices. Multiplicity of edges in the supplied edge list is allowed:
a graph can have several available edges between the same matching pairs.
-/

namespace VWCStructuralSelectors
open VWCStructuralA VWCUniformChoices VWCCharge

variable {I : Type} [DecidableEq I] {is : List I} {ng : I → List I}
  {fs : List (I → I)} {i j : I} {ds : List I}

def allF (is : List I) (ng : I → List I) := selectors id ng is
def votes (fs : List (I → I)) (i j : I) := fs.countP (fun f => decide (f i = j))
def ar (fs : List (I → I)) (ng : I → List I) (i j : I) : Arrow :=
  ⟨(ng i).length, votes fs i j⟩

structure Networks (is : List I) (ng : I → List I) : Prop where
  nd : is.Nodup
  pos : ∀ i ∈ is, 0 < (ng i).length
  nod : ∀ i ∈ is, (ng i).Nodup
  closed : ∀ i ∈ is, ∀ j ∈ ng i, j ∈ is
  sym : ∀ i ∈ is, ∀ j ∈ ng i, i ∈ ng j
  sep : ∀ i ∈ is, ∀ j ∈ ng i, 2 ≤ (ng i).length ∨ 2 ≤ (ng j).length
  leaves : ∀ j ∈ is, (ng j).countP (fun i => decide ((ng i).length = 1)) ≤ 3

theorem uniform (h : Networks is ng) (hi : i ∈ is) (hj : j ∈ ng i) :
    Uniform (allF is ng).length (ar (allF is ng) ng i j) :=
  ⟨h.pos i hi, frequency id ng is h.nd h.nod hi hj⟩

def tails (es : List (I × I)) (f : I → I) :=
  ((es.filter (fun e => decide (f e.1 = e.2))).map Prod.fst) ++
  ((es.filter (fun e => decide (f e.2 = e.1))).map Prod.snd)

theorem tail_hit {es : List (I × I)} {f : I → I}
    (h : (i,f i) ∈ es ∨ (f i,i) ∈ es) : i ∈ tails es f := by
  rcases h with h | h
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨(i,f i),List.mem_filter.mpr ⟨h,decide_eq_true rfl⟩,rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨(f i,i),List.mem_filter.mpr ⟨h,decide_eq_true rfl⟩,rfl⟩))

theorem paired_network (h : Networks is ng) (es : List (I × I))
    (valid : ∀ e ∈ es, e.1 ∈ is ∧ e.2 ∈ ng e.1) :
    Paired (allF is ng).length es.length
      (total (allF is ng) (fun f => (tails es f).length)) := by
  let ks := allF is ng
  let entries := fun e : I × I => (ar ks ng e.1 e.2, ar ks ng e.2 e.1)
  refine ⟨es.map entries, by simp, ?_, ?_⟩
  · have a := VWCDoubleCount.double_count ks es (fun f e => decide (f e.1 = e.2))
    have b := VWCDoubleCount.double_count ks es (fun f e => decide (f e.2 = e.1))
    have left : total ks (fun f => (tails es f).length) =
        total ks (fun f => es.countP (fun e => decide (f e.1 = e.2))) +
        total ks (fun f => es.countP (fun e => decide (f e.2 = e.1))) := by
      rw [← total_add]
      simp only [tails, List.length_append, List.length_map, List.countP_eq_length_filter]
    have right : total (es.map entries) both =
        total es (fun e => votes ks e.1 e.2) + total es (fun e => votes ks e.2 e.1) := by
      rw [← total_add]
      simp only [total, List.map_map, Function.comp_def, entries, both, ar]
    apply Nat.le_of_eq
    rw [left,right]
    exact congr (congrArg Nat.add a) b
  · intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    obtain ⟨m,n⟩ := valid e he
    exact ⟨uniform h m n, uniform h (h.closed _ m _ n) (h.sym _ m _ n), h.sep _ m _ n⟩

def arrowsIn (ds : List I) (ng : I → List I) (t : I) :=
  ds.filter (fun i => decide (t ∈ ng i))

def atSingle (ds : List I) (ng : I → List I) (t : I) (f : I → I) :=
  (arrowsIn ds ng t).filter (fun i => decide (f i = t))

theorem single_hit {t : I} {f : I → I} (hi : i ∈ ds) (ok : f i ∈ ng i)
    (e : f i = t) : i ∈ atSingle ds ng t f := by
  subst t
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hi,decide_eq_true ok⟩,decide_eq_true rfl⟩

theorem singles_network (h : Networks is ng) (nd : ds.Nodup) (sub : ds ⊆ is)
    {t : I} (ht : t ∈ is) :
    Singles (allF is ng).length ds.length
      (total (allF is ng) (fun f => (atSingle ds ng t f).length)) := by
  let ks := allF is ng
  let xs := arrowsIn ds ng t
  let entry := fun i => ar ks ng i t
  have spec : ∀ i ∈ xs, i ∈ is ∧ t ∈ ng i := by
    intro i hi
    obtain ⟨d,m⟩ := List.mem_filter.mp hi
    exact ⟨sub d,of_decide_eq_true m⟩
  refine ⟨xs.map entry,?_,?_,?_,?_⟩
  · rw [List.length_map]
    exact List.length_filter_le _ _
  · apply Nat.le_of_eq
    simp only [total, List.map_map, Function.comp_def, atSingle, ← List.countP_eq_length_filter]
    exact VWCDoubleCount.double_count ks xs (fun f i => decide (f i = t))
  · refine Nat.le_trans ?_ (h.leaves t ht)
    rw [List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply VWCInverse.length_le_of_inclusion _ _
      (List.filter_sublist.nodup (List.filter_sublist.nodup nd))
    intro i hi
    obtain ⟨mem,leaf⟩ := List.mem_filter.mp hi
    have m := spec i mem
    exact List.mem_filter.mpr ⟨h.sym i m.1 t m.2,leaf⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact uniform h (spec i hi).1 (spec i hi).2

/-- Saturated rows: each bad tag maps to a directed incidence of an
available nonmatching edge. -/
theorem paired_cover (h : Networks is ng) (es : List (I × I))
    (valid : ∀ e ∈ es, e.1 ∈ is ∧ e.2 ∈ ng e.1)
    (bad : (I → I) → List I)
    (nd : ∀ f ∈ allF is ng, (bad f).Nodup)
    (cover : ∀ f ∈ allF is ng, ∀ i ∈ bad f, (i,f i) ∈ es ∨ (f i,i) ∈ es) :
    Paired (allF is ng).length es.length (total (allF is ng) (fun f => (bad f).length)) := by
  obtain ⟨ledger,len,bnd,valid'⟩ := paired_network h es valid
  refine ⟨ledger,len,Nat.le_trans ?_ bnd,valid'⟩
  apply total_le
  intro f hf
  exact VWCInverse.length_le_of_inclusion _ _ (nd f hf)
    (fun i hi => tail_hit (cover f hf i hi))

/-- One exceptional unoccupied pair t: the same edge list plus the
sources in ds whose selector chose t. -/
theorem single_cover (h : Networks is ng) (es : List (I × I))
    (valid : ∀ e ∈ es, e.1 ∈ is ∧ e.2 ∈ ng e.1)
    (bad : (I → I) → List I)
    (nd : ∀ f ∈ allF is ng, (bad f).Nodup)
    (dd : ds.Nodup) (sub : ds ⊆ is) {t : I} (ht : t ∈ is)
    (cover : ∀ f ∈ allF is ng, ∀ i ∈ bad f,
      ((i,f i) ∈ es ∨ (f i,i) ∈ es) ∨ (i ∈ ds ∧ f i = t)) :
    ∃ E F, total (allF is ng) (fun f => (bad f).length) ≤ E+F ∧
      Paired (allF is ng).length es.length E ∧ Singles (allF is ng).length ds.length F := by
  refine ⟨_,_,?_,paired_network h es valid,singles_network h dd sub ht⟩
  rw [← total_add]
  apply total_le
  intro f hf
  rw [← List.length_append]
  apply VWCInverse.length_le_of_inclusion _ _ (nd f hf)
  intro i hi
  apply List.mem_append.mpr
  rcases cover f hf i hi with e | ⟨d,k⟩
  · exact .inl (tail_hit e)
  · exact .inr (single_hit d (selectors_legal id ng is h.nd (sub d) hf) k)

#print axioms uniform
#print axioms paired_cover
#print axioms single_cover

end VWCStructuralSelectors
