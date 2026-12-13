import VWCGraphEnum
import VWCMaximal
import VWCConvolution

/-!
The coefficient function here is literally the length of each VWCGraph.rank.
No convolution formula, graph polynomial identity, or assumption about the
shapes of the rank sequences is needed to derive the factorization.
-/
set_option warningAsError true
namespace VWCConvolutionGraph

open VWCConvolution VWCGraph VWCForward
variable {V : Type} {xs ys vs S T : List V} {adj : V → V → Prop}

/-- The two vertex blocks have no edges between them. -/
def Separated (adj : V → V → Prop) (xs ys : List V) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, ¬ adj x y

/-- Enumeration respects the order of each block. -/
theorem subsets_append (xs ys : List V) :
    subsets (xs ++ ys) =
      (subsets xs).flatMap (fun s => (subsets ys).map (fun t => s ++ t)) := by
  induction xs with
  | nil => simp [subsets]
  | cons v xs ih =>
    rw [List.cons_append, subsets, subsets, List.flatMap_append,
        List.flatMap_map, ih, List.map_flatMap]
    simp only [List.map_map, Function.comp_def, List.cons_append]

theorem independent_append (g : Simple adj) (sep : Separated adj xs ys)
    (hs : S ∈ subsets xs) (ht : T ∈ subsets ys) :
    Independent adj (S ++ T) ↔ Independent adj S ∧ Independent adj T := by
  constructor
  · intro hi
    exact ⟨fun a ha b hb => hi _ (List.mem_append.mpr (.inl ha))
      _ (List.mem_append.mpr (.inl hb)),
      fun a ha b hb => hi _ (List.mem_append.mpr (.inr ha))
      _ (List.mem_append.mpr (.inr hb))⟩
  · rintro ⟨left, right⟩ a ha b hb
    rcases List.mem_append.mp ha with ha | ha <;>
      rcases List.mem_append.mp hb with hb | hb
    · exact left a ha b hb
    · exact sep a (subsets_incl hs ha) b (subsets_incl ht hb)
    · exact fun h => sep b (subsets_incl hs hb) a (subsets_incl ht ha) (g.symm h)
    · exact right a ha b hb

variable [DecidableRel adj]

def coeff (adj : V → V → Prop) [DecidableRel adj] (vs : List V) : Seq :=
  fun i => (rank adj vs i).length

private def pass (adj : V → V → Prop) [DecidableRel adj] (i : Nat) (s : List V) :=
  decide (s.length = i ∧ ∀ a ∈ s, ∀ b ∈ s, ¬ adj a b)

private theorem pass_iff (i : Nat) (s : List V) :
    pass adj i s = true ↔ s.length = i ∧ Independent adj s := by
  rw [pass, decide_eq_true_eq]; rfl

private theorem coeff_count (k : Nat) :
    coeff adj vs k = (subsets vs).countP (pass adj k) := by
  rw [List.countP_eq_length_filter]; rfl

/-- A fixed first-block selection contributes in just one degree. -/
private theorem select_one (s : List V) (f : Seq) (n : Nat) :
    total (fun i => (if pass adj i s then 1 else 0) * f i) n =
    if s.length < n ∧ pass adj s.length s then f s.length else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    by_cases e : s.length = n
    · subst n; simp; split <;> simp_all
    · have no : ¬ pass adj n s := fun h => e ((pass_iff n s).mp h).1
      have eql : s.length < n+1 ↔ s.length < n := by omega
      simp [no, eql]

private theorem split_row (g : Simple adj) (sep : Separated adj xs ys)
    (hs : S ∈ subsets xs) (k : Nat) :
    ((subsets ys).map (fun t => S ++ t)).countP (pass adj k) =
      total (fun i => (if pass adj i S then 1 else 0) * coeff adj ys (k-i)) (k+1) := by
  rw [List.countP_map, select_one (adj := adj) S (fun i => coeff adj ys (k-i))]
  split
  · rename_i h
    have valid := ((pass_iff _ _).mp h.2).2
    rw [coeff_count]
    apply List.countP_congr
    intro t ht
    simp only [Function.comp_apply, pass_iff, List.length_append,
      independent_append g sep hs ht, valid, true_and]
    have hh : S.length + t.length = k ↔ t.length = k-S.length := by omega
    rw [hh]
  · rename_i h
    apply List.countP_eq_zero.mpr
    intro t ht ht'
    obtain ⟨size, ind⟩ := (pass_iff _ _).mp ht'
    rw [List.length_append] at size
    exact h ⟨by omega, (pass_iff _ _).mpr
      ⟨rfl, ((independent_append g sep hs ht).mp ind).1⟩⟩

private theorem split_rows (g : Simple adj) (sep : Separated adj xs ys)
    (rows : List (List V)) (cover : rows ⊆ subsets xs) (k : Nat) :
    (rows.flatMap (fun s => (subsets ys).map (fun t => s ++ t))).countP (pass adj k) =
      total (fun i => rows.countP (pass adj i) * coeff adj ys (k-i)) (k+1) := by
  induction rows with
  | nil => simp [total_zero]
  | cons s ss ih =>
    have hs : s ∈ subsets xs := cover List.mem_cons_self
    have sub : ss ⊆ subsets xs := fun _ h => cover (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons, List.countP_append, split_row g sep hs, ih sub]
    simp only [List.countP_cons, Nat.add_mul, total_add, Nat.add_comm]

/-- Exact coefficient factorization for an arbitrary disjoint block split. -/
theorem coeff_append (g : Simple adj) (sep : Separated adj xs ys) :
    coeff adj (xs ++ ys) = conv (coeff adj xs) (coeff adj ys) := by
  funext k
  rw [coeff_count, subsets_append, split_rows g sep _ (fun _ h => h)]
  unfold conv dot revAt
  apply total_congr
  intro i _
  rw [coeff_count (vs := xs)]

end VWCConvolutionGraph

namespace VWCConvolutionGraph

open VWCConvolution VWCGraph VWCForward
variable {V : Type} {xs ys vs S T : List V} {adj : V → V → Prop} [DecidableRel adj]

/-- An isolated two-vertex edge has exactly one empty selection and two
singletons. The two-vertex selection is forbidden by the given edge. -/
theorem coeff_edge {x y : V} (g : Simple adj) (xy : adj x y) :
    coeff adj [x,y] = edgePoly := by
  funext k
  cases k with
  | zero => simp [coeff, rank, subsets, edgePoly]
  | succ k =>
    cases k with
    | zero => simp [coeff, rank, subsets, edgePoly, g.loopless]
    | succ k => simp [coeff, rank, subsets, edgePoly, xy]

theorem coeff_edge_append {x y : V} (g : Simple adj) (xy : adj x y)
    (sep : Separated adj [x,y] vs) :
    coeff adj ([x,y] ++ vs) = edge (coeff adj vs) := by
  rw [coeff_append g sep, coeff_edge g xy, conv_edge]

variable [DecidableEq V]

omit [DecidableRel adj] in
/-- The canonical selection also works inside a vertex block, which
need not contain all vertices of the ambient type. -/
theorem canon_in (hi : S ⊆ vs) : SameMembers (canon vs S) S := by
  intro x
  simp [canon]
  exact fun h => hi h

omit [DecidableRel adj] in
theorem canon_in_length (nd : vs.Nodup) (sn : S.Nodup) (hi : S ⊆ vs) :
    (canon vs S).length = S.length := by
  have h := canon_in hi
  have nd' : (canon vs S).Nodup := List.filter_sublist.nodup nd
  exact Nat.le_antisymm
    (VWCInverse.length_le_of_inclusion _ _ nd' (fun v => (h v).mp))
    (VWCInverse.length_le_of_inclusion _ _ sn (fun v => (h v).mpr))

theorem covers_in {k : Nat} (nd : vs.Nodup) (sn : S.Nodup) (hi : S ⊆ vs)
    (ind : Independent adj S) (size : S.length = k) : canon vs S ∈ rank adj vs k := by
  refine mem_rank.mpr ⟨canon_subset _ _, (canon_in_length nd sn hi).trans size, ?_⟩
  have h := canon_in hi
  exact fun a ha b hb => ind a ((h a).mp ha) b ((h b).mp hb)

theorem coeff_monotone (nx : xs.Nodup) (ny : ys.Nodup) (sub : xs ⊆ ys) (k : Nat) :
    coeff adj xs k ≤ coeff adj ys k := by
  have source : (rank adj xs k).Nodup :=
    List.filter_sublist.nodup (subsets_nodup nx)
  have into : ∀ s ∈ rank adj xs k, s ⊆ ys :=
    fun s hs _ h => sub (subsets_incl (mem_rank.mp hs).1 h)
  have inj : ((rank adj xs k).map (canon ys)).Nodup := by
    apply VWCInverse.nodup_map_on _ _ source
    intro s hs t ht e
    refine subsets_ext nx (mem_rank.mp hs).1 (mem_rank.mp ht).1 ?_
    intro v
    rw [← canon_in (into s hs) v, ← canon_in (into t ht) v, e]
  have incl : ∀ s ∈ (rank adj xs k).map (canon ys), s ∈ rank adj ys k := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    obtain ⟨st, size, ind⟩ := mem_rank.mp ht
    exact covers_in ny (subset_row_nodup nx st) (into _ ht) ind size
  simpa only [coeff, List.length_map] using
    VWCInverse.length_le_of_inclusion _ _ inj incl

theorem coeff_same (nx : xs.Nodup) (ny : ys.Nodup) (eq : SameMembers xs ys) :
    coeff adj xs = coeff adj ys := by
  funext k
  exact Nat.le_antisymm
    (coeff_monotone nx ny (fun x => (eq x).mp) k)
    (coeff_monotone ny nx (fun x => (eq x).mpr) k)

/-- The vertex list need not initially be ordered by components. -/
theorem coeff_split (g : Simple adj) (nd : vs.Nodup) (blocks : (xs ++ ys).Nodup)
    (partition : SameMembers vs (xs ++ ys)) (sep : Separated adj xs ys) :
    coeff adj vs = conv (coeff adj xs) (coeff adj ys) := by
  rw [coeff_same nd blocks partition, coeff_append g sep]

theorem coeff_remove_edge {x y : V} (g : Simple adj) (nd : vs.Nodup)
    (blocks : ([x,y] ++ ys).Nodup) (partition : SameMembers vs ([x,y] ++ ys))
    (xy : adj x y) (sep : Separated adj [x,y] ys) :
    coeff adj vs = edge (coeff adj ys) := by
  rw [coeff_same nd blocks partition, coeff_edge_append g xy sep]

end VWCConvolutionGraph

namespace VWCConvolutionGraph

open VWCConvolution VWCGraph VWCForward
variable {V : Type} {xs ys vs S T : List V} {adj : V → V → Prop}
variable {n m r : Nat}

/-- Maximality is relative to the listed vertex set. This permits induced
components without assuming that every vertex of V lies in one component. -/
structure Maximal (adj : V → V → Prop) (vs s : List V) : Prop where
  nd : s.Nodup
  independent : Independent adj s
  inside : s ⊆ vs
  blocked : ∀ x ∈ vs, x ∉ s → ∃ y ∈ s, adj y x

def Well (adj : V → V → Prop) (vs : List V) (m : Nat) : Prop :=
  ∀ s : List V, s.Nodup → Independent adj s → (∀ x ∈ s, x ∈ vs) →
    (∀ x ∈ vs, x ∉ s → ∃ y ∈ s, adj y x) → s.length = m

theorem Well.size (well : Well adj vs m) (h : Maximal adj vs S) : S.length = m :=
  well S h.nd h.independent (fun _ h' => h.inside h') h.blocked

theorem maximal_split (g : Simple adj) (sep : Separated adj xs ys)
    (blocks : (xs ++ ys).Nodup) (partition : SameMembers vs (xs ++ ys))
    (hx : Maximal adj xs S) (hy : Maximal adj ys T) :
    Maximal adj vs (S ++ T) := by
  have disj := (List.pairwise_append.mp blocks).2.2
  constructor
  · exact List.pairwise_append.mpr
      ⟨hx.nd, hy.nd, fun x h y h' => disj x (hx.inside h) y (hy.inside h')⟩
  · intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha <;>
      rcases List.mem_append.mp hb with hb | hb
    · exact hx.independent _ ha _ hb
    · exact sep _ (hx.inside ha) _ (hy.inside hb)
    · exact fun h => sep _ (hx.inside hb) _ (hy.inside ha) (g.symm h)
    · exact hy.independent _ ha _ hb
  · intro a ha
    apply (partition a).mpr
    exact List.mem_append.mpr ((List.mem_append.mp ha).imp
      (fun h => hx.inside h) (fun h => hy.inside h))
  · intro a ha no
    rcases List.mem_append.mp ((partition a).mp ha) with h | h
    · obtain ⟨x, hx', edge⟩ := hx.blocked a h (fun hv => no (List.mem_append.mpr (.inl hv)))
      exact ⟨x, List.mem_append.mpr (.inl hx'), edge⟩
    · obtain ⟨x, hx', edge⟩ := hy.blocked a h (fun hv => no (List.mem_append.mpr (.inr hv)))
      exact ⟨x, List.mem_append.mpr (.inr hx'), edge⟩

theorem maximal_edge {x y : V} (g : Simple adj) (xy : adj x y) :
    Maximal adj [x,y] [x] := by
  constructor
  · simp
  · simp [Independent, g.loopless]
  · simp
  · intro v hv no
    have h : v = y := by
      simp at hv no
      exact hv.resolve_left no
    subst v
    exact ⟨x, by simp, xy⟩

theorem well_remove_edge {x y : V} (g : Simple adj) (xy : adj x y)
    (sep : Separated adj [x,y] ys) (blocks : ([x,y] ++ ys).Nodup)
    (partition : SameMembers vs ([x,y] ++ ys)) (well : Well adj vs (m+1)) :
    Well adj ys m := by
  intro t nd ind hi blocked
  have ht : Maximal adj ys t := ⟨nd, ind, fun a => hi a, blocked⟩
  have h := well.size (maximal_split g sep blocks partition (maximal_edge g xy) ht)
  rw [List.length_append, List.length_singleton] at h
  omega

variable [DecidableEq V] [DecidableRel adj]

theorem extend_maximal (g : Simple adj) (nd : S.Nodup) (ind : Independent adj S)
    (inside : S ⊆ vs) : ∃ t, Maximal adj vs t ∧ S ⊆ t := by
  obtain ⟨ti, tn⟩ := VWCMaximal.valid adj g vs ind nd
  have full := VWCMaximal.all_in_universe adj vs S vs (fun _ h => inside h) (fun _ h => h)
  exact ⟨_, ⟨tn, ti, fun v => full v, VWCMaximal.blocks adj S vs⟩,
    fun v => VWCMaximal.contains adj S vs v⟩

theorem has_maximal (g : Simple adj) (vs : List V) : ∃ t, Maximal adj vs t := by
  obtain ⟨t, ht, _⟩ := extend_maximal (S := []) (vs := vs) g
    List.nodup_nil (by simp [Independent]) (by simp)
  exact ⟨t, ht⟩

/-- Every degree through the common maximal size occurs: take a prefix
of a maximal independent set. No larger selection can occur by extension. -/
theorem coeff_supported (g : Simple adj) (nd : vs.Nodup) (well : Well adj vs n) :
    Supported (coeff adj vs) n := by
  constructor
  · intro i hi
    obtain ⟨t, ht⟩ := has_maximal g vs
    have le : i ≤ t.length := by rw [well.size ht]; exact hi
    have sub := (List.take_sublist i t).subset
    have good : Independent adj (t.take i) :=
      fun a ha b hb => ht.independent a (sub ha) b (sub hb)
    have mem := covers_in nd ((List.take_sublist i t).nodup ht.nd)
      (fun _ h => ht.inside (sub h)) good (List.length_take_of_le le)
    exact List.length_pos_of_mem mem
  · intro i hi
    apply Nat.eq_zero_of_not_pos
    intro positive
    obtain ⟨s, hs⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (rank adj vs i).length from positive)
    obtain ⟨hsub, len, ind⟩ := mem_rank.mp hs
    have sn := subset_row_nodup nd hsub
    obtain ⟨t, top, incl⟩ := extend_maximal g sn ind (subsets_incl hsub)
    have le := VWCInverse.length_le_of_inclusion _ _ sn (fun _ h => incl h)
    rw [well.size top, len] at le
    omega

/-- Both disjoint factors inherit the equal maximal-size property; their
two common sizes add to the original one. -/
theorem well_split (g : Simple adj) (sep : Separated adj xs ys)
    (blocks : (xs ++ ys).Nodup) (partition : SameMembers vs (xs ++ ys))
    (well : Well adj vs r) :
    ∃ n m, n + m = r ∧ Well adj xs n ∧ Well adj ys m := by
  obtain ⟨s, hs⟩ := has_maximal g xs
  obtain ⟨t, ht⟩ := has_maximal g ys
  have sum := well.size (maximal_split g sep blocks partition hs ht)
  rw [List.length_append] at sum
  refine ⟨s.length, t.length, sum, ?_, ?_⟩
  · intro u nd ind hi blocked
    have hu : Maximal adj xs u := ⟨nd, ind, fun a => hi a, blocked⟩
    have eq := well.size (maximal_split g sep blocks partition hu ht)
    rw [List.length_append] at eq
    omega
  · intro u nd ind hi blocked
    have hu : Maximal adj ys u := ⟨nd, ind, fun a => hi a, blocked⟩
    have eq := well.size (maximal_split g sep blocks partition hs hu)
    rw [List.length_append] at eq
    omega

end VWCConvolutionGraph

namespace VWCConvolutionGraph

open VWCConvolution VWCGraph VWCForward
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {vs xs ys : List V} {n m : Nat}

theorem split_strictLC (g : Simple adj) (nd : vs.Nodup) (blocks : (xs ++ ys).Nodup)
    (part : SameMembers vs (xs ++ ys)) (sep : Separated adj xs ys)
    (wx : Well adj xs n) (wy : Well adj ys m)
    (lx : StrictLC (coeff adj xs) n) (ly : StrictLC (coeff adj ys) m) :
    StrictLC (coeff adj vs) (n+m) := by
  have hn := List.pairwise_append.mp blocks
  rw [coeff_split g nd blocks part sep]
  exact conv_strictLC (coeff_supported g hn.1 wx) (coeff_supported g hn.2.1 wy) lx ly

/-- The two conclusions are independent: the second implication only
requires a weak mode in the smaller graph, not log-concavity. -/
theorem restore_edge {x y : V} (g : Simple adj) (nd : vs.Nodup)
    (xy : adj x y) (sep : Separated adj [x,y] ys)
    (blocks : ([x,y] ++ ys).Nodup) (part : SameMembers vs ([x,y] ++ ys))
    (well : Well adj vs (m+1)) :
    Well adj ys m ∧ coeff adj vs = edge (coeff adj ys) ∧
    (StrictLC (coeff adj ys) m → StrictLC (coeff adj vs) (m+1)) ∧
    (Unimodal (coeff adj ys) m → Unimodal (coeff adj vs) (m+1)) := by
  have wy := well_remove_edge g xy sep blocks part well
  have sy := coeff_supported g (List.pairwise_append.mp blocks).2.1 wy
  have eq := coeff_remove_edge g nd blocks part xy sep
  refine ⟨wy, eq, ?_, ?_⟩
  · rw [eq]; exact edge_strictLC sy
  · rw [eq]; exact edge_unimodal (sy.zero _ (Nat.lt_succ_self _))

/-- Specify an isolated edge by its endpoints in the original list, not
by a precomputed partition or by an assumption on the coefficients. -/
theorem remove_isolated_edge {x y : V} (g : Simple adj) (nd : vs.Nodup)
    (hx : x ∈ vs) (hy : y ∈ vs) (xy : adj x y)
    (iso : ∀ z ∈ vs, z ≠ x → z ≠ y → ¬ adj x z ∧ ¬ adj y z)
    (well : Well adj vs (m+1)) :
    let rest := vs.filter (fun z => decide (z ≠ x ∧ z ≠ y))
    rest.Nodup ∧ Well adj rest m ∧ coeff adj vs = edge (coeff adj rest) ∧
    (StrictLC (coeff adj rest) m → StrictLC (coeff adj vs) (m+1)) ∧
    (Unimodal (coeff adj rest) m → Unimodal (coeff adj vs) (m+1)) := by
  let rest := vs.filter (fun z => decide (z ≠ x ∧ z ≠ y))
  have mem (z : V) : z ∈ rest ↔ z ∈ vs ∧ z ≠ x ∧ z ≠ y := by
    simp only [rest, List.mem_filter, decide_eq_true_eq]
  have distinct : x ≠ y := by
    intro e
    subst y
    exact g.loopless _ xy
  have rn : rest.Nodup := List.filter_sublist.nodup nd
  have blocks : ([x,y] ++ rest).Nodup := by
    simp [List.nodup_cons, distinct, rn, mem]
  have part : SameMembers vs ([x,y] ++ rest) := by
    intro z
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem]
    constructor
    · intro h
      by_cases z₁ : z = x
      · exact .inl (.inl z₁)
      by_cases z₂ : z = y
      · exact .inl (.inr z₂)
      exact .inr ⟨h, z₁, z₂⟩
    · rintro ((rfl | rfl) | h)
      · exact hx
      · exact hy
      · exact h.1
  have sep : Separated adj [x,y] rest := by
    intro u hu v hv
    obtain ⟨hv', h₁, h₂⟩ := (mem _).mp hv
    have e := iso v hv' h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact e.1
    · exact e.2
  exact ⟨rn, restore_edge g nd xy sep blocks part well⟩

#print axioms coeff_append
#print axioms coeff_edge
#print axioms coeff_split
#print axioms coeff_supported
#print axioms well_split
#print axioms split_strictLC
#print axioms restore_edge
#print axioms remove_isolated_edge

end VWCConvolutionGraph
