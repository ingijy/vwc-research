import VWCGraphEnum
import VWCMaximal
import VWCCharge
set_option warningAsError true

namespace VWCRankCount
open VWCForward VWCGraph
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V} {r : Nat} {S T : List V}

def incl (S T : List V) : Bool := S.all (fun v => decide (v ∈ T))

theorem incl_iff : incl S T ↔ S ⊆ T := by
  simp [incl, List.all_eq_true, List.subset_def]

theorem mem_remove {xs : List V} (hn : xs.Nodup) (x v : V) :
    v ∈ xs.erase x ↔ v ≠ x ∧ v ∈ xs := hn.mem_erase_iff

theorem saturated {xs ys : List V} (nd : ys.Nodup)
    (len : xs.length = ys.length) (nx : xs.Nodup) (sub : xs ⊆ ys) :
    SameMembers xs ys := by
  intro v
  refine ⟨fun h => sub h, fun h => ?_⟩
  by_cases hx : v ∈ xs
  · exact hx
  · have hsub : ∀ x ∈ xs, x ∈ ys.erase v :=
      fun x hmem => (mem_remove nd v x).mpr ⟨fun eq => hx (eq ▸ hmem),sub hmem⟩
    have hlen := VWCInverse.length_le_of_inclusion xs (ys.erase v) nx hsub
    rw [List.length_erase_of_mem h, len] at hlen
    have pos : 0 < ys.length := List.length_pos_iff.mpr (List.ne_nil_of_mem h)
    omega

/-- A nested pair of canonical layers one rank apart differs by a unique
added vertex; the existence uses only an exact cardinality difference. -/
theorem one_difference {xs ys : List V} (nx : xs.Nodup) (ny : ys.Nodup)
    (len : ys.length = xs.length+1) (sub : xs ⊆ ys) :
    ∃ x, x ∈ ys ∧ x ∉ xs ∧ SameMembers xs (ys.erase x) := by
  classical
  by_cases hx : ∃ x ∈ ys, x ∉ xs
  · obtain ⟨x, hys, hxs⟩ := hx
    have hsub : xs ⊆ ys.erase x := fun v hv =>
      (mem_remove ny x v).mpr ⟨fun e => hxs (e ▸ hv), sub hv⟩
    have sz : xs.length = (ys.erase x).length := by
      rw [List.length_erase_of_mem hys, len]
      simp
    exact ⟨x,hys,hxs,saturated (ny.erase x) sz nx hsub⟩
  · have back : ∀ v ∈ ys, v ∈ xs := by
      intro v h
      apply Classical.byContradiction
      exact fun no => hx ⟨v,h,no⟩
    have le := VWCInverse.length_le_of_inclusion ys xs ny back
    omega

theorem tails {xs ys : List V} (nx : xs.Nodup) (ny : ys.Nodup)
    (len : ys.length = xs.length+1) (sub : xs ⊆ ys) :
    ∃ x, x ∈ ys ∧ x ∉ xs ∧ SameMembers (x::xs) ys := by
  obtain ⟨x, hy, hn, hh⟩ := one_difference nx ny len sub
  refine ⟨x,hy,hn,fun v => ?_⟩
  rw [List.mem_cons, hh v, mem_remove ny x v]
  by_cases e : v = x
  · subst v; simp [hy]
  · simp [e]

theorem length_congr {xs ys : List (List V)} (nx : xs.Nodup)
    (ny : ys.Nodup) (same : SameMembers xs ys) : xs.length = ys.length := by
  exact Nat.le_antisymm (VWCInverse.length_le_of_inclusion _ _ nx (fun v => (same v).mp))
    (VWCInverse.length_le_of_inclusion _ _ ny (fun v => (same v).mpr))

theorem perm_of_unique_members {α : Type} [DecidableEq α] {xs ys : List α}
    (nx : xs.Nodup) (ny : ys.Nodup) (h : SameMembers xs ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons y rest => exact False.elim (by simpa using (h y).mpr (by simp))
  | cons x rest ih =>
    have xmem : x ∈ ys := (h x).mp (by simp)
    have nd := List.nodup_cons.mp nx
    have eq : SameMembers rest (ys.erase x) := by
      intro v
      rw [mem_remove ny]
      constructor
      · intro hv
        exact ⟨fun e => nd.1 (e ▸ hv),(h v).mp (List.mem_cons_of_mem _ hv)⟩
      · intro hv
        rcases List.mem_cons.mp ((h v).mpr hv.2) with e | e
        · exact False.elim (hv.1 e)
        · exact e
    exact (List.Perm.cons x (ih nd.2 (ny.erase x) eq)).trans (List.perm_cons_erase xmem).symm

theorem row_images (u : Universe verts) (g : Simple adj)
    (hs : S ∈ rank adj verts r) :
    ((rank adj verts (r+1)).filter (incl S)).Perm
      ((avail adj verts S).map (fun x => canon verts (x::S))) := by
  let F := (rank adj verts (r+1)).filter (incl S)
  let A := avail adj verts S
  let build := fun x => canon verts (x :: S)
  have sn := row_nodup u hs
  have av : Enumeration adj S A := avail_spec u
  have sz := (mem_rank.mp hs).2.1
  have si := (mem_rank.mp hs).2.2
  have bn : (A.map build).Nodup := by
    apply VWCInverse.nodup_map_on _ _ av.nodup
    intro x hx y hy he
    have mem : x ∈ build x := (canon_mem u x).mpr (by simp)
    rw [he] at mem
    rcases List.mem_cons.mp ((canon_mem u x).mp mem) with e | m
    · exact e
    · exact False.elim (((av.spec x).mp hx).outside m)
  have same : SameMembers F (A.map build) := by
    intro Y
    constructor
    · intro hy
      obtain ⟨hyRank, sub⟩ := List.mem_filter.mp hy
      have sub := incl_iff.mp sub
      have yn := row_nodup u hyRank
      have yy := (mem_rank.mp hyRank).2.2
      have card : Y.length = S.length+1 := by rw [sz, (mem_rank.mp hyRank).2.1]
      obtain ⟨x, hx, hnot, hm⟩ := tails sn yn card sub
      have ha : x ∈ A :=
        (av.spec x).mpr ⟨hnot,fun a ha => yy _ (sub ha) _ hx⟩
      apply List.mem_map.mpr
      refine ⟨x,ha,?_⟩
      exact subsets_ext u.nodup (canon_subset _ _) (mem_rank.mp hyRank).1
        (fun v => (canon_mem u v).trans (hm v))
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have h := (av.spec x).mp hx
      have nd := List.nodup_cons.mpr ⟨h.outside,sn⟩
      have ns : (x::S).length = r+1 := by simp [sz]
      have ii := VWCMaximal.independent_cons adj g si h
      exact List.mem_filter.mpr ⟨rank_covers u nd ns ii,
        incl_iff.mpr (fun v hv => (canon_mem u v).mpr (List.mem_cons_of_mem _ hv))⟩
  exact perm_of_unique_members (List.filter_sublist.nodup (rank_nodup u)) bn same

theorem rows (u : Universe verts) (g : Simple adj)
    (hs : S ∈ rank adj verts r) :
    (rank adj verts (r+1)).countP (incl S) = (avail adj verts S).length := by
  have eq := (row_images u g hs).length_eq
  rwa [List.length_map, ← List.countP_eq_length_filter] at eq

theorem columns (u : Universe verts) (ht : T ∈ rank adj verts (r+1)) :
    (rank adj verts r).countP (fun S => incl S T) = r+1 := by
  let F := (rank adj verts r).filter (fun S => incl S T)
  let cut := fun x => canon verts (T.erase x)
  have tn := row_nodup u ht
  have sz := (mem_rank.mp ht).2.1
  have ti := (mem_rank.mp ht).2.2
  have bn : (T.map cut).Nodup := by
    apply VWCInverse.nodup_map_on _ _ tn
    intro x hx y hy he
    apply Classical.byContradiction
    intro ne
    have mem : x ∈ cut y := (canon_mem u x).mpr ((mem_remove tn y x).mpr ⟨ne,hx⟩)
    rw [← he] at mem
    exact ((mem_remove tn x x).mp ((canon_mem u x).mp mem)).1 rfl
  have same : SameMembers F (T.map cut) := by
    intro Y
    constructor
    · intro hy
      obtain ⟨rk, hsub⟩ := List.mem_filter.mp hy
      have card : T.length = Y.length+1 := by rw [sz, (mem_rank.mp rk).2.1]
      obtain ⟨x, hx, _, hm⟩ := one_difference (row_nodup u rk) tn card (incl_iff.mp hsub)
      apply List.mem_map.mpr
      refine ⟨x,hx,?_⟩
      exact subsets_ext u.nodup (canon_subset _ _) (mem_rank.mp rk).1
        (fun v => (canon_mem u v).trans (hm v).symm)
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have size : (T.erase x).length = r := by rw [List.length_erase_of_mem hx, sz]; simp
      have ind : Independent adj (T.erase x) := fun a ha b hb =>
        ti a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)
      exact List.mem_filter.mpr ⟨rank_covers u (tn.erase x) size ind,
        incl_iff.mpr (fun v hv => List.mem_of_mem_erase ((canon_mem u v).mp hv))⟩
  have h := length_congr (List.filter_sublist.nodup (rank_nodup u)) bn same
  rwa [List.length_map, sz, ← List.countP_eq_length_filter] at h

private theorem replace_map {α β : Type} (xs : List α) (f g : α → β)
    (eq : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons]
    rw [eq a (by simp), ih (fun x hx => eq x (List.mem_cons_of_mem a hx))]

private theorem sum_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = c * xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- Exact reverse counting for one-point extensions of every set in rank r. -/
theorem total_available (u : Universe verts) (g : Simple adj) :
    ((rank adj verts r).map (fun S => (avail adj verts S).length)).sum =
      (r+1)*(rank adj verts (r+1)).length := by
  rw [← replace_map (rank adj verts r)
      (fun S => (rank adj verts (r+1)).countP (incl S))
      (fun S => (avail adj verts S).length) (fun _ hs => rows u g hs)]
  rw [VWCDoubleCount.double_count]
  rw [replace_map (rank adj verts (r+1)) _ (fun _ => r+1) (fun _ ht => columns u ht)]
  exact sum_const _ _

open VWCCharge

theorem total_indicator {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    total xs (fun x => if p x then f x else 0) = total (xs.filter p) f := by
  induction xs with
  | nil => rfl
  | cons x xt ih =>
    cases h : p x <;> simp [total, h] at ih ⊢ <;> simp [ih]

theorem total_zero {α : Type} (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0 + total xs (fun _ => 0) = 0
    simp [ih]

theorem weighted_double {A B : Type} (as : List A) (bs : List B)
    (rel : A → B → Bool) (weight : B → Nat) :
    total as (fun a => total (bs.filter (rel a)) weight) =
      total bs (fun b => as.countP (fun a => rel a b) * weight b) := by
  induction as with
  | nil =>
    simp only [List.countP_nil, Nat.zero_mul]
    exact (total_zero bs).symm
  | cons a atail ih =>
    have local_formula : (fun b => (a::atail).countP (fun a => rel a b) * weight b) =
        (fun b => (if rel a b then weight b else 0) +
          atail.countP (fun a => rel a b)*weight b) := by
      funext b
      by_cases h : rel a b = true
      · simp [List.countP_cons, h, Nat.add_mul, Nat.add_comm]
      · simp [List.countP_cons, h]
    rw [local_formula, total_add, total_indicator]
    change total (bs.filter (rel a)) weight + total atail
      (fun v => total (bs.filter (rel v)) weight) = _
    rw [ih]

/-- Count chains through the next rank, giving the total of ordered
two-step extensions of all sets at rank r. -/
theorem total_two_steps (u : Universe verts) (g : Simple adj) :
    total (rank adj verts r) (fun S =>
        total ((rank adj verts (r+1)).filter (incl S)) (fun T => (avail adj verts T).length)) =
      (r+1)*(r+2)*(rank adj verts (r+2)).length := by
  rw [weighted_double]
  unfold total
  rw [replace_map (rank adj verts (r+1)) _ (fun T => (r+1)*(avail adj verts T).length)
    (fun T h => congrArg (fun a => a*(avail adj verts T).length) (columns u h))]
  change total (rank adj verts (r+1)) (fun T => (r+1)*(avail adj verts T).length) = _
  rw [total_mul]
  change (r+1)*((rank adj verts (r+1)).map (fun T => (avail adj verts T).length)).sum = _
  rw [total_available u g]
  simp only [Nat.add_assoc, Nat.mul_assoc]

def orderedCount (adj : V → V → Prop) [DecidableRel adj]
    (verts S : List V) : Nat :=
  total (avail adj verts S) (fun x =>
    (avail adj verts S).countP (fun y => decide (y ≠ x ∧ ¬adj x y)))

theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem avail_after_insert (u : Universe verts) (x : V) :
    SameMembers (avail adj verts (canon verts (x::S)))
      ((avail adj verts S).filter (fun y => decide (y ≠ x ∧ ¬adj x y))) := by
  intro y
  rw [(avail_spec u).spec, List.mem_filter, (avail_spec u).spec, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨⟨fun m => h.outside ((canon_mem u y).mpr (List.mem_cons_of_mem _ m)),
        fun a ha => h.free a ((canon_mem u a).mpr (List.mem_cons_of_mem _ ha))⟩,
      fun e => h.outside ((canon_mem u y).mpr (List.mem_cons.mpr (Or.inl e))),
      h.free x ((canon_mem u x).mpr (by simp))⟩
  · rintro ⟨av,ne,free⟩
    refine ⟨fun h => ?_,fun a ha => ?_⟩
    · rcases List.mem_cons.mp ((canon_mem u y).mp h) with e | m
      · exact ne e
      · exact av.outside m
    · rcases List.mem_cons.mp ((canon_mem u a).mp ha) with rfl | m
      · exact free
      · exact av.free a m

theorem ordered_eq_paths (u : Universe verts) (g : Simple adj)
    (hs : S ∈ rank adj verts r) :
    total ((rank adj verts (r+1)).filter (incl S)) (fun T => (avail adj verts T).length) =
      orderedCount adj verts S := by
  have h := sum_perm ((row_images u g hs).map (fun T => (avail adj verts T).length))
  unfold total orderedCount at *
  rw [h, List.map_map]
  apply congrArg List.sum
  apply replace_map
  intro x _
  change (avail adj verts (canon verts (x::S))).length =
    (avail adj verts S).countP (fun y => decide (y ≠ x ∧ ¬adj x y))
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply perm_of_unique_members (avail_spec u).nodup (List.filter_sublist.nodup (avail_spec u).nodup)
  exact avail_after_insert u x

theorem total_ordered (u : Universe verts) (g : Simple adj) :
    total (rank adj verts r) (orderedCount adj verts) =
      (r+1)*(r+2)*(rank adj verts (r+2)).length := by
  unfold total
  rw [← replace_map (rank adj verts r)
    (fun S => total ((rank adj verts (r+1)).filter (incl S)) (fun T => (avail adj verts T).length))
    (orderedCount adj verts) (fun _ hs => ordered_eq_paths u g hs)]
  exact total_two_steps u g

#print axioms total_ordered
#print axioms total_two_steps
#print axioms total_available

end VWCRankCount
