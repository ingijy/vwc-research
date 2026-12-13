import Std
set_option warningAsError true

/-!
Forward part of the VWC exchange argument, for a fixed tag i and neighbor j.
A selected set is a duplicate-free list, compared by membership, not order.
Only the local hypotheses below are used. The chosen matching itself, the
global sum over tags, and the extremal coefficient bounds are not assumed
to follow from this file.
-/

namespace VWCForward

variable {V : Type} {adj : V → V → Prop} {S T : List V}
         {i₀ i₁ safe blocked x y : V}

structure Simple (adj : V → V → Prop) : Prop where
  symm : ∀ {a b}, adj a b → adj b a
  loopless : ∀ a, ¬ adj a a

def Independent (adj : V → V → Prop) (S : List V) : Prop :=
  ∀ a, a ∈ S → ∀ b, b ∈ S → ¬ adj a b

/-- An available vertex is outside the selection and sees none of it. -/
structure Available (adj : V → V → Prop) (S : List V) (x : V) : Prop where
  outside : x ∉ S
  free : ∀ a, a ∈ S → ¬ adj a x

/-- Two disjoint matching edges and a specified edge from j into i.
The names of j's endpoints do not presuppose which one is selected. -/
structure Tag (adj : V → V → Prop) (i₀ i₁ safe blocked : V) : Prop where
  matched_i : adj i₀ i₁
  matched_j : adj safe blocked
  disjoint : i₀ ≠ safe ∧ i₀ ≠ blocked ∧ i₁ ≠ safe ∧ i₁ ≠ blocked
  edge : adj blocked i₀ ∨ adj blocked i₁

structure Good (adj : V → V → Prop) (S : List V)
    (i₀ i₁ safe blocked : V) : Prop where
  tag : Tag adj i₀ i₁ safe blocked
  free₀ : Available adj S i₀
  free₁ : Available adj S i₁
  occupied : safe ∈ S ∨ blocked ∈ S

structure Bad (adj : V → V → Prop) (T : List V)
    (i₀ i₁ safe blocked : V) : Prop where
  tag : Tag adj i₀ i₁ safe blocked
  free₀ : Available adj T i₀
  free₁ : Available adj T i₁
  empty : safe ∉ T ∧ blocked ∉ T

/-- One may add x to the original selection. It is not in i and does not
block either endpoint of i. No assumptions about a post-swap state occur. -/
structure Choice (adj : V → V → Prop) (S : List V) (i₀ i₁ x : V) : Prop where
  available : Available adj S x
  other₀ : x ≠ i₀
  other₁ : x ≠ i₁
  misses₀ : ¬ adj x i₀
  misses₁ : ¬ adj x i₁

/-- Occupancy plus the cross edge determines which endpoint was selected. -/
theorem selected_endpoint (g : Good adj S i₀ i₁ safe blocked) :
    safe ∈ S ∧ blocked ∉ S := by
  have no : blocked ∉ S := by
    intro h
    exact g.tag.edge.elim (g.free₀.free blocked h) (g.free₁.free blocked h)
  exact ⟨g.occupied.resolve_right no, no⟩

def SameMembers (S T : List V) : Prop := ∀ v, v ∈ S ↔ v ∈ T

/-- The replacement and restoration fields give the hypotheses of the
inverse argument for the move (x,safe), with source predicate fun v => v ∈ S. -/
structure ForwardResult (adj : V → V → Prop) (S T : List V)
    (i₀ i₁ safe blocked x : V) : Prop where
  old_in : safe ∈ S
  new_out : x ∉ S
  new_in : x ∈ T
  replace : ∀ v, v ∈ T ↔ v = x ∨ (v ≠ safe ∧ v ∈ S)
  restore₀ : ¬ adj safe i₀
  restore₁ : ¬ adj safe i₁
  nodup : T.Nodup
  size : T.length = S.length
  independent : Independent adj T
  bad : Bad adj T i₀ i₁ safe blocked

variable [DecidableEq V]

def exchange (S : List V) (safe x : V) : List V := x :: S.erase safe

theorem mem_exchange (nd : S.Nodup) (v : V) :
    v ∈ exchange S safe x ↔ v = x ∨ (v ≠ safe ∧ v ∈ S) := by
  exact List.mem_cons.trans (or_congr Iff.rfl nd.mem_erase_iff)

theorem exchange_independent (graph : Simple adj) (ind : Independent adj S)
    (avail : Available adj S x) (safe : V) :
    Independent adj (exchange S safe x) := by
  intro a ha b hb
  rcases List.mem_cons.mp ha with ea | ma <;>
    rcases List.mem_cons.mp hb with eb | mb
  · subst a; subst b
    exact graph.loopless _
  · subst a
    exact fun e => avail.free _ (List.mem_of_mem_erase mb) (graph.symm e)
  · subst b
    exact avail.free _ (List.mem_of_mem_erase ma)
  · exact ind _ (List.mem_of_mem_erase ma) _ (List.mem_of_mem_erase mb)

theorem remains_available {z : V} (free : Available adj S z)
    (other : x ≠ z) (misses : ¬ adj x z) (safe : V) :
    Available adj (exchange S safe x) z := by
  constructor
  · intro h
    rcases List.mem_cons.mp h with eq | h
    · exact other eq.symm
    · exact free.outside (List.mem_of_mem_erase h)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact misses
    · exact free.free _ (List.mem_of_mem_erase h)

/-- A legal forward move preserves size and independence, and turns this
good tag into a bad tag at the new selection. -/
theorem forward_swap (graph : Simple adj) (nd : S.Nodup) (ind : Independent adj S)
    (g : Good adj S i₀ i₁ safe blocked) (c : Choice adj S i₀ i₁ x) :
    ForwardResult adj S (exchange S safe x) i₀ i₁ safe blocked x := by
  obtain ⟨old, absent⟩ := selected_endpoint g
  have notSafe : x ≠ safe := fun eq => c.available.outside (eq.symm ▸ old)
  have notBlocked : x ≠ blocked := by
    intro eq
    subst x
    exact g.tag.edge.elim c.misses₀ c.misses₁
  refine ⟨old, c.available.outside, List.mem_cons_self, mem_exchange nd,
          g.free₀.free _ old, g.free₁.free _ old, ?_, ?_,
          exchange_independent graph ind c.available safe,
          g.tag, remains_available g.free₀ c.other₀ c.misses₀ safe,
          remains_available g.free₁ c.other₁ c.misses₁ safe, ?_, ?_⟩
  · exact List.nodup_cons.mpr
      ⟨fun h => c.available.outside (List.mem_of_mem_erase h), nd.erase safe⟩
  · have pos := List.length_pos_of_mem old
    rw [exchange, List.length_cons, List.length_erase_of_mem old]
    exact Nat.sub_add_cancel pos
  · intro h
    rcases (mem_exchange nd _).mp h with eq | ⟨ne, _⟩
    · exact notSafe eq.symm
    · exact ne rfl
  · intro h
    rcases (mem_exchange nd _).mp h with eq | ⟨_, mem⟩
    · exact notBlocked eq.symm
    · exact absent mem

/-- Injectivity holds even modulo permutation of target lists. -/
theorem choice_injective (cx : Choice adj S i₀ i₁ x)
    (same : SameMembers (exchange S safe x) (exchange S safe y)) : x = y := by
  have ht := (same x).mp List.mem_cons_self
  exact (List.mem_cons.mp ht).resolve_right
    (fun h => cx.available.outside (List.mem_of_mem_erase h))

/-! Counting distinct forward images from an explicit list of available vertices. -/

variable {D : List V}

/-- D enumerates the available vertices once each. -/
structure Enumeration (adj : V → V → Prop) (S D : List V) : Prop where
  nodup : D.Nodup
  spec : ∀ v, v ∈ D ↔ Available adj S v

def remaining (D : List V) (i₀ i₁ : V) : List V := (D.erase i₀).erase i₁

theorem mem_remaining (d : Enumeration adj S D) :
    x ∈ remaining D i₀ i₁ ↔ x ≠ i₁ ∧ x ≠ i₀ ∧ Available adj S x := by
  rw [remaining, (d.nodup.erase i₀).mem_erase_iff, d.nodup.mem_erase_iff, d.spec]

theorem remaining_length (graph : Simple adj) (d : Enumeration adj S D)
    (g : Good adj S i₀ i₁ safe blocked) :
    (remaining D i₀ i₁).length + 2 = D.length := by
  have h₀ := (d.spec i₀).mpr g.free₀
  have ne : i₁ ≠ i₀ := fun e => graph.loopless _ (e ▸ g.tag.matched_i)
  have h₁ := (List.mem_erase_of_ne ne).mpr ((d.spec i₁).mpr g.free₁)
  have one : (D.erase i₀).length + 1 = D.length := by
    rw [List.length_erase_of_mem h₀]
    exact Nat.sub_add_cancel (List.length_pos_of_mem h₀)
  have two : ((D.erase i₀).erase i₁).length + 1 = (D.erase i₀).length := by
    rw [List.length_erase_of_mem h₁]
    exact Nat.sub_add_cancel (List.length_pos_of_mem h₁)
  exact (congrArg (· + 1) two).trans one

def conflict (adj : V → V → Prop) [DecidableRel adj] (i₀ i₁ x : V) : Bool :=
  decide (adj x i₀ ∨ adj x i₁)

def conflicts (adj : V → V → Prop) [DecidableRel adj]
    (D : List V) (i₀ i₁ : V) : List V :=
  (remaining D i₀ i₁).filter (conflict adj i₀ i₁)

def choices (adj : V → V → Prop) [DecidableRel adj]
    (D : List V) (i₀ i₁ : V) : List V :=
  (remaining D i₀ i₁).filter (fun v => !conflict adj i₀ i₁ v)

def targets (adj : V → V → Prop) [DecidableRel adj]
    (S D : List V) (i₀ i₁ safe : V) : List (List V) :=
  (choices adj D i₀ i₁).map (exchange S safe)

variable [DecidableRel adj]

theorem mem_conflicts (d : Enumeration adj S D) :
    x ∈ conflicts adj D i₀ i₁ ↔
      (x ≠ i₁ ∧ x ≠ i₀ ∧ Available adj S x) ∧ (adj x i₀ ∨ adj x i₁) := by
  rw [conflicts, List.mem_filter, mem_remaining d, conflict, decide_eq_true_eq]

theorem mem_choices (d : Enumeration adj S D) :
    x ∈ choices adj D i₀ i₁ ↔ Choice adj S i₀ i₁ x := by
  rw [choices, List.mem_filter, mem_remaining d, Bool.not_eq_true',
      conflict, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨n₁,n₀,av⟩,no⟩
    exact ⟨av,n₀,n₁,fun h => no (.inl h),fun h => no (.inr h)⟩
  · intro c
    exact ⟨⟨c.other₁,c.other₀,c.available⟩,fun h => h.elim c.misses₀ c.misses₁⟩

theorem choices_nodup (d : Enumeration adj S D) :
    (choices adj D i₀ i₁).Nodup :=
  List.filter_sublist.nodup ((d.nodup.erase i₀).erase i₁)

theorem conflicts_nodup (d : Enumeration adj S D) :
    (conflicts adj D i₀ i₁).Nodup :=
  List.filter_sublist.nodup ((d.nodup.erase i₀).erase i₁)

/-- No two of the generated targets even have the same membership predicate. -/
theorem targets_distinct (d : Enumeration adj S D) :
    (targets adj S D i₀ i₁ safe).Pairwise (fun U W => ¬ SameMembers U W) := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem
    (fun hx _ ne same => ne (choice_injective ((mem_choices d).mp hx) same))
    (choices_nodup d)

/-- Distinct forward images number D minus the two endpoints of i minus
the number of conflicting vertices. A vertex adjacent to both ends is
counted only once, so this result need not assume Property P. -/
theorem forward_count (graph : Simple adj) (nd : S.Nodup)
    (ind : Independent adj S) (g : Good adj S i₀ i₁ safe blocked)
    (d : Enumeration adj S D) :
    (targets adj S D i₀ i₁ safe).length + (conflicts adj D i₀ i₁).length + 2 = D.length ∧
    (conflicts adj D i₀ i₁).Nodup ∧
    (targets adj S D i₀ i₁ safe).Pairwise (fun U W => ¬ SameMembers U W) ∧
    (∀ T, T ∈ targets adj S D i₀ i₁ safe →
      ∃ x, Choice adj S i₀ i₁ x ∧ ForwardResult adj S T i₀ i₁ safe blocked x) := by
  refine ⟨?_, conflicts_nodup d, targets_distinct d, ?_⟩
  · have eq := (List.filter_append_perm (conflict adj i₀ i₁)
          (remaining D i₀ i₁)).length_eq
    rw [List.length_append] at eq
    rw [targets, List.length_map, Nat.add_comm (choices adj D i₀ i₁).length]
    exact (congrArg (· + 2) eq).trans (remaining_length graph d g)
  · intro T ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have c := (mem_choices d).mp hx
    exact ⟨x, c, forward_swap graph nd ind g c⟩

#print axioms selected_endpoint
#print axioms forward_swap
#print axioms choice_injective
#print axioms mem_conflicts
#print axioms targets_distinct
#print axioms forward_count

end VWCForward
