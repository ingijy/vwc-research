import Std
set_option warningAsError true

namespace VWCMatchingBasics

def Independent {V : Type} (adj : V → V → Prop) (s : V → Prop) : Prop :=
  ∀ a b, s a → s b → a ≠ b → ¬ adj a b

def Available {V : Type} (adj : V → V → Prop) (s : V → Prop) (x : V) : Prop :=
  ¬ s x ∧ ∀ a, s a → ¬ adj x a

/-- Any independent set can extend to an independent set meeting the fixed
matched pair. The VWC size condition plus a perfect matching gives this. -/
def PairExtension {V : Type} (adj : V → V → Prop) (p q : V) : Prop :=
  ∀ s, Independent adj s →
    ∃ t, Independent adj t ∧ (∀ x, s x → t x) ∧ (t p ∨ t q)

theorem unoccupied_pair_offers_vertex {V : Type} {adj : V → V → Prop}
    {p q : V} (extend : PairExtension adj p q) {s : V → Prop}
    (ind : Independent adj s) (hp : ¬s p) (hq : ¬s q) :
    Available adj s p ∨ Available adj s q := by
  obtain ⟨t, ti, contains, mp | mq⟩ := extend s ind
  · left
    refine ⟨hp, fun a ha => ti p a mp (contains a ha) ?_⟩
    exact fun e => hp (e.symm ▸ ha)
  · right
    refine ⟨hq, fun a ha => ti q a mq (contains a ha) ?_⟩
    exact fun e => hq (e.symm ▸ ha)

/-- Two endpoints in an extendible matched pair cannot have a common
external neighbor. This is the first matching compatibility property. -/
theorem no_common_neighbor {V : Type} {adj : V → V → Prop} {p q z : V}
    (extend : PairExtension adj p q) (zp : z ≠ p) (zq : z ≠ q) :
    ¬(adj z p ∧ adj z q) := by
  intro h
  let s : V → Prop := fun a => a = z
  have si : Independent adj s := by
    intro a b ha hb ne
    exact False.elim (ne (ha.trans hb.symm))
  obtain ⟨t, ti, contains, mp | mq⟩ := extend s si
  · exact ti z p (contains z rfl) mp zp h.1
  · exact ti z q (contains z rfl) mq zq h.2

/-- Distinct outside neighbors of opposite endpoints are adjacent; otherwise
the independent two-element set of those neighbors blocks both endpoints. -/
theorem opposite_neighbors_adjacent {V : Type} {adj : V → V → Prop}
    (symm : ∀ a b, adj a b → adj b a) {p q z w : V}
    (extend : PairExtension adj p q) (zp : z ≠ p) (wq : w ≠ q)
    (z_p : adj z p) (w_q : adj w q) : adj z w := by
  classical
  apply Classical.byContradiction
  intro no
  let s : V → Prop := fun a => a = z ∨ a = w
  have si : Independent adj s := by
    intro a b ha hb ne connected
    rcases ha with e | e <;> rcases hb with f | f
    · exact ne (e.trans f.symm)
    · exact no (e ▸ f ▸ connected)
    · exact no (symm w z (e ▸ f ▸ connected))
    · exact ne (e.trans f.symm)
  obtain ⟨t, ti, contains, mp | mq⟩ := extend s si
  · exact ti z p (contains z (Or.inl rfl)) mp zp z_p
  · exact ti w q (contains w (Or.inr rfl)) mq wq w_q

#print axioms unoccupied_pair_offers_vertex
#print axioms no_common_neighbor
#print axioms opposite_neighbors_adjacent

end VWCMatchingBasics
