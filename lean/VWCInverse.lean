import Std
set_option warningAsError true

/-!
A small machine-checked part of the VWC Research exchange proof.
Fix the target selected set (as a list) and its tagged matching pair i.
The fixed neighbor j(i) is unoccupied in the target. The two vertices of j(i)
are called safe and blocked; blocked has an edge into i. A reverse move
specifies the vertex removed from the target and the vertex restored in j(i).

This file does not formalize the construction of forward moves, the full
weighted exchange lemma, Favaron's theorem, or the numerical bounds.
-/

namespace VWCInverse

def Legal {V : Type} (adj : V → V → Prop) (target : List V)
    (i₀ i₁ safe blocked : V) (w : V × V) : Prop :=
  w.1 ∈ target ∧
  (w.2 = safe ∨ w.2 = blocked) ∧
  ¬ adj w.2 i₀ ∧ ¬ adj w.2 i₁

/-- A reverse move cannot restore the endpoint of j that is incompatible
with either available endpoint of i. -/
theorem restore_safe {V : Type} {adj : V → V → Prop} {target : List V}
    {i₀ i₁ safe blocked : V} {w : V × V}
    (edge : adj blocked i₀ ∨ adj blocked i₁)
    (legal : Legal adj target i₀ i₁ safe blocked w) : w.2 = safe := by
  rcases legal with ⟨_, eq | eq, not₀, not₁⟩
  · exact eq
  · rcases edge with e | e
    · exact False.elim (not₀ (eq.symm ▸ e))
    · exact False.elim (not₁ (eq.symm ▸ e))

/-- Two legal moves with the same removed vertex are equal. -/
theorem inverse_key_injective {V : Type} {adj : V → V → Prop}
    {target : List V} {i₀ i₁ safe blocked : V} {w z : V × V}
    (edge : adj blocked i₀ ∨ adj blocked i₁)
    (hw : Legal adj target i₀ i₁ safe blocked w)
    (hz : Legal adj target i₀ i₁ safe blocked z)
    (key : w.1 = z.1) : w = z :=
  Prod.ext key ((restore_safe edge hw).trans (restore_safe edge hz).symm)

/-- Recover the source set from the target and a particular inverse pair.
The premise encodes a genuine forward replacement of restored by removed. -/
theorem recover_origin {V : Type} {target : List V} {source : V → Prop}
    {removed restored : V}
    (old_in : source restored) (new_out : ¬ source removed)
    (replace : ∀ v, v ∈ target ↔ v = removed ∨ (v ≠ restored ∧ source v))
    (v : V) : source v ↔ v = restored ∨ (v ≠ removed ∧ v ∈ target) := by
  constructor
  · intro h
    by_cases e : v = restored
    · exact Or.inl e
    · have ne : v ≠ removed := fun eq => new_out (eq ▸ h)
      exact Or.inr ⟨ne, (replace v).mpr (Or.inr ⟨e, h⟩)⟩
  · rintro (e | ⟨ne, mem⟩)
    · exact e.symm ▸ old_in
    · rcases (replace v).mp mem with e | ⟨_, h⟩
      · exact False.elim (ne e)
      · exact h

/-- The cross edge is necessary for this key argument: on an edgeless
toy relation, two distinct restored vertices may both be legal. -/
example :
    Legal (fun (_ _ : Nat) => False) [4] 0 1 2 3 (4, 2) ∧
    Legal (fun (_ _ : Nat) => False) [4] 0 1 2 3 (4, 3) := by
  simp [Legal]

/-- A duplicate-free list included in another list has no more elements.
The induction explicitly removes the head from the larger list. -/
theorem length_le_of_inclusion {V : Type} [DecidableEq V]
    (xs ys : List V) (hn : xs.Nodup)
    (incl : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    have ha : a ∈ ys := incl a (by simp)
    have nd := List.nodup_cons.mp hn
    have hsub : ∀ x, x ∈ as → x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := by
        intro e
        subst x
        exact nd.1 hx
      have hy := incl x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hne).mpr hy
    have hle := ih (ys.erase a) nd.2 hsub
    rw [List.length_erase_of_mem ha] at hle
    simp only [List.length_cons]
    have positive : 0 < ys.length := List.length_pos_iff.mpr (List.ne_nil_of_mem ha)
    omega

/-- Mapping cannot introduce a duplicate on a list where the key is injective. -/
theorem nodup_map_on {α β : Type} (xs : List α) (f : α → β)
    (hn : xs.Nodup) (inj : ∀ x, x ∈ xs → ∀ y, y ∈ xs → f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have nd := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
      have e : x = a := inj x (List.mem_cons_of_mem a hx) a (by simp) he
      exact nd.1 (e ▸ hx)
    · exact ih nd.2 (fun x hx y hy => inj x (List.mem_cons_of_mem a hx)
                                          y (List.mem_cons_of_mem a hy))

/-- For a fixed target and tagged matching pair, at most |target| distinct
legal reverse moves are possible. No assumption about forward existence is
needed for this upper bound. -/
theorem inverse_card_bound {V : Type} [DecidableEq V] {adj : V → V → Prop}
    {target : List V} {i₀ i₁ safe blocked : V}
    (edge : adj blocked i₀ ∨ adj blocked i₁)
    (inverses : List (V × V)) (nodup : inverses.Nodup)
    (legal : ∀ w, w ∈ inverses → Legal adj target i₀ i₁ safe blocked w) :
    inverses.length ≤ target.length := by
  have keys_nodup : (inverses.map Prod.fst).Nodup :=
    nodup_map_on inverses Prod.fst nodup
      (fun w hw z hz e => inverse_key_injective edge (legal w hw) (legal z hz) e)
  have incl : ∀ x, x ∈ inverses.map Prod.fst → x ∈ target := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact (legal w hw).1
  simpa only [List.length_map] using
    (length_le_of_inclusion (inverses.map Prod.fst) target keys_nodup incl)

#print axioms recover_origin
#print axioms inverse_card_bound

end VWCInverse
