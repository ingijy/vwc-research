import VWCInverse
set_option warningAsError true

/-!
Finite incidence counting for the VWC exchange. A row indexes a source set;
a column indexes a target set *with* the distinguished pair i. Boolean entries
are incidences, not multiplicities. A row lower bound therefore has to count
distinct tagged targets. The total identity also holds for repeated list entries.

The reverse-move bridge below needs no assumed column bound or injectivity of
inverse keys. Its external conditions are explicit in InverseData. This file
does not construct the graph, source enumeration, or forward row lower bound.
-/

namespace VWCDoubleCount

private theorem add_row {T : Type} (ts : List T) (f : T → Nat) (p : T → Bool) :
    (ts.map (fun t => f t + if p t then 1 else 0)).sum =
      ts.countP p + (ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [ih]
    omega

/-- Count every true matrix entry first by row, then by column. -/
theorem double_count {S T : Type} (ss : List S) (ts : List T) (rel : S → T → Bool) :
    (ss.map (fun s => ts.countP (rel s))).sum =
      (ts.map (fun t => ss.countP (fun s => rel s t))).sum := by
  induction ss with
  | nil =>
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_nil, Nat.zero_add]
      exact ih
  | cons s ss ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.countP_cons]
    exact (add_row ts (fun t => ss.countP (fun x => rel x t)) (rel s)).symm

private theorem sum_le {S : Type} (ss : List S) (f g : S → Nat)
    (h : ∀ s ∈ ss, f s ≤ g s) : (ss.map f).sum ≤ (ss.map g).sum := by
  induction ss with
  | nil => exact Nat.le_refl 0
  | cons s ss ih =>
    exact Nat.add_le_add (h s (by simp))
      (ih (fun x hx => h x (List.mem_cons_of_mem s hx)))

private theorem sum_cap {T : Type} (ts : List T) (f : T → Nat) (r : Nat)
    (h : ∀ t ∈ ts, f t ≤ r) : (ts.map f).sum ≤ r * ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem t hy))) (h t (by simp))

/-- A general two-sided counting inequality, with arbitrary row lower bounds. -/
theorem aggregate {S T : Type} (ss : List S) (ts : List T) (rel : S → T → Bool)
    (r : Nat) (lower : S → Nat)
    (hl : ∀ s ∈ ss, lower s ≤ ts.countP (rel s))
    (hc : ∀ t ∈ ts, ss.countP (fun s => rel s t) ≤ r) :
    (ss.map lower).sum ≤ r * ts.length := by
  calc
    _ ≤ (ss.map (fun s => ts.countP (rel s))).sum := sum_le ss _ _ hl
    _ = _ := double_count ss ts rel
    _ ≤ _ := sum_cap ts _ r hc

/-- The target and the two matching pairs i, j(i), with j's blocked endpoint
named so its cross edge into i can be supplied separately. -/
structure Tag (V : Type) where
  target : List V
  i₀ : V
  i₁ : V
  safe : V
  blocked : V

/-- Raw forward facts for a true incidence. w.1 is the vertex added in
forming the target, and w.2 is the old vertex of the neighboring pair j.
The old vertex was compatible with both endpoints of i. -/
structure Step {V : Type} (adj : V → V → Prop) (source : V → Prop)
    (tag : Tag V) (w : V × V) : Prop where
  old_in : source w.2
  new_out : ¬ source w.1
  old_pair : w.2 = tag.safe ∨ w.2 = tag.blocked
  free : ¬ adj w.2 tag.i₀ ∧ ¬ adj w.2 tag.i₁
  replace : ∀ x, x ∈ tag.target ↔ x = w.1 ∨ (x ≠ w.2 ∧ source x)

/-- A representation contract, not a cardinality conclusion. Duplicate-free
source indices and extensionality mean that each selected set occurs at most
once. The same tag (including j's endpoints) is used for all rows of a column.
Only true incidences require a witness; values on other cells are ignored. -/
structure InverseData (V : Type) {S T : Type} (ss : List S) (ts : List T)
    (rel : S → T → Bool) (r : Nat) where
  adj : V → V → Prop
  src : S → V → Prop
  tag : T → Tag V
  move : S → T → V × V
  nodup : ss.Nodup
  ext : ∀ s ∈ ss, ∀ z ∈ ss, (∀ x, src s x ↔ src z x) → s = z
  size : ∀ t ∈ ts, (tag t).target.length ≤ r
  edge : ∀ t ∈ ts, adj (tag t).blocked (tag t).i₀ ∨ adj (tag t).blocked (tag t).i₁
  step : ∀ s ∈ ss, ∀ t ∈ ts, rel s t = true → Step adj (src s) (tag t) (move s t)

theorem Step.legal {V : Type} {adj : V → V → Prop} {source : V → Prop}
    {tag : Tag V} {w : V × V} (h : Step adj source tag w) :
    VWCInverse.Legal adj tag.target tag.i₀ tag.i₁ tag.safe tag.blocked w := by
  exact ⟨(h.replace w.1).mpr (Or.inl rfl), h.old_pair, h.free⟩

/-- The same reverse move at a fixed tag determines the entire source set. -/
theorem Step.same_source {V : Type} {adj : V → V → Prop}
    {s z : V → Prop} {tag : Tag V} {w y : V × V}
    (hs : Step adj s tag w) (hz : Step adj z tag y) (eq : w = y) :
    ∀ x, s x ↔ z x := by
  subst y
  intro x
  exact (VWCInverse.recover_origin hs.old_in hs.new_out hs.replace x).trans
    (VWCInverse.recover_origin hz.old_in hz.new_out hz.replace x).symm

/-- Filtering a column gives distinct sources. Recover their source sets from
the inverse pairs to prove the *pairs* are distinct. Then use the cross edge
and VWCInverse.inverse_card_bound to count by removed vertex. -/
theorem column_inverse {V S T : Type} [DecidableEq V]
    {ss : List S} {ts : List T} {rel : S → T → Bool} {r : Nat}
    (audit : InverseData V ss ts rel r) (t : T) (ht : t ∈ ts) :
    ss.countP (fun s => rel s t) ≤ r := by
  let col := ss.filter (fun s => rel s t)
  let key := fun s => audit.move s t
  have mem : ∀ s ∈ col, s ∈ ss := fun _ h => (List.mem_filter.mp h).1
  have steps : ∀ s ∈ col, Step audit.adj (audit.src s) (audit.tag t) (key s) :=
    fun s h => audit.step s (mem s h) t ht (List.mem_filter.mp h).2
  have nd : col.Nodup := List.Nodup.sublist List.filter_sublist audit.nodup
  have distinct : (col.map key).Nodup := by
    apply VWCInverse.nodup_map_on col key nd
    intro s hs z hz e
    exact audit.ext s (mem s hs) z (mem z hz)
      (Step.same_source (steps s hs) (steps z hz) e)
  have legal : ∀ w ∈ col.map key, VWCInverse.Legal audit.adj (audit.tag t).target
      (audit.tag t).i₀ (audit.tag t).i₁ (audit.tag t).safe (audit.tag t).blocked w := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact (steps s hs).legal
  have bound := VWCInverse.inverse_card_bound (audit.edge t ht) (col.map key) distinct legal
  rw [List.length_map] at bound
  rw [List.countP_eq_length_filter]
  exact Nat.le_trans bound (audit.size t ht)

/-- The full aggregate interface with no assumed column cardinality. -/
theorem aggregate_inverse {V S T : Type} [DecidableEq V]
    (ss : List S) (ts : List T) (rel : S → T → Bool) (r : Nat) (lower : S → Nat)
    (hl : ∀ s ∈ ss, lower s ≤ ts.countP (rel s))
    (audit : InverseData V ss ts rel r) :
    (ss.map lower).sum ≤ r * ts.length :=
  aggregate ss ts rel r lower hl (column_inverse audit)

#print axioms double_count
#print axioms aggregate
#print axioms Step.same_source
#print axioms column_inverse
#print axioms aggregate_inverse

end VWCDoubleCount
