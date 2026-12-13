import VWCConvolutionHall

/-! Public statement check. Express the hypotheses, the coefficient filter and
the two types of failure explicitly, so a change of notation cannot silently
weaken a released theorem. Only the enumeration of sublists is shared. -/
set_option warningAsError true
namespace Audit

theorem thresholds {V : Type} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (vs : List V) (nd : vs.Nodup) (full : ∀ v, v ∈ vs)
    (sym : ∀ x y, adj x y → adj y x) (irr : ∀ x, ¬ adj x x)
    (neighbour : ∀ x, ∃ y, adj x y)
    (half : ∀ S : List V, S.Nodup → (∀ x ∈ S, ∀ y ∈ S, ¬ adj x y) →
      (∀ x, x ∉ S → ∃ y ∈ S, adj y x) → 2 * S.length = vs.length) :
    let s := fun k : Nat => ((VWCGraph.subsets vs).filter fun S =>
      decide (S.length = k ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ adj x y)).length
    let m := vs.length / 2
    (∀ k, k ≤ m → 0 < s k) ∧ (∀ k, m < k → s k = 0) ∧
    (vs.length ≤ 70 → ∀ i, 1 ≤ i → i < m →
      s (i-1) * s (i+1) < s i * s i) ∧
    (vs.length ≤ 74 → ∃ p, p ≤ m ∧
      (∀ i, i < p → s i ≤ s (i+1)) ∧ (∀ i, p ≤ i → i < m → s (i+1) ≤ s i)) ∧
    ((∃ i, 1 ≤ i ∧ i < m ∧ s i * s i < s (i-1) * s (i+1)) → 72 ≤ vs.length) ∧
    ((¬ ∃ p, p ≤ m ∧ (∀ i, i < p → s i ≤ s (i+1)) ∧
      (∀ i, p ≤ i → i < m → s (i+1) ≤ s i)) → 76 ≤ vs.length) := by
  have h : VWCClassification.VeryWellCovered adj vs := by
    refine ⟨⟨nd, full⟩, ⟨fun {x y} => sym x y, irr⟩, ?_, ?_⟩
    · intro x _
      obtain ⟨y, e⟩ := neighbour x
      exact ⟨y, full y, e⟩
    · intro S d ind _ blocked
      exact half S d ind (fun x => blocked x (full x))
  obtain ⟨pos, zero, lc, uni⟩ := VWCConvolutionHall.rank_bounds h
  obtain ⟨badLC, badU⟩ := VWCConvolutionHall.counterexample_bounds h
  refine ⟨pos, zero, lc, uni, ?_, badU⟩
  rintro ⟨i, lo, hi, dip⟩
  exact badLC (fun ok => Nat.not_le_of_gt dip (ok i lo hi))

#print axioms VWCConvolutionHall.vwc_bounds
#print axioms VWCConvolutionHall.rank_bounds
#print axioms VWCConvolutionHall.counterexample_bounds
#print axioms Audit.thresholds
end Audit
