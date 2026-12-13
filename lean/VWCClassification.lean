import VWCBerge
import VWCConvolutionGraph
set_option warningAsError true

namespace VWCClassification
open VWCForward VWCGraph
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V}

/-- Original graph-theoretic definition: a finite simple graph, no isolated
vertices, every maximal independent set contains exactly half the vertices.
Maximality is expressed by every outside vertex having an inside neighbor. -/
structure VeryWellCovered (adj : V → V → Prop) (verts : List V) : Prop where
  enumeration : Universe verts
  graph : Simple adj
  no_isolated : ∀ x∈verts, ∃ y∈verts, adj x y
  half : ∀ T : List V, T.Nodup → Independent adj T → T ⊆ verts →
    (∀ x ∈ verts, x ∉ T → ∃ y∈T, adj y x) → 2*T.length = verts.length

theorem order_even (h : VeryWellCovered adj verts) :
    verts.length = 2*(verts.length/2) := by
  let T := VWCMaximal.grow adj [] verts
  have j0 : Independent adj ([] : List V) := by simp [Independent]
  obtain ⟨ti,tn⟩ := VWCMaximal.valid adj h.graph verts j0 (by simp)
  have x := h.half T tn ti (VWCMaximal.all_in_universe adj verts [] verts (by simp) (fun _ g => g))
    (VWCMaximal.blocks adj [] verts)
  omega

omit [DecidableEq V] [DecidableRel adj] in
theorem maximal_size (h : VeryWellCovered adj verts) :
    ∀ T : List V, T.Nodup → Independent adj T → T ⊆ verts →
      (∀ x ∈ verts, x ∉ T → ∃ y∈T, adj y x) → T.length = verts.length/2 := by
  intro T nd ind inside max
  have x := h.half T nd ind inside max
  omega

theorem Hall_data (h : VeryWellCovered adj verts) :
    ∃ M R : List V, (M++R).Perm verts ∧ M.Nodup ∧ R.Nodup ∧
      (∀ x∈M, x∉R) ∧ M.length=R.length ∧
      (∀ X : List V, X.Nodup → X ⊆ M → X.length ≤ (VWCBerge.neigh adj R X).length) :=
  VWCBerge.hall_ready h.graph h.enumeration.nodup h.no_isolated (verts.length/2)
    (order_even h) (maximal_size h)

/-- Turn verified ranges into lower bounds on the vertices of a
counterexample, using the parity forced by the VWC definition. -/
theorem lower_orders (h : VeryWellCovered adj verts)
    (strict : verts.length ≤ 70 →
      VWCConvolution.StrictLC (VWCConvolutionGraph.coeff adj verts) (verts.length/2))
    (uni : verts.length ≤ 74 →
      VWCConvolution.Unimodal (VWCConvolutionGraph.coeff adj verts) (verts.length/2)) :
    (¬ VWCConvolution.StrictLC (VWCConvolutionGraph.coeff adj verts) (verts.length/2) →
      72 ≤ verts.length) ∧
    (¬ VWCConvolution.Unimodal (VWCConvolutionGraph.coeff adj verts) (verts.length/2) →
      76 ≤ verts.length) := by
  have even := order_even h
  constructor
  · intro fails
    by_cases l : verts.length ≤ 70
    · exact False.elim (fails (strict l))
    · omega
  · intro fails
    by_cases l : verts.length ≤ 74
    · exact False.elim (fails (uni l))
    · omega

#print axioms lower_orders
#print axioms order_even
#print axioms Hall_data

end VWCClassification
