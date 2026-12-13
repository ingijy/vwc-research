import VWCGraphRich
import VWCStructuralFan
set_option warningAsError true

/-! Close the remaining rich-center interface by the actual rank encoder. -/
namespace VWCGraphComplete
open VWCGraphFinal VWCGraph VWCStrongConnected

variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
    {verts : List V} {pairs : List (V×V)} {j : V×V → V×V}

theorem rich (g : Context adj verts pairs j) : RichProof adj verts pairs j := by
  apply VWCGraphRich.rich_of_encoder g
  intro H hH large c d side mate shape r
  exact VWCStructuralFan.model g hH large side mate shape r

theorem thresholds (g : Context adj verts pairs j) (near : Neighbors pairs j)
    (conn : VWCQuotientConnectivity.VertexConnected adj verts) :
    (pairs.length ≤ 35 → ∀ k, 1 ≤ k → k < pairs.length →
      coefs adj verts (k-1)*coefs adj verts (k+1) < coefs adj verts k*coefs adj verts k) ∧
    (pairs.length ≤ 37 → ∃ t, t ≤ pairs.length ∧
      (∀ i, i < t → coefs adj verts i ≤ coefs adj verts (i+1)) ∧
      (∀ i, t ≤ i → i < pairs.length → coefs adj verts (i+1) ≤ coefs adj verts i)) :=
  ⟨strict_connected g near conn (rich g), unimodal_connected g near conn (rich g)⟩

#print axioms rich
#print axioms thresholds

end VWCGraphComplete
