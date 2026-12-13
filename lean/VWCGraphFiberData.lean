import VWCGraphFan
set_option warningAsError true

/-! Interface for a lossless encoding on an actual rank. -/
namespace VWCGraphFiberData
open VWCGraph VWCStructuralB

structure Model {V : Type} (adj : V → V → Prop) [DecidableRel adj]
    (verts : List V) (c : V) (r : Nat) where
  encode : List V → Pattern
  outside : List V → List V
  decode : List V → Pattern → List V
  chosen : ∀ S ∈ rank adj verts r, c ∈ S → encode S ∈ VWCStructuralB.chosen
  recover : ∀ S ∈ rank adj verts r, c ∈ S → decode (outside S) (encode S) = S
  valid : ∀ S ∈ rank adj verts r, c ∈ S → ∀ p ∈ absent,
    weight p = weight (encode S) →
    let T := decode (outside S) p
    T ∈ rank adj verts r ∧ c ∉ T ∧ outside T = outside S ∧ encode T = p

end VWCGraphFiberData
