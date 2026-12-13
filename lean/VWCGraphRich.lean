import VWCGraphPacking
import VWCStrongConnected
set_option warningAsError true

/-!
Combine the concrete rich-center swaps with the center-frequency bound.
This file isolates the local encoding interface from the graph operations.
-/

namespace VWCGraphRich
open VWCGraph VWCGraphFan VWCCharge VWCGraphFinal VWCStrongConnected
open VWCQuotientFan VWCLeafShape VWCGraphFiberData

variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
    {verts : List V} {pairs L : List (V×V)} {j : V×V → V×V}
    {H : V×V} {c d : V} {q r : Nat}

theorem fan_of_shape (g : Context adj verts pairs j)
    (hub : H ∈ pairs) (large : 4 ≤ (leaves adj pairs H).length)
    (side : (c=H.1 ∧ d=H.2) ∨ (c=H.2 ∧ d=H.1))
    (shape : ∀ p ∈ leaves adj pairs H, Touch adj p c ∧ ¬Touch adj p d ∧
      ¬(adj p.1 c ∧ adj p.2 c) ∧
      ∀ x y, InPair p x → ¬InPair p y → adj x y → y=c) :
    Fan adj pairs H c (leaves adj pairs H) := by
  refine ⟨hub,side.imp And.left And.left,large,
    List.filter_sublist.nodup (List.filter_sublist.nodup g.setup.distinct),
    fun _ hp => (raw g hub hp).1, fun _ hp => (raw g hub hp).2.1, ?_⟩
  intro p hp x y m a b e
  exact (shape p hp).2.2.2 x y m (fun v => v.elim a b) e

theorem extra_B (g : Context adj verts pairs j)
    (fan : Fan adj pairs H c L) (hm : pairs.length = r+q)
    (m : Model adj verts c r) : ExtraAt adj verts pairs j q r := by
  let ss := rank adj verts r
  let u := freePairs adj verts pairs
  let a := VWCGraphCounts.A adj verts pairs
  let f := centerChosen c
  let Z := fun s => VWCStructuralB.low (u s) (f s)
  let F := fun s => (f s).toNat
  let l := fun s => VWCStructuralB.loss q (u s) (a s)
  have size : pairs.length-r = q := by omega
  have centers : 9 * total ss F ≤ ss.length := VWCGraphPacking.few g.setup.allVerts m
  have moves := low_mass g.setup fan g.once g.well r (by omega)
  dsimp only at moves
  rw [size] at moves
  have hu : ∀ s ∈ ss, u s ≤ q := by
    intro s hs
    rw [← size]
    exact double_le g.setup g.once hs
  have cov := total_le ss (fun _ => q)
    (fun s => q * Z s + q * F s + u s + l s)
    (fun s hs => VWCStructuralB.cover q (u s) (a s) (f s) (hu s hs))
  rw [VWCIntegrated.total_const, Nat.mul_comm ss.length, total_add, total_add,
    total_add,total_mul,total_mul] at cov
  apply Or.inr
  exact VWCStructuralB.loss_ineq ss.length q r (total ss u) (total ss l)
    (total ss F) (total ss Z) (VWCStructuralB.p q) cov centers moves

/-- Local construction requested for an oriented rich center. -/
def Builds (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (pairs : List (V×V)) : Prop :=
  ∀ H ∈ pairs, 4 ≤ (leaves adj pairs H).length →
  ∀ c d, ((c=H.1 ∧ d=H.2) ∨ (c=H.2 ∧ d=H.1)) →
    (∀ y, ¬InPair H y → ¬adj d y) →
    (∀ p ∈ leaves adj pairs H, Touch adj p c ∧ ¬Touch adj p d ∧
      ¬(adj p.1 c ∧ adj p.2 c) ∧
      ∀ x y, InPair p x → ¬InPair p y → adj x y → y=c) →
    ∀ r : Nat, Nonempty (Model adj verts c r)

theorem rich_of_encoder (g : Context adj verts pairs j)
    (make : Builds adj verts pairs) : RichProof adj verts pairs j := by
  intro H hH large q r _ hm _
  obtain ⟨c,d,side,mate,shape⟩ := detect_fan g hH large
  obtain ⟨m⟩ := make H hH large c d side mate shape r
  exact extra_B g (fan_of_shape g hH large side shape) hm m

#print axioms fan_of_shape
#print axioms extra_B
#print axioms rich_of_encoder
end VWCGraphRich
