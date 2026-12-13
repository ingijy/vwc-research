import VWCMatePairs
import VWCConvolutionTransport
set_option warningAsError true

namespace VWCMateBase
open VWCForward VWCGraph VWCConvolution
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V}

/-- A fixed-point-free adjacent mate involution and the VWC maximal-size
condition suffice for the base 34/36 ranks, including isolated edge components.
No ordered matching enumeration or exposure assumption is supplied. -/
theorem from_involution (u : Universe verts) (g : Simple adj)
    (m : VWCMatePairs.Mate adj)
    (well : ∀ t : List V, t.Nodup → Independent adj t →
      (∀ x ∈ t, x ∈ verts) →
      (∀ x ∈ verts, x ∉ t → ∃ y ∈ t, adj y x) →
      2*t.length = verts.length) :
    let n := (VWCMatePairs.pairList verts m).length
    (n ≤ 34 → StrictLC (VWCGraphFinal.coefs adj verts) n) ∧
    (n ≤ 36 → Unimodal (VWCGraphFinal.coefs adj verts) n) := by
  apply VWCConvolutionTransport.all_matched u g (VWCMatePairs.pairList_nodup u m)
    (VWCMatePairs.face_once u m) (VWCMatePairs.pairList_matched verts m)
  intro S nd ind inside maximal
  have h := well S nd ind inside maximal
  have e := VWCMatePairs.double_length u m
  omega

#print axioms from_involution
end VWCMateBase
