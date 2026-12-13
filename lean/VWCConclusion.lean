import VWCGraphComplete
import VWCConvolutionSplit
import VWCMatePairs
set_option warningAsError true

namespace VWCConclusion
open VWCForward VWCGraph VWCConvolution
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V} {pairs : List (V×V)}

theorem all_rich : VWCConvolutionSplit.RichEverywhere := by
  intro W _ rel _ vertices es j ctx _
  exact VWCGraphComplete.rich ctx

/-- Both new thresholds, for a finite graph supplied with a perfect matching
and the VWC equal-size property. No connectivity or rank hypotheses. -/
theorem matched_bounds (u : Universe verts) (g : Simple adj) (nd : pairs.Nodup)
    (once : ∀ v, pairs.countP (VWCMaximal.face v) = 1)
    (matched : ∀ p∈pairs, adj p.1 p.2)
    (well : AllMaximal adj verts pairs.length) :
    (pairs.length ≤ 35 → StrictLC (VWCGraphFinal.coefs adj verts) pairs.length) ∧
    (pairs.length ≤ 37 → Unimodal (VWCGraphFinal.coefs adj verts) pairs.length) :=
  VWCConvolutionSplit.all_bounds all_rich u g nd once matched well

/-- Same conclusion with a fixed-point-free mate function, the usual
representation of a perfect matching. The pair list is constructed in Lean. -/
theorem mate_bounds (u : Universe verts) (g : Simple adj)
    (mate : VWCMatePairs.Mate adj)
    (well : ∀ t : List V, t.Nodup → Independent adj t →
      (∀ x ∈ t, x ∈ verts) →
      (∀ x ∈ verts, x ∉ t → ∃ y ∈ t, adj y x) →
      2*t.length = verts.length) :
    let n := (VWCMatePairs.pairList verts mate).length
    (verts.length ≤ 70 → StrictLC (VWCGraphFinal.coefs adj verts) n) ∧
    (verts.length ≤ 74 → Unimodal (VWCGraphFinal.coefs adj verts) n) := by
  have double := VWCMatePairs.double_length u mate
  have h := matched_bounds u g (VWCMatePairs.pairList_nodup u mate)
    (VWCMatePairs.face_once u mate) (VWCMatePairs.pairList_matched verts mate) (by
      intro T nd indep inverts max
      have sz := well T nd indep inverts max
      omega)
  exact ⟨fun le => h.1 (by omega),fun le => h.2 (by omega)⟩

#print axioms matched_bounds
#print axioms mate_bounds
end VWCConclusion
