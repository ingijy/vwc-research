import VWCStrongConnected
import VWCConvolutionTransport
set_option warningAsError true

namespace VWCConnectedInterface
open VWCForward VWCGraph VWCConvolution VWCGraphFinal
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V} {pairs : List (V×V)}

omit [DecidableRel adj] in
theorem connected_external (u : Universe verts) (g : Simple adj)
    (nd : pairs.Nodup) (once : ∀ v, pairs.countP (VWCMaximal.face v)=1)
    (con : VWCQuotientConnectivity.VertexConnected adj verts)
    (hn : 2 ≤ pairs.length) :
    ∀ p∈pairs, ∃ v, v ≠ p.1 ∧ v ≠ p.2 ∧ (adj v p.1 ∨ adj v p.2) := by
  intro p hp
  have outside : ∃ t∈pairs, t ≠ p := by
    classical
    apply Classical.byContradiction
    intro no
    have incl : ∀ t∈pairs, t ∈ [p] := by
      intro t ht
      by_cases e : t=p
      · simp [e]
      · exact False.elim (no ⟨t,ht,e⟩)
    have one := VWCInverse.length_le_of_inclusion pairs [p] nd incl
    simp at one
    omega
  obtain ⟨t,ht,ne⟩ := outside
  have dt := VWCGraphSetup.disjoint_of_ne once ht hp ne
  have out : t.1 ∉ [p.1,p.2] := by simp [dt.1,dt.2.1]
  obtain ⟨x,hx,y,hy,edge⟩ := con [p.1,p.2]
    ⟨p.1,by simp,u.full _⟩ ⟨t.1,u.full _,out⟩
  have e : y ≠ p.1 ∧ y ≠ p.2 := by simpa using hy
  refine ⟨y,e.1,e.2,?_⟩
  have hx' : x = p.1 ∨ x = p.2 := by simpa using hx
  rcases hx' with rfl | rfl
  · exact .inl (g.symm edge)
  · exact .inr (g.symm edge)

def AllRich (adj : V → V → Prop) [DecidableRel adj] (verts : List V) (pairs : List (V×V)) :=
  ∀ j : V×V → V×V, Context adj verts pairs j →
    Neighbors pairs j → VWCStrongConnected.RichProof adj verts pairs j

theorem connected_bounds (u : Universe verts) (g : Simple adj) (nd : pairs.Nodup)
    (once : ∀ v, pairs.countP (VWCMaximal.face v)=1)
    (matched : ∀ p∈pairs, adj p.1 p.2)
    (well : AllMaximal adj verts pairs.length)
    (con : VWCQuotientConnectivity.VertexConnected adj verts)
    (rich : AllRich adj verts pairs) :
    (pairs.length ≤ 35 → StrictLC (coefs adj verts) pairs.length) ∧
    (pairs.length ≤ 37 → Unimodal (coefs adj verts) pairs.length) := by
  have base := VWCConvolutionTransport.all_matched u g nd once matched well
  by_cases size : 2 ≤ pairs.length
  · obtain ⟨j,setup,near⟩ := VWCGraphSetup.exists_setup u g nd once matched
       (connected_external u g nd once con size)
    let c : Context adj verts pairs j := ⟨setup,once,well⟩
    exact ⟨fun ht => VWCStrongConnected.strict_connected c near con (rich j c near) ht,
      fun ht => VWCStrongConnected.unimodal_connected c near con (rich j c near) ht⟩
  · exact ⟨fun _ => base.1 (by omega), fun _ => base.2 (by omega)⟩

#print axioms connected_bounds
end VWCConnectedInterface
