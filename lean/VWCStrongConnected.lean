import VWCQuotientConnectivity
import VWCStructuralExtra
set_option warningAsError true

namespace VWCStrongConnected
open VWCGraph VWCCharge VWCGraphFinal
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V} {pairs : List (V×V)} {j : V×V → V×V}

def ExtraAt (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (pairs : List (V×V)) (j : V×V → V×V) (q r : Nat) : Prop :=
  let ss := rank adj verts r
  let stat := row adj verts pairs j
  VWCCoefficients.ExtraLoss q r ss.length (total ss (fun s => (stat s).u))
    (total ss (fun s => loss q (stat s)))

/-- The sole remaining structural obligation for the connected theorem:
realize the Case B weighted bound from the rich center. -/
def RichProof (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (pairs : List (V×V)) (j : V×V → V×V) : Prop :=
  ∀ H ∈ pairs, 4 ≤ (VWCQuotientFan.leaves adj pairs H).length →
    ∀ q r : Nat, 7 ≤ q → pairs.length = r+q →
      VWCCoefficients.Exceptional pairs.length (r+1) → ExtraAt adj verts pairs j q r

theorem extra_branch (g : Context adj verts pairs j) (near : Neighbors pairs j)
    (conn : VWCQuotientConnectivity.Connected adj pairs)
    (rich : RichProof adj verts pairs j)
    (q r : Nat) (hq : 7 ≤ q) (hm : pairs.length = r+q)
    (needed : VWCCoefficients.Exceptional pairs.length (r+1)) :
    ExtraAt adj verts pairs j q r := by
  classical
  by_cases large : ∃ H ∈ pairs, 4 ≤ (VWCQuotientFan.leaves adj pairs H).length
  · obtain ⟨H,hH,hfan⟩ := large
    exact rich H hH hfan q r hq hm needed
  · have sp : VWCStructuralGraph.Sparse adj pairs := by
      refine ⟨?_,?_⟩
      · intro i hi t ht
        exact VWCQuotientConnectivity.wide conn g.setup.graph (by omega) hi ht
      · intro i hi
        have l : (VWCQuotientFan.leaves adj pairs i).length ≤ 3 := by
          by_cases b : 4 ≤ (VWCQuotientFan.leaves adj pairs i).length
          · exact False.elim (large ⟨i,hi,b⟩)
          · omega
        rw [List.countP_eq_length_filter]
        exact l
    exact VWCStructuralGraph.extra_A g near sp q r hq hm

theorem strict_connected (g : Context adj verts pairs j) (near : Neighbors pairs j)
    (conn : VWCQuotientConnectivity.VertexConnected adj verts)
    (rich : RichProof adj verts pairs j) (ht : pairs.length ≤ 35) :
    ∀ k, 1 ≤ k → k < pairs.length →
      coefs adj verts (k-1)*coefs adj verts (k+1) < coefs adj verts k*coefs adj verts k := by
  intro k hk hi
  let r := k-1
  let q := pairs.length-r
  have mr : pairs.length = r+q := by dsimp [q,r]; omega
  have kk : k=r+1 := by dsimp [r]; omega
  have connq := VWCQuotientConnectivity.contract_connected g.setup.allVerts g.setup.distinct g.once conn
  have ret := VWCGraphFinal.strict_rank g q r (by dsimp [q,r]; omega) mr ht
    (concrete_geometry g near mr)
    (fun m rankE => extra_branch g near connq rich q r
      (by rcases rankE with eq | eq <;> omega) mr (Or.inl ⟨m,rankE⟩))
  rw [kk]
  simpa using ret

theorem unimodal_connected (g : Context adj verts pairs j) (near : Neighbors pairs j)
    (conn : VWCQuotientConnectivity.VertexConnected adj verts)
    (rich : RichProof adj verts pairs j) (ht : pairs.length ≤ 37) :
    ∃ t, t ≤ pairs.length ∧ (∀ i, i < t → coefs adj verts i ≤ coefs adj verts (i+1)) ∧
      (∀ i, t ≤ i → i < pairs.length → coefs adj verts (i+1) ≤ coefs adj verts i) := by
  apply VWCCoefficients.nat_peak_of_no_rebound
  intro k hk hi
  let r := k-1
  let q := pairs.length-r
  have mr : pairs.length = r+q := by dsimp [q,r]; omega
  have kk : k=r+1 := by dsimp [r]; omega
  have connq := VWCQuotientConnectivity.contract_connected g.setup.allVerts g.setup.distinct g.once conn
  have ret := VWCGraphFinal.no_rebound_rank g q r (by dsimp [q,r]; omega) mr ht
    (concrete_geometry g near mr)
    (fun m rankE => extra_branch g near connq rich q r (by omega) mr (Or.inr ⟨m,rankE⟩))
  rw [kk]
  simpa using ret

#print axioms strict_connected
#print axioms unimodal_connected
end VWCStrongConnected
