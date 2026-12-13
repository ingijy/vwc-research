import VWCGraphEnum
import VWCMaximal
set_option warningAsError true

/-! Bipartite neighborhood convention used for the finite Hall argument. -/
namespace VWCGraphHall

variable {V : Type} {adj : V → V → Prop} [DecidableRel adj]
    {M R X : List V} {y : V}

def neigh (adj : V → V → Prop) [DecidableRel adj] (R X : List V) : List V :=
  R.filter (fun y => X.any (fun x => decide (adj x y)))

def Hall (adj : V → V → Prop) [DecidableRel adj] (M R : List V) : Prop :=
  ∀ X : List V, X.Nodup → X ⊆ M → X.length ≤ (neigh adj R X).length

theorem mem_neigh :
    y ∈ neigh adj R X ↔ y ∈ R ∧ ∃ x ∈ X, adj x y := by
  simp only [neigh,List.mem_filter,List.any_eq_true,decide_eq_true_eq]

theorem neigh_nd (nd : R.Nodup) : (neigh adj R X).Nodup :=
  List.filter_sublist.nodup nd

theorem neigh_sub : neigh adj R X ⊆ R := fun _ m => (mem_neigh.mp m).1

structure Matching (adj : V → V → Prop) (M R : List V) (ps : List (V×V)) : Prop where
  left : (ps.map Prod.fst).Perm M
  right : (ps.map Prod.snd).Perm R
  edge : ∀ p ∈ ps, adj p.1 p.2

end VWCGraphHall
