import VWCStructuralFan
import VWCGraphPacking
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

/-!
A sharpness check for the *center frequency lemma*, not a counterexample
or an optimality claim for the new rank bounds. The graph is the corona of
a star with four leaves. At rank 2 exactly 4 of the 36 independent sets
select the center, so the universal 1/9 cannot be lowered at every rank.
-/
namespace VWCStructuralSharp
open VWCStructuralFiber VWCGraph VWCForward

abbrev X := Fin 5 × Bool
def c : X := (0,true)
def verts : List X := VWCStructuralB.product slots [false,true]
def pairs : List (X×X) := slots.map (fun i => ((i,false),(i,true)))

def adj (x y : X) : Prop :=
  (x.1=y.1 ∧ x.2 ≠ y.2) ∨
    (x.2=true ∧ y.2=true ∧
      ((x.1=0 ∧ y.1 ≠ 0) ∨ (x.1≠0 ∧ y.1=0)))
instance (x y : X) : Decidable (adj x y) := by unfold adj; infer_instance

theorem univ : Universe verts := by
  refine ⟨by decide,?_⟩
  rintro ⟨i,b⟩
  exact VWCStructuralB.product_mem.mpr ⟨in_slots i, by cases b <;> simp⟩

theorem simple : Simple adj := by
  constructor
  · intro x y h
    rcases h with ⟨e,n⟩ | ⟨a,b,ab | ab⟩
    · exact .inl ⟨e.symm,n.symm⟩
    · exact .inr ⟨b,a,.inr ⟨ab.2,ab.1⟩⟩
    · exact .inr ⟨b,a,.inl ⟨ab.2,ab.1⟩⟩
  · intro x
    simp [adj]

def frame : Frame adj c where
  point := fun i b => (i,b)
  apart := fun _ _ _ _ e => Prod.mk.inj e
  hub := rfl
  edge := fun _ => Or.inl ⟨rfl, by simp⟩
  block := fun i h => Or.inr ⟨rfl,rfl,.inr ⟨h,rfl⟩⟩
  closed := by
    rintro i b ⟨k,d⟩ nc e
    rcases e with ⟨eq,_⟩ | ⟨e₁,e₂,⟨e₃,_⟩ | ⟨_,e₄⟩⟩
    · exact .inr ⟨d,Prod.ext eq.symm rfl⟩
    · exact False.elim (nc (Prod.ext e₃ e₁))
    · exact .inl (Prod.ext e₄ e₂)

theorem four_leaves : verts.length = 10 ∧ pairs.length = 5 ∧
    (VWCQuotientFan.leaves adj pairs ((0,false),c)).length = 4 := by
  decide +kernel

theorem once : ∀ x : X, pairs.countP (VWCMaximal.face x) = 1 := by
  rintro ⟨i,b⟩
  have all : ∀ j : Fin 5, ∀ d : Bool, pairs.countP (VWCMaximal.face (j,d)) = 1 := by
    decide +kernel
  exact all i b

theorem mate : ∀ p ∈ pairs, adj p.1 p.2 := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact frame.edge i

theorem nonisolated : ∀ x ∈ verts, ∃ y ∈ verts, adj x y := by
  rintro ⟨i,b⟩ _
  cases b
  · exact ⟨_,univ.full _,frame.edge i⟩
  · exact ⟨_,univ.full _,simple.symm (frame.edge i)⟩

open VWCCharge

theorem well : AllMaximal adj verts pairs.length := by
  intro S nd ind _ maximal
  have eq : ∀ p ∈ pairs, VWCPairStats.pairCount S p = 1 := by
    intro p hp
    have le := VWCMaximal.at_most_one adj nd ind (mate p hp)
    have pos : 0 < VWCPairStats.pairCount S p := by
      apply List.countP_pos_iff.mpr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      by_cases h : (i,false) ∈ S
      · exact ⟨(i,false),h,(VWCMaximal.face_iff _ _).mpr (.inl rfl)⟩
      obtain ⟨⟨k,b⟩,hm,edge⟩ := maximal (i,false) (univ.full _) h
      have ki : k = i := by simp [adj] at edge; exact edge.1
      subst k
      refine ⟨(i,b),hm,(VWCMaximal.face_iff _ _).mpr ?_⟩
      cases b <;> simp
    exact Nat.le_antisymm le pos
  have t := VWCPairStats.total_pair S pairs (fun v _ => once v)
  have a := total_le pairs (VWCPairStats.pairCount S) (fun _ => 1)
    (fun i hi => Nat.le_of_eq (eq i hi))
  have b := total_le pairs (fun _ => 1) (VWCPairStats.pairCount S)
    (fun i hi => Nat.le_of_eq (eq i hi).symm)
  rw [Nat.le_antisymm a b, VWCIntegrated.total_const, Nat.mul_one] at t
  exact t.symm

theorem count_bound (r : Nat) :
    9 * VWCCharge.total (rank adj verts r) (fun s => (VWCGraphFan.centerChosen c s).toNat)
      ≤ (rank adj verts r).length :=
  VWCGraphPacking.few univ (frame.model univ simple r)

def two : List (List X) := rank adj verts 2
def twoCenter := two.filter (VWCGraphFan.centerChosen c)

theorem exact_two : two.length = 36 ∧ twoCenter.length = 4 := by decide +kernel
theorem sharp : 9 * twoCenter.length = two.length := by
  rw [exact_two.1,exact_two.2]

#print axioms well
#print axioms exact_two
#print axioms sharp
#print axioms count_bound
end VWCStructuralSharp
