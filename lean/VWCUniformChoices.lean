import VWCEdgeCount
set_option warningAsError true

namespace VWCUniformChoices
open VWCCharge
variable {I J : Type} [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
def selectors (fallback : I → J) (neighbors : I → List J) : List I → List (I → J)
  | [] => [fallback]
  | i::is => (neighbors i).flatMap (fun n =>
      (selectors fallback neighbors is).map (fun f t => if t=i then n else f t))

omit [DecidableEq J] in
theorem selectors_length (fallback : I → J) (ng : I → List J) (a : I) (tail : List I) :
    (selectors fallback ng (a::tail)).length =
      (ng a).length*(selectors fallback ng tail).length := by
  rw [selectors, List.length_flatMap]
  simp only [List.length_map]
  exact VWCIntegrated.total_const _ _

omit [DecidableEq J] in
theorem selectors_pos (fallback : I → J) (ng : I → List J) (is : List I)
    (nonempty : ∀ i ∈ is, 0 < (ng i).length) :
    0 < (selectors fallback ng is).length := by
  induction is with
  | nil => simp [selectors]
  | cons a as ih =>
    rw [selectors_length]
    exact Nat.mul_pos (nonempty a (by simp))
      (ih (fun v h => nonempty v (List.mem_cons_of_mem _ h)))

omit [DecidableEq J] in
theorem selectors_legal (fallback : I → J) (ng : I → List J) (is : List I)
    (nd : is.Nodup) {i : I} (hi : i ∈ is) {f : I → J}
    (hf : f ∈ selectors fallback ng is) : f i ∈ ng i := by
  induction is generalizing f with
  | nil => simp at hi
  | cons a as ih =>
    have ht := List.nodup_cons.mp nd
    rw [selectors] at hf
    obtain ⟨n,hn,m⟩ := List.mem_flatMap.mp hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp m
    rcases List.mem_cons.mp hi with rfl | h
    · simpa using hn
    · have e : i ≠ a := fun eq => ht.1 (eq ▸ h)
      simpa [e] using ih ht.2 h hg

private theorem count_const {α : Type} (xs : List α) (p : Bool) :
    xs.countP (fun _ => p) = if p then xs.length else 0 := by
  cases p <;> induction xs <;> simp_all

omit [DecidableEq I] in
private theorem only_once (xs : List J) (nd : xs.Nodup) {x : J} (h : x ∈ xs) :
    xs.countP (fun a => decide (a=x)) = 1 := by
  rw [List.countP_eq_length_filter]
  have hEquiv : VWCForward.SameMembers (xs.filter (fun a => decide (a=x))) [x] := by
    intro a
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
    exact ⟨And.right,fun e => ⟨e.symm ▸ h,e⟩⟩
  exact (VWCRankCount.perm_of_unique_members (List.filter_sublist.nodup nd)
    (by simp) hEquiv).length_eq

/-- Uniform frequency of each choice at any one index. Enumeration multiplicity
does not require comparing functions for equality. -/
theorem frequency (fallback : I → J) (ng : I → List J) (is : List I)
    (nd : is.Nodup) (distinct : ∀ i ∈ is, (ng i).Nodup)
    {i : I} (hi : i ∈ is) {j : J} (hj : j ∈ ng i) :
    (ng i).length * (selectors fallback ng is).countP (fun f => decide (f i=j)) =
      (selectors fallback ng is).length := by
  induction is with
  | nil => simp at hi
  | cons a tail ih =>
    have nds := List.nodup_cons.mp nd
    have target := selectors_length fallback ng a tail
    have expand :
        (selectors fallback ng (a::tail)).countP (fun f => decide (f i=j)) =
          total (ng a) (fun n => (selectors fallback ng tail).countP
            (fun f => decide ((if i=a then n else f i)=j))) := by
      rw [selectors, List.countP_flatMap]
      unfold total
      apply congrArg List.sum
      simp only [List.countP_map, Function.comp_def]
    rw [expand,target]
    rcases List.mem_cons.mp hi with rfl | hi
    · have h : (fun n => (selectors fallback ng tail).countP
          (fun f => decide ((if i=i then n else f i)=j))) =
          (fun n => if decide (n=j) then (selectors fallback ng tail).length else 0) := by
        funext n
        simp [count_const]
      rw [h, VWCRankCount.total_indicator]
      rw [VWCIntegrated.total_const, ← List.countP_eq_length_filter,
        only_once _ (distinct i (by simp)) hj, Nat.one_mul]
    · have e : i ≠ a := fun he => nds.1 (he ▸ hi)
      have h : (fun n => (selectors fallback ng tail).countP
          (fun f => decide ((if i=a then n else f i)=j))) =
          (fun _ => (selectors fallback ng tail).countP (fun f => decide (f i=j))) := by
        funext n
        simp [e]
      rw [h, VWCIntegrated.total_const]
      have smaller := ih nds.2 (fun v hv => distinct v (List.mem_cons_of_mem _ hv)) hi
      rw [Nat.mul_left_comm, smaller]

#print axioms selectors_legal
#print axioms frequency
end VWCUniformChoices
