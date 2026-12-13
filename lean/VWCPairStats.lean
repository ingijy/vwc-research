import VWCEdgeCount
import VWCGraphTags
set_option warningAsError true

namespace VWCPairStats
open VWCCharge VWCForward VWCGraph
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts S : List V} {pairs : List (V × V)} {j : V × V → V × V}
variable {r : Nat}

def isMatched (pairs : List (V × V)) (x y : V) : Bool :=
  decide ((x,y) ∈ pairs ∨ (y,x) ∈ pairs)

def pairCount (D : List V) (p : V × V) : Nat :=
  D.countP (fun x => VWCMaximal.face x p)

omit [DecidableRel adj] in
private theorem pairCount_eq (D : List V) (nd : D.Nodup) (p : V × V) (distinct : p.1 ≠ p.2) :
    pairCount D p = (if p.1 ∈ D then 1 else 0) + (if p.2 ∈ D then 1 else 0) := by
  let a := p.1
  let b := p.2
  have hn : ([a,b] : List V).Nodup := by simp [a,b,distinct]
  have same : SameMembers (D.filter (fun x => VWCMaximal.face x p))
      (([a,b] : List V).filter (fun x => decide (x ∈ D))) := by
    intro x
    simp only [List.mem_filter, VWCMaximal.face_iff, List.mem_cons, List.not_mem_nil,
      or_false, decide_eq_true_eq, a, b]
    exact and_comm
  have h := (VWCRankCount.perm_of_unique_members
    (List.filter_sublist.nodup nd) (List.filter_sublist.nodup hn) same).length_eq
  change (D.filter (fun x => VWCMaximal.face x p)).length = _ at h
  unfold pairCount
  rw [List.countP_eq_length_filter, h]
  change (([a,b] : List V).filter (fun x => decide (x ∈ D))).length = _
  rw [← List.countP_eq_length_filter, List.countP_cons, List.countP_cons]
  simp [a,b,Nat.add_comm]

omit [DecidableRel adj] in
theorem total_pair (D : List V) (pairs : List (V × V))
    (once : ∀ v ∈ D, pairs.countP (VWCMaximal.face v) = 1) :
    total pairs (pairCount D) = D.length := by
  unfold total pairCount
  rw [← VWCDoubleCount.double_count D pairs VWCMaximal.face]
  change total D (fun v => pairs.countP (VWCMaximal.face v)) = D.length
  have le := total_le D _ (fun _ => 1) (fun v h => Nat.le_of_eq (once v h))
  have ge := total_le D (fun _ => 1) _ (fun v h => Nat.le_of_eq (once v h).symm)
  rw [Nat.le_antisymm le ge, VWCIntegrated.total_const, Nat.mul_one]

theorem pair_supply (g : Setup adj verts pairs j)
    (once : ∀ v, pairs.countP (VWCMaximal.face v) = 1)
    (well : ∀ t : List V, t.Nodup → Independent adj t →
      (∀ x ∈ t, x ∈ verts) →
      (∀ x ∈ verts, x ∉ t → ∃ y ∈ t, adj y x) →
      t.length = pairs.length)
    (hs : S ∈ rank adj verts r) (p : V×V) (hp : p ∈ pairs) :
    pairCount S p + pairCount (avail adj verts S) p =
      1 + if p.1 ∈ avail adj verts S ∧ p.2 ∈ avail adj verts S then 1 else 0 := by
  let D := avail adj verts S
  have edge := (g.tags p hp).matched_i
  have dist : p.1 ≠ p.2 := by
    intro h
    exact g.graph.loopless p.1 (h.symm ▸ edge)
  have ind := (mem_rank.mp hs).2.2
  have nd := row_nodup g.allVerts hs
  have en : Enumeration adj S D := avail_spec g.allVerts
  have block₁ : p.1 ∈ S → p.2 ∉ D :=
    fun h e => ((en.spec p.2).mp e).free p.1 h edge
  have block₂ : p.2 ∈ S → p.1 ∉ D :=
    fun h e => ((en.spec p.1).mp e).free p.2 h (g.graph.symm edge)
  obtain ⟨T, _, ti, _, sub, covers⟩ :=
    VWCMaximal.maximal_to_pair_extension adj verts pairs g.graph
      (fun v _ => once v) (fun i h => (g.tags i h).matched_i)
      well nd ind (fun v _ => g.allVerts.full v)
  have no_block : ∀ v ∈ T, v ∉ S → v ∈ D := by
    intro v hv hns
    exact (en.spec v).mpr ⟨hns, fun w hw => ti w (sub w hw) v hv⟩
  change pairCount S p + pairCount D p =
    1 + if p.1 ∈ D ∧ p.2 ∈ D then 1 else 0
  rw [pairCount_eq S nd p dist, pairCount_eq D en.nodup p dist]
  by_cases h₁ : p.1 ∈ S
  · have n1 : p.1 ∉ D := fun hd => ((en.spec p.1).mp hd).outside h₁
    have n2 : p.2 ∉ D := block₁ h₁
    have n3 : p.2 ∉ S := fun h₂ => ind p.1 h₁ p.2 h₂ edge
    simp [h₁,n1,n2,n3]
  · by_cases h₂ : p.2 ∈ S
    · have n1 : p.1 ∉ D := block₂ h₂
      have n2 : p.2 ∉ D := fun hd => ((en.spec p.2).mp hd).outside h₂
      simp [h₁,h₂,n1,n2]
    · have hD := (covers p hp).imp (fun a => no_block p.1 a h₁) (fun b => no_block p.2 b h₂)
      rcases hD with d₁ | d₂
      · by_cases d₂ : p.2 ∈ D <;> simp [h₁,h₂,d₁,d₂]
      · by_cases d₁ : p.1 ∈ D <;> simp [h₁,h₂,d₁,d₂]

/-- Global available-vertex count: D = m-r + u. Derives the input equality
for forward-choice counting from graph matching and maximality. -/
theorem available_length (g : Setup adj verts pairs j)
    (once : ∀ v, pairs.countP (VWCMaximal.face v) = 1)
    (well : ∀ t : List V, t.Nodup → Independent adj t →
      (∀ x ∈ t, x ∈ verts) →
      (∀ x ∈ verts, x ∉ t → ∃ y ∈ t, adj y x) →
      t.length = pairs.length)
    (hs : S ∈ rank adj verts r) (hr : r ≤ pairs.length) :
    (avail adj verts S).length = pairs.length-r+
      (both (avail adj verts S) pairs).length := by
  let D := avail adj verts S
  have f := total_pair S pairs (fun v _ => once v)
  have d := total_pair D pairs (fun v _ => once v)
  have t := (mem_rank.mp hs).2.1
  have sumEq : total pairs (fun p => pairCount S p + pairCount D p) =
      total pairs (fun p => 1 + if p.1 ∈ D ∧ p.2 ∈ D then 1 else 0) := by
    exact Nat.le_antisymm
      (total_le pairs _ _ (fun p hp => Nat.le_of_eq (pair_supply g once well hs p hp)))
      (total_le pairs _ _ (fun p hp => Nat.le_of_eq (pair_supply g once well hs p hp).symm))
  have eI : (fun p : V×V => if p.1 ∈ D ∧ p.2 ∈ D then 1 else 0) =
      (fun p => if decide (p.1 ∈ D ∧ p.2 ∈ D) then 1 else 0) := by
    funext p
    simp
  rw [total_add, total_add, f, d, VWCIntegrated.total_const, Nat.mul_one,
    eI, VWCEdgeCount.count_indicator] at sumEq
  rw [List.countP_eq_length_filter] at sumEq
  change S.length + D.length = pairs.length + (both D pairs).length at sumEq
  change D.length = pairs.length-r+(both D pairs).length
  omega

#print axioms available_length

end VWCPairStats
