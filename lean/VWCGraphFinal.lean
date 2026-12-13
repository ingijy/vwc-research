import VWCGraphGeometry
import VWCGraphCounts
import VWCGraphSetup
import VWCCoefficients
set_option warningAsError true

namespace VWCGraphFinal
open VWCForward VWCGraph VWCCharge
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V} {pairs : List (V×V)} {j : V×V → V×V}

/-- Graph data directly corresponding to the matching-based written setup. -/
structure Context (adj : V → V → Prop) (verts : List V)
    (pairs : List (V×V)) (j : V×V → V×V) : Prop where
  setup : Setup adj verts pairs j
  once : ∀ v, pairs.countP (VWCMaximal.face v) = 1
  well : ∀ t : List V, t.Nodup → Independent adj t → (∀ x ∈ t, x ∈ verts) →
    (∀ x ∈ verts, x ∉ t → ∃ y ∈ t, adj y x) → t.length = pairs.length

def coefs (adj : V → V → Prop) [DecidableRel adj] (verts : List V) (k : Nat) : Nat :=
  (rank adj verts k).length

theorem rank_pos (g : Context adj verts pairs j) (k : Nat) (h : k ≤ pairs.length) :
    0 < coefs adj verts k := by
  let T := VWCMaximal.grow adj [] verts
  have ie : Independent adj ([] : List V) := by simp [Independent]
  obtain ⟨ti, tn⟩ := VWCMaximal.valid adj g.setup.graph verts ie (by simp)
  have ti' := VWCMaximal.all_in_universe adj verts [] verts (by simp) (fun _ h => h)
  have size := g.well T tn ti ti' (VWCMaximal.blocks adj [] verts)
  let P := T.take k
  have sub : P.Sublist T := List.take_sublist k T
  have pn := sub.nodup tn
  have pi : Independent adj P := fun a ha b hb => ti a (sub.subset ha) b (sub.subset hb)
  have plen : P.length = k := by simp [P, size, Nat.min_eq_left h]
  have rk : canon verts P ∈ rank adj verts k := rank_covers g.setup.allVerts pn plen pi
  exact List.length_pos_iff_exists_mem.mpr ⟨_,rk⟩

def row (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (pairs : List (V×V)) (j : V×V → V×V) (S : List V) : Row :=
  stats adj verts pairs j (VWCGraphCounts.A adj verts pairs) S

def C (q : Nat) (x : Row) : Nat := (q+x.u)*(q+x.u-1) - (2*x.u+2*x.A)

theorem local_counts (g : Context adj verts pairs j) {S : List V} {r q : Nat}
    (hs : S ∈ rank adj verts r) (h : pairs.length = r+q) :
    (avail adj verts S).length = q+(row adj verts pairs j S).u ∧
      C q (row adj verts pairs j S) = VWCRankCount.orderedCount adj verts S ∧
      C q (row adj verts pairs j S) + 2*(row adj verts pairs j S).u +
        2*(row adj verts pairs j S).A =
      (q+(row adj verts pairs j S).u)*(q+(row adj verts pairs j S).u-1) := by
  have hr : r ≤ pairs.length := by omega
  have d := VWCPairStats.available_length g.setup g.once g.well hs hr
  rw [h, Nat.add_sub_cancel_left] at d
  have count := VWCGraphCounts.ordered_identity g.setup g.once S
  rw [d] at count
  change (avail adj verts S).length = q+(both (avail adj verts S) pairs).length at d
  change _ ∧ (_ - _ = VWCRankCount.orderedCount adj verts S) ∧ _
  refine ⟨d, ?_, ?_⟩
  · simp only [C, row]
    simp only [stats]
    omega
  · simp only [C, row]
    simp only [stats]
    omega

/-- The exact inputs to the final coefficient theorem, from actual canonical
independent sets, plus the source-geometry obligation exposed by the base
exchange bound. -/
theorem graph_charge (g : Context adj verts pairs j) (q r : Nat) (hq : 2 ≤ q)
    (hm : pairs.length = r+q)
    (geo : ∀ S ∈ rank adj verts r,
      let x := row adj verts pairs j S
      x.u ≤ q ∧ x.a ≤ 2*x.A ∧ (q-x.u = 0 → x.b+x.a ≤ 2*x.A)) :
    let ss := rank adj verts r
    let stat := row adj verts pairs j
    let us := fun s => (stat s).u
    let cs := fun s => C q (stat s)
    let ls := fun s => loss q (stat s)
    total ss (fun s => q+us s) = (r+1)*coefs adj verts (r+1) ∧
    total ss cs = (r+1)*(r+2)*coefs adj verts (r+2) ∧
    (r+(2*q-2))*total ss cs+(2*q-2)*total ss us ≤
      (r+(2*q-2))*total ss (fun s => (q-1)*(q+3*us s)) ∧
    (∀ s ∈ ss, cs s+ls s=(q-1)*(q+3*us s)) := by
  let ss := rank adj verts r
  let st := row adj verts pairs j
  have base := graph_bound g.setup q r hq (VWCGraphCounts.A adj verts pairs) (C q)
    (fun s hs => ⟨(local_counts g hs hm).1, (geo s hs).1, (geo s hs).2.1,
      (geo s hs).2.2, (local_counts g hs hm).2.2⟩)
  change (r+(2*q-2))*total (ss.map st) (C q)+(2*q-2)*total (ss.map st) Row.u ≤
      (r+(2*q-2))*total (ss.map st) (fun x => (q-1)*(q+3*x.u)) at base
  rw [VWCBridge.lens, VWCBridge.lens, VWCBridge.lens] at base
  refine ⟨?_,?_,base,?_⟩
  · have first := VWCRankCount.total_available (r := r) g.setup.allVerts g.setup.graph
    change total ss (fun S => (avail adj verts S).length) = _ at first
    have eq : total ss (fun S => q+(st S).u) = total ss (fun S => (avail adj verts S).length) :=
      Nat.le_antisymm
        (total_le ss _ _ (fun s hs => Nat.le_of_eq (local_counts g hs hm).1.symm))
        (total_le ss _ _ (fun s hs => Nat.le_of_eq (local_counts g hs hm).1))
    exact eq.trans first
  · have second := VWCRankCount.total_ordered (r := r) g.setup.allVerts g.setup.graph
    have eq : total ss (fun S => C q (st S)) = total ss (VWCRankCount.orderedCount adj verts) :=
      Nat.le_antisymm
        (total_le ss _ _ (fun s hs => Nat.le_of_eq (local_counts g hs hm).2.1))
        (total_le ss _ _ (fun s hs => Nat.le_of_eq (local_counts g hs hm).2.1.symm))
    exact eq.trans second
  · intro s hs
    exact VWCExtension.identity q (st s).u (st s).A (C q (st s))
      (by omega) (geo s hs).1 (local_counts g hs hm).2.2

/-- Combinatorial rank conclusion, with separate obligations for the
geometric budgets and the three exceptional ranks. -/
theorem strict_rank (g : Context adj verts pairs j) (q r : Nat)
    (hq : 2 ≤ q) (hm : pairs.length = r+q) (ht : pairs.length ≤ 35)
    (geo : ∀ S ∈ rank adj verts r,
      let x := row adj verts pairs j S
      x.u ≤ q ∧ x.a ≤ 2*x.A ∧ (q-x.u = 0 → x.b+x.a ≤ 2*x.A))
    (extra : pairs.length = 35 → (r+1 = 17 ∨ r+1 = 18) →
      let ss := rank adj verts r
      let stat := row adj verts pairs j
      VWCCoefficients.ExtraLoss q r ss.length
        (total ss (fun s => (stat s).u)) (total ss (fun s => loss q (stat s)))) :
    coefs adj verts r * coefs adj verts (r+2) <
      coefs adj verts (r+1) * coefs adj verts (r+1) := by
  obtain ⟨one,two,ordinary,pointwise⟩ := graph_charge g q r hq hm geo
  exact VWCCoefficients.strict_of_charge (rank adj verts r) pairs.length (r+1) q r
    (fun S => (row adj verts pairs j S).u) (fun S => C q (row adj verts pairs j S))
    (fun S => loss q (row adj verts pairs j S))
    _ _ hq hm rfl ht (rank_pos g r (by omega)) (rank_pos g (r+1) (by omega))
    one two ordinary pointwise extra

theorem no_rebound_rank (g : Context adj verts pairs j) (q r : Nat)
    (hq : 2 ≤ q) (hm : pairs.length = r+q) (ht : pairs.length ≤ 37)
    (geo : ∀ S ∈ rank adj verts r,
      let x := row adj verts pairs j S
      x.u ≤ q ∧ x.a ≤ 2*x.A ∧ (q-x.u = 0 → x.b+x.a ≤ 2*x.A))
    (extra : pairs.length = 37 → r+1 = 22 →
      let ss := rank adj verts r
      let stat := row adj verts pairs j
      VWCCoefficients.ExtraLoss q r ss.length
        (total ss (fun s => (stat s).u)) (total ss (fun s => loss q (stat s)))) :
    coefs adj verts (r+1) ≤ coefs adj verts r →
      coefs adj verts (r+2) ≤ coefs adj verts (r+1) := by
  obtain ⟨one,two,ordinary,pointwise⟩ := graph_charge g q r hq hm geo
  exact VWCCoefficients.no_rebound_of_charge (rank adj verts r) pairs.length (r+1) q r
    (fun S => (row adj verts pairs j S).u) (fun S => C q (row adj verts pairs j S))
    (fun S => loss q (row adj verts pairs j S)) _ _
    hq hm rfl ht (rank_pos g r (by omega)) one two ordinary pointwise extra

theorem concrete_geometry (g : Context adj verts pairs j)
    (near : Neighbors pairs j) {q r : Nat} (hm : pairs.length = r+q)
    (S : List V) (hs : S ∈ rank adj verts r) :
    let x := row adj verts pairs j S
    x.u ≤ q ∧ x.a ≤ 2*x.A ∧ (q-x.u = 0 → x.b+x.a ≤ 2*x.A) := by
  let x := row adj verts pairs j S
  have heq : pairs.length-r=q := by omega
  have hdouble := double_le g.setup g.once hs
  have geom := geometric_budget g.setup near g.once hs
  change x.u ≤ pairs.length-r at hdouble
  change x.a ≤ 2*x.A ∧ (pairs.length-r-x.u = 0 → x.b+x.a ≤ 2*x.A) at geom
  rw [heq] at hdouble geom
  exact ⟨hdouble,geom⟩

/-- Strict log-concavity through 34 pairs for a matched VWC graph without
isolated matching components. The exchange relation and all row data are
now instantiated from the graph, not premises of this theorem. -/
theorem base_strict (g : Context adj verts pairs j) (near : Neighbors pairs j)
    (ht : pairs.length ≤ 34) :
    ∀ k, 1 ≤ k → k < pairs.length →
      coefs adj verts (k-1)*coefs adj verts (k+1) <
        coefs adj verts k*coefs adj verts k := by
  intro k hk hi
  let r := k-1
  let q := pairs.length-r
  have hk' : k=r+1 := by dsimp [r]; omega
  have q2 : 2 ≤ q := by dsimp [q,r]; omega
  have mq : pairs.length=r+q := by dsimp [q,r]; omega
  have got := strict_rank g q r q2 mq (by omega) (concrete_geometry g near mq)
    (fun e _ => False.elim (by omega))
  rw [hk']
  change coefs adj verts ((r+1)-1)*coefs adj verts (r+2) <
    coefs adj verts (r+1)*coefs adj verts (r+1)
  simpa using got

theorem base_no_rebound (g : Context adj verts pairs j) (near : Neighbors pairs j)
    (ht : pairs.length ≤ 36) :
    ∀ k, 1 ≤ k → k < pairs.length →
      coefs adj verts k ≤ coefs adj verts (k-1) →
      coefs adj verts (k+1) ≤ coefs adj verts k := by
  intro k hk hi
  let r := k-1
  let q := pairs.length-r
  have hk' : k=r+1 := by dsimp [r]; omega
  have q2 : 2 ≤ q := by dsimp [q,r]; omega
  have mq : pairs.length=r+q := by dsimp [q,r]; omega
  have got := no_rebound_rank g q r q2 mq (by omega) (concrete_geometry g near mq)
    (fun e _ => False.elim (by omega))
  rw [hk']
  change coefs adj verts (r+1) ≤ coefs adj verts ((r+1)-1) →
    coefs adj verts (r+2) ≤ coefs adj verts (r+1)
  simpa using got

theorem base_unimodal (g : Context adj verts pairs j) (near : Neighbors pairs j)
    (ht : pairs.length ≤ 36) :
    ∃ t, t ≤ pairs.length ∧ (∀ i, i < t → coefs adj verts i ≤ coefs adj verts (i+1)) ∧
      (∀ i, t ≤ i → i < pairs.length → coefs adj verts (i+1) ≤ coefs adj verts i) :=
  VWCCoefficients.nat_peak_of_no_rebound (coefs adj verts) pairs.length (base_no_rebound g near ht)

theorem base_deterministic (univ : Universe verts) (graph : Simple adj) (nd : pairs.Nodup)
    (once : ∀ v, pairs.countP (VWCMaximal.face v) = 1)
    (matched : ∀ p ∈ pairs, adj p.1 p.2)
    (well : AllMaximal adj verts pairs.length)
    (external : ∀ i ∈ pairs, ∃ v, v ≠ i.1 ∧ v ≠ i.2 ∧ (adj v i.1 ∨ adj v i.2)) :
    (pairs.length ≤ 34 → ∀ k, 1 ≤ k → k < pairs.length →
      coefs adj verts (k-1)*coefs adj verts (k+1) < coefs adj verts k*coefs adj verts k) ∧
    (pairs.length ≤ 36 → ∃ t, t ≤ pairs.length ∧
      (∀ i, i < t → coefs adj verts i ≤ coefs adj verts (i+1)) ∧
      (∀ i, t ≤ i → i < pairs.length → coefs adj verts (i+1) ≤ coefs adj verts i)) := by
  obtain ⟨select,gs,near⟩ := VWCGraphSetup.exists_setup univ graph nd once matched external
  let ctx : Context adj verts pairs select := ⟨gs,once,well⟩
  exact ⟨base_strict ctx near, base_unimodal ctx near⟩

#print axioms base_deterministic
#print axioms strict_rank
#print axioms no_rebound_rank
end VWCGraphFinal
