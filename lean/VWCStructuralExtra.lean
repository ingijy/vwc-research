import VWCStructuralGraph
import VWCGraphFinal
set_option warningAsError true
set_option maxHeartbeats 1800000

/-!
Case A on an actual matched graph. The source sums, selector enumeration,
forward supply, inverse column counts, geometric budgets and edge ledgers
are all constructed here or in the imported modules. The remaining low-leaf
hypothesis is stated on the actual contracted matching graph.
-/

namespace VWCStructuralGraph
open VWCGraph VWCForward VWCStructuralSelectors VWCCharge VWCGraphFinal
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
    {verts : List V} {pairs : List (V×V)} {j : V×V → V×V}

/-- The pre-averaging exchange count, prior to any loss estimate. -/
theorem swap_concrete (g : Context adj verts pairs j)
    (q r : Nat) (hm : pairs.length=r+q) :
    total (rank adj verts r) (fun s => out q (row adj verts pairs j s)) ≤
      total (rank adj verts r) (fun s => bound r (row adj verts pairs j s)) := by
  let ss := rank adj verts r
  let ts := ss.flatMap (columns adj verts pairs j)
  let rel := related adj verts pairs j
  let cost := fun s => ts.countP (rel s)
  let st := row adj verts pairs j
  have totalCols : ts.length = total ss (fun s => (st s).b) := by
    dsimp only [ts]
    rw [List.length_flatMap]
    simp only [total,st,row,stats,columns,List.length_map]
  have inv : total ss cost ≤ r*ts.length :=
    VWCDoubleCount.aggregate_inverse ss ts rel r cost (fun _ _ => Nat.le_refl _)
      (audit g.setup r)
  rw [totalCols] at inv
  have fwd : total ss (fun s => out q (st s)) ≤
      total ss cost + total ss (fun s => (st s).a) := by
    rw [← total_add]
    apply total_le
    intro s hs
    have supply := row_bound g.setup hs
    rw [good_length (VWCGraphCounts.A adj verts pairs), (local_counts g hs hm).1] at supply
    exact supply
  change total ss (fun s => out q (st s)) ≤ total ss (fun s => r*(st s).b + (st s).a)
  rw [total_add,total_mul]
  exact Nat.le_trans fwd (Nat.add_le_add_right inv _)

theorem extra_A (g : Context adj verts pairs j) (near : Neighbors pairs j)
    (sp : Sparse adj pairs) (q r : Nat) (hq : 7 ≤ q) (hm : pairs.length=r+q) :
    let ss := rank adj verts r
    let stat := row adj verts pairs j
    VWCCoefficients.ExtraLoss q r ss.length
      (total ss (fun s => (stat s).u)) (total ss (fun s => loss q (stat s))) := by
  let ss := rank adj verts r
  let ks := allF pairs (ng adj pairs)
  let u := freePairs adj verts pairs
  let A := VWCGraphCounts.A adj verts pairs
  let st := fun s f => row adj verts pairs (turn adj f) s
  have ctx : ∀ f ∈ ks, Context adj verts pairs (turn adj f) :=
    fun _ hf => ⟨(oriented g.setup g.once hf).1, g.once,g.well⟩
  have np : 0 < ks.length :=
    VWCUniformChoices.selectors_pos id _ _ (fun _ hi => ng_pos g.setup near hi)
  have eq : pairs.length-r = q := by omega
  apply Or.inl
  apply VWCStructuralA.caseA ss ks st q r u A hq np
  · intro s hs
    exact (concrete_geometry g near hm s hs).1
  · intro s hs f hf
    have geo := concrete_geometry (ctx f hf) (oriented g.setup g.once hf).2 hm s hs
    exact ⟨rfl,bad_le_double A,geo.2.1⟩
  · intro s hs hz
    apply graph_zero g.setup near sp g.once hs
    rw [eq]
    exact hz
  · intro s hs ho
    apply graph_one g.setup near sp g.once hs
    rw [eq]
    exact ho
  · intro f hf
    exact swap_concrete (ctx f hf) q r hm

#print axioms swap_concrete
#print axioms extra_A
end VWCStructuralGraph
