import VWCGraphSaturation
import VWCGraphCounts
set_option warningAsError true

/-!
A directed nonmatching edge pays for at most one conflict: the endpoint
being charged belongs to exactly one matched pair. At saturation each
bad tag costs at least one conflict, so the same budget covers them too.
-/

namespace VWCGraph
open VWCForward VWCCharge VWCMaximal VWCPairStats VWCGraphCounts

theorem total_perm {Y : Type} {xs ys : List Y} (h : xs.Perm ys) (f : Y → Nat) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap a b t =>
    change f b + (f a + total t f) = f a + (f b + total t f)
    omega
  | trans _ _ h k => exact h.trans k

theorem total_append {Y : Type} (xs ys : List Y) (f : Y → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons a as ih =>
    change f a + total (as ++ ys) f = (f a + total as f) + total ys f
    rw [ih, Nat.add_assoc]

theorem total_incl {Y : Type} [DecidableEq Y] {xs ys : List Y}
    (nd : xs.Nodup) (inc : xs ⊆ ys) (f : Y → Nat) :
    total xs f ≤ total ys f := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    obtain ⟨na,nd'⟩ := List.nodup_cons.mp nd
    have ha := inc List.mem_cons_self
    have sub : as ⊆ ys.erase a := by
      intro v hv
      have ne : v ≠ a := fun eq => na (eq ▸ hv)
      exact (List.mem_erase_of_ne ne).mpr (inc (List.mem_cons_of_mem _ hv))
    rw [total_perm (List.perm_cons_erase ha) f]
    exact Nat.add_le_add_left (ih nd' sub) (f a)

variable {V : Type} [DecidableEq V] {verts S D : List V}
  {pairs : List (V × V)} {j : V × V → V × V}
  {adj : V → V → Prop} [DecidableRel adj] {r : Nat} {i : V × V}

def ends (ps : List (V × V)) := ps.flatMap (fun p => [p.1,p.2])

omit [DecidableRel adj] in
theorem ends_nodup (g : Setup adj verts pairs j)
    (once : ∀ v, pairs.countP (face v) = 1) (D : List V) :
    (ends (both D pairs)).Nodup := by
  have nd : (both D pairs).Nodup := List.filter_sublist.nodup g.distinct
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p hp
    exact List.nodup_cons.mpr
      ⟨fun h => unordered_mem_tag g p (mem_both.mp hp).1 (List.mem_singleton.mp h),
       by simp⟩
  · apply List.Pairwise.imp_of_mem _ nd
    intro p q hp hq ne x hx y hy e
    subst y
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    exact ne (common_pair pairs once x p q (mem_both.mp hp).1 (mem_both.mp hq).1 hx hy)

theorem ends_incl (D : List V) (pairs : List (V × V)) :
    ends (both D pairs) ⊆ D := by
  intro v hv
  obtain ⟨p,hp,x⟩ := List.mem_flatMap.mp hv
  obtain ⟨_,a,b⟩ := mem_both.mp hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at x
  rcases x with e | e
  · exact e.symm ▸ a
  · exact e.symm ▸ b

omit [DecidableEq V] in
theorem total_ends (ps : List (V × V)) (f : V → Nat) :
    total (ends ps) f = total ps (fun p => f p.1 + f p.2) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change f p.1 + (f p.2 + total (ends ps) f) =
      f p.1 + f p.2 + total ps (fun z => f z.1 + f z.2)
    rw [ih, Nat.add_assoc]

omit [DecidableRel adj] in
theorem outside_unmatched (once : ∀ v, pairs.countP (face v) = 1)
    (hi : i ∈ pairs) {a y : V} (side : a = i.1 ∨ a = i.2)
    (n₀ : y ≠ i.1) (n₁ : y ≠ i.2) : isMatched pairs a y = false := by
  apply decide_eq_false
  rintro (m | m)
  · have eq := common_pair pairs once a (a,y) i m hi (.inl rfl) side
    exact n₁ (congrArg Prod.snd eq)
  · have eq := common_pair pairs once a (y,a) i m hi (.inr rfl) side
    exact n₀ (congrArg Prod.fst eq)

theorem cost_at_most (g : Setup adj verts pairs j)
    (once : ∀ v, pairs.countP (face v) = 1) (S : List V) (hi : i ∈ pairs) :
    cost adj verts S i ≤
      (avail adj verts S).countP (nonmatch adj pairs i.1) +
      (avail adj verts S).countP (nonmatch adj pairs i.2) := by
  let D := avail adj verts S
  have en : Enumeration adj S D := avail_spec g.allVerts
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, ← List.length_append]
  apply VWCInverse.length_le_of_inclusion _ _ (conflicts_nodup en)
  intro y hy
  obtain ⟨⟨n₁,n₀,free⟩,edge⟩ := (mem_conflicts en).mp hy
  have m := (en.spec y).mpr free
  apply List.mem_append.mpr
  rcases edge with e | e
  · left
    apply List.mem_filter.mpr
    exact ⟨m,by simp [nonmatch,adjBool,g.graph.symm e,
                    outside_unmatched once hi (.inl rfl) n₀ n₁]⟩
  · right
    apply List.mem_filter.mpr
    exact ⟨m,by simp [nonmatch,adjBool,g.graph.symm e,
                    outside_unmatched once hi (.inr rfl) n₀ n₁]⟩

/-- Total conflict incidence on all double-available pairs, even the bad
ones, fits in the two orientations of each nonmatching edge. -/
theorem all_cost (g : Setup adj verts pairs j)
    (once : ∀ v, pairs.countP (face v) = 1) (S : List V) :
    total (both (avail adj verts S) pairs) (cost adj verts S) ≤
      2*A adj verts pairs S := by
  let D := avail adj verts S
  let B := nonmatch adj pairs
  let f := fun x => D.countP (B x)
  have sym : ∀ x y, B x y = B y x := by
    intro x y
    have e : adjBool adj x y = adjBool adj y x :=
      Bool.eq_iff_iff.mpr (by
        simp only [adjBool,decide_eq_true_eq]
        exact ⟨g.graph.symm,g.graph.symm⟩)
    simp only [B, nonmatch, e, matched_sym pairs x y]
  have diag : ∀ x, B x x = false := by simp [B, nonmatch, adjBool, g.graph.loopless]
  calc
    _ ≤ total (both D pairs) (fun p => f p.1 + f p.2) :=
      total_le _ _ _ (fun _ hp => cost_at_most g once S (mem_both.mp hp).1)
    _ = total (ends (both D pairs)) f := (total_ends _ _).symm
    _ ≤ total D f := total_incl (ends_nodup g once D) (ends_incl D pairs) f
    _ = 2*A adj verts pairs S := VWCEdgeCount.directed_twice D B sym diag

/-- This is the pair of local charge hypotheses in graph_bound, proved
directly from the graph rather than stipulated as numeric constraints. -/
theorem geometric_budget (g : Setup adj verts pairs j) (near : Neighbors pairs j)
    (once : ∀ v, pairs.countP (face v) = 1) (hs : S ∈ rank adj verts r) :
    let x := stats adj verts pairs j (A adj verts pairs) S
    x.a ≤ 2*x.A ∧ (pairs.length-r-x.u = 0 → x.b+x.a ≤ 2*x.A) := by
  let D := avail adj verts S
  let f := cost adj verts S
  let G := good D pairs j S
  let B := bad D pairs j S
  have partition : total G f + total B f = total (both D pairs) f :=
    (total_append G B f).symm.trans
      (total_perm (List.filter_append_perm (occupied j S) (both D pairs)) f)
  have cap := all_cost g once S
  change total (both D pairs) f ≤ 2*A adj verts pairs S at cap
  change total G f ≤ 2*A adj verts pairs S ∧
    (pairs.length-r-(both D pairs).length = 0 → B.length + total G f ≤ 2*A adj verts pairs S)
  constructor
  · omega
  · intro sat
    have pay := total_le B (fun _ => 1) f (fun _ m => bad_cost g near once hs sat m)
    rw [VWCIntegrated.total_const, Nat.mul_one] at pay
    omega

/-- Mathematical maximality condition for the finite perfect-matching model. -/
def AllMaximal (adj : V → V → Prop) (verts : List V) (m : Nat) : Prop :=
  ∀ t : List V, t.Nodup → Independent adj t →
    (∀ x ∈ t, x ∈ verts) →
    (∀ x ∈ verts, x ∉ t → ∃ y ∈ t, adj y x) → t.length = m

/-- The number of free matched pairs at S. -/
def freePairs (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (pairs : List (V × V)) (S : List V) :=
  (both (avail adj verts S) pairs).length

/-- The corrected extension inequality at any eligible rank of a graph
with a supplied perfect matching and a neighboring matched pair for each
matching edge. The graph is not required to be bipartite or connected.
No externally supplied list of independent sets, exchange relation, row
statistics, local charge estimate, or inequality of averages is used. -/
theorem graph_exchange (g : Setup adj verts pairs j) (near : Neighbors pairs j)
    (once : ∀ v, pairs.countP (face v) = 1)
    (well : AllMaximal adj verts pairs.length) (r : Nat) (hq : 2 ≤ pairs.length-r) :
    let q := pairs.length-r
    let ss := rank adj verts r
    let f := freePairs adj verts pairs
    (r+(2*q-2))*total ss (VWCRankCount.orderedCount adj verts) +
      (2*q-2)*total ss f ≤
      (r+(2*q-2))*total ss (fun s => (q-1)*(q+3*f s)) := by
  let q := pairs.length-r
  let ss := rank adj verts r
  let st := stats adj verts pairs j (A adj verts pairs)
  let C := fun x : Row => (q+x.u)*(q+x.u-1) - (2*x.u + 2*x.A)
  have hr : r ≤ pairs.length := by omega
  have dsize : ∀ s ∈ ss, (avail adj verts s).length = q + (st s).u :=
    fun _ hs => available_length g once well hs hr
  have count : ∀ s ∈ ss, VWCRankCount.orderedCount adj verts s + 2*(st s).u +
      2*(st s).A = (q+(st s).u)*(q+(st s).u-1) := by
    intro s hs
    rw [← dsize s hs]
    exact ordered_identity g once s
  have exactC : ∀ s ∈ ss, C (st s) = VWCRankCount.orderedCount adj verts s := by
    intro s hs
    dsimp only [C]
    rw [← count s hs, Nat.add_assoc, Nat.add_sub_cancel]
  have bound := graph_bound g q r hq (A adj verts pairs) C (by
    intro s hs
    have geom := geometric_budget g near once hs
    refine ⟨dsize s hs, double_le g once hs, geom.1, geom.2, ?_⟩
    show C (st s) + 2*(st s).u + 2*(st s).A = (q+(st s).u)*(q+(st s).u-1)
    rw [exactC s hs]; exact count s hs)
  have cnt : total (ss.map st) C = total ss (VWCRankCount.orderedCount adj verts) := by
    rw [VWCBridge.lens]
    exact Nat.le_antisymm
      (total_le _ _ _ (fun s hs => Nat.le_of_eq (exactC s hs)))
      (total_le _ _ _ (fun s hs => Nat.le_of_eq (exactC s hs).symm))
  change (r+(2*q-2))*total (ss.map st) C + (2*q-2)*total (ss.map st) Row.u ≤
      (r+(2*q-2))*total (ss.map st) (fun x => (q-1)*(q+3*x.u)) at bound
  rw [cnt, VWCBridge.lens, VWCBridge.lens] at bound
  exact bound

#print axioms all_cost
#print axioms geometric_budget
#print axioms graph_exchange

end VWCGraph
