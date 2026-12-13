import VWCInverse
set_option warningAsError true
namespace VWCBudgetGeometry

def incidences {E : Type} (edges : List E) : List (E × Bool) :=
  edges.map (fun e => (e, false)) ++ edges.map (fun e => (e, true))

theorem mem_incidences {E : Type} (edges : List E) (p : E × Bool) :
    p ∈ incidences edges ↔ p.1 ∈ edges := by
  cases p with
  | mk e side =>
    cases side <;> simp [incidences, List.mem_map]

/-- Each bad tag can claim one incident endpoint with that tag, disjoint
from the good-tag conflict incidences. Capacity is two endpoints per edge,
not one per edge. -/
theorem bad_good_budget {E T : Type} [DecidableEq E] (edges : List E)
    (bad : List T) (good : List (E × Bool)) (tag : E × Bool → T)
    (choose : T → E × Bool)
    (nb : bad.Nodup) (ng : good.Nodup)
    (choice : ∀ t ∈ bad, (choose t).1 ∈ edges ∧ tag (choose t) = t)
    (good_geometry : ∀ p ∈ good, p.1 ∈ edges ∧ tag p ∉ bad) :
    bad.length + good.length ≤ 2 * edges.length := by
  have hfirst : (bad.map choose).Nodup :=
    VWCInverse.nodup_map_on bad choose nb (by
      intro t ht s hs he
      exact (choice t ht).2.symm.trans ((congrArg tag he).trans (choice s hs).2))
  have hn : ((bad.map choose) ++ good).Nodup := by
    -- Express no-duplicates as pairwise inequality across the concatenation.
    change List.Pairwise (fun x y => x ≠ y) (bad.map choose ++ good)
    apply List.pairwise_append.mpr
    refine ⟨hfirst, ng, ?_⟩
    intro p hp z hz eq
    obtain ⟨t, ht, htp⟩ := List.mem_map.mp hp
    have cl : tag z = t := by rw [← eq, ← htp]; exact (choice t ht).2
    exact (good_geometry z hz).2 (cl.symm ▸ ht)
  have all : ∀ p, p ∈ bad.map choose ++ good → p ∈ incidences edges := by
    intro p hp
    apply (mem_incidences edges p).mpr
    rcases List.mem_append.mp hp with left | right
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp left
      exact (choice t ht).1
    · exact (good_geometry p right).1
  have h := VWCInverse.length_le_of_inclusion _ _ hn all
  simpa [incidences, Nat.two_mul] using h

#print axioms bad_good_budget

end VWCBudgetGeometry
