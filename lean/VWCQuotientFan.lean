import VWCLeafShape
set_option warningAsError true
namespace VWCQuotientFan
open VWCForward VWCGraph VWCLeafShape
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V} {pairs : List (V×V)} {j : V×V → V×V}

def joined (adj : V → V → Prop) (p t : V×V) : Prop :=
  adj p.1 t.1 ∨ adj p.1 t.2 ∨ adj p.2 t.1 ∨ adj p.2 t.2

instance (p t : V×V) : Decidable (joined adj p t) := by unfold joined; infer_instance

def ng (adj : V → V → Prop) [DecidableRel adj] (pairs : List (V×V)) (p : V×V) :=
  pairs.filter (fun t => decide (t ≠ p ∧ joined adj p t))

def leaves (adj : V → V → Prop) [DecidableRel adj] (pairs : List (V×V)) (H : V×V) :=
  (ng adj pairs H).filter (fun t => decide ((ng adj pairs t).length = 1))

theorem mem_ng {p t : V×V} :
    t ∈ ng adj pairs p ↔ t ∈ pairs ∧ t ≠ p ∧ joined adj p t := by
  simp [ng]

theorem mem_leaves {H p : V×V} :
    p ∈ leaves adj pairs H ↔ p ∈ ng adj pairs H ∧ (ng adj pairs p).length = 1 := by
  simp [leaves]

omit [DecidableEq V] [DecidableRel adj] in
theorem joined_comm (g : Simple adj) {p t : V×V} (h : joined adj p t) :
    joined adj t p := by
  rcases h with h | h | h | h
  · exact Or.inl (g.symm h)
  · exact Or.inr (Or.inr (Or.inl (g.symm h)))
  · exact Or.inr (Or.inl (g.symm h))
  · exact Or.inr (Or.inr (Or.inr (g.symm h)))

omit [DecidableEq V] [DecidableRel adj] in
theorem edge_joins {p t : V×V} {x y : V} (xp : InPair p x) (yt : InPair t y)
    (e : adj x y) : joined adj p t := by
  rcases xp with h | h <;> rcases yt with l | l
  · exact Or.inl (h ▸ l ▸ e)
  · exact Or.inr (Or.inl (h ▸ l ▸ e))
  · exact Or.inr (Or.inr (Or.inl (h ▸ l ▸ e)))
  · exact Or.inr (Or.inr (Or.inr (h ▸ l ▸ e)))

theorem raw (g : VWCGraphFinal.Context adj verts pairs j)
    {H p : V×V} (hH : H ∈ pairs) (hL : p ∈ leaves adj pairs H) :
    p ∈ pairs ∧ p ≠ H ∧ RawLeaf adj H p := by
  obtain ⟨pt,one⟩ := mem_leaves.mp hL
  obtain ⟨hp,ne,join⟩ := mem_ng.mp pt
  have rev := joined_comm g.setup.graph join
  have hN : H ∈ ng adj pairs p := mem_ng.mpr ⟨hH,fun e => ne e.symm,rev⟩
  obtain ⟨q,eq⟩ := List.length_eq_one_iff.mp one
  have HQ : H=q := List.mem_singleton.mp (eq ▸ hN)
  refine ⟨hp,ne,⟨?_,?_⟩⟩
  · rcases rev with h | h | h | h
    · exact .inl ⟨p.1,.inl rfl,h⟩
    · exact .inr ⟨p.1,.inl rfl,h⟩
    · exact .inl ⟨p.2,.inr rfl,h⟩
    · exact .inr ⟨p.2,.inr rfl,h⟩
  · intro x y xp ynp xy
    obtain ⟨a,ha,ya⟩ := VWCGraphSetup.vertex_pair pairs g.once y
    have na : a ≠ p := fun e => ynp (e ▸ ya)
    have aN : a ∈ ng adj pairs p := mem_ng.mpr ⟨ha,na,edge_joins xp ya xy⟩
    have aq : a=q := List.mem_singleton.mp (eq ▸ aN)
    exact (aq.trans HQ.symm) ▸ ya

theorem find_two {α : Type} (xs : List α) (nd : xs.Nodup) (len : 2 ≤ xs.length) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b := by
  cases xs with
  | nil => simp at len
  | cons a tail =>
    cases tail with
    | nil => simp at len
    | cons b rest =>
      exact ⟨a,by simp,b,by simp,fun e => (List.nodup_cons.mp nd).1 (by simp [e])⟩

/-- Actual quotient-degree detector → center/fan geometry. -/
theorem detect_fan (g : VWCGraphFinal.Context adj verts pairs j)
    {H : V×V} (hH : H ∈ pairs) (large : 4 ≤ (leaves adj pairs H).length) :
    ∃ c d, ((c=H.1 ∧ d=H.2) ∨ (c=H.2 ∧ d=H.1)) ∧
      (∀ y, ¬InPair H y → ¬adj d y) ∧
      (∀ p ∈ leaves adj pairs H, Touch adj p c ∧ ¬Touch adj p d ∧
        ¬(adj p.1 c ∧ adj p.2 c) ∧
        ∀ x y, InPair p x → ¬InPair p y → adj x y → y=c) := by
  have nd : (leaves adj pairs H).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup g.setup.distinct)
  obtain ⟨a,ha,b,hb,ne⟩ := find_two _ nd (by omega)
  exact leaf_center g hH ha hb ne (fun p hp => raw g hH hp)

#print axioms detect_fan

end VWCQuotientFan
