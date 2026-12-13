import VWCForward
import VWCMatchingBasics
import VWCDoubleCount
set_option warningAsError true

namespace VWCMaximal
open VWCForward
variable {V : Type} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

def pick (s : List V) (x : V) : Bool :=
  decide (x ∉ s) && s.all (fun y => !decide (adj y x))

theorem pick_iff (s : List V) (x : V) : pick adj s x ↔ Available adj s x := by
  simp only [pick, Bool.and_eq_true_iff, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.outside,h.free⟩⟩

def grow (s todo : List V) : List V :=
  match todo with
  | [] => s
  | x :: xs => grow (if pick adj s x then x :: s else s) xs

theorem contains (s todo : List V) : ∀ x ∈ s, x ∈ grow adj s todo := by
  induction todo generalizing s with
  | nil => exact fun _ h => h
  | cons a rest ih =>
    intro x hx
    rw [grow]
    split
    · exact ih _ x (List.mem_cons_of_mem _ hx)
    · exact ih _ x hx

theorem all_in_universe (vertices s todo : List V)
    (hs : ∀ x ∈ s, x ∈ vertices) (ht : ∀ x ∈ todo, x ∈ vertices) :
    ∀ x ∈ grow adj s todo, x ∈ vertices := by
  induction todo generalizing s with
  | nil => exact hs
  | cons a rest ih =>
    intro x hx
    rw [grow] at hx
    have hr : ∀ y ∈ rest, y ∈ vertices := fun y hy => ht y (List.mem_cons_of_mem _ hy)
    split at hx
    · apply ih (a :: s) _ hr x hx
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact ht y (by simp)
      · exact hs y hm
    · exact ih s hs hr x hx

omit [DecidableEq V] [DecidableRel adj] in
theorem independent_cons {s : List V} {x : V}
    (graph : Simple adj) (hs : Independent adj s) (hx : Available adj s x) :
    Independent adj (x :: s) := by
  intro a ha b hb h
  rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
  · exact graph.loopless _ h
  · exact hx.free _ mb (graph.symm h)
  · exact hx.free _ ma h
  · exact hs _ ma _ mb h

theorem valid (graph : Simple adj) {s : List V} (todo : List V)
    (hs : Independent adj s) (nd : s.Nodup) :
    Independent adj (grow adj s todo) ∧ (grow adj s todo).Nodup := by
  induction todo generalizing s with
  | nil => exact ⟨hs,nd⟩
  | cons a rest ih =>
    rw [grow]
    split
    · rename_i h
      have av := (pick_iff adj s a).mp h
      exact ih (independent_cons adj graph hs av) (List.nodup_cons.mpr ⟨av.outside,nd⟩)
    · exact ih hs nd

/-- Any vertex visited but not picked is blocked by a vertex still present
at the end. Thus growing through the full universe produces a maximal set. -/
theorem blocks (s todo : List V) :
    ∀ x ∈ todo, x ∉ grow adj s todo → ∃ y ∈ grow adj s todo, adj y x := by
  induction todo generalizing s with
  | nil => simp
  | cons a rest ih =>
    intro x hx absent
    have cases_x := List.mem_cons.mp hx
    rw [grow] at absent ⊢
    by_cases h : pick adj s a = true
    · simp only [h, if_true] at absent ⊢
      rcases cases_x with rfl | ht
      · exact False.elim (absent (contains adj (x :: s) rest x (by simp)))
      · exact ih (a::s) x ht absent
    · simp only [h, if_false] at absent ⊢
      rcases cases_x with rfl | ht
      · have xns : x ∉ s := fun hx => absent (contains adj s rest x hx)
        have choose : ¬ ∀ y ∈ s, ¬ adj y x :=
          fun p => h ((pick_iff adj s x).mpr ⟨xns,p⟩)
        classical
        by_cases e : ∃ y ∈ s, adj y x
        · obtain ⟨y, hy, hxy⟩ := e
          exact ⟨y, contains adj s rest y hy, hxy⟩
        · exact False.elim (choose (fun y hy hyx => e ⟨y,hy,hyx⟩))
      · exact ih s x ht absent

def face (x : V) (pair : V × V) : Bool :=
  decide (x = pair.1 ∨ x = pair.2)

theorem face_iff (x : V) (pair : V × V) :
    face x pair ↔ x = pair.1 ∨ x = pair.2 := by simp [face]

omit [DecidableRel adj] in
theorem at_most_one {s : List V} {pair : V × V} (nd : s.Nodup)
    (ind : Independent adj s) (edge : adj pair.1 pair.2) :
    s.countP (fun x => face x pair) ≤ 1 := by
  let filt := s.filter (fun x => face x pair)
  have sub : filt.Nodup := List.filter_sublist.nodup nd
  have inside : ∀ x ∈ filt, x ∈ s ∧ (x = pair.1 ∨ x = pair.2) := by
    intro x hx
    have hh := List.mem_filter.mp hx
    exact ⟨hh.1,(face_iff x pair).mp hh.2⟩
  have leOne : filt.length ≤ 1 := by
    by_cases v : pair.1 ∈ s
    · have other : pair.2 ∉ s := fun u => ind _ v _ u edge
      have incl : ∀ x ∈ filt, x ∈ [pair.1] := by
        intro x hx
        rcases (inside x hx).2 with e | e
        · simp [e]
        · exact False.elim (other (e ▸ (inside x hx).1))
      exact VWCInverse.length_le_of_inclusion _ _ sub incl
    · have incl : ∀ x ∈ filt, x ∈ [pair.2] := by
        intro x hx
        rcases (inside x hx).2 with e | e
        · exact False.elim (v (e ▸ (inside x hx).1))
        · simp [e]
      exact VWCInverse.length_le_of_inclusion _ _ sub incl
  simpa only [List.countP_eq_length_filter] using leOne

private theorem sum_le_length {α : Type} (xs : List α) (f : α → Nat)
    (cap : ∀ x ∈ xs, f x ≤ 1) : (xs.map f).sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have h₁ := cap a (by simp)
    have h₂ := ih (fun x hx => cap x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem all_one {α : Type} (xs : List α) (f : α → Nat)
    (cap : ∀ x ∈ xs, f x ≤ 1) (full : (xs.map f).sum = xs.length) :
    ∀ x ∈ xs, f x = 1 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ca := cap a (by simp)
    have cr : ∀ x ∈ as, f x ≤ 1 := fun x hx => cap x (List.mem_cons_of_mem a hx)
    have tail := sum_le_length as f cr
    have ff : f a + (as.map f).sum = as.length + 1 := full
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih cr (by omega) x hx

omit [DecidableRel adj] in
/-- An independent set of size equal to the number of matching pairs must
meet each pair, as long as every selected vertex occurs in exactly one pair. -/
theorem meets_every_pair {s : List V} (pairs : List (V × V))
    (nd : s.Nodup) (ind : Independent adj s) (size : s.length = pairs.length)
    (once : ∀ x ∈ s, pairs.countP (face x) = 1)
    (matched : ∀ p ∈ pairs, adj p.1 p.2) :
    ∀ p ∈ pairs, p.1 ∈ s ∨ p.2 ∈ s := by
  have summed : (s.map (fun x => pairs.countP (face x))).sum = s.length := by
    clear size ind nd matched
    induction s with
    | nil => rfl
    | cons a rest ih =>
      have ha := once a (by simp)
      have hrest := ih (fun x hx => once x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hfull : (pairs.map (fun p => s.countP (fun x => face x p))).sum = pairs.length := by
    rw [← VWCDoubleCount.double_count s pairs face, summed, size]
  have pos := all_one pairs (fun p => s.countP (fun x => face x p))
      (fun p hp => at_most_one adj nd ind (matched p hp)) hfull
  intro p hp
  have hc : s.countP (fun x => face x p) = 1 := pos p hp
  rw [List.countP_eq_length_filter] at hc
  obtain ⟨x, hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (s.filter (fun x => face x p)).length)
  have hs := (List.mem_filter.mp hx).1
  rcases (face_iff x p).mp (List.mem_filter.mp hx).2 with e | e
  · exact Or.inl (e ▸ hs)
  · exact Or.inr (e ▸ hs)

/-- Build the pair-extension witness from a finite vertex universe, a
perfect matching, and the defining equal-size maximal-set property. -/
theorem maximal_to_pair_extension (vertices : List V) (pairs : List (V × V))
    (graph : Simple adj)
    (once : ∀ x ∈ vertices, pairs.countP (face x) = 1)
    (matched : ∀ p ∈ pairs, adj p.1 p.2)
    (well : ∀ t : List V, t.Nodup → Independent adj t →
      (∀ x ∈ t, x ∈ vertices) →
      (∀ x ∈ vertices, x ∉ t → ∃ y ∈ t, adj y x) →
      t.length = pairs.length)
    {s : List V} (nd : s.Nodup) (ind : Independent adj s)
    (inside : ∀ x ∈ s, x ∈ vertices) :
    ∃ t : List V, t.Nodup ∧ Independent adj t ∧
      (∀ x ∈ t, x ∈ vertices) ∧ (∀ x ∈ s, x ∈ t) ∧
      (∀ p ∈ pairs, p.1 ∈ t ∨ p.2 ∈ t) := by
  let t := grow adj s vertices
  obtain ⟨ti, tn⟩ := valid adj graph vertices ind nd
  have within := all_in_universe adj vertices s vertices inside (fun _ h => h)
  have tSize := well t tn ti within (blocks adj s vertices)
  exact ⟨t,tn,ti,within,contains adj s vertices,
    meets_every_pair adj pairs tn ti tSize (fun x hx => once x (within x hx)) matched⟩

#print axioms maximal_to_pair_extension

end VWCMaximal
