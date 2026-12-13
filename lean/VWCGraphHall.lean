import VWCGraphHallBase
import VWCRankCount
set_option warningAsError true

/-!
Finite Hall theorem by induction on the left side. A tight nontrivial
subset splits the matching problem into two smaller ones. If no such
subset exists, remove one edge: every nonempty remaining subset had
at least one spare neighbor, which pays for the removed endpoint.
-/

namespace VWCGraphHall
variable {V : Type} [DecidableEq V] {M R X Y : List V} {x y : V}
    {adj : V → V → Prop} [DecidableRel adj]

def diff (M X : List V) := M.filter (fun v => !decide (v ∈ X))

theorem mem_diff : x ∈ diff M X ↔ x ∈ M ∧ x ∉ X := by
  simp [diff]

theorem diff_nd (nd : M.Nodup) : (diff M X).Nodup :=
  List.filter_sublist.nodup nd

theorem split_perm (nd : M.Nodup) (nx : X.Nodup) (sub : X ⊆ M) :
    (X ++ diff M X).Perm M := by
  let A := M.filter (fun v => decide (v ∈ X))
  have e : VWCForward.SameMembers X A := by
    intro v
    simp only [A,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨sub h,h⟩, And.right⟩
  have h : X.Perm A := VWCRankCount.perm_of_unique_members nx (List.filter_sublist.nodup nd) e
  exact (h.append_right (diff M X)).trans
    (List.filter_append_perm (fun v => decide (v ∈ X)) M)

omit [DecidableEq V] in
theorem tight_left (hall : Hall adj M R) (sub : X ⊆ M) :
    Hall adj X (neigh adj R X) := by
  intro Y ny yn
  have a := hall Y ny (fun _ m => sub (yn m))
  have e : neigh adj (neigh adj R X) Y = neigh adj R Y := by
    simp only [neigh,List.filter_filter]
    apply List.filter_congr
    intro v _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
    exact ⟨And.left,fun h => ⟨h,by
      obtain ⟨w,m,e⟩ := h
      exact ⟨w,yn m,e⟩⟩⟩
  rw [e]
  exact a

theorem tight_right (hall : Hall adj M R) (nr : R.Nodup)
    (nx : X.Nodup) (sub : X ⊆ M) (tight : X.length = (neigh adj R X).length) :
    Hall adj (diff M X) (diff R (neigh adj R X)) := by
  intro Y ny yn
  have apart : (X ++ Y).Nodup := by
    apply List.pairwise_append.mpr
    exact ⟨nx, ny, fun a ha b hb e => (mem_diff.mp (yn hb)).2 (e ▸ ha)⟩
  have union : X ++ Y ⊆ M := by
    intro a ha
    exact (List.mem_append.mp ha).elim (fun m => sub m) (fun m => (mem_diff.mp (yn m)).1)
  have h := hall _ apart union
  have cover : neigh adj R (X ++ Y) ⊆
      neigh adj R X ++ neigh adj (diff R (neigh adj R X)) Y := by
    intro b hb
    obtain ⟨mb,a,ma,e⟩ := mem_neigh.mp hb
    apply List.mem_append.mpr
    by_cases m : b ∈ neigh adj R X
    · exact .inl m
    · have skip : a ∉ X := fun mx => m (mem_neigh.mpr ⟨mb,a,mx,e⟩)
      exact .inr (mem_neigh.mpr
        ⟨mem_diff.mpr ⟨mb,m⟩,a,(List.mem_append.mp ma).resolve_left skip,e⟩)
  have le := VWCInverse.length_le_of_inclusion _ _ (neigh_nd nr) (fun _ m => cover m)
  rw [List.length_append] at h le
  omega

theorem strict_delete {a b : V} {rest : List V} (nr : R.Nodup)
    (hall : Hall adj (a::rest) R)
    (strict : ¬ ∃ X : List V, X.Nodup ∧ X ⊆ a::rest ∧ 0 < X.length ∧
      X.length < (a::rest).length ∧ X.length = (neigh adj R X).length) :
    Hall adj rest (R.erase b) := by
  intro Y ny yn
  by_cases z : Y.length = 0
  · rw [z]; exact Nat.zero_le _
  have proper := VWCInverse.length_le_of_inclusion Y rest ny (fun _ h => yn h)
  have ys : Y ⊆ a :: rest := fun _ h => List.mem_cons_of_mem _ (yn h)
  have ne : Y.length ≠ (neigh adj R Y).length :=
    fun eq => strict ⟨Y,ny,ys,Nat.pos_of_ne_zero z,Nat.lt_succ_of_le proper,eq⟩
  have ge := hall Y ny ys
  have sub : neigh adj R Y ⊆ b :: neigh adj (R.erase b) Y := by
    intro v hv
    by_cases e : v = b
    · exact List.mem_cons.mpr (.inl e)
    · obtain ⟨m,w⟩ := mem_neigh.mp hv
      exact List.mem_cons_of_mem _ (mem_neigh.mpr ⟨(List.mem_erase_of_ne e).mpr m,w⟩)
  have le := VWCInverse.length_le_of_inclusion _ _ (neigh_nd nr) (fun _ h => sub h)
  rw [List.length_cons] at le
  omega

/-- Balanced finite Hall theorem. The produced list remembers both
bijections, one to each side of the matching. -/
theorem balanced (ndM : M.Nodup) (ndR : R.Nodup) (eq : M.length = R.length)
    (hall : Hall adj M R) : ∃ ps : List (V×V), Matching adj M R ps := by
  classical
  generalize hn : M.length = n
  induction n using Nat.strongRecOn generalizing M R with
  | ind n ih =>
    by_cases split : ∃ X : List V, X.Nodup ∧ X ⊆ M ∧ 0 < X.length ∧
      X.length < M.length ∧ X.length = (neigh adj R X).length
    · obtain ⟨X,nx,sub,pos,sm,tight⟩ := split
      have left := split_perm ndM nx sub
      have right := split_perm ndR (neigh_nd ndR) (neigh_sub (adj := adj) (X := X))
      have ll := left.length_eq
      have rr := right.length_eq
      rw [List.length_append] at ll rr
      obtain ⟨P,p⟩ := ih X.length (by omega) nx (neigh_nd ndR) tight (tight_left hall sub) rfl
      have sizes : (diff M X).length = (diff R (neigh adj R X)).length := by omega
      obtain ⟨Q,b⟩ := ih (diff M X).length (by omega) (diff_nd ndM) (diff_nd ndR) sizes
        (tight_right hall ndR nx sub tight) rfl
      refine ⟨P ++ Q, ?_, ?_, ?_⟩
      · rw [List.map_append]; exact (p.left.append b.left).trans left
      · rw [List.map_append]; exact (p.right.append b.right).trans right
      · intro t ht
        exact (List.mem_append.mp ht).elim (p.edge t) (b.edge t)
    · cases M with
      | nil =>
        have e : R = [] := List.length_eq_zero_iff.mp eq.symm
        subst R
        exact ⟨[],List.Perm.nil,List.Perm.nil,by simp⟩
      | cons a rest =>
        have incl : [a] ⊆ a :: rest := by simp
        have pos : 0 < (neigh adj R [a]).length := hall [a] (by simp) incl
        obtain ⟨b,mb⟩ := List.length_pos_iff_exists_mem.mp pos
        obtain ⟨inR,x,mx,ab⟩ := mem_neigh.mp mb
        have ex := List.mem_singleton.mp mx
        subst x
        have small : rest.length < n := by simp at hn; omega
        have sizes : rest.length = (R.erase b).length := by
          rw [List.length_erase_of_mem inR, ← eq, List.length_cons, Nat.add_sub_cancel]
        obtain ⟨P,p⟩ := ih rest.length small (List.nodup_cons.mp ndM).2 (ndR.erase b) sizes
          (strict_delete ndR hall split) rfl
        refine ⟨(a,b)::P,List.Perm.cons _ p.left,
          (List.Perm.cons _ p.right).trans (List.perm_cons_erase inR).symm, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with e | m
        · subst t; exact ab
        · exact p.edge t m

omit [DecidableEq V] [DecidableRel adj] in
theorem original_nd {A B : Type} {xs : List A} {f : A → B}
    (nd : (xs.map f).Nodup) : xs.Nodup := by
  apply List.Pairwise.imp _ (List.pairwise_map.mp nd)
  exact fun h e => h (congrArg f e)

omit [DecidableRel adj] in
theorem count_self (nd : M.Nodup) (m : x ∈ M) :
    M.countP (fun y => decide (x=y)) = 1 := by
  have none : (M.erase x).countP (fun y => decide (x=y)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro y hy e
    exact nd.not_mem_erase ((of_decide_eq_true e).symm ▸ hy)
  rw [(List.perm_cons_erase m).countP_eq, List.countP_cons, none]
  simp

omit [DecidableRel adj] in
theorem count_congr {Y : Type} (xs : List Y) (p q : Y → Bool)
    (same : ∀ v ∈ xs, p v = q v) : xs.countP p = xs.countP q := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_congr same]

omit [DecidableRel adj] in
theorem face_exactly_once {ps : List (V×V)} (m : Matching adj M R ps)
    (ndM : M.Nodup) (ndR : R.Nodup) (partition : ∀ v, v ∈ R ↔ v ∉ M) (v : V) :
    ps.countP (VWCMaximal.face v) = 1 := by
  by_cases vm : v ∈ M
  · have vr : v ∉ R := fun h => (partition v).mp h vm
    have h := (m.left.countP_eq (fun y => decide (v=y))).trans (count_self ndM vm)
    rw [List.countP_map] at h
    refine (count_congr _ _ _ ?_).trans h
    intro t ht
    have rt := m.right.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have ne : v ≠ t.2 := fun e => vr (e.symm ▸ rt)
    simp only [VWCMaximal.face,Function.comp_apply,ne,or_false]
  · have vr := (partition v).mpr vm
    have h := (m.right.countP_eq (fun y => decide (v=y))).trans (count_self ndR vr)
    rw [List.countP_map] at h
    refine (count_congr _ _ _ ?_).trans h
    intro t ht
    have mt := m.left.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have ne : v ≠ t.1 := fun e => vm (e.symm ▸ mt)
    simp only [VWCMaximal.face,Function.comp_apply,ne,false_or]

/-- Concrete list of undirected matching edges, represented once each
with the endpoint in M first. Every vertex occurs in exactly one pair. -/
theorem perfect (ndM : M.Nodup) (ndR : R.Nodup) (eq : M.length = R.length)
    (partition : ∀ v, v ∈ R ↔ v ∉ M) (hall : Hall adj M R) :
    ∃ ps : List (V×V), ps.Nodup ∧ (∀ v, ps.countP (VWCMaximal.face v)=1) ∧
      (∀ p∈ps, adj p.1 p.2) ∧ ps.length=M.length := by
  obtain ⟨ps,m⟩ := balanced ndM ndR eq hall
  refine ⟨ps,original_nd (m.left.nodup_iff.mpr ndM),
    face_exactly_once m ndM ndR partition,m.edge,?_⟩
  simpa only [List.length_map] using m.left.length_eq

#print axioms balanced
#print axioms face_exactly_once
#print axioms perfect

end VWCGraphHall
