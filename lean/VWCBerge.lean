import VWCMaximal
import VWCRankCount
set_option warningAsError true

namespace VWCBerge
open VWCForward
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V}

def neigh (adj : V → V → Prop) [DecidableRel adj] (vs X : List V) :=
  vs.filter (fun y => X.any (fun x => decide (adj x y)))

omit [DecidableEq V] in
theorem mem_neigh {X : List V} {y : V} :
    y ∈ neigh adj verts X ↔ y ∈ verts ∧ ∃ x ∈ X, adj x y := by
  simp [neigh,List.any_eq_true]

omit [DecidableEq V] in
theorem neigh_mono {X Y : List V} (sub : X ⊆ Y) :
    neigh adj verts X ⊆ neigh adj verts Y := by
  intro z hz
  obtain ⟨hv,x,hx,e⟩ := mem_neigh.mp hz
  exact mem_neigh.mpr ⟨hv,x,sub hx,e⟩

omit [DecidableEq V] [DecidableRel adj] in
theorem ind_sub {X Y : List V} (ind : Independent adj Y) (sub : X ⊆ Y) :
    Independent adj X := fun a ha b hb => ind a (sub ha) b (sub hb)

omit [DecidableEq V] in
theorem pair_filtered_count (L : List V) (p : V → Bool) :
    (L.filter p).length + (L.filter (fun v => !p v)).length = L.length := by
  have h := (List.filter_append_perm p L).length_eq
  rwa [List.length_append] at h

/-- Neighborhood expansion for finite well-covered graphs with no isolated
vertices. The argument picks a neighbor of x in the independent set, extends
that neighbor, and uses strong induction on the proper intersection. -/
theorem independent_expansion (graph : Simple adj) (vnd : verts.Nodup)
    (none_isolated : ∀ x ∈ verts, ∃ y ∈ verts, adj x y)
    (m : Nat)
    (well : ∀ T : List V, T.Nodup → Independent adj T → T ⊆ verts →
      (∀ x ∈ verts, x ∉ T → ∃ y ∈ T, adj y x) → T.length = m)
    (X : List V) (xn : X.Nodup) (xi : Independent adj X) (xin : X ⊆ verts) :
    X.length ≤ (neigh adj verts X).length := by
  generalize eq_len : X.length = n
  induction n using Nat.strongRecOn generalizing X with
  | ind n ih =>
    by_cases high : X.length ≤ (neigh adj verts X).length
    · simpa [eq_len] using high
    · have xpos : 0 < X.length := by omega
      obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp xpos
      obtain ⟨y,hy,xy⟩ := none_isolated x (xin hx)
      let J := VWCMaximal.grow adj [y] verts
      have j0 : Independent adj [y] := by
        intro a ha b hb
        have ea := List.mem_singleton.mp ha
        have eb := List.mem_singleton.mp hb
        exact ea.symm ▸ eb.symm ▸ graph.loopless y
      obtain ⟨ji,jn⟩ := VWCMaximal.valid adj graph verts j0 (by simp)
      have Jin : J ⊆ verts := VWCMaximal.all_in_universe adj verts [y] verts
        (fun z hz => (List.mem_singleton.mp hz).symm ▸ hy) (fun _ h => h)
      have Jsize : J.length = m := well J jn ji Jin (VWCMaximal.blocks adj [y] verts)
      have Jy : y∈J := VWCMaximal.contains adj [y] verts y (by simp)
      have Jx : x∉J := fun hh => ji x hh y Jy xy
      let N := neigh adj verts X
      let K := X.filter (fun v => decide (v∈J))
      let A := X.filter (fun v => !decide (v∈J))
      let B := J.filter (fun v => decide (v∈N))
      let T := J.filter (fun v => !decide (v∈N))
      have Kx : K ⊆ X := List.filter_sublist.subset
      have Kn : K.Nodup := List.filter_sublist.nodup xn
      have filtered : K.length < X.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,fun p => Jx (of_decide_eq_true p)⟩
      have Kexp := ih K.length (by omega) K Kn (ind_sub xi Kx) (fun _ h => xin (Kx h)) rfl
      have memA : ∀ v, v∈A ↔ v∈X ∧ v∉J := by intro v; simp [A]
      have memB : ∀ v, v∈B ↔ v∈J ∧ v∈N := by intro v; simp [B]
      have memT : ∀ v, v∈T ↔ v∈J ∧ v∉N := by intro v; simp [T]
      have An : A.Nodup := List.filter_sublist.nodup xn
      have Bn : B.Nodup := List.filter_sublist.nodup jn
      have Tn : T.Nodup := List.filter_sublist.nodup jn
      have NKnoB : ∀ v, v ∈ neigh adj verts K → v ∉ B := by
        intro v h hB
        obtain ⟨_,u,hu,edge⟩ := mem_neigh.mp h
        have uj : u∈J := of_decide_eq_true (List.mem_filter.mp hu).2
        exact ji u uj v ((memB v).mp hB).1 edge
      have NKplus : ((neigh adj verts K)++B).Nodup := by
        change List.Pairwise (fun x y => x ≠ y) ((neigh adj verts K)++B)
        exact List.pairwise_append.mpr ⟨List.filter_sublist.nodup vnd,Bn,
          fun v hv w hw e => NKnoB v hv (e.symm ▸ hw)⟩
      have inclu : ∀ v ∈ (neigh adj verts K)++B, v∈N := by
        intro v h
        exact (List.mem_append.mp h).elim (fun hh => neigh_mono Kx hh) (fun m => ((memB v).mp m).2)
      have total := VWCInverse.length_le_of_inclusion _ _ NKplus inclu
      rw [List.length_append] at total
      have cntX : K.length+A.length=X.length := pair_filtered_count X _
      have cntJ : B.length+T.length=J.length := pair_filtered_count J _
      have gt : J.length < (A++T).length := by
        rw [List.length_append]
        change ¬X.length ≤ N.length at high
        omega
      have nAT : (A++T).Nodup := by
        change List.Pairwise (fun x y => x ≠ y) (A++T)
        exact List.pairwise_append.mpr ⟨An,Tn,
          fun v hv w hw e => ((memA v).mp hv).2 (e.symm ▸ ((memT w).mp hw).1)⟩
      have iAT : Independent adj (A++T) := by
        intro v hv w hw e
        rcases List.mem_append.mp hv with va | vt <;>
          rcases List.mem_append.mp hw with wa | wt
        · exact xi v ((memA v).mp va).1 w ((memA w).mp wa).1 e
        · exact ((memT w).mp wt).2 (mem_neigh.mpr
            ⟨Jin ((memT w).mp wt).1,v,((memA v).mp va).1,e⟩)
        · exact ((memT v).mp vt).2 (mem_neigh.mpr
            ⟨Jin ((memT v).mp vt).1,w,((memA w).mp wa).1,graph.symm e⟩)
        · exact ji v ((memT v).mp vt).1 w ((memT w).mp wt).1 e
      have inAT : A++T ⊆ verts := fun _ h =>
        (List.mem_append.mp h).elim (fun a => xin ((memA _).mp a).1)
          (fun t => Jin ((memT _).mp t).1)
      let K' := VWCMaximal.grow adj (A++T) verts
      obtain ⟨ti,tn⟩ := VWCMaximal.valid adj graph verts iAT nAT
      have size := well K' tn ti (VWCMaximal.all_in_universe adj verts _ _ inAT (fun _ h => h))
        (VWCMaximal.blocks adj _ _)
      have le := VWCInverse.length_le_of_inclusion _ _ nAT
        (VWCMaximal.contains adj (A++T) verts)
      change (A++T).length ≤ K'.length at le
      omega

/-- Choose a maximum half-size independent set and its complement; the
proved neighborhood expansion is Hall's condition in this cut. -/
theorem hall_ready (graph : Simple adj) (vnd : verts.Nodup)
    (none_isolated : ∀ x ∈ verts, ∃ y ∈ verts, adj x y)
    (m : Nat) (fullLen : verts.length = 2*m)
    (well : ∀ T : List V, T.Nodup → Independent adj T → T ⊆ verts →
      (∀ x ∈ verts, x ∉ T → ∃ y ∈ T, adj y x) → T.length = m) :
    ∃ M R : List V, (M++R).Perm verts ∧ M.Nodup ∧ R.Nodup ∧
      (∀ x∈M, x∉R) ∧ M.length=R.length ∧
      (∀ X : List V, X.Nodup → X ⊆ M → X.length ≤ (neigh adj R X).length) := by
  let M := VWCMaximal.grow adj [] verts
  let R := verts.filter (fun x => !decide (x∈M))
  have indep : Independent adj ([] : List V) := by simp [Independent]
  obtain ⟨mi,mn⟩ := VWCMaximal.valid adj graph verts indep (by simp)
  have Min : M ⊆ verts := VWCMaximal.all_in_universe adj verts [] verts (by simp) (fun _ h => h)
  have size := well M mn mi Min (VWCMaximal.blocks adj [] verts)
  let F := verts.filter (fun x => decide (x∈M))
  have mf : M.Perm F := VWCRankCount.perm_of_unique_members mn
    (List.filter_sublist.nodup vnd) (fun x => by
      constructor
      · intro hx
        exact List.mem_filter.mpr ⟨Min hx,decide_eq_true hx⟩
      · intro hx
        exact of_decide_eq_true (List.mem_filter.mp hx).2)
  have full : (M++R).Perm verts :=
    (mf.append_right R).trans (List.filter_append_perm (fun x => decide (x∈M)) verts)
  have rsize := full.length_eq
  rw [List.length_append,fullLen] at rsize
  refine ⟨M,R,full,mn,List.filter_sublist.nodup vnd,?_,by omega,?_⟩
  · intro x hx hr
    simp [R,hx] at hr
  · intro X xn Xm
    have expansion := independent_expansion graph vnd none_isolated m well X xn (ind_sub mi Xm)
      (fun _ hx => Min (Xm hx))
    have e : VWCForward.SameMembers (neigh adj verts X) (neigh adj R X) := by
      intro y
      rw [mem_neigh,mem_neigh]
      constructor
      · rintro ⟨h,x,hx,xy⟩
        have nM : y∉M := fun mem => mi x (Xm hx) y mem xy
        exact ⟨List.mem_filter.mpr ⟨h,by simp [nM]⟩,x,hx,xy⟩
      · rintro ⟨h,x,hx,xy⟩
        exact ⟨(List.mem_filter.mp h).1,x,hx,xy⟩
    have ndN : (neigh adj verts X).Nodup := List.filter_sublist.nodup vnd
    have incl := VWCInverse.length_le_of_inclusion _ _ ndN (fun y => (e y).mp)
    exact Nat.le_trans expansion incl

#print axioms hall_ready
#print axioms independent_expansion

end VWCBerge
