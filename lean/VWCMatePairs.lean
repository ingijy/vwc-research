import VWCPairStats
set_option warningAsError true
namespace VWCMatePairs
open VWCForward VWCGraph
variable {V : Type} [DecidableEq V]

theorem index_inj (vs : List V) {x y : V} (hx : x ∈ vs) (hy : y ∈ vs)
    (e : vs.idxOf x = vs.idxOf y) : x = y := by
  induction vs with
  | nil => simp at hx
  | cons a as ih =>
    by_cases e₁ : x=a <;> by_cases e₂ : y=a
    · exact e₁.trans e₂.symm
    · have ay : a ≠ y := fun z => e₂ z.symm
      simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,e₁,ay] at e
    · have ax : a ≠ x := fun z => e₁ z.symm
      simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,e₂,ax] at e
    · have nx : x∈as := (List.mem_cons.mp hx).resolve_left e₁
      have ny : y∈as := (List.mem_cons.mp hy).resolve_left e₂
      apply ih nx ny
      have ax : a ≠ x := fun z => e₁ z.symm
      have ay : a ≠ y := fun z => e₂ z.symm
      simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,ax,ay] at e
      exact e

structure Mate (adj : V → V → Prop) where
  f : V → V
  invol : ∀ v, f (f v) = v
  ne : ∀ v, f v ≠ v
  edge : ∀ v, adj v (f v)

def representatives {adj : V → V → Prop} (vs : List V) (m : Mate adj) :=
  vs.filter (fun v => decide (vs.idxOf v < vs.idxOf (m.f v)))

def pairList {adj : V → V → Prop} (vs : List V) (m : Mate adj) :=
  (representatives vs m).map (fun v => (v,m.f v))

theorem mem_pairList {adj : V → V → Prop} (vs : List V) (m : Mate adj) (p : V×V) :
    p ∈ pairList vs m ↔
      ∃ v ∈ vs, vs.idxOf v < vs.idxOf (m.f v) ∧ (v,m.f v)=p := by
  constructor
  · intro h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp h
    have hh := List.mem_filter.mp hv
    exact ⟨v, hh.1,of_decide_eq_true hh.2,e⟩
  · rintro ⟨v,hv,hlt,e⟩
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true hlt⟩,e⟩

theorem pairList_nodup {adj : V → V → Prop} {vs : List V} (u : Universe vs)
    (m : Mate adj) : (pairList vs m).Nodup :=
  VWCInverse.nodup_map_on _ _ (List.filter_sublist.nodup u.nodup)
    (fun _ _ _ _ e => congrArg Prod.fst e)

theorem pairList_matched {adj : V → V → Prop} (vs : List V) (m : Mate adj)
    (p : V×V) (h : p ∈ pairList vs m) : adj p.1 p.2 := by
  obtain ⟨v,_,_,rfl⟩ := (mem_pairList vs m p).mp h
  exact m.edge v

theorem member_unique {adj : V → V → Prop} {vs : List V} (u : Universe vs)
    (m : Mate adj) (x : V) :
    ∃ p ∈ pairList vs m, (x=p.1 ∨ x=p.2) ∧
      ∀ q ∈ pairList vs m, (x=q.1 ∨ x=q.2) → q=p := by
  have diff : vs.idxOf x ≠ vs.idxOf (m.f x) :=
    fun e => m.ne x (index_inj vs (u.full x) (u.full _) e).symm
  by_cases low : vs.idxOf x < vs.idxOf (m.f x)
  · refine ⟨(x,m.f x),(mem_pairList vs m _).mpr ⟨x,u.full x,low,rfl⟩,.inl rfl,?_⟩
    intro q hq face
    obtain ⟨v,_,hlt,rfl⟩ := (mem_pairList vs m q).mp hq
    rcases face with e | e
    · change x = v at e
      subst v; rfl
    · have e' : m.f x = v := by rw [e,m.invol]
      rw [← e',m.invol] at hlt
      exact False.elim (by omega)
  · have high : vs.idxOf (m.f x) < vs.idxOf x := by omega
    refine ⟨(m.f x,x),(mem_pairList vs m _).mpr
      ⟨m.f x,u.full _,by simpa [m.invol] using high, by simp [m.invol]⟩, .inr rfl,?_⟩
    intro q hq face
    obtain ⟨v,_,hlt,rfl⟩ := (mem_pairList vs m q).mp hq
    rcases face with e | e
    · change x = v at e
      subst v; exact False.elim (low hlt)
    · have e' : m.f x = v := by rw [e,m.invol]
      exact Prod.ext e'.symm e.symm

theorem face_once {adj : V → V → Prop} {vs : List V} (u : Universe vs)
    (m : Mate adj) (x : V) :
    (pairList vs m).countP (VWCMaximal.face x) = 1 := by
  obtain ⟨p,hp,face,unique⟩ := member_unique u m x
  have eq : SameMembers ((pairList vs m).filter (VWCMaximal.face x)) [p] := by
    intro q
    rw [List.mem_filter, VWCMaximal.face_iff, List.mem_singleton]
    exact ⟨fun ⟨hq,h⟩ => unique q hq h,fun h => h.symm ▸ ⟨hp,face⟩⟩
  rw [List.countP_eq_length_filter]
  exact (VWCRankCount.perm_of_unique_members (List.filter_sublist.nodup (pairList_nodup u m))
    (by simp) eq).length_eq

theorem double_length {adj : V → V → Prop} {vs : List V} (u : Universe vs)
    (m : Mate adj) : vs.length = 2*(pairList vs m).length := by
  have h1 := VWCPairStats.total_pair vs (pairList vs m) (fun x _ => face_once u m x)
  have h2 : ∀ p ∈ pairList vs m, VWCPairStats.pairCount vs p = 2 := by
    intro p hp
    obtain ⟨v,_,_,rfl⟩ := (mem_pairList vs m p).mp hp
    have eq : SameMembers (vs.filter (fun x => VWCMaximal.face x (v,m.f v))) [v,m.f v] := by
      intro x
      simp [VWCMaximal.face_iff,u.full x]
    rw [VWCPairStats.pairCount,List.countP_eq_length_filter]
    exact (VWCRankCount.perm_of_unique_members (List.filter_sublist.nodup u.nodup)
      (by simp [show v ≠ m.f v from fun e => m.ne v e.symm]) eq).length_eq
  have eh := Nat.le_antisymm (VWCCharge.total_le _ _ (fun _ => 2) (fun v h => Nat.le_of_eq (h2 v h)))
    (VWCCharge.total_le _ (fun _ => 2) _ (fun v h => Nat.le_of_eq (h2 v h).symm))
  rw [VWCIntegrated.total_const, Nat.mul_comm] at eh
  exact h1.symm.trans eh

#print axioms pairList_nodup
#print axioms face_once
#print axioms double_length

end VWCMatePairs
