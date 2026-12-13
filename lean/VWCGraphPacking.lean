import VWCGraphFiberData
set_option warningAsError true

/-!
For each local weight z, map every local pattern with center selected,
together with an index 0,...,7, injectively into the center-absent patterns
of the same weight. Recovery of the unchanged outside selection then lifts
this to an injection on the canonical independent-set rank. No fiber-size
inputs are used beyond the kernel-checked enumeration of local patterns.
-/

namespace VWCGraphPacking
open VWCStructuralB VWCGraphFiberData VWCGraph VWCGraphFan VWCCharge

def Embeds {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y) : Prop :=
  (∀ x ∈ xs, f x ∈ ys) ∧ ∀ x ∈ xs, ∀ z ∈ xs, f x = f z → x = z

theorem embed {X Y : Type} [DecidableEq X] (xs : List X) (ys : List Y) (y₀ : Y)
    (nx : xs.Nodup) (ny : ys.Nodup) (cap : xs.length ≤ ys.length) :
    ∃ f, Embeds xs ys f := by
  induction xs generalizing ys with
  | nil => exact ⟨fun _ => y₀, by simp [Embeds]⟩
  | cons a as ih =>
    cases ys with
    | nil => simp at cap
    | cons b bs =>
      obtain ⟨na,ha⟩ := List.nodup_cons.mp nx
      obtain ⟨nb,hb⟩ := List.nodup_cons.mp ny
      obtain ⟨f,cover,inj⟩ := ih bs ha hb (Nat.le_of_succ_le_succ cap)
      have ne : ∀ z ∈ as, z ≠ a := fun z hz e => na (e ▸ hz)
      have off : ∀ z ∈ as, f z ≠ b := fun z hz e => nb (e ▸ cover z hz)
      refine ⟨fun x => if x = a then b else f x, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with eq | m
        · simp [eq]
        · simp only [if_neg (ne x m)]
          exact List.mem_cons_of_mem _ (cover x m)
      · intro x hx z hz eq
        rcases List.mem_cons.mp hx with ex | mx <;>
          rcases List.mem_cons.mp hz with ez | mz
        · exact ex.trans ez.symm
        · simp only [if_pos ex,if_neg (ne z mz)] at eq
          exact False.elim (off z mz eq.symm)
        · simp only [if_pos ez,if_neg (ne x mx)] at eq
          exact False.elim (off x mx eq)
        · simp only [if_neg (ne x mx),if_neg (ne z mz)] at eq
          exact inj x mx z mz eq

def layer (xs : List Pattern) (z : Nat) := xs.filter (fun p => decide (weight p = z))
def eight (z : Nat) := product (layer chosen z) (List.range 8)

theorem layer_mem {p : Pattern} {z : Nat} {xs : List Pattern} :
    p ∈ layer xs z ↔ p ∈ xs ∧ weight p = z := by
  rw [layer,List.mem_filter,decide_eq_true_eq]

theorem weight_le (p : Pattern) : weight p ≤ 5 := by
  have h : ∀ t : Side, VWCStructuralB.occupied t ≤ 1 := by
    intro t; cases t <;> simp [VWCStructuralB.occupied]
  have a := h p.1
  have b := h p.2.1
  have d := h p.2.2.1
  have e := h p.2.2.2.1
  have f := h p.2.2.2.2
  unfold weight
  omega

theorem emb_layer (z : Nat) : ∃ f, Embeds (eight z) (layer absent z) f := by
  classical
  apply embed _ _ (none,none,none,none,none)
  · exact product_nodup (List.filter_sublist.nodup patterns_nodup.1) List.nodup_range
  · exact List.filter_sublist.nodup patterns_nodup.2
  · rw [eight, product_length, List.length_range,Nat.mul_comm]
    by_cases small : z ≤ 5
    · have ineq := fiber_eight z small
      simp only [atSize,List.countP_eq_length_filter] at ineq
      exact ineq
    · have empty : (layer chosen z).length = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        obtain ⟨p,m⟩ := List.length_pos_iff_exists_mem.mp h
        exact small ((layer_mem.mp m).2 ▸ weight_le p)
      rw [empty,Nat.mul_zero]
      exact Nat.zero_le _

noncomputable def layerPack (z : Nat) : Pattern × Nat → Pattern :=
  Classical.choose (emb_layer z)

noncomputable def pack (p : Pattern) (n : Nat) :=
  layerPack (weight p) (p,n)

theorem pack_valid {p : Pattern} {n : Nat} (hp : p ∈ chosen) (hn : n ∈ List.range 8) :
    pack p n ∈ absent ∧ weight (pack p n) = weight p :=
  layer_mem.mp ((Classical.choose_spec (emb_layer (weight p))).1 (p,n)
    (product_mem.mpr ⟨layer_mem.mpr ⟨hp,rfl⟩,hn⟩))

theorem pack_inj {p q : Pattern} {m n : Nat} (hp : p ∈ chosen) (hm : m ∈ List.range 8)
    (hq : q ∈ chosen) (hn : n ∈ List.range 8) (eq : pack p m = pack q n) :
    p = q ∧ m = n := by
  have size := (pack_valid hp hm).2.symm.trans
    ((congrArg weight eq).trans (pack_valid hq hn).2)
  unfold pack at eq
  rw [size] at eq
  exact Prod.mk.inj ((Classical.choose_spec (emb_layer (weight q))).2 (p,m)
    (product_mem.mpr ⟨layer_mem.mpr ⟨hp,size⟩,hm⟩) (q,n)
    (product_mem.mpr ⟨layer_mem.mpr ⟨hq,rfl⟩,hn⟩) eq)

variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  {verts S T : List V} {c : V} {r : Nat}

noncomputable def replaceInside (m : Model adj verts c r) (pair : List V × Nat) :=
  m.decode (m.outside pair.1) (pack (m.encode pair.1) pair.2)

omit [DecidableEq V] in
theorem replacement (m : Model adj verts c r) (hs : S ∈ rank adj verts r)
    (hc : c ∈ S) {n : Nat} (hn : n ∈ List.range 8) :
    let T := replaceInside m (S,n)
    T ∈ rank adj verts r ∧ c ∉ T ∧ m.outside T = m.outside S ∧
    m.encode T = pack (m.encode S) n := by
  obtain ⟨ok,eq⟩ := pack_valid (m.chosen S hs hc) hn
  exact m.valid S hs hc _ ok eq

omit [DecidableEq V] in
theorem replacement_inj (m : Model adj verts c r) (hs : S ∈ rank adj verts r)
    (cs : c ∈ S) (ht : T ∈ rank adj verts r) (ct : c ∈ T)
    {n k : Nat} (hn : n ∈ List.range 8) (hk : k ∈ List.range 8)
    (eq : replaceInside m (S,n) = replaceInside m (T,k)) :
    (S,n) = (T,k) := by
  have a := replacement m hs cs hn
  have b := replacement m ht ct hk
  have outside := a.2.2.1.symm.trans ((congrArg m.outside eq).trans b.2.2.1)
  have packed := a.2.2.2.symm.trans ((congrArg m.encode eq).trans b.2.2.2)
  obtain ⟨inside,ii⟩ := pack_inj (m.chosen S hs cs) hn (m.chosen T ht ct) hk packed
  have recover := m.recover S hs cs
  rw [outside,inside,m.recover T ht ct] at recover
  exact Prod.ext recover.symm ii

/-- The count of actual independent sets containing c is at most one
ninth of the rank, with no assumption that c is compatible with the
outside. Only center-absent patterns are required to be freely realizable. -/
theorem few (uv : Universe verts) (m : Model adj verts c r) :
    9 * total (rank adj verts r) (fun s => (centerChosen c s).toNat) ≤
      (rank adj verts r).length := by
  let ss := rank adj verts r
  let yes := ss.filter (centerChosen c)
  let no := ss.filter (fun s => !centerChosen c s)
  have spec : ∀ x ∈ yes, x ∈ ss ∧ c ∈ x := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx
    exact ⟨h₁, of_decide_eq_true h₂⟩
  have nd : yes.Nodup := List.filter_sublist.nodup (rank_nodup uv)
  have distinct : ((product yes (List.range 8)).map (replaceInside m)).Nodup := by
    apply VWCInverse.nodup_map_on _ _ (product_nodup nd List.nodup_range)
    rintro ⟨s,n⟩ hs ⟨t,k⟩ ht e
    obtain ⟨s₁,s₂⟩ := product_mem.mp hs
    obtain ⟨t₁,t₂⟩ := product_mem.mp ht
    exact replacement_inj m (spec s s₁).1 (spec s s₁).2 (spec t t₁).1 (spec t t₁).2 s₂ t₂ e
  have incl : ∀ x ∈ (product yes (List.range 8)).map (replaceInside m), x ∈ no := by
    intro x hx
    obtain ⟨⟨s,n⟩,h,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hs,hn⟩ := product_mem.mp h
    have result := replacement m (spec s hs).1 (spec s hs).2 hn
    exact List.mem_filter.mpr ⟨result.1,by simp [centerChosen,result.2.1]⟩
  have bound := VWCInverse.length_le_of_inclusion _ no distinct incl
  rw [List.length_map,product_length,List.length_range] at bound
  have split := (List.filter_append_perm (centerChosen c) ss).length_eq
  rw [List.length_append] at split
  change yes.length + no.length = ss.length at split
  have counted : total ss (fun s => (centerChosen c s).toNat) = yes.length := by
    have f : (fun s => (centerChosen c s).toNat) =
        (fun s => if centerChosen c s then 1 else 0) := by
      funext s
      cases centerChosen c s <;> rfl
    rw [f,VWCEdgeCount.count_indicator,List.countP_eq_length_filter]
  change 9*total ss (fun s => (centerChosen c s).toNat) ≤ ss.length
  rw [counted]
  omega

#print axioms pack_inj
#print axioms replacement_inj
#print axioms few

end VWCGraphPacking
