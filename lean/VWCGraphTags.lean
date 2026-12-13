import VWCGraphEnum
set_option warningAsError true

/-!
Each row S has double-available matched pairs i. The function j is fixed
before looking at S; it returns its neighboring pair in (safe,blocked)
order, with the second endpoint touching i. A column is a canonical rank
selection together with the *same* i. Different i stay distinct even if
the underlying untagged target is the same.
-/

namespace VWCGraph
open VWCForward
variable {V : Type} {verts S T U : List V}
  {pairs : List (V × V)} {j : V × V → V × V} {i : V × V}
  {adj : V → V → Prop} {r : Nat}

/-- Local graph hypotheses for the exchange. No incidence counts are assumed. -/
structure Setup (adj : V → V → Prop) (verts : List V)
    (pairs : List (V × V)) (j : V × V → V × V) : Prop where
  allVerts : Universe verts
  graph : Simple adj
  distinct : pairs.Nodup
  tags : ∀ i ∈ pairs, Tag adj i.1 i.2 (j i).1 (j i).2

abbrev Column (V : Type) := List V × (V × V)

variable [DecidableEq V]

def both (D : List V) (pairs : List (V × V)) :=
  pairs.filter (fun i => decide (i.1 ∈ D ∧ i.2 ∈ D))

def occupied (j : V × V → V × V) (S : List V) (i : V × V) : Bool :=
  decide ((j i).1 ∈ S ∨ (j i).2 ∈ S)

def good (D : List V) (pairs : List (V × V)) (j : V × V → V × V) (S : List V) :=
  (both D pairs).filter (occupied j S)

def bad (D : List V) (pairs : List (V × V)) (j : V × V → V × V) (S : List V) :=
  (both D pairs).filter (fun i => !occupied j S i)

theorem split_tags (D S : List V) (pairs : List (V × V)) (j : V × V → V × V) :
    (good D pairs j S).length + (bad D pairs j S).length = (both D pairs).length := by
  have h := (List.filter_append_perm (occupied j S) (both D pairs)).length_eq
  rw [List.length_append] at h
  exact h

theorem mem_good {D : List V} : i ∈ good D pairs j S ↔
    (i ∈ pairs ∧ (i.1 ∈ D ∧ i.2 ∈ D)) ∧ ((j i).1 ∈ S ∨ (j i).2 ∈ S) := by
  simp only [good, both, List.mem_filter, occupied, decide_eq_true_eq]

theorem mem_bad {D : List V} : i ∈ bad D pairs j S ↔
    (i ∈ pairs ∧ (i.1 ∈ D ∧ i.2 ∈ D)) ∧ ((j i).1 ∉ S ∧ (j i).2 ∉ S) := by
  simp only [bad, both, List.mem_filter, occupied, Bool.not_eq_true',
             decide_eq_true_eq, decide_eq_false_iff_not, not_or]

theorem good_nodup {D : List V} (nd : pairs.Nodup) : (good D pairs j S).Nodup :=
  List.filter_sublist.nodup (List.filter_sublist.nodup nd)

theorem bad_nodup {D : List V} (nd : pairs.Nodup) : (bad D pairs j S).Nodup :=
  List.filter_sublist.nodup (List.filter_sublist.nodup nd)

variable [DecidableRel adj]

theorem good_spec (g : Setup adj verts pairs j)
    (h : i ∈ good (avail adj verts S) pairs j S) :
    Good adj S i.1 i.2 (j i).1 (j i).2 := by
  obtain ⟨⟨hi, p, q⟩,occ⟩ := mem_good.mp h
  have en : Enumeration adj S (avail adj verts S) := avail_spec g.allVerts
  exact ⟨g.tags _ hi,(en.spec _).mp p,(en.spec _).mp q,occ⟩

theorem bad_spec (g : Setup adj verts pairs j)
    (h : i ∈ bad (avail adj verts S) pairs j S) :
    Bad adj S i.1 i.2 (j i).1 (j i).2 := by
  obtain ⟨⟨hi, p, q⟩,emp⟩ := mem_bad.mp h
  have en : Enumeration adj S (avail adj verts S) := avail_spec g.allVerts
  exact ⟨g.tags _ hi,(en.spec _).mp p,(en.spec _).mp q,emp⟩

/-- All bad columns for a specific target selection. -/
def columns (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (pairs : List (V × V)) (j : V × V → V × V) (T : List V) : List (Column V) :=
  (bad (avail adj verts T) pairs j T).map (fun i => (T,i))

theorem mem_columns {t : Column V} :
    t ∈ columns adj verts pairs j T ↔
      t.1 = T ∧ t.2 ∈ bad (avail adj verts T) pairs j T := by
  constructor
  · intro h
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,m⟩
  · rintro ⟨e,m⟩
    exact List.mem_map.mpr ⟨t.2,m,Prod.ext e.symm rfl⟩

/-- Global membership tests exactly rank, common canonical representation,
and the bad tag condition. -/
theorem mem_pool {t : Column V} :
    t ∈ (rank adj verts r).flatMap (columns adj verts pairs j) ↔
    t.1 ∈ rank adj verts r ∧ t.2 ∈ bad (avail adj verts t.1) pairs j t.1 := by
  constructor
  · intro h
    obtain ⟨W,hw,m⟩ := List.mem_flatMap.mp h
    obtain ⟨e,tag⟩ := mem_columns.mp m
    subst W
    exact ⟨hw,tag⟩
  · intro h
    exact List.mem_flatMap.mpr ⟨t.1,h.1,mem_columns.mpr ⟨rfl,h.2⟩⟩

theorem pool_nodup (g : Setup adj verts pairs j) :
    ((rank adj verts r).flatMap (columns adj verts pairs j)).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro W _
    exact VWCInverse.nodup_map_on _ _ (bad_nodup g.distinct)
      (fun _ _ _ _ e => (Prod.mk.inj e).2)
  · apply List.Pairwise.imp _ (rank_nodup g.allVerts)
    intro a b ne p hp q hq e
    subst q
    exact ne ((mem_columns.mp hp).1.symm.trans (mem_columns.mp hq).1)

def outputs (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (j : V × V → V × V) (S : List V) (i : V × V) : List (Column V) :=
  (targets adj S (avail adj verts S) i.1 i.2 (j i).1).map
    (fun W => (canon verts W,i))

def cost (adj : V → V → Prop) [DecidableRel adj] (verts S : List V) (i : V × V) :=
  (conflicts adj (avail adj verts S) i.1 i.2).length

theorem output_supply (g : Setup adj verts pairs j) (hs : S ∈ rank adj verts r)
    (hi : i ∈ good (avail adj verts S) pairs j S) :
    (outputs adj verts j S i).length + cost adj verts S i + 2 =
      (avail adj verts S).length := by
  rw [outputs, List.length_map]
  exact (forward_count g.graph (row_nodup g.allVerts hs) (mem_rank.mp hs).2.2
           (good_spec g hi) (avail_spec g.allVerts)).1

theorem output_nodup (u : Universe verts) :
    (outputs adj verts j S i).Nodup := by
  have en : Enumeration adj S (avail adj verts S) := avail_spec u
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (targets_distinct en)
  intro a b ne e
  have eq : canon verts a = canon verts b := (Prod.mk.inj e).1
  have ea : SameMembers (canon verts a) a := canon_mem u
  have eb : SameMembers (canon verts b) b := canon_mem u
  rw [eq] at ea
  exact ne (fun v => (ea v).symm.trans (eb v))

theorem output_tag {t : Column V} (h : t ∈ outputs adj verts j S i) : t.2 = i := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

/-- Distinct canonical targets within each tag, disjoint columns across tags. -/
theorem row_outputs_nodup (g : Setup adj verts pairs j) :
    ((good (avail adj verts S) pairs j S).flatMap (outputs adj verts j S)).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => output_nodup g.allVerts, ?_⟩
  apply List.Pairwise.imp _ (good_nodup g.distinct)
  intro a b ne p hp q hq e
  subst q
  exact ne ((output_tag hp).symm.trans (output_tag hq))

/-- We can take the first element not already selected, using an arbitrary
default only at non-incidences. No choice function on the matrix is needed. -/
def added (S T : List V) (fallback : V) : V :=
  (T.filter (fun x => decide (x ∉ S))).headD fallback

omit [DecidableRel adj] in
theorem added_eq {x old : V} (new : x ∉ S)
    (replace : ∀ v, v ∈ T ↔ v = x ∨ (v ≠ old ∧ v ∈ S)) (fallback : V) :
    added S T fallback = x := by
  let f := T.filter (fun y => decide (y ∉ S))
  have mem : x ∈ f := List.mem_filter.mpr
    ⟨(replace x).mpr (Or.inl rfl), decide_eq_true new⟩
  have head : f.headD fallback ∈ f := by
    cases hf : f with
    | nil => exact False.elim ((List.ne_nil_of_mem mem) hf)
    | cons a l => exact List.mem_cons_self
  have pair := List.mem_filter.mp head
  have no : f.headD fallback ∉ S := of_decide_eq_true pair.2
  exact ((replace _).mp pair.1).resolve_right (fun h => no h.2)

def describe (j : V × V → V × V) (t : Column V) : VWCDoubleCount.Tag V :=
  ⟨t.1,t.2.1,t.2.2,(j t.2).1,(j t.2).2⟩

def recover (j : V × V → V × V) (S : List V) (t : Column V) : V × V :=
  (added S t.1 t.2.1, (j t.2).1)

def related (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (pairs : List (V × V)) (j : V × V → V × V) (S : List V) (t : Column V) : Bool :=
  decide (t ∈ (good (avail adj verts S) pairs j S).flatMap (outputs adj verts j S))

omit [DecidableRel adj] [DecidableEq V] in
theorem same_free {v : V} (e : SameMembers T U) (h : Available adj U v) :
    Available adj T v :=
  ⟨fun m => h.outside ((e v).mp m),fun a m => h.free a ((e a).mp m)⟩

/-- A generated, tagged, canonicalized target lies in the rank's bad-column
pool. Its observable difference from the source is the correct inverse key. -/
theorem output_valid (g : Setup adj verts pairs j) (hs : S ∈ rank adj verts r)
    (hi : i ∈ good (avail adj verts S) pairs j S) {t : Column V}
    (ht : t ∈ outputs adj verts j S i) :
    t ∈ (rank adj verts r).flatMap (columns adj verts pairs j) ∧
    VWCDoubleCount.Step adj (fun v => v ∈ S) (describe j t) (recover j S t) := by
  obtain ⟨W,hw,rfl⟩ := List.mem_map.mp ht
  have gtag := good_spec g hi
  have en : Enumeration adj S (avail adj verts S) := avail_spec g.allVerts
  have forward := forward_count g.graph (row_nodup g.allVerts hs)
    (mem_rank.mp hs).2.2 gtag en
  obtain ⟨x, _, fwd⟩ := forward.2.2.2 W hw
  have eq : SameMembers (canon verts W) W := canon_mem g.allVerts
  constructor
  · apply mem_pool.mpr
    refine ⟨rank_covers g.allVerts fwd.nodup (fwd.size.trans (mem_rank.mp hs).2.1)
      fwd.independent, mem_bad.mpr ?_⟩
    have en' : Enumeration adj (canon verts W) (avail adj verts (canon verts W)) :=
      avail_spec g.allVerts
    refine ⟨⟨(mem_good.mp hi).1.1, (en'.spec _).mpr (same_free eq fwd.bad.free₀),
             (en'.spec _).mpr (same_free eq fwd.bad.free₁)⟩, ?_, ?_⟩
    · exact fun m => fwd.bad.empty.1 ((eq _).mp m)
    · exact fun m => fwd.bad.empty.2 ((eq _).mp m)
  · have step := VWCIntegrated.forward_to_inverse fwd eq
    have key := added_eq (S := S) (T := canon verts W) (old := (j i).1)
      fwd.new_out (fun v => (eq v).trans (fwd.replace v)) i.1
    simp only [recover, describe, key]
    exact step

theorem incident (g : Setup adj verts pairs j) (hs : S ∈ rank adj verts r)
    {t : Column V} (h : related adj verts pairs j S t) :
    t ∈ (rank adj verts r).flatMap (columns adj verts pairs j) ∧
    VWCDoubleCount.Step adj (fun v => v ∈ S) (describe j t) (recover j S t) := by
  obtain ⟨_,hi,ht⟩ := List.mem_flatMap.mp (of_decide_eq_true h)
  exact output_valid g hs hi ht

/-- Concrete inverse-data object. Its witnesses, rank, column pool and
incidence matrix are obtained from the graph, not from a guessed bound. -/
def audit (g : Setup adj verts pairs j) (r : Nat) :
    VWCDoubleCount.InverseData V (rank adj verts r)
      ((rank adj verts r).flatMap (columns adj verts pairs j))
      (related adj verts pairs j) r where
  adj := adj
  src := fun s v => v ∈ s
  tag := describe j
  move := recover j
  nodup := rank_nodup g.allVerts
  ext := fun _ hs _ ht => rank_ext g.allVerts hs ht
  size := fun _ ht => Nat.le_of_eq (mem_rank.mp (mem_pool.mp ht).1).2.1
  edge := fun _ ht => (bad_spec g (mem_pool.mp ht).2).tag.edge
  step := fun _ hs _ _ h => (incident g hs h).2

#print axioms pool_nodup
#print axioms output_supply
#print axioms row_outputs_nodup
#print axioms output_valid
#print axioms audit

end VWCGraph
