import VWCGraphGeometry
import VWCGraphSetup
import VWCStructuralB
set_option warningAsError true

/-!
The leaf-pair exchange in Case B. L consists of actual matching pairs in
the stored matching orientation. Each leaf pair can meet the rest of the
graph only at the same vertex c of the central pair H. The statements here
do not require a special order of the vertices within each leaf pair.
-/
namespace VWCGraphFan
open VWCForward VWCGraph VWCMaximal VWCGraphCounts

variable {V : Type} {pairs L : List (V × V)} {H P I : V × V}
    {c v x : V} {verts S T : List V} {adj : V → V → Prop}
    {j : V × V → V × V} {r : Nat}

structure Fan (adj : V → V → Prop) (pairs : List (V × V))
    (H : V × V) (c : V) (L : List (V × V)) : Prop where
  hub : H ∈ pairs
  side : c = H.1 ∨ c = H.2
  size : 4 ≤ L.length
  distinct : L.Nodup
  member : ∀ p ∈ L, p ∈ pairs
  apart : ∀ p ∈ L, p ≠ H
  external : ∀ p ∈ L, ∀ x y, (x=p.1 ∨ x=p.2) → y≠p.1 → y≠p.2 → adj x y → y=c

def endOf (p : V × V) (v : V) : Prop := v = p.1 ∨ v = p.2

/-- A free leaf pair if the center c and the leaf itself are not selected. -/
theorem leaf_free (graph : Simple adj) (fan : Fan adj pairs H c L)
    (lp : P ∈ L) (hc : c ∉ S) (a : P.1 ∉ S) (b : P.2 ∉ S)
    (side : endOf P v) : Available adj S v := by
  constructor
  · intro m
    exact side.elim (fun e => a (e ▸ m)) (fun e => b (e ▸ m))
  · intro y hy e
    have n₀ : y ≠ P.1 := fun eq => a (eq ▸ hy)
    have n₁ : y ≠ P.2 := fun eq => b (eq ▸ hy)
    exact hc ((fan.external P lp v y side n₀ n₁ (graph.symm e)) ▸ hy)

variable [DecidableEq V] [DecidableRel adj]

def selected (S : List V) (p : V × V) := if p.1 ∈ S then p.1 else p.2

theorem selected_side (S : List V) (p : V × V) : endOf p (selected S p) := by
  unfold selected endOf
  split <;> simp

theorem leaf_occupied (g : Setup adj verts pairs j) (fan : Fan adj pairs H c L)
    (lp : P ∈ L) (hc : c ∉ S) (low : freePairs adj verts pairs S = 0) :
    selected S P ∈ S := by
  let D := avail adj verts S
  have en : Enumeration adj S D := avail_spec g.allVerts
  unfold selected
  split
  · assumption
  · rename_i a
    apply Classical.byContradiction
    intro b
    have m : P ∈ both D pairs :=
      mem_both.mpr ⟨fan.member P lp,
        (en.spec _).mpr (leaf_free g.graph fan lp hc a b (.inl rfl)),
        (en.spec _).mpr (leaf_free g.graph fan lp hc a b (.inr rfl))⟩
    exact Nat.ne_of_gt (List.length_pos_of_mem m) low

omit [DecidableRel adj] in
theorem leaves_nodup (fan : Fan adj pairs H c L)
    (once : ∀ a, pairs.countP (face a) = 1) (S : List V) :
    (L.map (selected S)).Nodup := by
  apply VWCInverse.nodup_map_on _ _ fan.distinct
  intro p hp t ht e
  exact common_pair pairs once _ _ _ (fan.member p hp) (fan.member t ht)
    (selected_side S p) (e.symm ▸ selected_side S t)

omit [DecidableRel adj] in
/-- The old leaf vertex cannot equal or block a vertex in an unrelated
pair; a possible outside edge has its other endpoint in H. -/
theorem unrelated (fan : Fan adj pairs H c L) (once : ∀ a, pairs.countP (face a) = 1)
    (lp : P ∈ L) (m : I ∈ pairs) (np : I ≠ P) (nh : I ≠ H)
    (old : endOf P v) (side : endOf I x) : v ≠ x ∧ ¬ adj v x := by
  have notP : ¬ endOf P x :=
    fun h => np (common_pair pairs once x I P m (fan.member P lp) side h)
  refine ⟨fun e => notP (e ▸ old), ?_⟩
  intro edge
  have eq := fan.external P lp v x old (fun e => notP (.inl e))
    (fun e => notP (.inr e)) edge
  exact nh (common_pair pairs once x I H m fan.hub side (eq.symm ▸ fan.side))

def Changed (S T : List V) (v x : V) : Prop :=
  ∀ y, y ∈ T ↔ y = x ∨ (y ≠ v ∧ y ∈ S)

omit [DecidableEq V] [DecidableRel adj] in
theorem restore_free {y : V} (ch : Changed S T v x)
    (ne : v ≠ y) (none : ¬ adj v y) (h : Available adj T y) : Available adj S y := by
  refine ⟨fun m => h.outside ((ch _).mpr (.inr ⟨ne.symm,m⟩)), ?_⟩
  intro a ha
  by_cases eq : a = v
  · exact eq.symm ▸ none
  · exact h.free _ ((ch _).mpr (.inr ⟨eq,ha⟩))

/-- Starting from u=0, any doubled pair in the target is either the
vacated pair P or the central pair H. -/
theorem at_most_two (g : Setup adj verts pairs j) (fan : Fan adj pairs H c L)
    (once : ∀ a, pairs.countP (face a) = 1)
    (lp : P ∈ L) (old : endOf P v) (low : freePairs adj verts pairs S = 0)
    (ch : Changed S T v x) : freePairs adj verts pairs T ≤ 2 := by
  have src : Enumeration adj S (avail adj verts S) := avail_spec g.allVerts
  have tgt : Enumeration adj T (avail adj verts T) := avail_spec g.allVerts
  apply VWCInverse.length_le_of_inclusion (both (avail adj verts T) pairs)
    [P,H] (List.filter_sublist.nodup g.distinct)
  intro i hi
  obtain ⟨mi,a,b⟩ := mem_both.mp hi
  by_cases np : i = P
  · simp [np]
  by_cases nh : i = H
  · simp [nh]
  have y := unrelated fan once lp mi np nh old (show endOf i i.1 from .inl rfl)
  have z := unrelated fan once lp mi np nh old (show endOf i i.2 from .inr rfl)
  have mem : i ∈ both (avail adj verts S) pairs :=
    mem_both.mpr ⟨mi,(src.spec _).mpr (restore_free ch y.1 y.2 ((tgt.spec _).mp a)),
      (src.spec _).mpr (restore_free ch z.1 z.2 ((tgt.spec _).mp b))⟩
  exact False.elim (Nat.ne_of_gt (List.length_pos_of_mem mem) low)

/-- Once the selected endpoint of P is removed, its pair becomes free.
The added vertex may be the center's *mate*, but not c itself. -/
theorem vacated (g : Setup adj verts pairs j) (fan : Fan adj pairs H c L)
    (lp : P ∈ L) (ind : Independent adj S) (old : endOf P v)
    (mv : v ∈ S) (hc : c ∉ S) (nx : x ≠ c) (av : Available adj S x)
    (ch : Changed S T v x) : P ∈ both (avail adj verts T) pairs := by
  have m := fan.member P lp
  have e := (g.tags P m).matched_i
  have noC : c ∉ T := by
    intro h
    rcases (ch c).mp h with eq | keep
    · exact nx eq.symm
    · exact hc keep.2
  have absent : P.1 ∉ T ∧ P.2 ∉ T := by
    rcases old with eq | eq
    · subst v
      have a : P.1 ∉ T := by
        intro h
        rcases (ch _).mp h with eq | k
        · exact av.outside (eq ▸ mv)
        · exact k.1 rfl
      have b : P.2 ∉ T := by
        intro h
        rcases (ch _).mp h with eq | k
        · exact av.free _ mv (eq ▸ e)
        · exact ind _ mv _ k.2 e
      exact ⟨a,b⟩
    · subst v
      have a : P.1 ∉ T := by
        intro h
        rcases (ch _).mp h with eq | k
        · exact av.free _ mv (eq ▸ g.graph.symm e)
        · exact ind _ k.2 _ mv e
      have b : P.2 ∉ T := by
        intro h
        rcases (ch _).mp h with eq | k
        · exact av.outside (eq ▸ mv)
        · exact k.1 rfl
      exact ⟨a,b⟩
  have tgt : Enumeration adj T (avail adj verts T) := avail_spec g.allVerts
  exact mem_both.mpr ⟨m,
    (tgt.spec _).mpr (leaf_free g.graph fan lp noC absent.1 absent.2 (.inl rfl)),
    (tgt.spec _).mpr (leaf_free g.graph fan lp noC absent.1 absent.2 (.inr rfl))⟩

/-- The replacement pool omits exactly c if it is available. -/
def pool (adj : V → V → Prop) [DecidableRel adj] (verts S : List V) (c : V) :=
  (avail adj verts S).erase c

def put (verts S : List V) (p : V × V) := canon verts (exchange S p.1 p.2)

def reaches (adj : V → V → Prop) [DecidableRel adj] (verts : List V)
    (pairs L : List (V × V)) (c : V) (S T : List V) : Bool :=
  decide (freePairs adj verts pairs S = 0 ∧ c ∉ S ∧
    T ∈ (VWCStructuralB.product (L.map (selected S)) (pool adj verts S c)).map (put verts S))

def sideVertex (i : V × V) (b : Bool) := if b then i.2 else i.1

abbrev Move (V : Type) := VWCStructuralB.Key V (V × V)

/-- A witness for a true matrix entry. The key records the new vertex,
the vacated pair, and the side which was selected there. -/
structure Witness (adj : V → V → Prop) (L : List (V × V)) (c : V)
    (S T : List V) (w : Move V) : Prop where
  leaf : w.2.1 ∈ L
  old_in : VWCStructuralB.old sideVertex w ∈ S
  chosen : Available adj S w.1
  excluded : w.1 ≠ c
  change : Changed S T (VWCStructuralB.old sideVertex w) w.1

omit [DecidableRel adj] [DecidableEq V] in
theorem old_side (w : Move V) : endOf w.2.1 (VWCStructuralB.old sideVertex w) := by
  unfold endOf VWCStructuralB.old sideVertex
  split <;> simp

omit [DecidableRel adj] [DecidableEq V] in
noncomputable def key (adj : V → V → Prop) (L : List (V × V)) (c : V)
    (S T : List V) : Move V := by
  classical
  exact if h : ∃ w, Witness adj L c S T w then Classical.choose h else (c,(c,c),false)

omit [DecidableRel adj] [DecidableEq V] in
theorem key_spec (h : ∃ w, Witness adj L c S T w) :
    Witness adj L c S T (key adj L c S T) := by
  unfold key
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem put_changed (u : Universe verts) (nd : S.Nodup) (v x : V) :
    Changed S (put verts S (v,x)) v x := by
  have same : SameMembers (canon verts (exchange S v x)) (exchange S v x) := canon_mem u
  exact fun y => (same y).trans (mem_exchange nd _)

theorem swap_pool (u : Universe verts) (m : x ∈ pool adj verts S c) :
    x ≠ c ∧ Available adj S x := by
  have e : Enumeration adj S (avail adj verts S) := avail_spec u
  obtain ⟨ne,mem⟩ := e.nodup.mem_erase_iff.mp m
  exact ⟨ne,(e.spec x).mp mem⟩

theorem witness_of_reaches (g : Setup adj verts pairs j) (fan : Fan adj pairs H c L)
    (hs : S ∈ rank adj verts r) (rel : reaches adj verts pairs L c S T) :
    Witness adj L c S T (key adj L c S T) := by
  apply key_spec
  obtain ⟨low,hc,mem⟩ := of_decide_eq_true rel
  obtain ⟨⟨v,x⟩,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨vold,xin⟩ := VWCStructuralB.product_mem.mp m
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp vold
  obtain ⟨ne,ax⟩ := swap_pool g.allVerts xin
  let w : Move V := (x,p,decide (p.1 ∉ S))
  have old : VWCStructuralB.old sideVertex w = selected S p := by
    simp [w, VWCStructuralB.old, sideVertex, selected]
  refine ⟨w,hp,?_,ax,ne,?_⟩
  · rw [old]
    exact leaf_occupied g fan hp hc low
  · rw [old]
    exact put_changed g.allVerts (row_nodup g.allVerts hs) _ _

/-- Concrete instantiation of every inverse obligation in the generic
Case B count. Neither the column bound nor u' in {1,2} is assumed. -/
theorem inverse (g : Setup adj verts pairs j) (fan : Fan adj pairs H c L)
    (once : ∀ a, pairs.countP (face a) = 1) (r : Nat) :
    VWCStructuralB.Inverse (rank adj verts r) (reaches adj verts pairs L c)
      (freePairs adj verts pairs) r id
      (fun T => both (avail adj verts T) pairs) sideVertex (key adj L c) := by
  refine ⟨rank_nodup g.allVerts,fun _ hs _ hz => rank_ext g.allVerts hs hz,
    fun _ ht => ⟨Nat.le_of_eq (mem_rank.mp ht).2.1,Nat.le_refl _⟩, ?_⟩
  intro s hs t _ rel
  have w := witness_of_reaches g fan hs rel
  obtain ⟨low,hc,_⟩ := of_decide_eq_true rel
  have tag := vacated g fan w.leaf (mem_rank.mp hs).2.2
    (old_side _) w.old_in hc w.excluded w.chosen w.change
  exact ⟨List.length_pos_of_mem tag, at_most_two g fan once w.leaf (old_side _) low w.change,
    tag,w.old_in,w.chosen.outside,w.change⟩

/-- All choices in the Cartesian product are valid forward exchanges. -/
theorem supply (g : Setup adj verts pairs j) (fan : Fan adj pairs H c L)
    (once : ∀ a, pairs.countP (face a) = 1) (well : AllMaximal adj verts pairs.length)
    (hs : S ∈ rank adj verts r) (hr : r ≤ pairs.length)
    (low : freePairs adj verts pairs S = 0) (hc : c ∉ S) :
    VWCStructuralB.Supply (rank adj verts r) (reaches adj verts pairs L c)
      id (pairs.length-r) S := by
  let D := avail adj verts S
  have e : Enumeration adj S D := avail_spec g.allVerts
  refine ⟨L.map (selected S), pool adj verts S c, put verts S,
    leaves_nodup fan once S, e.nodup.erase c, ?_, ?_, ?_⟩
  · rw [List.length_map]; exact fan.size
  · have dl : D.length = pairs.length-r + freePairs adj verts pairs S :=
      VWCPairStats.available_length g once well hs hr
    rw [low,Nat.add_zero] at dl
    change pairs.length-r-1 ≤ (D.erase c).length
    by_cases h : c ∈ D
    · rw [List.length_erase_of_mem h,dl]
      exact Nat.le_refl _
    · rw [List.erase_of_not_mem h,dl]
      exact Nat.sub_le _ _
  · rintro ⟨v,x⟩ m
    obtain ⟨vold,xin⟩ := VWCStructuralB.product_mem.mp m
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp vold
    have sel := leaf_occupied g fan hp hc low
    have av := (swap_pool g.allVerts xin).2
    have nd := row_nodup g.allVerts hs
    refine ⟨?_, ?_, sel, av.outside, put_changed g.allVerts nd _ _⟩
    · apply rank_covers g.allVerts
      · exact List.nodup_cons.mpr
          ⟨fun h => av.outside (List.mem_of_mem_erase h),nd.erase _⟩
      · change (x :: S.erase (selected S p)).length = r
        rw [List.length_cons, List.length_erase_of_mem sel,
            Nat.sub_add_cancel (List.length_pos_of_mem sel), (mem_rank.mp hs).2.1]
      · exact exchange_independent g.graph (mem_rank.mp hs).2.2 av _
    · exact decide_eq_true ⟨low,hc,List.mem_map.mpr ⟨_,m,rfl⟩⟩

def centerChosen (c : V) (S : List V) : Bool := decide (c ∈ S)

/-- Fully assembled low-source inequality. The right side uses the
graph's actual count of available nonmatching edges. -/
theorem low_mass (g : Setup adj verts pairs j) (fan : Fan adj pairs H c L)
    (once : ∀ a, pairs.countP (face a) = 1) (well : AllMaximal adj verts pairs.length)
    (r : Nat) (hr : r ≤ pairs.length) :
    let ss := rank adj verts r
    let q := pairs.length-r
    let u := freePairs adj verts pairs
    VWCStructuralB.p q * VWCCharge.total ss
      (fun s => VWCStructuralB.low (u s) (centerChosen c s)) ≤
      r * VWCCharge.total ss (fun s => VWCStructuralB.loss q (u s) (A adj verts pairs s)) := by
  exact VWCStructuralB.low_count (inverse g fan once r) _ _ _
    (fun _ hs lo hc => supply g fan once well hs hr lo (of_decide_eq_false hc))

#print axioms leaf_occupied
#print axioms at_most_two
#print axioms vacated
#print axioms inverse
#print axioms supply
#print axioms low_mass

end VWCGraphFan
