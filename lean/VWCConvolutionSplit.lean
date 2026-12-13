import VWCComponentCut
import VWCConvolutionTransport
import VWCConnectedInterface

/-!
Restrictions of a perfect matching to vertex cuts. If both sides
are nonempty, every smaller block inherits the correct matching
size, without a connectivity assumption about either block.
-/
set_option warningAsError true
namespace VWCConvolutionSplit

open VWCForward VWCGraph VWCConvolution VWCConvolutionGraph
open VWCConvolutionTransport VWCMaximal VWCComponentCut VWCQuotientConnectivity

variable {V : Type} [DecidableEq V] {vs L R : List V} {pairs ps qs : List (V × V)}
  {adj : V → V → Prop} {n : Nat}

theorem sides_once (h : Local adj vs pairs) (u : Universe vs)
    (sp : Split adj vs L R) (perm : pairs.Perm (ps ++ qs))
    (lp : ∀ p ∈ ps, p.1 ∈ L ∧ p.2 ∈ L)
    (rp : ∀ p ∈ qs, p.1 ∈ R ∧ p.2 ∈ R) :
    (∀ x ∈ L, ps.countP (face x) = 1) ∧ (∀ x ∈ R, qs.countP (face x) = 1) := by
  have whole (x : V) : ps.countP (face x) + qs.countP (face x) = 1 := by
    have eq := h.once x (u.full x)
    rw [perm.countP_eq, List.countP_append] at eq
    exact eq
  constructor
  · intro x hx
    have zero : qs.countP (face x) = 0 := by
      apply List.countP_eq_zero.mpr
      intro p hp e
      apply sp.disjoint x hx
      rcases (face_iff _ _).mp e with rfl | rfl
      · exact (rp p hp).1
      · exact (rp p hp).2
    have one := whole x
    rw [zero, Nat.add_zero] at one
    exact one
  · intro x hx
    have zero : ps.countP (face x) = 0 := by
      apply List.countP_eq_zero.mpr
      intro p hp e
      rcases (face_iff _ _).mp e with rfl | rfl
      · exact sp.disjoint _ (lp p hp).1 hx
      · exact sp.disjoint _ (lp p hp).2 hx
    have one := whole x
    rw [zero, Nat.zero_add] at one
    exact one

theorem pairs_positive (hne : 0 < L.length)
    (once : ∀ x ∈ L, ps.countP (face x) = 1) : 0 < ps.length := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp hne
  have le : ps.countP (face x) ≤ ps.length := List.countP_le_length
  rw [once _ hx] at le
  exact le

variable [DecidableRel adj]

/-- Each independently selected vertex uses one matching edge, and
one matching edge cannot be used twice. -/
theorem size_cap (g : Simple adj) (well : Well adj L n)
    (once : ∀ x ∈ L, ps.countP (face x) = 1)
    (matched : ∀ p ∈ ps, adj p.1 p.2) : n ≤ ps.length := by
  obtain ⟨t,ht⟩ := has_maximal g L
  have eq := VWCPairStats.total_pair t ps (fun x hx => once x (ht.inside hx))
  have le := VWCCharge.total_le ps (VWCPairStats.pairCount t) (fun _ => 1)
    (fun p hp => at_most_one adj ht.nd ht.independent (matched p hp))
  rw [eq, well.size ht, VWCIntegrated.total_const, Nat.mul_one] at le
  exact le

theorem split_local (u : Universe vs) (h : Local adj vs pairs) (sp : Split adj vs L R) :
    ∃ ps qs : List (V × V), Local adj L ps ∧ Local adj R qs ∧
      0 < ps.length ∧ 0 < qs.length ∧ ps.length + qs.length = pairs.length := by
  obtain ⟨lp, rp, perm⟩ := pair_cut h.simple u sp h.matched
  let ps := leftPairs pairs L
  let qs := rightPairs pairs L
  change pairs.Perm (ps ++ qs) at perm
  obtain ⟨onceL,onceR⟩ := sides_once h u sp perm lp rp
  have len : ps.length + qs.length = pairs.length := by
    rw [← List.length_append, perm.length_eq]
  have matchedL : ∀ p ∈ ps, adj p.1 p.2 :=
    fun p hp => h.matched p (perm.mem_iff.mpr (List.mem_append.mpr (.inl hp)))
  have matchedR : ∀ p ∈ qs, adj p.1 p.2 :=
    fun p hp => h.matched p (perm.mem_iff.mpr (List.mem_append.mpr (.inr hp)))
  have nd := List.pairwise_append.mp (perm.nodup h.distinct)
  obtain ⟨l,r,eq,wl,wr⟩ := well_split h.simple sp.cross
    (sp.partition.nodup h.vertices) (fun _ => sp.partition.mem_iff) h.well
  have lc : l ≤ ps.length := size_cap h.simple wl onceL matchedL
  have rc : r ≤ qs.length := size_cap h.simple wr onceR matchedR
  have el : l = ps.length := by omega
  have er : r = qs.length := by omega
  rw [el] at wl
  rw [er] at wr
  exact ⟨ps,qs,⟨h.simple,sp.lnodup,nd.1,lp,matchedL,onceL,wl⟩,
    ⟨h.simple,sp.rnodup,nd.2.1,rp,matchedR,onceR,wr⟩,
    pairs_positive sp.lpos onceL, pairs_positive sp.rpos onceR,len⟩

/-- A disconnected graph of at most 35 matching pairs splits into two
graphs of at most 34 pairs. Neither smaller graph needs to be connected. -/
theorem disconnected_strict (u : Universe vs) (h : Local adj vs pairs)
    (disc : ¬ VertexConnected adj vs) (ht : pairs.length ≤ 35) :
    StrictLC (coeff adj vs) pairs.length := by
  obtain ⟨L,R,sp⟩ := disconnected_cut vs h.vertices disc
  obtain ⟨ps,qs,hx,hy,px,py,len⟩ := split_local u h sp
  rw [← len]
  exact split_strictLC h.simple h.vertices (sp.partition.nodup h.vertices)
    (fun _ => sp.partition.mem_iff) sp.cross hx.well hy.well
    ((local_base hx).1 (by omega)) ((local_base hy).1 (by omega))

#print axioms split_local
#print axioms disconnected_strict

end VWCConvolutionSplit

namespace VWCConvolutionSplit

open VWCForward VWCGraph VWCConvolution VWCConvolutionGraph VWCConnectedInterface
open VWCConvolutionTransport VWCMaximal VWCComponentCut VWCQuotientConnectivity

/-- One theorem about the rich-center case, available at every vertex
type. This lets the argument invoke it at the induced type of a block. -/
def RichEverywhere : Prop :=
  ∀ {W : Type} [DecidableEq W] (rel : W → W → Prop) [DecidableRel rel]
    (vertices : List W) (es : List (W × W)), AllRich rel vertices es

variable {V : Type} [DecidableEq V] {vs L R : List V} {pairs ps qs : List (V × V)}
  {adj : V → V → Prop} [DecidableRel adj]

theorem one_pair (h : Local adj L ps) (size : ps.length = 1) :
    coeff adj L = edgePoly := by
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp size
  have edge := h.matched p (by simp)
  have endpoints := h.endpoints p (by simp)
  have ne : p.1 ≠ p.2 := fun e => h.simple.loopless _ (e ▸ edge : adj p.2 p.2)
  have same : SameMembers L [p.1,p.2] := by
    intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hx
      have one := h.once x hx
      rw [List.countP_cons, List.countP_nil, Nat.zero_add] at one
      by_cases f : face x p = true
      · exact (face_iff _ _).mp f
      · rw [if_neg f] at one
        omega
    · rintro (e | e)
      · exact e.symm ▸ endpoints.1
      · exact e.symm ▸ endpoints.2
  rw [coeff_same h.vertices (by simp [ne]) same, coeff_edge h.simple edge]

theorem block36_plus_edge (g : Simple adj) (nd : vs.Nodup)
    (order : vs.Perm (L ++ R)) (sep : Separated adj L R)
    (hx : Local adj L ps) (hy : Local adj R qs)
    (nx : ps.length = 1) (ny : qs.length ≤ 36) :
    Unimodal (coeff adj vs) (qs.length+1) := by
  have support := coeff_supported g hy.vertices hy.well
  rw [coeff_split g nd (order.nodup nd) (fun _ => order.mem_iff) sep,
    one_pair hx nx, conv_edge]
  exact edge_unimodal (support.zero _ (Nat.lt_succ_self _)) ((local_base hy).2 ny)

theorem strict_full (u : Universe vs) (h : Local adj vs pairs)
    (rich : AllRich adj vs pairs) (ht : pairs.length ≤ 35) :
    StrictLC (coeff adj vs) pairs.length := by
  by_cases conn : VertexConnected adj vs
  · exact (connected_bounds u h.simple h.distinct (fun v => h.once v (u.full v))
      h.matched h.well conn rich).1 ht
  · exact disconnected_strict u h conn ht

/-- For ≤34 pairs the base argument suffices. Only the 35-pair block can
need the improved connected theorem, applied on its own vertex subtype. -/
theorem strict_block (rich : RichEverywhere) (h : Local adj vs pairs)
    (ht : pairs.length ≤ 35) : StrictLC (coeff adj vs) pairs.length := by
  by_cases small : pairs.length ≤ 34
  · exact (local_base h).1 small
  have u := block_universe h.vertices
  have well : Well (induced adj vs) vs.attach (liftPairs h).length := by
    rw [lift_length]
    exact induced_well h.well
  have sub : Local (induced adj vs) vs.attach (liftPairs h) :=
    ⟨induced_simple h.simple vs, u.nodup, lift_nodup h,
      fun p _ => ⟨u.full p.1, u.full p.2⟩, fun _ hp => h.matched _ (mem_down h hp),
      fun x _ => lift_once h x, well⟩
  have result := strict_full u sub (rich _ _ _) (by rw [lift_length]; exact ht)
  rw [induced_coeff, lift_length] at result
  exact result

/-- For 37 or fewer pairs the only split involving a block of degree
above 35 is 36+1. A one-pair graph is exactly the factor 1+2x. -/
theorem disconnected_unimodal (rich : RichEverywhere) (u : Universe vs)
    (h : Local adj vs pairs) (disc : ¬ VertexConnected adj vs)
    (ht : pairs.length ≤ 37) : Unimodal (coeff adj vs) pairs.length := by
  obtain ⟨L,R,sp⟩ := disconnected_cut vs h.vertices disc
  obtain ⟨ps,qs,hx,hy,px,py,len⟩ := split_local u h sp
  by_cases left : ps.length ≤ 35
  · by_cases right : qs.length ≤ 35
    · rw [← len]
      exact unimodal_of_strictLC (split_strictLC h.simple h.vertices
        (sp.partition.nodup h.vertices) (fun _ => sp.partition.mem_iff) sp.cross
        hx.well hy.well (strict_block rich hx left) (strict_block rich hy right))
    · have size : pairs.length = qs.length + 1 := by omega
      rw [size]
      exact block36_plus_edge h.simple h.vertices sp.partition sp.cross hx hy
        (by omega) (by omega)
  · have size : pairs.length = ps.length + 1 := by omega
    rw [size]
    have rev : Separated adj R L :=
      fun x a y b e => sp.cross y b x a (h.simple.symm e)
    exact block36_plus_edge h.simple h.vertices (sp.partition.trans List.perm_append_comm)
      rev hy hx (by omega) (by omega)

/-- The graph result, given one universal rich-center theorem, a supplied
perfect matching, and equal maximal independent-set size. There is no
extra hypothesis about connectedness, partitions, or isolated edges. -/
theorem all_bounds (rich : RichEverywhere) (u : Universe vs)
    (g : Simple adj) (nd : pairs.Nodup)
    (once : ∀ v, pairs.countP (face v) = 1)
    (matched : ∀ p ∈ pairs, adj p.1 p.2)
    (well : AllMaximal adj vs pairs.length) :
    (pairs.length ≤ 35 → StrictLC (VWCGraphFinal.coefs adj vs) pairs.length) ∧
    (pairs.length ≤ 37 → Unimodal (VWCGraphFinal.coefs adj vs) pairs.length) := by
  have h : Local adj vs pairs := ⟨g,u.nodup,nd,fun p _ => ⟨u.full p.1,u.full p.2⟩,
    matched,fun x _ => once x,well⟩
  by_cases conn : VertexConnected adj vs
  · exact connected_bounds u g nd once matched well conn (rich _ _ _)
  · exact ⟨disconnected_strict u h conn, disconnected_unimodal rich u h conn⟩

#print axioms strict_block
#print axioms disconnected_unimodal
#print axioms all_bounds

end VWCConvolutionSplit
