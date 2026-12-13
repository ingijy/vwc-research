import VWCConclusion
import VWCClassification
import VWCGraphHall

/-!
Full-definition endpoint. A graph is supplied by a list enumerating its
vertices and a decidable adjacency relation. The only mathematical input
to vwc_bounds is VeryWellCovered. The proof obtains the matching through
neighborhood expansion and finite Hall, rather than assuming its existence.
-/
set_option warningAsError true
namespace VWCConvolutionHall

open VWCGraph VWCConvolution VWCClassification VWCGraphFinal
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V}

omit [DecidableEq V] [DecidableRel adj] in
theorem degree (h : VeryWellCovered adj verts) : AllMaximal adj verts (verts.length/2) := by
  intro T nd ind inside blocked
  exact maximal_size h T nd ind (fun x => inside x) blocked

/-- The independence polynomial has no gaps and stops precisely at |V|/2. -/
theorem coeff_support (h : VeryWellCovered adj verts) :
    Supported (coefs adj verts) (verts.length/2) :=
  VWCConvolutionGraph.coeff_supported h.graph h.enumeration.nodup (degree h)

omit [DecidableEq V] [DecidableRel adj] in
theorem hall_partition (h : VeryWellCovered adj verts) {M R : List V}
    (perm : (M ++ R).Perm verts) (disjoint : ∀ x ∈ M, x ∉ R) :
    ∀ x, x ∈ R ↔ x ∉ M := by
  intro x
  have whole : x ∈ M ∨ x ∈ R :=
    List.mem_append.mp (perm.mem_iff.mpr (h.enumeration.full x))
  exact ⟨fun rx mx => disjoint x mx rx, fun out => whole.resolve_left out⟩

/-- Convert the independent-set expansion into a perfect matching of all
vertices. The list size and one occurrence per vertex are part of the result. -/
theorem matching_from_vwc (h : VeryWellCovered adj verts) :
    ∃ ps : List (V × V), ps.Nodup ∧ (∀ v, ps.countP (VWCMaximal.face v) = 1) ∧
      (∀ p ∈ ps, adj p.1 p.2) ∧ ps.length = verts.length/2 := by
  obtain ⟨M,R,perm,nM,nR,apart,size,expansion⟩ := Hall_data h
  have part := hall_partition h perm apart
  have hall : VWCGraphHall.Hall adj M R := expansion
  obtain ⟨ps,nd,once,matched,len⟩ := VWCGraphHall.perfect nM nR size part hall
  have eq := perm.length_eq
  rw [List.length_append] at eq
  exact ⟨ps, nd, once, matched, by omega⟩

/-- The two strict vertex cutoffs, for arbitrary finite VWC graphs. -/
theorem vwc_bounds (h : VeryWellCovered adj verts) :
    (verts.length ≤ 70 → StrictLC (coefs adj verts) (verts.length/2)) ∧
    (verts.length ≤ 74 → Unimodal (coefs adj verts) (verts.length/2)) := by
  obtain ⟨ps,nd,once,matched,len⟩ := matching_from_vwc h
  have well : AllMaximal adj verts ps.length := by
    rw [len]; exact degree h
  have result := VWCConclusion.matched_bounds h.enumeration h.graph nd once matched well
  rw [len] at result
  exact ⟨fun size => result.1 (by omega), fun size => result.2 (by omega)⟩

/-- Ordinary (weak) log-concavity, on the actual support. -/
def LogConcave (s : Seq) (m : Nat) : Prop :=
  ∀ i, 1 ≤ i → i < m → s (i-1) * s (i+1) ≤ s i * s i

/-- Even order rules out the intervening odd cardinalities. -/
theorem counterexample_bounds (h : VeryWellCovered adj verts) :
    (¬ LogConcave (coefs adj verts) (verts.length/2) → 72 ≤ verts.length) ∧
    (¬ Unimodal (coefs adj verts) (verts.length/2) → 76 ≤ verts.length) := by
  have ev := order_even h
  obtain ⟨lc, uni⟩ := vwc_bounds h
  constructor
  · intro bad
    have large : ¬ verts.length ≤ 70 :=
      fun small => bad (fun i lo hi => Nat.le_of_lt (lc small i lo hi))
    omega
  · intro bad
    have large : ¬ verts.length ≤ 74 := fun small => bad (uni small)
    omega

/-- Unfolded statement on the lengths of the canonical rank enumerations.
No matching, connectivity or case-split assumptions appear here. -/
theorem rank_bounds (h : VeryWellCovered adj verts) :
    let s := fun k => (rank adj verts k).length
    let d := verts.length / 2
    (∀ i, i ≤ d → 0 < s i) ∧ (∀ i, d < i → s i = 0) ∧
    (verts.length ≤ 70 → ∀ i, 1 ≤ i → i < d →
      s (i-1) * s (i+1) < s i * s i) ∧
    (verts.length ≤ 74 → ∃ p, p ≤ d ∧
      (∀ i, i < p → s i ≤ s (i+1)) ∧ (∀ i, p ≤ i → i < d → s (i+1) ≤ s i)) :=
  ⟨(coeff_support h).pos, (coeff_support h).zero, (vwc_bounds h).1, (vwc_bounds h).2⟩

#print axioms coeff_support
#print axioms matching_from_vwc
#print axioms vwc_bounds
#print axioms counterexample_bounds
#print axioms rank_bounds

end VWCConvolutionHall
