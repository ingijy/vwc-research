import VWCGraphFinal
import VWCConvolutionGraph

/-!
Transport to the actual induced vertex subtype and delete isolated
matching edges by induction. Local enumeration is by ordered sublists;
the transport preserves the rank counts exactly, not up to a scale.
-/
set_option warningAsError true

namespace VWCConvolutionTransport

open VWCForward VWCGraph VWCConvolution VWCConvolutionGraph
open VWCMaximal

variable {V W : Type} {vs : List V} {pairs : List (V × V)}
  {adj : V → V → Prop}

/-- A matching on a possibly proper subset of the ambient vertex type. -/
structure Local [DecidableEq V] (adj : V → V → Prop)
    (vs : List V) (pairs : List (V × V)) : Prop where
  simple : Simple adj
  vertices : vs.Nodup
  distinct : pairs.Nodup
  endpoints : ∀ p ∈ pairs, p.1 ∈ vs ∧ p.2 ∈ vs
  matched : ∀ p ∈ pairs, adj p.1 p.2
  once : ∀ x ∈ vs, pairs.countP (face x) = 1
  well : Well adj vs pairs.length

def External (adj : V → V → Prop) (vs : List V) (pairs : List (V × V)) : Prop :=
  ∀ i ∈ pairs, ∃ v ∈ vs, v ≠ i.1 ∧ v ≠ i.2 ∧ (adj v i.1 ∨ adj v i.2)

def Conclusion (a : Seq) (n : Nat) : Prop :=
  (n ≤ 34 → StrictLC a n) ∧ (n ≤ 36 → Unimodal a n)

theorem subsets_map (f : V → W) (vs : List V) :
    subsets (vs.map f) = (subsets vs).map (List.map f) := by
  induction vs with
  | nil => simp [subsets]
  | cons v vs ih =>
    rw [List.map_cons, subsets, subsets, ih, List.map_append, List.map_map,
      List.map_map]
    rfl

/-- An induced relation agrees on every selected sublist; the enumeration
on the mapped vertex list therefore has precisely the same counts. -/
theorem coeff_map [DecidableRel adj] {rel : W → W → Prop} [DecidableRel rel]
    (f : V → W) (iffAdj : ∀ x y, rel (f x) (f y) ↔ adj x y) (vs : List V) :
    coeff rel (vs.map f) = coeff adj vs := by
  funext k
  unfold coeff rank
  rw [subsets_map, List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro s _
  rw [Bool.eq_iff_iff, Function.comp_apply, decide_eq_true_eq, decide_eq_true_eq,
    List.length_map]
  constructor
  · rintro ⟨sz, ind⟩
    exact ⟨sz, fun a ha b hb h => ind (f a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
        (f b) (List.mem_map.mpr ⟨b,hb,rfl⟩) ((iffAdj a b).mpr h)⟩
  · rintro ⟨sz, ind⟩
    refine ⟨sz, ?_⟩
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    exact ind a' ha' b' hb' ((iffAdj a' b').mp h)

theorem nodup_of_map {f : V → W} (h : (vs.map f).Nodup) : vs.Nodup := by
  have p := List.pairwise_map.mp h
  exact p.imp (fun h e => h (congrArg f e))

abbrev Block (vs : List V) := {v // v ∈ vs}

def induced (adj : V → V → Prop) (vs : List V) (u v : Block vs) : Prop :=
  adj u.val v.val

instance inducedDec [DecidableRel adj] :
    DecidableRel (induced adj vs) := fun u v => inferInstanceAs (Decidable (adj u.val v.val))

theorem induced_simple (g : Simple adj) (vs : List V) : Simple (induced adj vs) :=
  ⟨fun h => g.symm h, fun x => g.loopless x.val⟩

theorem block_universe (nd : vs.Nodup) : Universe vs.attach := by
  refine ⟨nodup_of_map (f := Subtype.val) ?_, List.mem_attach vs⟩
  rw [List.attach_map_subtype_val]
  exact nd

theorem induced_coeff [DecidableRel adj] (vs : List V) :
    coeff (induced adj vs) vs.attach = coeff adj vs := by
  have h := coeff_map (adj := induced adj vs) (rel := adj) Subtype.val
    (fun _ _ => Iff.rfl) vs.attach
  rw [List.attach_map_subtype_val] at h
  exact h.symm

theorem induced_well {n : Nat} (well : Well adj vs n) :
    Well (induced adj vs) vs.attach n := by
  intro t nd ind _ blocked
  let T := t.map Subtype.val
  have nd' : T.Nodup := VWCInverse.nodup_map_on t Subtype.val nd
    (fun _ _ _ _ h => Subtype.ext h)
  have ind' : Independent adj T := by
    intro a ha b hb h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact ind u hu v hv h
  have inside : ∀ x ∈ T, x ∈ vs := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact u.property
  have blocked' : ∀ x ∈ vs, x ∉ T → ∃ y ∈ T, adj y x := by
    intro x hx out
    let u : Block vs := ⟨x,hx⟩
    have h : u ∉ t := fun h => out (List.mem_map.mpr ⟨u,h,rfl⟩)
    obtain ⟨v, hv, e⟩ := blocked u (List.mem_attach vs u) h
    exact ⟨v.val, List.mem_map.mpr ⟨v, hv, rfl⟩, e⟩
  simpa only [T, List.length_map] using well T nd' ind' inside blocked'

end VWCConvolutionTransport

namespace VWCConvolutionTransport

open VWCForward VWCGraph VWCConvolution VWCConvolutionGraph
open VWCMaximal

variable {V : Type} [DecidableEq V] {vs : List V} {pairs : List (V × V)}
  {adj : V → V → Prop}

def down (p : Block vs × Block vs) : V × V := (p.1.val, p.2.val)

def liftPairs (h : Local adj vs pairs) : List (Block vs × Block vs) :=
  pairs.attach.map fun i =>
    (⟨i.val.1,(h.endpoints i.val i.property).1⟩,
     ⟨i.val.2,(h.endpoints i.val i.property).2⟩)

theorem pairs_back (h : Local adj vs pairs) : (liftPairs h).map down = pairs := by
  unfold liftPairs
  rw [List.map_map]
  exact List.attach_map_subtype_val pairs

theorem lift_length (h : Local adj vs pairs) : (liftPairs h).length = pairs.length := by
  rw [liftPairs, List.length_map, List.length_attach]

theorem mem_down (h : Local adj vs pairs) {i : Block vs × Block vs}
    (hi : i ∈ liftPairs h) : down i ∈ pairs := by
  rw [← pairs_back h]
  exact List.mem_map.mpr ⟨i,hi,rfl⟩

theorem lift_nodup (h : Local adj vs pairs) : (liftPairs h).Nodup := by
  apply nodup_of_map (f := down)
  rw [pairs_back]
  exact h.distinct

theorem lift_once (h : Local adj vs pairs) (x : Block vs) :
    (liftPairs h).countP (face x) = 1 := by
  have one := h.once x.val x.property
  rw [← pairs_back h, List.countP_map] at one
  refine Eq.trans ?_ one
  apply List.countP_congr
  intro i _
  simp only [Function.comp_apply, face_iff, down, Subtype.ext_iff]

theorem lift_external (h : Local adj vs pairs) (ex : External adj vs pairs) :
    ∀ i ∈ liftPairs h, ∃ v : Block vs, v ≠ i.1 ∧ v ≠ i.2 ∧
      (induced adj vs v i.1 ∨ induced adj vs v i.2) := by
  intro i hi
  obtain ⟨v,hv,h₁,h₂,edge⟩ := ex (down i) (mem_down h hi)
  exact ⟨⟨v,hv⟩, fun e => h₁ (congrArg Subtype.val e),
    fun e => h₂ (congrArg Subtype.val e), edge⟩

variable [DecidableRel adj]

/-- An arbitrary induced block with no isolated matching edge now fits
the universal-vertex theorem. None of its external vertices are retained. -/
theorem local_core (h : Local adj vs pairs) (ex : External adj vs pairs) :
    Conclusion (coeff adj vs) pairs.length := by
  have well : AllMaximal (induced adj vs) vs.attach (liftPairs h).length := by
    rw [lift_length]
    exact induced_well h.well
  have core := VWCGraphFinal.base_deterministic (block_universe h.vertices)
    (induced_simple h.simple vs) (lift_nodup h) (lift_once h)
    (fun i hi => h.matched _ (mem_down h hi)) well (lift_external h ex)
  change Conclusion (coeff (induced adj vs) vs.attach) (liftPairs h).length at core
  rw [induced_coeff, lift_length] at core
  exact core

#print axioms local_core

end VWCConvolutionTransport

namespace VWCConvolutionTransport

open VWCForward VWCGraph VWCConvolution VWCConvolutionGraph
open VWCMaximal

variable {V : Type} {vs : List V} {pairs : List (V × V)}
  {adj : V → V → Prop} {i : V × V}

def Isolated (adj : V → V → Prop) (vs : List V) (i : V × V) : Prop :=
  ∀ z ∈ vs, z ≠ i.1 → z ≠ i.2 → ¬ adj i.1 z ∧ ¬ adj i.2 z

theorem find_isolated (g : Simple adj) (bad : ¬ External adj vs pairs) :
    ∃ i ∈ pairs, Isolated adj vs i := by
  apply Classical.byContradiction
  intro none
  apply bad
  intro i hi
  apply Classical.byContradiction
  intro out
  apply none
  refine ⟨i, hi, ?_⟩
  intro z hz h₁ h₂
  exact ⟨fun e => out ⟨z,hz,h₁,h₂,.inl (g.symm e)⟩,
    fun e => out ⟨z,hz,h₁,h₂,.inr (g.symm e)⟩⟩

private theorem erase_perm {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (h : a ∈ xs) : xs.Perm (a :: xs.erase a) := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    by_cases e : b = a
    · subst b; rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (show ¬ (b == a) = true from fun z => e (eq_of_beq z))]
      exact (List.Perm.cons _ (ih ((List.mem_cons.mp h).resolve_left (Ne.symm e)))).trans
        (List.Perm.swap _ _ _)

variable [DecidableEq V]

def cut (vs : List V) (i : V × V) : List V :=
  vs.filter (fun z => decide (z ≠ i.1 ∧ z ≠ i.2))

theorem mem_cut {z : V} : z ∈ cut vs i ↔ z ∈ vs ∧ z ≠ i.1 ∧ z ≠ i.2 := by
  rw [cut, List.mem_filter, decide_eq_true_eq]

/-- Exact incidence equation after erasing a labelled matching edge. -/
theorem erase_faces (h : Local adj vs pairs) (hi : i ∈ pairs)
    (x : V) (hx : x ∈ vs) :
    (pairs.erase i).countP (face x) + (if face x i then 1 else 0) = 1 := by
  have one := h.once x hx
  rw [(erase_perm hi).countP_eq, List.countP_cons] at one
  exact one

theorem retained (h : Local adj vs pairs) (hi : i ∈ pairs)
    {p : V × V} (hp : p ∈ pairs.erase i) (x : V)
    (hx : x ∈ vs) (belongs : x = p.1 ∨ x = p.2) : x ∈ cut vs i := by
  have count := erase_faces h hi x hx
  have positive : 0 < (pairs.erase i).countP (face x) :=
    List.countP_pos_iff.mpr ⟨p,hp,(face_iff _ _).mpr belongs⟩
  have no : ¬ (x = i.1 ∨ x = i.2) := by
    intro e
    rw [if_pos ((face_iff _ _).mpr e)] at count
    omega
  exact mem_cut.mpr ⟨hx, fun e => no (.inl e), fun e => no (.inr e)⟩

theorem kept_once (h : Local adj vs pairs) (hi : i ∈ pairs) (x : V)
    (hx : x ∈ cut vs i) : (pairs.erase i).countP (face x) = 1 := by
  obtain ⟨inc, h₁, h₂⟩ := mem_cut.mp hx
  have count := erase_faces h hi x inc
  have no : ¬ face x i := fun ht => ((face_iff _ _).mp ht).elim h₁ h₂
  rw [if_neg no, Nat.add_zero] at count
  exact count

variable [DecidableRel adj]

/-- Delete one isolated pair. The retained vertices, matching, maximal
independent-set degree, and coefficient identity are all derived. -/
theorem cut_local (h : Local adj vs pairs) (hi : i ∈ pairs)
    (iso : Isolated adj vs i) :
    Local adj (cut vs i) (pairs.erase i) ∧
    (pairs.erase i).length + 1 = pairs.length ∧
    coeff adj vs = edge (coeff adj (cut vs i)) := by
  have lt := List.length_pos_of_mem hi
  have len : (pairs.erase i).length + 1 = pairs.length := by
    rw [List.length_erase_of_mem hi, Nat.sub_add_cancel lt]
  have well : Well adj vs ((pairs.erase i).length + 1) := by
    rw [len]; exact h.well
  obtain ⟨hx,hy⟩ := h.endpoints i hi
  obtain ⟨nd, rem, eq, _, _⟩ := remove_isolated_edge h.simple h.vertices
    hx hy (h.matched i hi) iso well
  refine ⟨⟨h.simple, nd, List.Nodup.erase _ h.distinct, ?_, ?_, kept_once h hi, rem⟩,
    len, eq⟩
  · intro p hp
    obtain ⟨e₁,e₂⟩ := h.endpoints p (List.erase_subset hp)
    exact ⟨retained h hi hp _ e₁ (.inl rfl), retained h hi hp _ e₂ (.inr rfl)⟩
  · exact fun p hp => h.matched p (List.erase_subset hp)

/-- The base ranges require no exclusion of isolated single-edge
components. Strong induction covers pure matchings and the empty graph. -/
theorem local_base (h : Local adj vs pairs) : Conclusion (coeff adj vs) pairs.length := by
  suffices ∀ n : Nat, ∀ (xs : List V) (ps : List (V × V)),
      ps.length = n → Local adj xs ps → Conclusion (coeff adj xs) n from
    this pairs.length vs pairs rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs ps len g
    by_cases ex : External adj xs ps
    · rw [← len]
      exact local_core g ex
    obtain ⟨p,hp,isolated⟩ := find_isolated g.simple ex
    obtain ⟨smaller, size, eq⟩ := cut_local g hp isolated
    have sub := ih (ps.erase p).length (by omega) _ _ rfl smaller
    have supp := coeff_supported smaller.simple smaller.vertices smaller.well
    have en : n = (ps.erase p).length + 1 := by omega
    rw [eq, en]
    exact ⟨fun hn => edge_strictLC supp (sub.1 (by omega)),
      fun hn => edge_unimodal (supp.zero _ (Nat.lt_succ_self _)) (sub.2 (by omega))⟩

/-- The matched-graph theorem with the original full-universe
hypotheses. A perfect matching is supplied, not inferred from VWC. -/
theorem all_matched (univ : Universe vs) (graph : Simple adj) (nd : pairs.Nodup)
    (once : ∀ v, pairs.countP (face v) = 1)
    (matched : ∀ p ∈ pairs, adj p.1 p.2)
    (well : AllMaximal adj vs pairs.length) :
    (pairs.length ≤ 34 → StrictLC (VWCGraphFinal.coefs adj vs) pairs.length) ∧
    (pairs.length ≤ 36 → Unimodal (VWCGraphFinal.coefs adj vs) pairs.length) := by
  have h : Local adj vs pairs := ⟨graph, univ.nodup, nd,
    fun p _ => ⟨univ.full p.1, univ.full p.2⟩, matched, fun v _ => once v, well⟩
  exact local_base h

#print axioms induced_coeff
#print axioms induced_well
#print axioms cut_local
#print axioms local_base
#print axioms all_matched
end VWCConvolutionTransport
