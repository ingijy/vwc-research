import VWCBridge
import VWCDoubleCount
import VWCBudgetGeometry
import VWCForward
set_option warningAsError true

namespace VWCIntegrated
open VWCCharge

/-- Compile the inverse-cardinality proof, finite double count and
loss arithmetic into one theorem. What remains is to instantiate the
lists and incidence relation for the given graph and rank. -/
theorem corrected_of_incidence {V S T : Type} [DecidableEq V]
    (ss : List S) (ts : List T) (rel : S → T → Bool) (stat : S → Row)
    (q r : Nat) (hq : 2 ≤ q)
    (audit : VWCDoubleCount.InverseData V ss ts rel r)
    (target_budget : ts.length ≤ total ss (fun s => (stat s).b))
    (source_budget : ∀ s ∈ ss, out q (stat s) ≤ ts.countP (rel s) + (stat s).a)
    (C : Row → Nat)
    (hu : ∀ x ∈ ss.map stat, x.u ≤ q)
    (hb : ∀ x ∈ ss.map stat, x.b ≤ x.u)
    (ha : ∀ x ∈ ss.map stat, x.a ≤ 2*x.A)
    (hs : ∀ x ∈ ss.map stat, q-x.u = 0 → x.b+x.a ≤ 2*x.A)
    (counts : ∀ x ∈ ss.map stat, C x+2*x.u+2*x.A = (q+x.u)*(q+x.u-1)) :
    (r+(2*q-2))*total (ss.map stat) C +
      (2*q-2)*total (ss.map stat) Row.u ≤
      (r+(2*q-2))*total (ss.map stat) (fun x => (q-1)*(q+3*x.u)) := by
  apply VWCBridge.correct_of_cardinality ss stat q r hq ts.length target_budget
    _ C hu hb ha hs counts
  apply VWCDoubleCount.aggregate_inverse ss ts rel r
    (fun s => VWCBridge.lower q (stat s)) _ audit
  intro s hs'
  have h := source_budget s hs'
  simp only [VWCBridge.lower]
  omega

/-- Interface between the actual forward-swap result and the inverse lemma.
A canonical target representation can change order, but not membership. -/
theorem forward_to_inverse {V : Type} {adj : V → V → Prop}
    {S U T : List V} {i₀ i₁ safe blocked x : V}
    (fwd : VWCForward.ForwardResult adj S U i₀ i₁ safe blocked x)
    (same : VWCForward.SameMembers T U) :
    VWCDoubleCount.Step adj (fun v => v ∈ S)
      ⟨T, i₀, i₁, safe, blocked⟩ (x, safe) :=
  ⟨fwd.old_in, fwd.new_out, Or.inl rfl, ⟨fwd.restore₀, fwd.restore₁⟩,
    fun v => (same v).trans (fwd.replace v)⟩

/-- Generated targets produce precisely the data expected by the inverse
column count; no trial independent set is assumed on the inverse side. -/
theorem generated_target_step {V : Type} [DecidableEq V] {adj : V → V → Prop}
    [DecidableRel adj] {S D U T : List V} {i₀ i₁ safe blocked : V}
    (graph : VWCForward.Simple adj) (nd : S.Nodup)
    (ind : VWCForward.Independent adj S)
    (good : VWCForward.Good adj S i₀ i₁ safe blocked)
    (enum : VWCForward.Enumeration adj S D)
    (mem : U ∈ VWCForward.targets adj S D i₀ i₁ safe)
    (same : VWCForward.SameMembers T U) :
    ∃ x, VWCDoubleCount.Step adj (fun v => v ∈ S)
      ⟨T, i₀, i₁, safe, blocked⟩ (x, safe) := by
  obtain ⟨x, _, fwd⟩ := (VWCForward.forward_count graph nd ind good enum).2.2.2 U mem
  exact ⟨x, forward_to_inverse fwd same⟩

theorem total_const {I : Type} (xs : List I) (d : Nat) :
    total xs (fun _ => d) = xs.length*d := by
  induction xs with
  | nil => simp [total]
  | cons _ xs ih =>
    change d + total xs (fun _ => d) = (xs.length+1)*d
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Sum the candidate and conflict counts over good tags of one source.
A supplied duplicate-free flat list is then counted inside the incidence row. -/
theorem row_budget {I T : Type} [DecidableEq T]
    (tags : List I) (choices : I → List T) (conflicts : I → Nat)
    (targetPool : List T) (related : T → Bool) (d a : Nat)
    (supply : ∀ i ∈ tags, d ≤ (choices i).length + conflicts i)
    (incidences : total tags conflicts ≤ a)
    (no_duplicates : (tags.flatMap choices).Nodup)
    (valid : ∀ t ∈ tags.flatMap choices, t ∈ targetPool ∧ related t) :
    tags.length*d ≤ targetPool.countP related + a := by
  have hs := total_le tags (fun _ => d) (fun i => (choices i).length + conflicts i) supply
  rw [total_const, total_add] at hs
  have included :
      (tags.flatMap choices).length ≤ (targetPool.filter related).length :=
    VWCInverse.length_le_of_inclusion _ _ no_duplicates
      (fun t h => List.mem_filter.mpr (valid t h))
  rw [← List.countP_eq_length_filter, List.length_flatMap] at included
  change total tags (fun i => (choices i).length) ≤ targetPool.countP related at included
  omega

/-- A complete finite counting pipeline from explicit tag lists, candidate
lists and certified inverse moves. It exposes graph obligations locally
(compatibility, membership, counting conflicts), not as the final bound. -/
theorem corrected_of_enumeration {V S T I : Type} [DecidableEq V] [DecidableEq T]
    (ss : List S) (badTags : S → List T) (rel : S → T → Bool) (stat : S → Row)
    (good : S → List I) (choices : S → I → List T) (conflicts : S → I → Nat)
    (q r : Nat) (hq : 2 ≤ q)
    (audit : VWCDoubleCount.InverseData V ss (ss.flatMap badTags) rel r)
    (bad_size : ∀ s ∈ ss, (badTags s).length ≤ (stat s).b)
    (good_size : ∀ s ∈ ss, (good s).length = (stat s).u - (stat s).b)
    (supply : ∀ s ∈ ss, ∀ i ∈ good s, q+(stat s).u-2 ≤ (choices s i).length+conflicts s i)
    (incidences : ∀ s ∈ ss, total (good s) (conflicts s) ≤ (stat s).a)
    (no_duplicates : ∀ s ∈ ss, ((good s).flatMap (choices s)).Nodup)
    (valid : ∀ s ∈ ss, ∀ t ∈ (good s).flatMap (choices s),
      t ∈ ss.flatMap badTags ∧ rel s t)
    (C : Row → Nat)
    (hu : ∀ x ∈ ss.map stat, x.u ≤ q)
    (hb : ∀ x ∈ ss.map stat, x.b ≤ x.u)
    (ha : ∀ x ∈ ss.map stat, x.a ≤ 2*x.A)
    (hs : ∀ x ∈ ss.map stat, q-x.u = 0 → x.b+x.a ≤ 2*x.A)
    (counts : ∀ x ∈ ss.map stat, C x+2*x.u+2*x.A = (q+x.u)*(q+x.u-1)) :
    (r+(2*q-2))*total (ss.map stat) C +
      (2*q-2)*total (ss.map stat) Row.u ≤
      (r+(2*q-2))*total (ss.map stat) (fun x => (q-1)*(q+3*x.u)) := by
  apply corrected_of_incidence ss (ss.flatMap badTags) rel stat q r hq
    audit _ _ C hu hb ha hs counts
  · rw [List.length_flatMap]
    exact total_le ss (fun s => (badTags s).length) (fun s => (stat s).b) bad_size
  · intro s hs'
    have h := row_budget (good s) (choices s) (conflicts s) (ss.flatMap badTags)
      (rel s) (q+(stat s).u-2) (stat s).a (supply s hs') (incidences s hs')
      (no_duplicates s hs') (valid s hs')
    rw [good_size s hs'] at h
    exact h

#print axioms generated_target_step
#print axioms corrected_of_enumeration
#print axioms corrected_of_incidence

end VWCIntegrated
