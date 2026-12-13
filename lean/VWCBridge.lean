import VWCExtension
set_option warningAsError true

namespace VWCBridge
open VWCCharge

def lower (q : Nat) (x : Row) : Nat := out q x - x.a

theorem lens {S : Type} (ss : List S) (stat : S → Row) (f : Row → Nat) :
    total (ss.map stat) f = total ss (fun s => f (stat s)) := by
  simp [total, List.map_map, Function.comp_def]

/-- Bridge a cardinality bound on the tagged bipartite incidence relation
to the exact exchange-budget inequality. S can represent actual independent
sets, so distinct sets with equal numerical summaries remain distinct. -/
theorem correct_of_cardinality {S : Type} (ss : List S) (stat : S → Row)
    (q r : Nat) (hq : 2 ≤ q) (nTargets : Nat)
    (target_budget : nTargets ≤ total ss (fun s => (stat s).b))
    (exchange : total ss (fun s => lower q (stat s)) ≤ r*nTargets)
    (C : Row → Nat)
    (hu : ∀ x ∈ ss.map stat, x.u ≤ q)
    (hb : ∀ x ∈ ss.map stat, x.b ≤ x.u)
    (ha : ∀ x ∈ ss.map stat, x.a ≤ 2*x.A)
    (hs : ∀ x ∈ ss.map stat, q-x.u = 0 → x.b+x.a ≤ 2*x.A)
    (counts : ∀ x ∈ ss.map stat, C x+2*x.u+2*x.A = (q+x.u)*(q+x.u-1)) :
    (r+(2*q-2))*total (ss.map stat) C +
      (2*q-2)*total (ss.map stat) Row.u ≤
      (r+(2*q-2))*total (ss.map stat) (fun x => (q-1)*(q+3*x.u)) := by
  apply VWCExtension.corrected_bound q r hq (ss.map stat) C hu hb ha hs _ counts
  have hout : total ss (fun s => out q (stat s)) ≤
      total ss (fun s => lower q (stat s)) + total ss (fun s => (stat s).a) := by
    rw [← total_add]
    apply total_le
    intro s _
    simp only [lower]
    omega
  have hx := Nat.le_trans exchange (Nat.mul_le_mul_left r target_budget)
  rw [lens, lens]
  change total ss (fun s => out q (stat s)) ≤
    total ss (fun s => r*(stat s).b + (stat s).a)
  rw [total_add, total_mul]
  omega

#print axioms correct_of_cardinality

end VWCBridge
