import VWCCharge
import VWCDoubleCount
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-!
Case B: four specified leaves of the contracted matching graph.
The five local pairs have states empty, selected on the first side,
selected on the second side. If the center c is selected then one side
of each leaf is blocked. Counts are checked from the enumerated states,
not a supplied table. The graph-to-fiber identification and the forward
exchange incidences are explicit hypotheses, not generated here.
-/

namespace VWCStructuralB
open VWCCharge

def product {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem product_length {α β : Type} (xs : List α) (ys : List β) :
    (product xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    change ((ys.map (fun y => (x,y))) ++ product xs ys).length =
      (xs.length + 1)*ys.length
    rw [List.length_append, List.length_map, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem product_mem {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y) ∈ product xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [product, List.mem_flatMap]

theorem product_nodup {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (product xs ys).Nodup := by
  unfold product List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h eq => h (congrArg Prod.snd eq)) hy
  · apply List.Pairwise.imp _ hx
    intro x z ne p hp q hq eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
    exact ne (congrArg Prod.fst eq)

abbrev Side := Option Bool
abbrev Pattern := Side × Side × Side × Side × Side
def openPair : List Side := [none, some false, some true]
def restricted : List Side := [none, some false]
def four (xs : List Side) := product xs (product xs (product xs xs))
def chosen : List Pattern := product [some true] (four restricted)
def absent : List Pattern := product restricted (four openPair)

def occupied : Side → Nat
  | none => 0
  | some _ => 1
def weight (p : Pattern) : Nat :=
  occupied p.1 + occupied p.2.1 + occupied p.2.2.1 +
  occupied p.2.2.2.1 + occupied p.2.2.2.2
def atSize (xs : List Pattern) (z : Nat) := xs.countP (fun p => decide (weight p = z))

theorem patterns_nodup : chosen.Nodup ∧ absent.Nodup := by
  have h₁ : openPair.Nodup := by decide
  have h₂ : restricted.Nodup := by decide
  have h₃ : ([some true] : List Side).Nodup := by decide
  exact ⟨product_nodup h₃ (product_nodup h₂ (product_nodup h₂ (product_nodup h₂ h₂))),
    product_nodup h₂ (product_nodup h₁ (product_nodup h₁ (product_nodup h₁ h₁)))⟩

theorem patterns_at_sizes :
    (List.range 6).map (atSize chosen) = [0,1,4,6,4,1] ∧
    (List.range 6).map (atSize absent) = [1,9,32,56,48,16] := by
  decide +kernel

theorem fiber_eight (z : Nat) (hz : z ≤ 5) :
    8 * atSize chosen z ≤ atSize absent z := by
  have check : (List.range 6).all (fun n =>
    decide (8 * atSize chosen n ≤ atSize absent n)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check z (List.mem_range.mpr (by omega)))

structure Fiber where
  z : Nat
  yes : Nat
  no : Nat

def Fiber.ok (f : Fiber) :=
  f.z ≤ 5 ∧ f.yes ≤ atSize chosen f.z ∧ atSize absent f.z ≤ f.no

theorem center_bound (fs : List Fiber) (valid : ∀ f ∈ fs, f.ok) :
    9 * total fs Fiber.yes ≤ total fs (fun f => f.yes + f.no) := by
  rw [← total_mul]
  apply total_le
  intro f hf
  obtain ⟨z,y,n⟩ := valid f hf
  have h := fiber_eight f.z z
  omega

theorem mem_open (x : Side) : x ∈ openPair := by
  cases x with
  | none => simp [openPair]
  | some b => cases b <;> simp [openPair]

theorem mem_restricted (x : Side) : x ∈ restricted ↔ x ≠ some true := by
  cases x with
  | none => simp [restricted]
  | some b => cases b <;> simp [restricted]

theorem chosen_iff (c a b d e : Side) :
    (c,a,b,d,e) ∈ chosen ↔
      c = some true ∧ a ≠ some true ∧ b ≠ some true ∧ d ≠ some true ∧ e ≠ some true := by
  simp only [chosen, four, product_mem, List.mem_singleton, mem_restricted]

theorem absent_iff (c a b d e : Side) :
    (c,a,b,d,e) ∈ absent ↔ c ≠ some true := by
  simp only [absent, four, product_mem, mem_restricted, mem_open, and_true]

abbrev Key (V I : Type) := V × I × Bool
def old {V I : Type} (vertex : I → Bool → V) (key : Key V I) : V :=
  vertex key.2.1 key.2.2

/-- The key is (new vertex in the target, freed leaf pair, restored side).
No uniqueness of keys or incoming cardinality is assumed. -/
structure Inverse {S V I : Type} (ss : List S) (rel : S → S → Bool)
    (u : S → Nat) (r : Nat) (vertices : S → List V) (leafTags : S → List I)
    (vertex : I → Bool → V) (key : S → S → Key V I) : Prop where
  nodup : ss.Nodup
  ext : ∀ s ∈ ss, ∀ z ∈ ss, (∀ x, x ∈ vertices s ↔ x ∈ vertices z) → s = z
  size : ∀ t ∈ ss, (vertices t).length ≤ r ∧ (leafTags t).length ≤ u t
  step : ∀ s ∈ ss, ∀ t ∈ ss, rel s t = true →
    1 ≤ u t ∧ u t ≤ 2 ∧ (key s t).2.1 ∈ leafTags t ∧
    old vertex (key s t) ∈ vertices s ∧ (key s t).1 ∉ vertices s ∧
    ∀ x, x ∈ vertices t ↔
      x = (key s t).1 ∨ (x ≠ old vertex (key s t) ∧ x ∈ vertices s)

variable {S V I : Type} {ss : List S} {rel : S → S → Bool} {u : S → Nat} {r : Nat}
  {vertices : S → List V} {leafTags : S → List I}
  {vertex : I → Bool → V} {key : S → S → Key V I}

/-- Distinct incoming sources use distinct triples, by recovery under a
one-point swap. The product has at most 2 r u(t) entries. -/
theorem inverse_cap [DecidableEq V] [DecidableEq I]
    (h : Inverse ss rel u r vertices leafTags vertex key) (t : S) (ht : t ∈ ss) :
    ss.countP (fun s => rel s t) ≤ 2 * (r * u t) := by
  let col := ss.filter (fun s => rel s t)
  let k := fun s => key s t
  let pool := product (vertices t) (product (leafTags t) [false,true])
  have mem : ∀ s ∈ col, s ∈ ss := fun _ hs => (List.mem_filter.mp hs).1
  have recover : ∀ s ∈ col, ∀ x, x ∈ vertices s ↔
      x = old vertex (k s) ∨ (x ≠ (k s).1 ∧ x ∈ vertices t) := by
    intro s hs
    obtain ⟨_,_,_,old_in,new_out,replace⟩ :=
      h.step s (mem s hs) t ht (List.mem_filter.mp hs).2
    exact VWCInverse.recover_origin (source := fun x => x ∈ vertices s) old_in new_out replace
  have nd : (col.map k).Nodup := by
    apply VWCInverse.nodup_map_on col k (List.Nodup.sublist List.filter_sublist h.nodup)
    intro s hs z hz eq
    apply h.ext s (mem s hs) z (mem z hz)
    intro x
    rw [recover s hs x, recover z hz x, eq]
  have incl : ∀ w ∈ col.map k, w ∈ pool := by
    intro w hw
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    obtain ⟨_,_,tag,_,_,replace⟩ := h.step s (mem s hs) t ht (List.mem_filter.mp hs).2
    have side : (k s).2.2 ∈ [false,true] := by cases (k s).2.2 <;> simp
    exact product_mem.mpr ⟨(replace (k s).1).mpr (Or.inl rfl), product_mem.mpr ⟨tag,side⟩⟩
  have le := VWCInverse.length_le_of_inclusion (col.map k) pool nd incl
  rw [List.length_map] at le
  have cap : pool.length ≤ 2*(r*u t) := by
    dsimp only [pool]
    rw [product_length, product_length, ← Nat.mul_assoc]
    change (vertices t).length * (leafTags t).length * 2 ≤ 2 * (r*u t)
    rw [Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (h.size t ht).1 (h.size t ht).2)
  rw [List.countP_eq_length_filter]
  exact Nat.le_trans le cap

def low (n : Nat) (center : Bool) := if n = 0 ∧ center = false then 1 else 0
def loss (q n a : Nat) := n*(q-n) + 2*a

/-- Local forward moves: the first list holds four occupied leaf vertices;
the second contains at least q-1 replacement vertices outside the center.
No distinctness of the resulting target sets is assumed. -/
def Supply {S V : Type} (ss : List S) (rel : S → S → Bool) (vertices : S → List V)
    (q : Nat) (s : S) : Prop :=
  ∃ (fs xs : List V) (put : V × V → S),
    fs.Nodup ∧ xs.Nodup ∧ 4 ≤ fs.length ∧ q-1 ≤ xs.length ∧
    ∀ p ∈ product fs xs, put p ∈ ss ∧ rel s (put p) = true ∧
      p.1 ∈ vertices s ∧ p.2 ∉ vertices s ∧
      ∀ x, x ∈ vertices (put p) ↔ x = p.2 ∨ (x ≠ p.1 ∧ x ∈ vertices s)

theorem forward_cap [DecidableEq S] {q : Nat} {s : S}
    (h : Supply ss rel vertices q s) : 4*(q-1) ≤ ss.countP (rel s) := by
  obtain ⟨fs,xs,put,ndf,ndx,hf,hx,good⟩ := h
  have nd : ((product fs xs).map put).Nodup := by
    apply VWCInverse.nodup_map_on _ _ (product_nodup ndf ndx)
    intro p hp z hz eq
    obtain ⟨_,_,oldp,newp,rep⟩ := good p hp
    obtain ⟨_,_,_,_,rez⟩ := good z hz
    apply Prod.ext
    · apply Classical.byContradiction
      intro ne
      have b : p.1 ∈ vertices (put z) := (rez p.1).mpr (Or.inr ⟨ne,oldp⟩)
      rw [← eq] at b
      rcases (rep p.1).mp b with a | a
      · exact newp (a ▸ oldp)
      · exact a.1 rfl
    · have b : p.2 ∈ vertices (put p) := (rep p.2).mpr (Or.inl rfl)
      rw [eq] at b
      exact ((rez p.2).mp b).resolve_right (fun a => newp a.2)
  have sub : ∀ t ∈ (product fs xs).map put, t ∈ ss.filter (rel s) := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact List.mem_filter.mpr ⟨(good p hp).1, (good p hp).2.1⟩
  have le := VWCInverse.length_le_of_inclusion _ _ nd sub
  rw [List.length_map, product_length] at le
  rw [List.countP_eq_length_filter]
  exact Nat.le_trans (Nat.mul_le_mul hf hx) le

theorem column_loss [DecidableEq V] [DecidableEq I]
    (h : Inverse ss rel u r vertices leafTags vertex key)
    (q : Nat) (A : S → Nat) (t : S) (ht : t ∈ ss) :
    (q-2)*ss.countP (fun s => rel s t) ≤ 2*(r*loss q (u t) (A t)) := by
  by_cases hz : ss.countP (fun s => rel s t) = 0
  · rw [hz, Nat.mul_zero]
    exact Nat.zero_le _
  have pos := Nat.pos_of_ne_zero hz
  obtain ⟨s,hs,hst⟩ := List.countP_pos_iff.mp pos
  have hu := (h.step s hs t ht hst).2.1
  have le : (q-2)*u t ≤ loss q (u t) (A t) := by
    have a := Nat.mul_le_mul_right (u t) (Nat.sub_le_sub_left hu q)
    rw [Nat.mul_comm (q-u t)] at a
    exact Nat.le_trans a (Nat.le_add_right _ _)
  have cap := Nat.mul_le_mul_left (q-2) (inverse_cap h t ht)
  rw [Nat.mul_left_comm (q-2) 2, Nat.mul_left_comm (q-2) r] at cap
  exact Nat.le_trans cap (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r le))

def p (q : Nat) := 2*((q-1)*(q-2))

theorem low_count [DecidableEq S] [DecidableEq V] [DecidableEq I]
    (h : Inverse ss rel u r vertices leafTags vertex key)
    (q : Nat) (A : S → Nat) (c : S → Bool)
    (supply : ∀ s ∈ ss, u s = 0 → c s = false → Supply ss rel vertices q s) :
    p q * total ss (fun s => low (u s) (c s)) ≤
      r * total ss (fun s => loss q (u s) (A s)) := by
  have row : (4*(q-1))*total ss (fun s => low (u s) (c s)) ≤
      total ss (fun s => ss.countP (rel s)) := by
    rw [← total_mul]
    apply total_le
    intro s hs
    unfold low
    split
    · next e =>
      rw [Nat.mul_one]
      exact forward_cap (supply s hs e.1 e.2)
    · rw [Nat.mul_zero]
      exact Nat.zero_le _
  have col : (q-2)*total ss (fun t => ss.countP (fun s => rel s t)) ≤
      2*(r*total ss (fun t => loss q (u t) (A t))) := by
    rw [← total_mul, ← total_mul ss _ r, ← total_mul]
    exact total_le ss _ _ (column_loss h q A)
  have eq : total ss (fun s => ss.countP (rel s)) =
      total ss (fun t => ss.countP (fun s => rel s t)) :=
    VWCDoubleCount.double_count ss ss rel
  rw [eq] at row
  have combined := Nat.le_trans (Nat.mul_le_mul_left (q-2) row) col
  have heq : (q-2)*(4*(q-1)) = 2*p q := by
    unfold p
    rw [Nat.mul_left_comm (q-2) 4, Nat.mul_comm (q-2) (q-1)]
    omega
  rw [← Nat.mul_assoc (q-2), heq, Nat.mul_assoc 2] at combined
  exact Nat.le_of_mul_le_mul_left combined (by decide)

/-- If u is positive then u + L >= q. At u = 0 either the center is
selected, or this is a low source. -/
theorem cover (q n a : Nat) (c : Bool) (hn : n ≤ q) :
    q ≤ q * low n c + q * c.toNat + n + loss q n a := by
  by_cases hz : n = 0
  · subst n
    cases c <;> simp [low,loss] <;> omega
  · have le := Nat.mul_le_mul_right (q-n) (show 1 ≤ n by omega)
    rw [Nat.one_mul] at le
    unfold loss
    omega

theorem loss_ineq (N q r U L C Z P : Nat)
    (coverage : q*N ≤ q*Z + q*C + U + L)
    (few : 9*C ≤ N) (move : P*Z ≤ r*L) :
    8*(P*(q*N)) ≤ 9*(P*U) + 9*((P+q*r)*L) := by
  have hf := Nat.mul_le_mul_left q few
  rw [Nat.mul_left_comm q 9] at hf
  have hcov : 8*(q*N) ≤ 9*(q*Z) + 9*U + 9*L := by omega
  have h := Nat.mul_le_mul_left P hcov
  rw [Nat.mul_left_comm P 8, Nat.mul_add P, Nat.mul_add P,
      Nat.mul_left_comm P 9, Nat.mul_left_comm P 9 U,
      Nat.mul_left_comm P 9 L, Nat.mul_left_comm P q Z] at h
  have bound := Nat.mul_le_mul_left q move
  rw [Nat.add_mul, Nat.mul_assoc q r L]
  omega

/-- Let N = |ss|, U = sum u, L = sum loss, P = 2(q-1)(q-2).
This is 9(P+qr)L >= P(8qN-9U), i.e.
average loss >= (P/(P+qr))*(17q/9 - mu), with mu=q+U/N,
when the displayed rational denominators are positive.
The graph-specific identifications of the fibers and swaps are hypotheses. -/
theorem caseB [DecidableEq S] [DecidableEq V] [DecidableEq I]
    (h : Inverse ss rel u r vertices leafTags vertex key)
    (q : Nat) (A : S → Nat) (c : S → Bool)
    (hu : ∀ s ∈ ss, u s ≤ q)
    (supply : ∀ s ∈ ss, u s = 0 → c s = false → Supply ss rel vertices q s)
    (fs : List Fiber) (valid : ∀ f ∈ fs, f.ok)
    (n_all : total fs (fun f => f.yes + f.no) = ss.length)
    (n_yes : total fs Fiber.yes = total ss (fun s => (c s).toNat)) :
    8*(p q*(q*ss.length)) ≤ 9*(p q*total ss u) +
      9*((p q+q*r)*total ss (fun s => loss q (u s) (A s))) := by
  have centers := center_bound fs valid
  rw [n_all, n_yes] at centers
  have moves := low_count h q A c supply
  apply loss_ineq _ _ _ _ _ _ _ _ _ centers moves
  have cov := total_le ss (fun _ => q) (fun s =>
      q*low (u s) (c s) + q*(c s).toNat + u s + loss q (u s) (A s))
    (fun s hs => cover q (u s) (A s) (c s) (hu s hs))
  rw [total_add, total_add, total_add, total_mul, total_mul] at cov
  have const : total ss (fun _ => q) = q*ss.length := by
    clear h hu supply n_all n_yes centers moves cov
    induction ss with
    | nil => simp [total]
    | cons s xs ih =>
      change q + total xs (fun _ => q) = q*(xs.length+1)
      rw [Nat.mul_succ, Nat.add_comm]
      exact congrArg (fun n => n+q) ih
  rw [const] at cov
  exact cov

/-- Equivalent form using D = q*N + U, with natural subtraction. -/
theorem replace_D {N q r U L D : Nat}
    (h : 8*(p q*(q*N)) ≤ 9*(p q*U) + 9*((p q+q*r)*L))
    (hD : D = q*N+U) :
    p q * (17*q*N - 9*D) ≤ 9*((p q+q*r)*L) := by
  rw [hD, Nat.mul_sub_left_distrib, Nat.mul_assoc 17 q N,
    Nat.mul_left_comm (p q) 17, Nat.mul_left_comm (p q) 9, Nat.mul_add (p q)]
  omega

#print axioms replace_D
#print axioms patterns_nodup
#print axioms patterns_at_sizes
#print axioms fiber_eight
#print axioms center_bound
#print axioms inverse_cap
#print axioms forward_cap
#print axioms low_count
#print axioms caseB
end VWCStructuralB
