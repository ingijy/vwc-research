import Std

/-!
Strict log-concavity of a convolution, with a direct weak-unimodality
and strict log-concavity proof for multiplication by 1 + 2x.
Coefficients are natural numbers, extended by zero outside 0,...,n.
The mode need not be unique. These lemmas concern coefficient sequences;
they do not assert a factorization for an unspecified graph.
-/

set_option warningAsError true
namespace VWCConvolution

abbrev Seq := Nat → Nat

/-- Exactly the support {0,...,n}; also covers a nonzero constant. -/
structure Supported (a : Seq) (n : Nat) : Prop where
  pos : ∀ i, i ≤ n → 0 < a i
  zero : ∀ i, n < i → a i = 0

def StrictLC (a : Seq) (n : Nat) : Prop :=
  ∀ i, 1 ≤ i → i < n → a (i-1) * a (i+1) < a i * a i

/-- Adjacent differences are nonnegative up to p, nonpositive after p. -/
def Mode (a : Seq) (n p : Nat) : Prop :=
  p ≤ n ∧ (∀ i, i < p → a i ≤ a (i+1)) ∧
    (∀ i, p ≤ i → i < n → a (i+1) ≤ a i)

def Unimodal (a : Seq) (n : Nat) : Prop := ∃ p, Mode a n p

/-- Coefficients of x A(x). -/
def prev (a : Seq) : Seq
  | 0 => 0
  | i+1 => a i

/-- Coefficients of (1+2x) A(x). -/
def edge (a : Seq) : Seq := fun i => a i + 2 * prev a i

theorem edge_supported {a : Seq} {n : Nat} (ha : Supported a n) :
    Supported (edge a) (n+1) := by
  constructor
  · intro i hi
    cases i with
    | zero => simpa [edge, prev] using ha.pos 0 (Nat.zero_le n)
    | succ j =>
      have := ha.pos j (by omega)
      simp only [edge, prev]
      omega
  · intro i hi
    cases i with
    | zero => omega
    | succ j => simp [edge, prev, ha.zero j (by omega), ha.zero (j+1) (by omega)]

/-- A mode either stays put or shifts exactly one place to the right. -/
theorem edge_mode {a : Seq} {n p : Nat} (hz : a (n+1) = 0) (hp : Mode a n p) :
    Mode (edge a) (n+1) p ∨ Mode (edge a) (n+1) (p+1) := by
  obtain ⟨hpn, inc, dec⟩ := hp
  have rise : ∀ i, i < p → edge a i ≤ edge a (i+1) := by
    intro i hi
    have hi₁ := inc i hi
    cases i with
    | zero => simp only [edge, prev]; omega
    | succ i =>
      have hi₀ := inc i (by omega)
      simp only [edge, prev]
      omega
  have fall : ∀ i, p < i → i < n+1 → edge a (i+1) ≤ edge a i := by
    intro i hi hu
    cases i with
    | zero => omega
    | succ j =>
      have hd₀ := dec j (by omega) (by omega)
      have hd₁ : a (j+1+1) ≤ a (j+1) := by
        by_cases hj : j+1 = n
        · rw [hj, hz]; exact Nat.zero_le _
        · exact dec _ (by omega) (by omega)
      simp only [edge, prev]
      omega
  by_cases atMode : edge a (p+1) ≤ edge a p
  · left
    refine ⟨by omega, rise, ?_⟩
    intro i lo hi
    by_cases e : p = i
    · subst i; exact atMode
    · exact fall i (by omega) hi
  · right
    refine ⟨by omega, ?_, fun i lo hi => fall i lo hi⟩
    intro i lo
    by_cases e : i = p
    · subst i; omega
    · exact rise i (by omega)

theorem edge_unimodal {a : Seq} {n : Nat} (hz : a (n+1) = 0)
    (hu : Unimodal a n) : Unimodal (edge a) (n+1) := by
  obtain ⟨p, hp⟩ := hu
  rcases edge_mode hz hp with h | h
  · exact ⟨p, h⟩
  · exact ⟨p+1, h⟩

/-- Endpoint minors use the zero extension, so are strictly positive too. -/
theorem minor_self {a : Seq} {n : Nat} (ha : Supported a n) (hl : StrictLC a n)
    {i : Nat} (hi : i ≤ n) : prev a i * a (i+1) < a i * a i := by
  have sq := Nat.mul_pos (ha.pos i hi) (ha.pos i hi)
  cases i with
  | zero => simpa [prev] using sq
  | succ j =>
    by_cases e : j+1 = n
    · rw [ha.zero _ (by omega), Nat.mul_zero]; exact sq
    · exact hl (j+1) (by omega) (by omega)

/-- The middle term in the expanded minor follows by cancelling y. -/
theorem middle {x y z w : Nat} (hy : 0 < y) (h₁ : x*z ≤ y*y) (h₂ : y*w ≤ z*z) :
    x*w ≤ y*z := by
  apply Nat.le_of_mul_le_mul_left _ hy
  calc
    y*(x*w) = x*(y*w) := by ac_rfl
    _ ≤ x*(z*z) := Nat.mul_le_mul_left _ h₂
    _ = (x*z)*z := by ac_rfl
    _ ≤ (y*y)*z := Nat.mul_le_mul_right _ h₁
    _ = y*(y*z) := by ac_rfl

theorem edge_minor {x y z w : Nat} (hy : 0 < y) (h₁ : x*z < y*y) (h₂ : y*w < z*z) :
    (y+2*x)*(w+2*z) < (z+2*y)*(z+2*y) := by
  have h₃ := middle hy (Nat.le_of_lt h₁) (Nat.le_of_lt h₂)
  calc
    (y+2*x)*(w+2*z) = y*w + 2*(x*w) + 2*(y*z) + (2*2)*(x*z) := by
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl
    _ < z*z + 2*(y*z) + 2*(y*z) + (2*2)*(y*y) := by omega
    _ = (z+2*y)*(z+2*y) := by
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl

theorem edge_strictLC {a : Seq} {n : Nat} (ha : Supported a n) (hl : StrictLC a n) :
    StrictLC (edge a) (n+1) := by
  intro i lo hi
  cases i with
  | zero => omega
  | succ j =>
    have h₁ := minor_self ha hl (i := j) (by omega)
    have h₂ := minor_self ha hl (i := j+1) (by omega)
    exact edge_minor (ha.pos j (by omega)) h₁ h₂

def edges (a : Seq) : Nat → Seq
  | 0 => a
  | t+1 => edge (edges a t)

theorem edges_strictLC {a : Seq} {n : Nat} (ha : Supported a n) (hl : StrictLC a n)
    (t : Nat) : Supported (edges a t) (n+t) ∧ StrictLC (edges a t) (n+t) := by
  induction t with
  | zero => exact ⟨ha, hl⟩
  | succ t ih => exact ⟨edge_supported ih.1, edge_strictLC ih.1 ih.2⟩

theorem edges_unimodal {a : Seq} {n : Nat} (ha : Supported a n) (hu : Unimodal a n)
    (t : Nat) : Supported (edges a t) (n+t) ∧ Unimodal (edges a t) (n+t) := by
  induction t with
  | zero => exact ⟨ha, hu⟩
  | succ t ih => exact ⟨edge_supported ih.1, edge_unimodal (ih.1.zero _ (Nat.lt_succ_self _)) ih.2⟩

#print axioms edge_mode
#print axioms edge_unimodal
#print axioms edge_strictLC
#print axioms edges_unimodal
#print axioms edges_strictLC




/-! A finite two-row Cauchy–Binet argument in Nat. Write
X_i = A_i D_i, Y_i = C_i B_i, U_i = A_i B_i, V_i = C_i D_i.
The diagonal products agree. The sum of the two off-diagonal terms
at each i < j has a nonnegative gap, strict at a witnessed pair.
No subtraction, sign convention for a determinant, or division is needed. -/

def total (f : Seq) : Nat → Nat
  | 0 => 0
  | r+1 => total f r + f r

theorem total_congr {r : Nat} {f g : Seq}
    (h : ∀ i, i < r → f i = g i) : total f r = total g r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [total, total, h r (by omega), ih (fun i hi => h i (by omega))]

theorem total_front (f : Seq) (r : Nat) :
    total f (r+1) = f 0 + total (fun i => f (i+1)) r := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [total, ih, total, Nat.add_assoc]

theorem total_add (f g : Seq) (r : Nat) :
    total (fun i => f i + g i) r = total f r + total g r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [total, total, total, ih]
    ac_rfl

theorem total_scale (f : Seq) (r b : Nat) :
    total (fun i => f i * b) r = total f r * b := by
  induction r with
  | zero => simp [total]
  | succ r ih => rw [total, total, ih, Nat.add_mul]

theorem total_order {r : Nat} {f g : Seq} (h : ∀ i, i < r → f i ≤ g i) :
    total f r ≤ total g r ∧ (∀ i, i < r → f i < g i → total f r < total g r) := by
  induction r with
  | zero => exact ⟨Nat.le_refl _, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ r ih =>
    obtain ⟨le, lt⟩ := ih (fun i hi => h i (by omega))
    have tail := h r (by omega)
    rw [total, total]
    refine ⟨Nat.add_le_add le tail, ?_⟩
    intro i hi hs
    by_cases e : i = r
    · subst i; exact Nat.add_lt_add_of_le_of_lt le hs
    · exact Nat.add_lt_add_of_lt_of_le (lt i (by omega) hs) tail

theorem total_zero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih]

theorem total_pos {r i : Nat} {f : Seq} (hi : i < r) (h : 0 < f i) :
    0 < total f r := by
  have hlt := (total_order (r := r) (f := fun _ => 0) (g := f)
    (fun j _ => Nat.zero_le _)).2 i hi h
  rw [total_zero] at hlt
  exact hlt

/-- Two-term rearrangement, strict when both supplied gaps are strict. -/
theorem rearrange {x y u v : Nat} (h₁ : y ≤ x) (h₂ : v ≤ u) :
    x*v + y*u ≤ x*u + y*v ∧
    (y < x → v < u → x*v + y*u < x*u + y*v) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h₂
  simp only [Nat.add_mul, Nat.mul_add]
  constructor
  · omega
  · intro hs ht
    have := Nat.mul_pos (show 0 < s by omega) (show 0 < t by omega)
    omega

def cross (f g : Seq) (j i : Nat) : Nat := f i * g j + g i * f j

theorem split_product (f g : Seq) (r : Nat) :
    total f (r+1) * total g (r+1) =
    total f r * total g r + total (cross f g r) r + f r * g r := by
  unfold cross
  rw [total, total, total_add, total_scale, total_scale, Nat.add_mul,
      Nat.mul_add, Nat.mul_add]
  ac_rfl

/-- Propagate a strict off-diagonal witness through all larger partial sums. -/
theorem product_order {f g h l : Seq} {r : Nat}
    (diag : ∀ i, i < r → f i * g i = h i * l i)
    (pair : ∀ i j, i < j → j < r → cross f g j i ≤ cross h l j i) :
    total f r * total g r ≤ total h r * total l r ∧
    (∀ i j, i < j → j < r → cross f g j i < cross h l j i →
      total f r * total g r < total h r * total l r) := by
  induction r with
  | zero => exact ⟨Nat.le_refl _, fun i j _ hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ r ih =>
    obtain ⟨prevLE, prevLT⟩ := ih (fun i hi => diag i (by omega))
      (fun i j hij hj => pair i j hij (by omega))
    obtain ⟨tailLE, tailLT⟩ := total_order (r := r)
      (fun i hi => pair i r hi (by omega))
    rw [split_product, split_product h, diag r (by omega)]
    refine ⟨Nat.add_le_add_right (Nat.add_le_add prevLE tailLE) _, ?_⟩
    intro i j hij hj hs
    apply Nat.add_lt_add_right
    by_cases e : j = r
    · subst j
      exact Nat.add_lt_add_of_le_of_lt prevLE (tailLT i hij hs)
    · exact Nat.add_lt_add_of_lt_of_le (prevLT i j hij (by omega) hs) tailLE




def dot (a b : Seq) (r : Nat) := total (fun i => a i * b i) r

def cmp (a c : Seq) (i j : Nat) := a i * c j

theorem cross_cmp (a c d b : Seq) (i j : Nat) :
    cross (fun t => a t * b t) (fun t => c t * d t) j i =
      cmp a c i j * cmp d b j i + cmp a c j i * cmp d b i j := by
  dsimp only [cross, cmp]
  ac_rfl

theorem dot_strict {a c d b : Seq} {r : Nat}
    (left : ∀ i j, i < j → j < r → cmp a c j i ≤ cmp a c i j)
    (right : ∀ i j, i < j → j < r → cmp d b j i ≤ cmp d b i j)
    {u v : Nat} (hu : u < v) (hv : v < r)
    (hl : cmp a c v u < cmp a c u v)
    (hr : cmp d b v u < cmp d b u v) :
    dot a b r * dot c d r < dot a d r * dot c b r := by
  let f := fun i => a i * b i
  let g := fun i => c i * d i
  let h := fun i => a i * d i
  let l := fun i => c i * b i
  have diag : ∀ i, i < r → f i * g i = h i * l i := by
    intro i _
    dsimp [f, g, h, l]; ac_rfl
  have both (i j : Nat) (hij : i < j) (hj : j < r) :
      cross f g j i ≤ cross h l j i ∧
      (cmp a c j i < cmp a c i j → cmp d b j i < cmp d b i j →
        cross f g j i < cross h l j i) := by
    dsimp only [f, g, h, l]
    rw [cross_cmp a c d b, cross_cmp a c b d]
    have x : cmp b d j i = cmp d b i j := Nat.mul_comm _ _
    have y : cmp b d i j = cmp d b j i := Nat.mul_comm _ _
    rw [x, y]
    exact rearrange (left i j hij hj) (right i j hij hj)
  exact (product_order diag (fun i j hij hj => (both i j hij hj).1)).2
    u v hu hv ((both u v hu hv).2 hl hr)

/-- All two-column minors for a sequence and its right shift. -/
theorem minor_far {a : Seq} {n : Nat} (ha : Supported a n) (hl : StrictLC a n)
    {i j : Nat} (hij : i ≤ j) : cmp a (prev a) j i ≤ cmp a (prev a) i j := by
  unfold cmp
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; exact Nat.le_refl _
    by_cases out : n < j+1
    · rw [ha.zero _ out, Nat.zero_mul]; exact Nat.zero_le _
    have hj : j ≤ n := by omega
    have step := minor_self ha hl hj
    have hh := ih (by omega)
    apply Nat.le_of_mul_le_mul_left _ (ha.pos _ hj)
    calc
      a j * (a (j+1) * prev a i) = (a j * prev a i) * a (j+1) := by ac_rfl
      _ ≤ (a i * prev a j) * a (j+1) := Nat.mul_le_mul_right _ hh
      _ = a i * (prev a j * a (j+1)) := by ac_rfl
      _ ≤ a i * (a j * a j) := Nat.mul_le_mul_left _ (Nat.le_of_lt step)
      _ = a j * (a i * prev a (j+1)) := by rw [prev]; ac_rfl

def revAt (a : Seq) (k i : Nat) : Nat := a (k-i)

/-- Coefficient k of the product: sum over 0 ≤ i ≤ k. -/
def conv (a b : Seq) : Seq := fun k => dot a (revAt b k) (k+1)

theorem conv_supported {a b : Seq} {n m : Nat} (ha : Supported a n)
    (hb : Supported b m) : Supported (conv a b) (n+m) := by
  constructor
  · intro k hk
    let i := min k n
    have hi : i ≤ k := Nat.min_le_left _ _
    have hin : i ≤ n := Nat.min_le_right _ _
    have hj : k-i ≤ m := by dsimp [i]; omega
    exact total_pos (f := fun x => a x * b (k-x)) (i := i) (r := k+1)
      (by omega) (Nat.mul_pos (ha.pos i hin) (hb.pos (k-i) hj))
  · intro k hk
    have aux (r : Nat) : total (fun i => a i * b (k-i)) r = 0 := by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [total, ih]
        by_cases h : n < r
        · simp [ha.zero r h]
        · simp [hb.zero (k-r) (by omega)]
    exact aux (k+1)

theorem shift_right (a b : Seq) (k : Nat) :
    conv a (prev b) (k+1) = conv a b k := by
  unfold conv dot revAt
  rw [total, Nat.sub_self, prev, Nat.mul_zero, Nat.add_zero]
  apply total_congr
  intro i hi
  rw [Nat.succ_sub (show i ≤ k by omega), prev]

theorem shift_left (a b : Seq) (k : Nat) :
    conv (prev a) b (k+1) = conv a b k := by
  unfold conv dot revAt
  rw [total_front, prev, Nat.zero_mul, Nat.zero_add]
  apply total_congr
  intro i _
  rw [prev, Nat.succ_sub_succ_eq_sub]




/-- Closure under an arbitrary convolution. At rank k choose i=min(k,n)
so both adjacent minors at i and k-i are strictly positive, including
the case where one factor is constant. -/
theorem conv_strictLC {a b : Seq} {n m : Nat}
    (ha : Supported a n) (hb : Supported b m)
    (la : StrictLC a n) (lb : StrictLC b m) :
    StrictLC (conv a b) (n+m) := by
  intro k hlo hhi
  let i := min k n
  have hi : i ≤ k := Nat.min_le_left _ _
  have hin : i ≤ n := Nat.min_le_right _ _
  have hj : k-i ≤ m := by dsimp [i]; omega
  have left : ∀ u v, u < v → v < k+1+1 →
      cmp a (prev a) v u ≤ cmp a (prev a) u v :=
    fun _ _ h _ => minor_far ha la (Nat.le_of_lt h)
  have right : ∀ u v, u < v → v < k+1+1 →
      cmp (revAt (prev b) (k+1)) (revAt b (k+1)) v u ≤
      cmp (revAt (prev b) (k+1)) (revAt b (k+1)) u v := by
    intro u v huv _
    have h := minor_far hb lb (i := k+1-v) (j := k+1-u) (by omega)
    unfold cmp at h
    unfold cmp revAt
    rw [Nat.mul_comm (prev b (k+1-v)), Nat.mul_comm (prev b (k+1-u))]
    exact h
  have hl : cmp a (prev a) (i+1) i < cmp a (prev a) i (i+1) := by
    unfold cmp
    rw [Nat.mul_comm (a (i+1))]
    exact minor_self ha la hin
  have hr : cmp (revAt (prev b) (k+1)) (revAt b (k+1)) (i+1) i <
      cmp (revAt (prev b) (k+1)) (revAt b (k+1)) i (i+1) := by
    unfold cmp revAt
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub hi]
    exact minor_self hb lb hj
  have h := dot_strict left right (Nat.lt_succ_self i) (by omega) hl hr
  change conv a b (k+1) * conv (prev a) (prev b) (k+1) <
    conv a (prev b) (k+1) * conv (prev a) b (k+1) at h
  rw [shift_left, shift_right, shift_left] at h
  have hp : conv a (prev b) k = conv a b (k-1) := by
    cases k with
    | zero => omega
    | succ k => exact shift_right a b k
  rw [hp, Nat.mul_comm (conv a b (k+1))] at h
  exact h

/-- A local non-rebound condition (including ties) suffices to find a mode. -/
theorem unimodal_of_noRebound {a : Seq} {n : Nat}
    (h : ∀ i, 1 ≤ i → i < n → a i ≤ a (i-1) → a (i+1) ≤ a i) :
    Unimodal a n := by
  induction n with
  | zero =>
    exact ⟨0, Nat.le_refl _, fun _ hi => by omega, fun _ _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨p, hpn, inc, dec⟩ := ih (fun i lo hi => h i lo (by omega))
    by_cases tail : a (n+1) ≤ a n
    · refine ⟨p, by omega, inc, ?_⟩
      intro i hi lo
      by_cases e : i = n
      · subst i; exact tail
      · exact dec _ hi (by omega)
    · have eq : p = n := by
        by_cases e : p = n
        · exact e
        · have prevDrop := dec (n-1) (by omega) (by omega)
          rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at prevDrop
          exact False.elim (tail (h n (by omega) (by omega) prevDrop))
      subst p
      refine ⟨n+1, Nat.le_refl _, ?_, fun i hi lo => by omega⟩
      intro i hi
      by_cases e : i = n
      · subst i; omega
      · exact inc _ (by omega)

theorem unimodal_of_strictLC {a : Seq} {n : Nat} (hl : StrictLC a n) :
    Unimodal a n := by
  apply unimodal_of_noRebound
  intro i lo hi h
  have hlt := hl i lo hi
  by_cases h' : a (i+1) ≤ a i
  · exact h'
  · have he := Nat.mul_le_mul h (Nat.le_of_lt (Nat.gt_of_not_le h'))
    omega

theorem conv_unimodal {a b : Seq} {n m : Nat}
    (ha : Supported a n) (hb : Supported b m)
    (la : StrictLC a n) (lb : StrictLC b m) :
    Unimodal (conv a b) (n+m) :=
  unimodal_of_strictLC (conv_strictLC ha hb la lb)

#print axioms dot_strict
#print axioms conv_supported
#print axioms conv_strictLC
#print axioms unimodal_of_noRebound
#print axioms conv_unimodal



def edgePoly : Seq
  | 0 => 1
  | 1 => 2
  | _+2 => 0

theorem conv_edge (a : Seq) : conv edgePoly a = edge a := by
  funext k
  cases k with
  | zero => simp [conv, dot, edgePoly, revAt, edge, prev, total]
  | succ k =>
    unfold conv dot revAt
    rw [total_front, total_front]
    simp only [edgePoly, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, total_zero, edge, prev]

/-- Direct bridge to signed arithmetic at the same coefficients. -/
theorem strictLC_cast {a : Seq} {n : Nat} :
    StrictLC a n ↔ ∀ i, 1 ≤ i → i < n →
      (a (i-1) : Int) * a (i+1) < (a i : Int) * a i := by
  simp only [StrictLC, ← Int.ofNat_mul, Int.ofNat_lt]

theorem unimodal_cast {a : Seq} {n : Nat} :
    Unimodal a n ↔ ∃ p, p ≤ n ∧ (∀ i, i < p → (a i : Int) ≤ a (i+1)) ∧
      (∀ i, p ≤ i → i < n → (a (i+1) : Int) ≤ a i) := by
  simp only [Unimodal, Mode, Int.ofNat_le]

#print axioms conv_edge
#print axioms strictLC_cast
#print axioms unimodal_cast
end VWCConvolution
