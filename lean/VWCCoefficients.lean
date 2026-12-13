import VWCArithmetic
import VWCCharge
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-!
Division-free coefficient deductions for the VWC lower-bound argument.
All variables in the algebra are signed unbounded integers. For a given
rank k the three counts n,y,z denote s_{k-1},s_k,s_{k+1}; D and C are
TOTAL one- and ordered two-vertex extensions, not their averages.
The input interface supplies the rank counts and the applicable graph
inequalities. This file does not assert that all graphs supply them.
-/
namespace VWCCoefficients
open VWCArithmetic

/-- Coefficients of T*E[C] ≤ A*mu-B after clearing denominators. -/
structure Bound where
  A : Int
  B : Int
  T : Int

def Applies (w : Bound) (n D C : Int) : Prop :=
  w.T * C ≤ w.A * D - w.B * n

def Slope (w : Bound) (K : Int) : Int := w.A - w.T * (K+1)

def Endpoint (w : Bound) (K x : Int) : Int := Slope w K * x - w.B

def StrictTest (w : Bound) (K : Int) : Prop :=
  0 < w.T ∧ 0 < w.B ∧ K*w.A*w.A < 4*w.B*w.T*(K+1)

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- 0 ≤ (X-2Y)^2 gives 4Y(X-Y) ≤ X^2, even for signed X,Y. -/
theorem square_bound (X Y : Int) : 4*Y*(X-Y) ≤ X*X := by
  have h₂ (a : Int) : 2*a=a+a := by omega
  have h₄ (a : Int) : 4*a=a+a+a+a := by omega
  have e : (X-2*Y)*(X-2*Y) = X*X-4*Y*(X-Y) := by
    simp only [h₂, h₄, Int.sub_mul, Int.mul_sub, Int.add_mul,
      Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega
  have h := square_nonneg (X-2*Y)
  rw [e] at h
  omega

/-- A strict cleared ratio bound implies strict log-concavity.
The identities D=K*y and C=K*(K+1)*z come from reverse counting. -/
theorem strict_of_line (w : Bound) (K n y z D C : Int)
    (hK : 0 < K) (hn : 0 < n) (hy : 0 < y)
    (one : D = K*y) (two : C = K*(K+1)*z)
    (line : Applies w n D C) (test : StrictTest w K) :
    n*z < y*y := by
  obtain ⟨hT, hB, htest⟩ := test
  have h₄ : (0:Int) < 4 := by decide
  have hKn : 0 < K+1 := by omega
  have hpos : 0 < 4*w.B*w.T*(K+1)*K :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos h₄ hB) hT) hKn) hK
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hpos)
  calc
    (4*w.B*w.T*(K+1)*K) * (n*z)
        = 4*(w.B*n)*(w.T*C) := by rw [two]; ac_rfl
    _ ≤ 4*(w.B*n)*(w.A*D-w.B*n) :=
      Int.mul_le_mul_of_nonneg_left line
        (Int.le_of_lt (Int.mul_pos h₄ (Int.mul_pos hB hn)))
    _ ≤ (w.A*D)*(w.A*D) := square_bound _ _
    _ = (K*w.A*w.A)*(K*y*y) := by rw [one]; ac_rfl
    _ < (4*w.B*w.T*(K+1))*(K*y*y) :=
      Int.mul_lt_mul_of_pos_right htest (Int.mul_pos (Int.mul_pos hK hy) hy)
    _ = (4*w.B*w.T*(K+1)*K)*(y*y) := by ac_rfl

/-- For a rational mu=D/n in [Q,K], a linear function bounded at
both endpoints is bounded throughout. No division and no strict Q<K
assumption is used. -/
theorem affine_segment (S B Q K n D : Int)
    (hn : 0 < n) (low : Q*n ≤ D) (high : D ≤ K*n)
    (atQ : S*Q-B ≤ 0) (atK : S*K-B ≤ 0) :
    S*D ≤ B*n := by
  rcases Int.le_total 0 S with hs | hs
  · calc
      S*D ≤ S*(K*n) := Int.mul_le_mul_of_nonneg_left high hs
      _ = S*K*n := (Int.mul_assoc _ _ _).symm
      _ ≤ B*n := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hn)
  · calc
      S*D ≤ S*(Q*n) := Int.mul_le_mul_of_nonpos_left hs low
      _ = S*Q*n := (Int.mul_assoc _ _ _).symm
      _ ≤ B*n := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hn)

/-- Once y≤n, the next coefficient z cannot rebound above y. -/
theorem no_rebound_of_line (w : Bound) (K Q n y z D C : Int)
    (hK : 0 < K) (hn : 0 < n) (hT : 0 < w.T)
    (one : D = K*y) (two : C = K*(K+1)*z)
    (low : Q*n ≤ D) (fall : y ≤ n)
    (line : Applies w n D C)
    (atQ : Endpoint w K Q ≤ 0) (atK : Endpoint w K K ≤ 0) :
    z ≤ y := by
  have high : D ≤ K*n := one.symm ▸
    Int.mul_le_mul_of_nonneg_left fall (Int.le_of_lt hK)
  have h := affine_segment (Slope w K) w.B Q K n D hn low high atQ atK
  unfold Slope at h
  rw [Int.sub_mul] at h
  have hKn : 0 < K+1 := by omega
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos hT hKn) hK)
  calc
    w.T*(K+1)*K*z = w.T*C := by rw [two]; ac_rfl
    _ ≤ w.A*D - w.B*n := line
    _ ≤ w.T*(K+1)*D := by omega
    _ = w.T*(K+1)*K*y := by rw [one, Int.mul_assoc (w.T*(K+1))]

/-! Base exchange line. Q=q and T=M. -/
def base (Q T : Int) : Bound :=
  ⟨(Q-1)*(3*T-2), 2*Q*(Q-1)*(T-1), T⟩

private theorem twice (x : Int) : 2*x = x+x := by omega
private theorem thrice (x : Int) : 3*x = x+x+x := by omega

/-- The cleared weighted extension inequality implies the base line.
U is the sum of u, and D=Q*n+U is the total number of extensions. -/
theorem base_of_totals (Q T n D C U : Int)
    (one : D = Q*n+U)
    (bound : T*C + (2*Q-2)*U ≤ T*((Q-1)*(Q*n+3*U))) :
    Applies (base Q T) n D C := by
  have ident :
      (Q-1)*(3*T-2)*D - 2*Q*(Q-1)*(T-1)*n =
      T*((Q-1)*(Q*n+3*U)) - (2*Q-2)*U := by
    rw [one]
    simp only [twice, thrice, show (2:Int)=1+1 from by decide]
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
      Int.one_mul, Int.mul_one, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega
  change T*C ≤ (Q-1)*(3*T-2)*D - 2*Q*(Q-1)*(T-1)*n
  rw [ident]
  omega

theorem base_endpoint (m k : Nat) (x : Int) :
    Endpoint (base (q m k) (M m k)) (k:Int) x = uEndpoint m k x := by
  unfold Endpoint Slope base uEndpoint
  generalize q m k = Q
  generalize M m k = T
  simp only [twice, thrice, show (2:Int)=1+1 from by decide]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
    Int.one_mul, Int.mul_one, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

private theorem pow2 (x : Int) : x^2 = x*x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

/-- Multiply the slack comparison by Q-1. No scale factor is omitted. -/
theorem base_strict (m k : Nat) (hq : 1 < q m k) (ht : 1 < M m k)
    (slack : 0 < lcSlack m k) :
    StrictTest (base (q m k) (M m k)) (k:Int) := by
  let Q := q m k
  let T := M m k
  let K := (k : Int)
  change 1 < Q at hq
  change 1 < T at ht
  change 0 < 8*Q*(K+1)*T*(T-1) - K*(Q-1)*(3*T-2)^2 at slack
  have hq' : 0 < Q-1 := Int.sub_pos_of_lt hq
  have ht' : 0 < T-1 := Int.sub_pos_of_lt ht
  have cmp : K*(Q-1)*(3*T-2)^2 < 8*Q*(K+1)*T*(T-1) := by omega
  refine ⟨show 0 < T from by omega,
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2)
      (show 0 < Q from by omega)) hq') ht', ?_⟩
  change K*((Q-1)*(3*T-2))*((Q-1)*(3*T-2)) <
    4*(2*Q*(Q-1)*(T-1))*T*(K+1)
  calc
    _ = K*(Q-1)*(3*T-2)^2*(Q-1) := by rw [pow2]; ac_rfl
    _ < 8*Q*(K+1)*T*(T-1)*(Q-1) := Int.mul_lt_mul_of_pos_right cmp hq'
    _ = _ := by rw [show (8:Int)=4*2 from by decide]; ac_rfl

/-! The two exceptional lines may have *different* a and b denominators.
Clearing them uses T = den(a) * den(b). -/
def clearLine (c : Line) : Bound :=
  ⟨c.a.num*c.b.den, c.b.num*c.a.den, c.a.den*c.b.den⟩

/-- The fraction comparison in VWCArithmetic, multiplied by den(b),
is exactly the test needed by strict_of_line. -/
theorem clear_strict (k : Nat) (c : Line) (ok : ratioOK k c) :
    StrictTest (clearLine c) (k:Int) := by
  obtain ⟨ha, hb, hn, _, cmp⟩ := ok
  let K := (k:Int)
  change K*c.a.num*c.a.num*(1*c.b.den) <
    (K+1)*c.a.den*c.a.den*(4*c.b.num) at cmp
  rw [Int.one_mul] at cmp
  refine ⟨Int.mul_pos ha hb, Int.mul_pos hn ha, ?_⟩
  change K*(c.a.num*c.b.den)*(c.a.num*c.b.den) <
    4*(c.b.num*c.a.den)*(c.a.den*c.b.den)*(K+1)
  calc
    _ = K*c.a.num*c.a.num*c.b.den*c.b.den := by ac_rfl
    _ < (K+1)*c.a.den*c.a.den*(4*c.b.num)*c.b.den :=
      Int.mul_lt_mul_of_pos_right cmp hb
    _ = _ := by ac_rfl

/-- A positive final slope sends the largest endpoint to K. -/
theorem clear_endpoints (k : Nat) (c : Line) (Q : Int)
    (hq : Q ≤ (k:Int)) (ok : gapOK k c) :
    0 < (clearLine c).T ∧
    Endpoint (clearLine c) (k:Int) Q ≤ 0 ∧
    Endpoint (clearLine c) (k:Int) (k:Int) ≤ 0 := by
  obtain ⟨ha, hb, _, slope, _, gapNeg⟩ := ok
  let K := (k:Int)
  change (c.a.num*K*c.b.den - c.b.num*(c.a.den*1))*1 -
    K*(K+1)*(c.a.den*1*c.b.den) < 0 at gapNeg
  simp only [Int.mul_one] at gapNeg
  have hpos : 0 < Slope (clearLine c) K := by
    change 0 < c.a.num*c.b.den - c.a.den*c.b.den*(K+1)
    apply Int.sub_pos_of_lt
    rw [show c.a.den*c.b.den*(K+1)=(K+1)*c.a.den*c.b.den from by ac_rfl]
    exact Int.mul_lt_mul_of_pos_right slope hb
  have atK : Endpoint (clearLine c) K K ≤ 0 := by
    change (c.a.num*c.b.den - c.a.den*c.b.den*(K+1))*K -
      c.b.num*c.a.den ≤ 0
    rw [Int.sub_mul,
        show c.a.num*c.b.den*K = c.a.num*K*c.b.den from by ac_rfl,
        show c.a.den*c.b.den*(K+1)*K = K*(K+1)*(c.a.den*c.b.den) from by ac_rfl]
    omega
  have atQ : Endpoint (clearLine c) K Q ≤ 0 := by
    have le := Int.mul_le_mul_of_nonneg_left hq (Int.le_of_lt hpos)
    change Slope (clearLine c) K * Q ≤ Slope (clearLine c) K * K at le
    unfold Endpoint at *
    omega
  exact ⟨Int.mul_pos ha hb, atQ, atK⟩

/-- Only the three exceptional ranks need the branch-specific graph input.
Which line applies is not presumed by this numerical layer. -/
def EitherLine (m k : Nat) (n D C : Int) : Prop :=
  Applies (clearLine (caseA m k)) n D C ∨ Applies (clearLine (caseB m k)) n D C

/-- Local strict LC for every interior rank in the claimed range. -/
theorem strict_rank (m k : Nat) (n y z D C : Int)
    (hm : 2 ≤ m) (ht : m ≤ 35) (hk : 1 ≤ k) (hi : k < m)
    (hn : 0 < n) (hy : 0 < y)
    (one : D = (k:Int)*y) (two : C = (k:Int)*((k:Int)+1)*z)
    (ordinary : Applies (base (q m k) (M m k)) n D C)
    (extra : m = 35 → (k = 17 ∨ k = 18) → EitherLine m k n D C) :
    n*z < y*y := by
  have hK : 0 < (k:Int) := Int.ofNat_pos.mpr hk
  have row := lc_row m k hm ht hk hi
  by_cases h : lcSlack m k ≤ 0
  · obtain ⟨em,ek⟩ := row.2.2.2.2.mp h
    have ok : LCExtra m k :=
      (lc_arithmetic_through_35 m k hm ht hk hi).resolve_left (by omega)
    rcases extra em ek with a | b
    · exact strict_of_line _ _ n y z D C hK hn hy one two a
        (clear_strict k _ ok.2.1)
    · exact strict_of_line _ _ n y z D C hK hn hy one two b
        (clear_strict k _ ok.2.2)
  · exact strict_of_line _ _ n y z D C hK hn hy one two ordinary
      (base_strict m k row.2.1 row.1 (Int.lt_of_not_ge h))

/-- Local no-rebound conclusion. A decline forces q≤k automatically;
there is no need to impose that restriction on the rank in advance. -/
theorem no_rebound_rank (m k : Nat) (n y z D C : Int)
    (hm : 2 ≤ m) (ht : m ≤ 37) (hk : 1 ≤ k) (hi : k < m)
    (hn : 0 < n)
    (one : D = (k:Int)*y) (two : C = (k:Int)*((k:Int)+1)*z)
    (low : q m k * n ≤ D)
    (ordinary : Applies (base (q m k) (M m k)) n D C)
    (extra : m = 37 → k = 22 → EitherLine m k n D C)
    (fall : y ≤ n) : z ≤ y := by
  have hK : 0 < (k:Int) := Int.ofNat_pos.mpr hk
  have high : D ≤ (k:Int)*n := one.symm ▸
    Int.mul_le_mul_of_nonneg_left fall (Int.le_of_lt hK)
  have hq : q m k ≤ (k:Int) :=
    Int.le_of_mul_le_mul_right (Int.le_trans low high) hn
  obtain ⟨hM,_,neg,atK,_,exc⟩ := u_row m k hm ht hk hi hq
  by_cases h : uSlack m k < 0
  · obtain ⟨em,ek⟩ := exc.mp h
    have ok : UExtra m k := by rw [em,ek]; exact u_37_22.2.1
    rcases extra em ek with a | b
    · obtain ⟨hT,l,r'⟩ := clear_endpoints k _ _ hq ok.2.1
      exact no_rebound_of_line _ _ _ n y z D C hK hn hT one two low fall a l r'
    · obtain ⟨hT,l,r'⟩ := clear_endpoints k _ _ hq ok.2.2
      exact no_rebound_of_line _ _ _ n y z D C hK hn hT one two low fall b l r'
  · apply no_rebound_of_line _ _ _ n y z D C hK hn hM one two low fall ordinary
    · rw [base_endpoint]
      exact Int.le_of_lt neg
    · rw [base_endpoint, atK]
      exact Int.neg_nonpos_of_nonneg (Int.le_of_not_gt h)

/-- Ordinary non-strict unimodality, with a peak in [0,m]. -/
def HasPeak (s : Nat → Int) (m : Nat) : Prop :=
  ∃ t, t ≤ m ∧ (∀ i, i < t → s i ≤ s (i+1)) ∧
    (∀ i, t ≤ i → i < m → s (i+1) ≤ s i)

theorem peak_of_no_rebound (s : Nat → Int) (m : Nat)
    (localStep : ∀ k, 1 ≤ k → k < m → s k ≤ s (k-1) → s (k+1) ≤ s k) :
    HasPeak s m := by
  induction m with
  | zero =>
    exact ⟨0, Nat.le_refl _, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    obtain ⟨t,ht,left,right⟩ := ih (fun k hk hi => localStep k hk (by omega))
    by_cases last : s (m+1) ≤ s m
    · refine ⟨t, by omega, left, ?_⟩
      intro i hti hi
      by_cases e : i = m
      · subst i; exact last
      · exact right i hti (by omega)
    · have et : t = m := by
        by_cases e : t < m
        · have fall := right (m-1) (by omega) (by omega)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at fall
          exact False.elim (last (localStep m (by omega) (by omega) fall))
        · omega
      subst t
      refine ⟨m+1, Nat.le_refl _, ?_, fun _ h₁ h₂ => False.elim (by omega)⟩
      intro i hi
      by_cases e : i = m
      · subst i; exact Int.le_of_lt (Int.lt_of_not_ge last)
      · exact left i (by omega)

/-! Extraction from the natural-number sums used by VWCIntegrated.
The functions u and C need not be injective statistics on the source rows. -/
open VWCCharge

private theorem sum_const {α : Type} (ss : List α) (a : Nat) :
    total ss (fun _ => a) = a*ss.length := by
  induction ss with
  | nil => simp [total]
  | cons x xs ih =>
    change a + total xs (fun _ => a) = a*(xs.length+1)
    rw [ih, Nat.mul_succ, Nat.add_comm]

theorem sum_available {α : Type} (ss : List α) (Q : Nat) (u : α → Nat) :
    total ss (fun s => Q+u s) = Q*ss.length + total ss u := by
  rw [total_add, sum_const]

theorem sum_potential {α : Type} (ss : List α) (Q : Nat) (u : α → Nat) :
    total ss (fun s => (Q-1)*(Q+3*u s)) =
      (Q-1)*(Q*ss.length + 3*total ss u) := by
  rw [total_mul, total_add, sum_const, total_mul]

/-- The exact right and left sums of the corrected inequality, with
all Nat subtractions transferred to signed Int only after their guards. -/
theorem base_of_charge {α : Type} (ss : List α) (Q R : Nat) (u C : α → Nat)
    (hQ : 2 ≤ Q)
    (bound : (R+(2*Q-2))*total ss C + (2*Q-2)*total ss u ≤
      (R+(2*Q-2))*total ss (fun s => (Q-1)*(Q+3*u s))) :
    (Q:Int)*ss.length ≤ (total ss (fun s => Q+u s) : Int) ∧
    Applies (base Q ((R:Int)+(2*(Q:Int)-2))) ss.length
      (total ss (fun s => Q+u s)) (total ss C) := by
  rw [sum_potential] at bound
  rw [sum_available]
  have h := Int.ofNat_le.mpr bound
  simp only [Int.natCast_add, Int.natCast_mul,
    Int.ofNat_sub (by omega : 2 ≤ 2*Q), Int.ofNat_sub (by omega : 1 ≤ Q),
    Int.cast_ofNat_Int] at h
  constructor
  · simp only [Int.natCast_add, Int.natCast_mul]
    exact Int.le_add_of_nonneg_right (Int.ofNat_nonneg _)
  · apply base_of_totals _ _ _ _ _ (total ss u)
    · simp only [Int.natCast_add, Int.natCast_mul]
    · exact h

/-- The same interface rewritten in rank notation, with all algebra of
Q=m-k+1 and R=k-1 isolated from the natural-number row statistics. -/
theorem rank_of_charge {α : Type} (ss : List α) (m k Q R : Nat) (u C : α → Nat)
    (hQ : 2 ≤ Q) (hm : m = R+Q) (hk : k = R+1)
    (bound : (R+(2*Q-2))*total ss C + (2*Q-2)*total ss u ≤
      (R+(2*Q-2))*total ss (fun s => (Q-1)*(Q+3*u s))) :
    q m k * ss.length ≤ (total ss (fun s => Q+u s) : Int) ∧
    Applies (base (q m k) (M m k)) ss.length
      (total ss (fun s => Q+u s)) (total ss C) := by
  have eQ : q m k = (Q:Int) := by unfold q; omega
  have eM : M m k = (R:Int)+(2*(Q:Int)-2) := by unfold M r; omega
  rw [eQ,eM]
  exact base_of_charge ss Q R u C hQ bound

/-! Algebraic link from a lower bound on the total loss L to the two
exceptional graph lines. The uncorrected extension identity reads
C + L = 3*(Q-1)*D - 2*Q*(Q-1)*n. -/

def Exceptional (m k : Nat) : Prop :=
  (m = 35 ∧ (k = 17 ∨ k = 18)) ∨ (m = 37 ∧ k = 22)

def hNum (m k : Nat) : Int := 2*(q m k-1)*(q m k-2)

theorem exceptional_scales (m k : Nat) (ex : Exceptional m k) :
    (pA m k).num = 4*(2*q m k-2) ∧
    (pA m k).den = 3*M m k+4 ∧ 0 < (pA m k).den ∧
    (dB m k).num = r k * hNum m k ∧
    (dB m k).den = r k * (hNum m k + q m k * r k) ∧
    0 < (dB m k).den ∧ 0 < r k := by
  rcases ex with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

theorem loss_identity (Q n U D C L : Int)
    (one : D = Q*n+U)
    (count : C+L = (Q-1)*(Q*n+3*U)) :
    C+L = 3*(Q-1)*D - 2*Q*(Q-1)*n := by
  rw [one, count]
  simp only [twice, thrice]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
    Int.one_mul, Int.mul_one, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

/-- If p=P/T is the first loss correction, both line coefficients
have denominator T. Clearing their product leaves one extra factor T. -/
private theorem transfer_A (a b P T Q n D C L : Int)
    (ht : 0 < T) (ident : C+L = a*D-b*n)
    (loss : P*(D-Q*n) ≤ T*L) :
    T*T*C ≤ (a*T-P)*T*D - (b*T-Q*P)*T*n := by
  have raw : T*C ≤ (a*T-P)*D - (b*T-Q*P)*n := by
    have x := congrArg (fun v => T*v) ident
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_comm, Int.mul_left_comm] at x loss ⊢
    omega
  calc
    _ = T*(T*C) := Int.mul_assoc _ _ _
    _ ≤ T*((a*T-P)*D - (b*T-Q*P)*n) :=
      Int.mul_le_mul_of_nonneg_left raw (Int.le_of_lt ht)
    _ = _ := by
      rw [Int.mul_sub]
      congr 1 <;> ac_rfl

/-- If d=P/T is the second correction, the two original denominators
are T and 9T; the loss comparison has already cleared the factor 9. -/
private theorem transfer_B (a b P T Q n D C L : Int)
    (ht : 0 < T) (ident : C+L = a*D-b*n)
    (loss : P*(17*Q*n-9*D) ≤ 9*T*L) :
    T*(9*T)*C ≤ (a*T+P)*(9*T)*D - (b*(9*T)+17*Q*P)*T*n := by
  have raw : 9*T*C ≤ (a*T+P)*9*D - (b*(9*T)+17*Q*P)*n := by
    have x := congrArg (fun v => 9*T*v) ident
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at x loss ⊢
    omega
  calc
    _ = T*(9*T*C) := Int.mul_assoc _ _ _
    _ ≤ T*((a*T+P)*9*D - (b*(9*T)+17*Q*P)*n) :=
      Int.mul_le_mul_of_nonneg_left raw (Int.le_of_lt ht)
    _ = _ := by
      rw [Int.mul_sub]
      congr 1 <;> ac_rfl

theorem line_A_of_loss (m k : Nat) (n D C U L : Int)
    (ex : Exceptional m k) (one : D = q m k*n+U)
    (count : C+L = (q m k-1)*(q m k*n+3*U))
    (loss : 4*((2*q m k-2)*U) ≤ (3*M m k+4)*L) :
    Applies (clearLine (caseA m k)) n D C := by
  obtain ⟨hn,hd,ht,_⟩ := exceptional_scales m k ex
  have h : (pA m k).num*(D-q m k*n) ≤ (pA m k).den*L := by
    rw [hn,hd,show D-q m k*n=U from by omega, Int.mul_assoc]
    exact loss
  let Q := q m k
  let p := pA m k
  let a := 3*(Q-1)
  let b := 2*Q*(Q-1)
  change (1*p.den)*(1*(1*p.den))*C ≤
    (a*p.den-p.num*1)*(1*(1*p.den))*D -
    (b*(1*p.den)-Q*p.num*1)*(1*p.den)*n
  simp only [Int.one_mul, Int.mul_one]
  exact transfer_A a b p.num p.den Q n D C L ht (loss_identity Q n U D C L one count) h

theorem line_B_of_loss (m k : Nat) (n D C U L : Int)
    (ex : Exceptional m k) (one : D = q m k*n+U)
    (count : C+L = (q m k-1)*(q m k*n+3*U))
    (loss : hNum m k * (17*q m k*n-9*D) ≤
      9*(hNum m k + q m k*r k)*L) :
    Applies (clearLine (caseB m k)) n D C := by
  obtain ⟨_,_,_,hn,hd,ht,hr⟩ := exceptional_scales m k ex
  have h : (dB m k).num*(17*q m k*n-9*D) ≤ 9*(dB m k).den*L := by
    rw [hn,hd, Int.mul_assoc (r k), Int.mul_left_comm 9 (r k),
      Int.mul_assoc (r k)]
    exact Int.mul_le_mul_of_nonneg_left loss (Int.le_of_lt hr)
  let Q := q m k
  let d := dB m k
  let a := 3*(Q-1)
  let b := 2*Q*(Q-1)
  change (1*d.den)*(1*(9*d.den))*C ≤
    (a*d.den+d.num*1)*(1*(9*d.den))*D -
    (b*(9*d.den)+17*Q*d.num*1)*(1*d.den)*n
  simp only [Int.one_mul, Int.mul_one]
  exact transfer_B a b d.num d.den Q n D C L ht (loss_identity Q n U D C L one count) h

/-- Exactly the natural-number alternatives from the Case A selector
bound and Case B leaf-center bound, without a signed subtraction. -/
def ExtraLoss (Q R n U L : Nat) : Prop :=
  let p := 2*((Q-1)*(Q-2))
  4*((2*Q-2)*U) ≤ (3*(R+(2*Q-2))+4)*L ∨
  8*(p*(Q*n)) ≤ 9*(p*U) + 9*((p+Q*R)*L)

private theorem b_signed (P Q R n D U L : Int)
    (one : D = Q*n+U)
    (bound : 8*(P*(Q*n)) ≤ 9*(P*U) + 9*((P+Q*R)*L)) :
    P*(17*Q*n-9*D) ≤ 9*(P+Q*R)*L := by
  have e : 17*Q*n-9*D = 8*(Q*n)-9*U := by
    rw [one, Int.mul_assoc, Int.mul_add]
    omega
  rw [e, Int.mul_sub, Int.mul_left_comm P 8, Int.mul_left_comm P 9, Int.mul_assoc 9]
  omega

/-- Lift the natural loss estimates and pointwise ordered-pair identities
to the two integer extension lines. -/
theorem extra_of_charge {α : Type} (ss : List α) (m k Q R : Nat) (u C ℓ : α → Nat)
    (hQ : 2 ≤ Q) (hm : m = R+Q) (hk : k = R+1)
    (ex : Exceptional m k)
    (pointwise : ∀ s ∈ ss, C s+ℓ s = (Q-1)*(Q+3*u s))
    (extra : ExtraLoss Q R ss.length (total ss u) (total ss ℓ)) :
    EitherLine m k ss.length (total ss (fun s => Q+u s)) (total ss C) := by
  have eQ : q m k = (Q:Int) := by unfold q; omega
  have eR : r k = (R:Int) := by unfold r; omega
  have eM : M m k = (R:Int)+(2*(Q:Int)-2) := by unfold M r; omega
  have one : (total ss (fun s => Q+u s):Int) = q m k*ss.length + total ss u := by
    rw [sum_available,eQ, Int.natCast_add, Int.natCast_mul]
  have sum : total ss C + total ss ℓ = (Q-1)*(Q*ss.length + 3*total ss u) := by
    rw [← total_add, ← sum_potential]
    exact congrArg List.sum (List.map_congr_left pointwise)
  have count : (total ss C:Int) + total ss ℓ =
      (q m k-1)*(q m k*ss.length+3*total ss u) := by
    rw [eQ]
    have h := congrArg Int.ofNat sum
    simpa only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul,
      Int.ofNat_sub (by omega : 1 ≤ Q), Int.cast_ofNat_Int] using h
  rcases extra with a | b
  · left
    apply line_A_of_loss m k _ _ _ _ _ ex one count
    rw [eQ,eM]
    have ha := Int.ofNat_le.mpr a
    simpa only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub (by omega : 2 ≤ 2*Q),
      Int.cast_ofNat_Int] using ha
  · right
    apply line_B_of_loss m k _ _ _ _ _ ex one count
    apply b_signed _ _ _ _ _ _ _ one
    unfold hNum
    rw [eQ,eR, Int.mul_assoc 2]
    have hb := Int.ofNat_le.mpr b
    simpa only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub (by omega : 1 ≤ Q),
      Int.ofNat_sub hQ, Int.cast_ofNat_Int] using hb

/-- Natural-number strict LC directly from the corrected sum, rank
identities, and (at the two exceptional ranks only) the improved sums. -/
theorem strict_of_charge {α : Type} (ss : List α) (m k Q R : Nat)
    (u C ℓ : α → Nat) (y z : Nat)
    (hQ : 2 ≤ Q) (hm : m = R+Q) (hk : k = R+1) (ht : m ≤ 35)
    (hn : 0 < ss.length) (hy : 0 < y)
    (one : total ss (fun s => Q+u s) = k*y)
    (two : total ss C = k*(k+1)*z)
    (ordinary : (R+(2*Q-2))*total ss C + (2*Q-2)*total ss u ≤
      (R+(2*Q-2))*total ss (fun s => (Q-1)*(Q+3*u s)))
    (pointwise : ∀ s ∈ ss, C s+ℓ s = (Q-1)*(Q+3*u s))
    (extra : m = 35 → (k = 17 ∨ k = 18) →
        ExtraLoss Q R ss.length (total ss u) (total ss ℓ)) :
    ss.length*z < y*y := by
  have rows := rank_of_charge ss m k Q R u C hQ hm hk ordinary
  apply Int.ofNat_lt.mp
  rw [Int.natCast_mul,Int.natCast_mul]
  apply strict_rank m k ss.length y z (total ss (fun s => Q+u s)) (total ss C)
    (by omega) ht (by omega) (by omega) (Int.ofNat_pos.mpr hn) (Int.ofNat_pos.mpr hy)
    _ _ rows.2
  · intro em ek
    exact extra_of_charge ss m k Q R u C ℓ hQ hm hk (Or.inl ⟨em,ek⟩)
      pointwise (extra em ek)
  · rw [one, Int.natCast_mul]
  · rw [two, Int.natCast_mul, Int.natCast_mul, Int.natCast_add]
    rfl

/-- Natural-number no-rebound conclusion, with no q≤k assumption. -/
theorem no_rebound_of_charge {α : Type} (ss : List α) (m k Q R : Nat)
    (u C ℓ : α → Nat) (y z : Nat)
    (hQ : 2 ≤ Q) (hm : m = R+Q) (hk : k = R+1) (ht : m ≤ 37)
    (hn : 0 < ss.length)
    (one : total ss (fun s => Q+u s) = k*y)
    (two : total ss C = k*(k+1)*z)
    (ordinary : (R+(2*Q-2))*total ss C + (2*Q-2)*total ss u ≤
      (R+(2*Q-2))*total ss (fun s => (Q-1)*(Q+3*u s)))
    (pointwise : ∀ s ∈ ss, C s+ℓ s = (Q-1)*(Q+3*u s))
    (extra : m = 37 → k = 22 →
        ExtraLoss Q R ss.length (total ss u) (total ss ℓ))
    (fall : y ≤ ss.length) : z ≤ y := by
  have rows := rank_of_charge ss m k Q R u C hQ hm hk ordinary
  apply Int.ofNat_le.mp
  apply no_rebound_rank m k ss.length y z (total ss (fun s => Q+u s)) (total ss C)
    (by omega) ht (by omega) (by omega) (Int.ofNat_pos.mpr hn)
    _ _ rows.1 rows.2 _ (Int.ofNat_le.mpr fall)
  · rw [one, Int.natCast_mul]
  · rw [two, Int.natCast_mul, Int.natCast_mul, Int.natCast_add]
    rfl
  · intro em ek
    exact extra_of_charge ss m k Q R u C ℓ hQ hm hk (Or.inr ⟨em,ek⟩)
      pointwise (extra em ek)

/-- Natural-number peak formulation for a coefficient sequence. -/
theorem nat_peak_of_no_rebound (s : Nat → Nat) (m : Nat)
    (localStep : ∀ k, 1 ≤ k → k < m → s k ≤ s (k-1) → s (k+1) ≤ s k) :
    ∃ t, t ≤ m ∧ (∀ i, i < t → s i ≤ s (i+1)) ∧
      (∀ i, t ≤ i → i < m → s (i+1) ≤ s i) := by
  obtain ⟨t,ht,left,right⟩ := peak_of_no_rebound (fun i => (s i:Int)) m
    (fun k hk hi fall => Int.ofNat_le.mpr (localStep k hk hi (Int.ofNat_le.mp fall)))
  exact ⟨t,ht,fun i h => Int.ofNat_le.mp (left i h),
    fun i h h' => Int.ofNat_le.mp (right i h h')⟩

#print axioms square_bound
#print axioms strict_of_line
#print axioms no_rebound_of_line
#print axioms base_of_totals
#print axioms base_strict
#print axioms clear_strict
#print axioms clear_endpoints
#print axioms strict_rank
#print axioms no_rebound_rank
#print axioms peak_of_no_rebound
#print axioms rank_of_charge

#print axioms exceptional_scales
#print axioms line_A_of_loss
#print axioms line_B_of_loss
#print axioms extra_of_charge
#print axioms strict_of_charge
#print axioms no_rebound_of_charge
#print axioms nat_peak_of_no_rebound

end VWCCoefficients
