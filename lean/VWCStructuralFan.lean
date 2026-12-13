import VWCStructuralFiber
import VWCQuotientFan
set_option warningAsError true
set_option maxHeartbeats 1500000

/-!
Turn a real matching pair with at least four degree-one neighbors into
the five-slot frame used by the fiber codec. Only the first four distinct
leaves are used. Additional leaves remain outside the local configuration.
-/
namespace VWCStructuralFan
open VWCForward VWCGraph VWCLeafShape VWCStructuralFiber

variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  {verts : List V} {pairs : List (V×V)} {j : V×V → V×V}

def atFive (xs : List (V×V)) (n : 5 ≤ xs.length) (i : Slot) : V×V :=
  xs[i.val]'(Nat.lt_of_lt_of_le i.isLt n)

omit [DecidableEq V] [DecidableRel adj] in
theorem five_inj (xs : List (V×V)) (nd : xs.Nodup) (n : 5 ≤ xs.length)
    (i k : Slot) (eq : atFive xs n i = atFive xs n k) : i = k := by
  have ord := List.pairwise_iff_getElem.mp nd
  have a := Nat.lt_of_lt_of_le i.isLt n
  have b := Nat.lt_of_lt_of_le k.isLt n
  rcases Nat.lt_trichotomy i.val k.val with h | h | h
  · exact False.elim (ord i.val k.val a b h eq)
  · exact Fin.ext h
  · exact False.elim (ord k.val i.val b a h eq.symm)

def getEnd (p : V × V) (b : Bool) : V := if b then p.2 else p.1

omit [DecidableEq V] [DecidableRel adj] in
theorem ends_iff {p t : V×V} (h : t = p ∨ t = p.swap) (x : V) :
    InPair p x ↔ ∃ b, x = getEnd t b := by
  rcases h with rfl | rfl
  · simp [InPair,getEnd]
  · simp [InPair,getEnd,or_comm]

omit [DecidableEq V] [DecidableRel adj] in
theorem different {p : V×V} (simpG : Simple adj) (edge : adj p.1 p.2)
    (a b : Bool) (eq : getEnd p a = getEnd p b) : a=b := by
  have ne : p.1 ≠ p.2 := fun e => simpG.loopless _ (e ▸ edge)
  cases a <;> cases b
  · rfl
  · exact False.elim (ne eq)
  · exact False.elim (ne eq.symm)
  · rfl

theorem model (g : VWCGraphFinal.Context adj verts pairs j)
    {H : V × V} {c d : V} (hH : H ∈ pairs)
    (large : 4 ≤ (VWCQuotientFan.leaves adj pairs H).length)
    (orient : (c=H.1 ∧ d=H.2) ∨ (c=H.2 ∧ d=H.1))
    (pendant : ∀ y, ¬InPair H y → ¬adj d y)
    (each : ∀ p ∈ VWCQuotientFan.leaves adj pairs H, Touch adj p c ∧ ¬Touch adj p d ∧
      ¬(adj p.1 c ∧ adj p.2 c) ∧ ∀ x y, InPair p x → ¬InPair p y → adj x y → y=c)
    (r : Nat) : Nonempty (VWCGraphFiberData.Model adj verts c r) := by
  let L := VWCQuotientFan.leaves adj pairs H
  let xs := H :: L
  have ndL : L.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup g.setup.distinct)
  have ext : ∀ p ∈ L, p ∈ pairs ∧ p ≠ H ∧ RawLeaf adj H p :=
    fun _ hp => VWCQuotientFan.raw g hH hp
  have nd : xs.Nodup :=
    List.nodup_cons.mpr ⟨fun hl => (ext H hl).2.1 rfl,ndL⟩
  have size : 5 ≤ xs.length := Nat.succ_le_succ large
  let raw := atFive xs size
  have root : raw 0 = H := rfl
  have rawmem : ∀ i : Slot, raw i ∈ xs := fun i =>
    List.getElem_mem (Nat.lt_of_lt_of_le i.isLt size)
  have leaf : ∀ i : Slot, i ≠ 0 → raw i ∈ L := by
    intro i hi
    exact (List.mem_cons.mp (rawmem i)).resolve_left
      (fun e => hi (five_inj xs nd size i 0 (e.trans root.symm)))
  have member : ∀ i, raw i ∈ pairs := by
    intro i
    rcases List.mem_cons.mp (rawmem i) with e | h
    · exact e.symm ▸ hH
    · exact (ext _ h).1
  let tags := fun i : Slot => if i = 0 then (d,c)
    else if adj (raw i).1 c then (raw i).swap else raw i
  have ordered : ∀ i, tags i = raw i ∨ tags i = (raw i).swap := by
    intro i
    by_cases hi : i=0
    · subst i
      have tc : tags 0 = (d,c) := by simp [tags]
      rw [tc,root]
      rcases orient with ⟨a,b⟩ | ⟨a,b⟩
      · exact .inr (Prod.ext b a)
      · exact .inl (Prod.ext b a)
    · dsimp only [tags]
      rw [if_neg hi]
      split
      · exact .inr rfl
      · exact .inl rfl
  have edge : ∀ i, adj (tags i).1 (tags i).2 := by
    intro i
    have e := (g.setup.tags _ (member i)).matched_i
    rcases ordered i with f | f
    · rw [f]; exact e
    · rw [f]; exact g.setup.graph.symm e
  let point := fun i b => getEnd (tags i) b
  have side : ∀ i b, InPair (raw i) (point i b) :=
    fun i b => (ends_iff (ordered i) _).mpr ⟨b,rfl⟩
  have inj : ∀ i b k a, point i b = point k a → i=k ∧ b=a := by
    intro i b k a eq
    have same := VWCGraphCounts.common_pair pairs g.once (point i b)
      (raw i) (raw k) (member i) (member k) (side i b)
      (show InPair (raw k) (point i b) from eq.symm ▸ side k a)
    have e := five_inj xs nd size i k same
    subst k
    exact ⟨rfl, different g.setup.graph (edge i) b a eq⟩
  have center : point 0 true = c := by simp [point,tags,getEnd]
  have block : ∀ i, i ≠ 0 → adj (point i true) c := by
    intro i hi
    have ht := (each _ (leaf i hi)).1
    dsimp only [point,tags,getEnd]
    rw [if_neg hi]
    by_cases a : adj (raw i).1 c
    · simp [a]
    · obtain ⟨x,hx,e⟩ := ht
      have b : adj (raw i).2 c := by
        rcases hx with k | k
        · exact False.elim (a (k ▸ e))
        · exact k ▸ e
      simp [a,b]
  have closed : ∀ i b y, point i b ≠ c → adj (point i b) y →
      y=c ∨ ∃ z, y = point i z := by
    intro i b y nc e
    by_cases h : InPair (raw i) y
    · exact .inr ((ends_iff (ordered i) y).mp h)
    by_cases hi : i=0
    · subst i
      rw [root] at h
      have d0 : point 0 b = d := by
        cases b
        · simp [point,tags,getEnd]
        · exact False.elim (nc center)
      exact False.elim (pendant y h (d0 ▸ e))
    · exact .inl ((each _ (leaf i hi)).2.2.2 _ y (side i b) h e)
  let F : Frame adj c := ⟨point,inj,center,fun i => edge i,block,closed⟩
  exact ⟨F.model g.setup.allVerts g.setup.graph r⟩

#print axioms model
end VWCStructuralFan
