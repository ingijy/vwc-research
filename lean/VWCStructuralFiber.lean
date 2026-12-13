import VWCGraphFiberData
set_option warningAsError true
set_option maxHeartbeats 1800000

/-!
A five-pair local codec. Index 0 is the hub, with true = c. At each
remaining slot true is the endpoint blocked by c. The outside vertices
retain canonical order. Every absent pattern of the same weight gives a
member of the original rank and is recovered exactly by re-encoding.
-/
namespace VWCStructuralFiber
open VWCGraph VWCForward VWCStructuralB

abbrev Slot := Fin 5
def slots : List Slot := [0,1,2,3,4]
theorem in_slots (i : Slot) : i ∈ slots := by
  have all : ∀ x : Fin 5, x ∈ slots := by decide
  exact all i

def coord (p : Pattern) (i : Slot) : Side :=
  match i.val with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2.1
  | _ => p.2.2.2.2

theorem coords_ext {p t : Pattern} (h : ∀ i, coord p i = coord t i) : p = t :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (Prod.ext (h 3) (h 4))))

variable {V : Type} {adj : V → V → Prop} {c : V} {verts S : List V}

structure Frame (adj : V → V → Prop) (c : V) where
  point : Slot → Bool → V
  apart : ∀ i b k d, point i b = point k d → i = k ∧ b = d
  hub : point 0 true = c
  edge : ∀ i, adj (point i false) (point i true)
  block : ∀ i, i ≠ 0 → adj (point i true) c
  closed : ∀ i b y, point i b ≠ c → adj (point i b) y →
    y = c ∨ ∃ d, y = point i d

namespace Frame
variable (F : Frame adj c)

def localPt (F : Frame adj c) (x : V) : Prop := ∃ i b, x = F.point i b

def piece (F : Frame adj c) (i : Slot) (s : Side) : List V :=
  match s with
  | none => []
  | some b => [F.point i b]

def blockList (F : Frame adj c) (p : Pattern) :=
  slots.flatMap (fun i => F.piece i (coord p i))

theorem piece_size (i : Slot) (s : Side) : (F.piece i s).length = VWCStructuralB.occupied s := by
  cases s <;> rfl

theorem block_size (p : Pattern) : (F.blockList p).length = weight p := by
  simp only [blockList, slots, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_nil, piece_size, Nat.add_zero]
  change VWCStructuralB.occupied p.1 + (VWCStructuralB.occupied p.2.1 +
    (VWCStructuralB.occupied p.2.2.1 + (VWCStructuralB.occupied p.2.2.2.1 +
      VWCStructuralB.occupied p.2.2.2.2))) = _
  simp only [weight, Nat.add_assoc]

theorem piece_mem {x : V} {i : Slot} {s : Side} :
    x ∈ F.piece i s ↔ ∃ b, s = some b ∧ x = F.point i b := by
  cases s <;> simp [piece]

theorem block_mem {x : V} {p : Pattern} :
    x ∈ F.blockList p ↔ ∃ i b, coord p i = some b ∧ x = F.point i b := by
  simp only [blockList, List.mem_flatMap, in_slots, true_and, F.piece_mem]

theorem block_lookup (p : Pattern) (i : Slot) (b : Bool) :
    F.point i b ∈ F.blockList p ↔ coord p i = some b := by
  constructor
  · intro h
    obtain ⟨k,d,hp,e⟩ := F.block_mem.mp h
    obtain ⟨rfl,rfl⟩ := F.apart i b k d e
    exact hp
  · exact fun h => F.block_mem.mpr ⟨i,b,h,rfl⟩

theorem block_local {p : Pattern} {x : V} (h : x ∈ F.blockList p) : F.localPt x := by
  obtain ⟨i,b,_,e⟩ := F.block_mem.mp h
  exact ⟨i,b,e⟩

theorem block_nodup (p : Pattern) : (F.blockList p).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    cases e : coord p i <;> simp [piece]
  · apply List.Pairwise.imp _ (show slots.Nodup by decide)
    intro i k ne x hx y hy eq
    obtain ⟨b,_,ex⟩ := F.piece_mem.mp hx
    obtain ⟨d,_,ey⟩ := F.piece_mem.mp hy
    exact ne (F.apart _ _ _ _ (ex.symm.trans (eq.trans ey))).1

variable [DecidableEq V]

def readSide (F : Frame adj c) (S : List V) (i : Slot) : Side :=
  if F.point i true ∈ S then some true
  else if F.point i false ∈ S then some false else none

def encode (F : Frame adj c) (S : List V) : Pattern :=
  (F.readSide S 0, F.readSide S 1, F.readSide S 2, F.readSide S 3, F.readSide S 4)

theorem coord_encode (S : List V) (i : Slot) :
    coord (F.encode S) i = F.readSide S i := by
  have all : ∀ t : Fin 5, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by decide
  have e := all i
  rcases e with e | e | e | e | e <;> subst i <;> rfl

theorem read_iff (ind : Independent adj S) (i : Slot) (b : Bool) :
    coord (F.encode S) i = some b ↔ F.point i b ∈ S := by
  rw [F.coord_encode]
  have sep : F.point i true ∈ S → F.point i false ∉ S :=
    fun h k => ind _ k _ h (F.edge i)
  by_cases t : F.point i true ∈ S
  · cases b <;> simp [readSide,t,sep t]
  · by_cases f : F.point i false ∈ S <;> cases b <;> simp [readSide,t,f]

theorem encode_chosen (ind : Independent adj S) (hc : c ∈ S) :
    F.encode S ∈ chosen := by
  have yes : coord (F.encode S) 0 = some true := (F.read_iff ind 0 true).mpr (F.hub.symm ▸ hc)
  have no : ∀ i : Slot, i ≠ 0 → coord (F.encode S) i ≠ some true :=
    fun i ne eq => ind _ ((F.read_iff ind i true).mp eq) _ hc (F.block i ne)
  exact (chosen_iff _ _ _ _ _).mpr ⟨yes,no 1 (by decide),no 2 (by decide),
    no 3 (by decide),no 4 (by decide)⟩

noncomputable def outside (F : Frame adj c) (verts S : List V) : List V := by
  classical
  exact verts.filter (fun x => decide (x ∈ S ∧ ¬ F.localPt x))

def decode (F : Frame adj c) (verts W : List V) (p : Pattern) :=
  canon verts (W ++ F.blockList p)

theorem outside_mem (univ : Universe verts) (x : V) :
    x ∈ F.outside verts S ↔ x ∈ S ∧ ¬ F.localPt x := by
  simp [outside,univ.full x]

theorem parts_nodup (univ : Universe verts) (S : List V) (p : Pattern) :
    (F.outside verts S ++ F.blockList p).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨List.filter_sublist.nodup univ.nodup, F.block_nodup p, ?_⟩
  intro x hx y hy eq
  subst y
  exact ((F.outside_mem univ x).mp hx).2 (F.block_local hy)

theorem parts_same (univ : Universe verts) (ind : Independent adj S) :
    SameMembers (F.outside verts S ++ F.blockList (F.encode S)) S := by
  intro x
  rw [List.mem_append, F.outside_mem univ]
  constructor
  · rintro (a | b)
    · exact a.1
    · obtain ⟨i,d,be,rfl⟩ := F.block_mem.mp b
      exact (F.read_iff ind i d).mp be
  · intro h
    by_cases loc : F.localPt x
    · obtain ⟨i,d,rfl⟩ := loc
      exact .inr ((F.block_lookup _ i d).mpr ((F.read_iff ind i d).mpr h))
    exact .inl ⟨h,loc⟩

theorem decoded_mem (univ : Universe verts) (p : Pattern) (x : V) :
    x ∈ F.decode verts (F.outside verts S) p ↔
      (x ∈ S ∧ ¬ F.localPt x) ∨ x ∈ F.blockList p := by
  rw [decode, canon_mem univ x, List.mem_append, F.outside_mem univ]

theorem decoded_lookup (univ : Universe verts) (p : Pattern) (i : Slot) (b : Bool) :
    F.point i b ∈ F.decode verts (F.outside verts S) p ↔ coord p i = some b := by
  rw [F.decoded_mem univ, F.block_lookup]
  have loc : F.localPt (F.point i b) := ⟨i,b,rfl⟩
  simp only [loc,not_true_eq_false,and_false,false_or]

theorem outside_decode (univ : Universe verts) (p : Pattern) :
    F.outside verts (F.decode verts (F.outside verts S) p) = F.outside verts S := by
  unfold outside
  apply List.filter_congr
  intro x _
  rw [decide_eq_decide]
  change (x ∈ F.decode verts (F.outside verts S) p ∧ ¬ F.localPt x) ↔ _
  rw [F.decoded_mem univ]
  constructor
  · rintro ⟨hx,no⟩
    exact hx.resolve_right (fun hb => no (F.block_local hb))
  · exact fun h => ⟨.inl h,h.2⟩

theorem encode_decode (univ : Universe verts) {p : Pattern}
    (ind : Independent adj (F.decode verts (F.outside verts S) p)) :
    F.encode (F.decode verts (F.outside verts S) p) = p := by
  apply coords_ext
  intro i
  apply Option.ext
  intro b
  rw [Option.mem_def,Option.mem_def,F.read_iff ind,F.decoded_lookup univ]

theorem no_center (univ : Universe verts) {p : Pattern} (hp : p ∈ absent) :
    c ∉ F.decode verts (F.outside verts S) p := by
  have no : coord p 0 ≠ some true := (absent_iff _ _ _ _ _).mp hp
  exact fun hc => no ((F.decoded_lookup (S:=S) univ p 0 true).mp (F.hub.symm ▸ hc))

omit [DecidableEq V] in
theorem compatible_block (graph : Simple adj) {p : Pattern} {x y : V}
    (hx : x ∈ F.blockList p) (hc : x ≠ c) (hy : y ≠ c)
    (member : ¬F.localPt y ∨ y ∈ F.blockList p) : ¬ adj x y := by
  intro edge
  obtain ⟨i,b,hb,rfl⟩ := F.block_mem.mp hx
  obtain ⟨d,rfl⟩ := (F.closed i b y hc edge).resolve_left hy
  have loc : F.localPt (F.point i d) := ⟨i,d,rfl⟩
  have hd := (F.block_lookup p i d).mp (member.resolve_left (fun h => h loc))
  have e := Option.some.inj (hb.symm.trans hd)
  subst d
  exact graph.loopless _ edge

theorem absent_independent (univ : Universe verts) (graph : Simple adj)
    (ind : Independent adj S) {p : Pattern} (hp : p ∈ absent) :
    Independent adj (F.decode verts (F.outside verts S) p) := by
  intro x hx y hy
  have no := F.no_center (S:=S) univ hp
  have nx : x ≠ c := fun e => no (e ▸ hx)
  have ny : y ≠ c := fun e => no (e ▸ hy)
  rcases (F.decoded_mem univ p x).mp hx with a | a <;>
    rcases (F.decoded_mem univ p y).mp hy with b | b
  · exact ind _ a.1 _ b.1
  · exact fun e => F.compatible_block graph b ny nx (.inl a.2) (graph.symm e)
  · exact F.compatible_block graph a nx ny (.inl b.2)
  · exact F.compatible_block graph a nx ny (.inr b)

variable [DecidableRel adj] {r : Nat}

theorem recover (univ : Universe verts) (hs : S ∈ rank adj verts r) :
    F.decode verts (F.outside verts S) (F.encode S) = S := by
  apply subsets_ext univ.nodup (canon_subset _ _) (mem_rank.mp hs).1
  intro x
  exact (canon_mem univ x).trans (F.parts_same univ (mem_rank.mp hs).2.2 x)

theorem valid (univ : Universe verts) (graph : Simple adj)
    (hs : S ∈ rank adj verts r) (p : Pattern) (hp : p ∈ absent)
    (same : weight p = weight (F.encode S)) :
    let T := F.decode verts (F.outside verts S) p
    T ∈ rank adj verts r ∧ c ∉ T ∧ F.outside verts T = F.outside verts S ∧ F.encode T = p := by
  have ind := F.absent_independent univ graph (mem_rank.mp hs).2.2 hp
  refine ⟨mem_rank.mpr ⟨canon_subset _ _,?_,ind⟩,F.no_center univ hp,
    F.outside_decode univ p,F.encode_decode univ ind⟩
  have original := congrArg List.length (F.recover univ hs)
  rw [decode, canon_length univ (F.parts_nodup univ S _), List.length_append,
    F.block_size, (mem_rank.mp hs).2.1] at original
  rw [decode, canon_length univ (F.parts_nodup univ S _), List.length_append,
    F.block_size, same]
  exact original

noncomputable def model (univ : Universe verts) (graph : Simple adj) (r : Nat) :
    VWCGraphFiberData.Model adj verts c r where
  encode := F.encode
  outside := F.outside verts
  decode := F.decode verts
  chosen := fun _ hs hc => F.encode_chosen (mem_rank.mp hs).2.2 hc
  recover := fun _ hs _ => F.recover univ hs
  valid := fun _ hs _ => F.valid univ graph hs

#print axioms model
#print axioms recover
#print axioms valid
end Frame
end VWCStructuralFiber
