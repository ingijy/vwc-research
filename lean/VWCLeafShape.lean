import VWCGraphFinal
set_option warningAsError true

namespace VWCLeafShape
open VWCForward VWCGraph
variable {V : Type} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
variable {verts : List V} {pairs : List (V×V)} {j : V×V → V×V}

theorem extension (g : VWCGraphFinal.Context adj verts pairs j)
    (p : V×V) (hp : p ∈ pairs) :
    VWCMatchingBasics.PairExtension adj p.1 p.2 := by
  intro s si
  classical
  let l := verts.filter (fun v => decide (s v))
  have eq : ∀ v, v ∈ l ↔ s v := by
    intro v
    simp [l,g.setup.allVerts.full v]
  have nd : l.Nodup := List.filter_sublist.nodup g.setup.allVerts.nodup
  have ind : Independent adj l := by
    intro a ha b hb e
    by_cases ee : a=b
    · subst b; exact g.setup.graph.loopless a e
    · exact si a b ((eq a).mp ha) ((eq b).mp hb) ee e
  obtain ⟨t,_,ti,_,sub,meet⟩ := VWCMaximal.maximal_to_pair_extension adj verts pairs
    g.setup.graph (fun v _ => g.once v) (fun q hq => (g.setup.tags q hq).matched_i)
    g.well nd ind (fun v _ => g.setup.allVerts.full v)
  exact ⟨fun v => v∈t,fun a b ha hb _ => ti a ha b hb,
    fun x hx => sub x ((eq x).mpr hx),meet p hp⟩

def InPair (p : V×V) (x : V) : Prop := x=p.1 ∨ x=p.2

def Touch (adj : V → V → Prop) (p : V×V) (c : V) : Prop :=
  ∃ x, InPair p x ∧ adj x c

/-- Membership and degree-one information for one vertex in the quotient of
the matching pairs. It may have two contacts until the lemma rules that out. -/
structure RawLeaf (adj : V → V → Prop) (H p : V×V) : Prop where
  touch : Touch adj p H.1 ∨ Touch adj p H.2
  only : ∀ x y, InPair p x → ¬InPair p y → adj x y → InPair H y

omit [DecidableRel adj] in
theorem no_shared (once : ∀ x, pairs.countP (VWCMaximal.face x) = 1)
    {a b : V×V} (ha : a ∈ pairs) (hb : b ∈ pairs) (ne : a ≠ b)
    {v : V} (av : InPair a v) : ¬ InPair b v := by
  exact fun bv => ne (VWCGraphCounts.common_pair pairs once v a b ha hb av bv)

/-- Local orientation result for any ordered center and at least two
distinct quotient leaves. The four-leaf application uses it unchanged. -/
theorem oriented (g : VWCGraphFinal.Context adj verts pairs j)
    {H a b : V×V} {c d : V} {L : List (V×V)}
    (hH : H ∈ pairs) (haL : a ∈ L) (hbL : b ∈ L) (ab : a ≠ b)
    (each : ∀ p ∈ L, p ∈ pairs ∧ p ≠ H ∧ RawLeaf adj H p)
    (sides : ∀ v, InPair H v ↔ v=c ∨ v=d)
    (pairEx : VWCMatchingBasics.PairExtension adj c d)
    (at_a : Touch adj a c) :
    (∀ y, ¬InPair H y → ¬adj d y) ∧
    (∀ p ∈ L, Touch adj p c ∧ ¬Touch adj p d ∧
      ¬(adj p.1 c ∧ adj p.2 c) ∧
      ∀ x y, InPair p x → ¬InPair p y → adj x y → y=c) := by
  have cc : InPair H c := (sides c).mpr (Or.inl rfl)
  have dd : InPair H d := (sides d).mpr (Or.inr rfl)
  have only_other : ∀ p ∈ L, ∀ t ∈ L, p ≠ t → Touch adj p c → ¬Touch adj t d := by
    intro p hp t ht ne hpC htD
    obtain ⟨z,zp,zc⟩ := hpC
    obtain ⟨w,wt,wd⟩ := htD
    have npz : ¬InPair H z := no_shared g.once (each p hp).1 hH (each p hp).2.1 zp
    have ntw : ¬InPair H w := no_shared g.once (each t ht).1 hH (each t ht).2.1 wt
    have nwp : ¬InPair p w := no_shared g.once (each t ht).1 (each p hp).1 ne.symm wt
    have cross := VWCMatchingBasics.opposite_neighbors_adjacent
      (fun _ _ e => g.setup.graph.symm e) pairEx
      (fun e => npz ((congrArg (InPair H) e).mpr cc)) (fun e => ntw ((congrArg (InPair H) e).mpr dd)) zc wd
    exact ntw ((each p hp).2.2.only z w zp nwp cross)
  have touching : ∀ p ∈ L, Touch adj p c ∨ Touch adj p d := by
    intro p hp
    rcases (each p hp).2.2.touch with ⟨x,m,e⟩ | ⟨x,m,e⟩
    · rcases (sides H.1).mp (Or.inl rfl) with h | h
      · exact .inl ⟨x,m,h ▸ e⟩
      · exact .inr ⟨x,m,h ▸ e⟩
    · rcases (sides H.2).mp (Or.inr rfl) with h | h
      · exact .inl ⟨x,m,h ▸ e⟩
      · exact .inr ⟨x,m,h ▸ e⟩
  have no_b := only_other a haL b hbL ab at_a
  have at_b := (touching b hbL).resolve_right no_b
  have no_other : ∀ p ∈ L, ¬Touch adj p d := by
    intro p hp
    by_cases e : p = a
    · subst p; exact only_other b hbL a haL ab.symm at_b
    · exact only_other a haL p hp (fun eq => e eq.symm) at_a
  have ncd : ∀ y, ¬InPair H y → ¬adj d y := by
    intro y outside dy
    have go : ∀ p ∈ L, Touch adj p c → ¬ InPair p y → False := by
      intro p hp hc np
      obtain ⟨z,zp,zc⟩ := hc
      have nz := no_shared g.once (each p hp).1 hH (each p hp).2.1 zp
      have cross := VWCMatchingBasics.opposite_neighbors_adjacent
        (fun _ _ e => g.setup.graph.symm e) pairEx
        (fun e => nz ((congrArg (InPair H) e).mpr cc)) (fun e => outside ((congrArg (InPair H) e).mpr dd)) zc (g.setup.graph.symm dy)
      exact outside ((each p hp).2.2.only z y zp np cross)
    by_cases haY : InPair a y
    · exact go b hbL at_b (no_shared g.once (each a haL).1 (each b hbL).1 ab haY)
    · exact go a haL at_a haY
  refine ⟨ncd,fun p hp => ⟨(touching p hp).resolve_right (no_other p hp),no_other p hp,?_,?_⟩⟩
  · rintro ⟨h1,h2⟩
    have cp : ¬InPair p c := no_shared g.once hH (each p hp).1 (each p hp).2.1.symm cc
    exact VWCMatchingBasics.no_common_neighbor (extension g p (each p hp).1)
      (fun e => cp (.inl e)) (fun e => cp (.inr e)) ⟨g.setup.graph.symm h1,g.setup.graph.symm h2⟩
  · intro x y xp np xy
    have choice := (sides y).mp ((each p hp).2.2.only x y xp np xy)
    rcases choice with e | e
    · exact e
    · exact False.elim (no_other p hp ⟨x,xp,e ▸ xy⟩)

theorem leaf_center (g : VWCGraphFinal.Context adj verts pairs j)
    {H a b : V×V} {L : List (V×V)}
    (hH : H ∈ pairs) (haL : a ∈ L) (hbL : b ∈ L) (ab : a ≠ b)
    (each : ∀ p ∈ L, p ∈ pairs ∧ p ≠ H ∧ RawLeaf adj H p) :
    ∃ c d, ((c=H.1 ∧ d=H.2) ∨ (c=H.2 ∧ d=H.1)) ∧
      (∀ y, ¬InPair H y → ¬adj d y) ∧
      (∀ p ∈ L, Touch adj p c ∧ ¬Touch adj p d ∧
        ¬(adj p.1 c ∧ adj p.2 c) ∧
        ∀ x y, InPair p x → ¬InPair p y → adj x y → y=c) := by
  have ex := extension g H hH
  rcases (each a haL).2.2.touch with h | h
  · exact ⟨H.1,H.2,.inl ⟨rfl,rfl⟩,oriented g hH haL hbL ab each (fun _ => Iff.rfl) ex h⟩
  · have flipEx : VWCMatchingBasics.PairExtension adj H.2 H.1 := by
      intro s si
      obtain ⟨t,ti,sub,meet⟩ := ex s si
      exact ⟨t,ti,sub,meet.elim Or.inr Or.inl⟩
    exact ⟨H.2,H.1,.inr ⟨rfl,rfl⟩,
      oriented g hH haL hbL ab each (fun _ => or_comm) flipEx h⟩

#print axioms leaf_center

end VWCLeafShape
