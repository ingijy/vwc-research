import VWCGraphFinal
set_option warningAsError true
namespace VWCExample

/-! Independent regression control: the corona of a three-vertex path,
with matched pairs (0,1),(2,3),(4,5), and extra edges 0--2 and 2--4. -/

abbrev V := Fin 6
def verts : List V := List.finRange 6
def edgeTable : List (V×V) := [(0,1),(2,3),(4,5),(0,2),(2,4)]
def adj (x y : V) : Prop := (x,y) ∈ edgeTable ∨ (y,x) ∈ edgeTable
instance : DecidableRel adj := fun x y => inferInstanceAs (Decidable ((x,y) ∈ edgeTable ∨ (y,x) ∈ edgeTable))

/-- Exact search for all four independence numbers of the six-vertex sample. -/
theorem coeffs :
    (List.range 4).map (VWCGraphFinal.coefs adj verts) = [1,6,10,5] := by
  decide +kernel

/-- The two extension identities hit 20 and 30 in the same graph. -/
theorem extensions :
    VWCCharge.total (VWCGraph.rank adj verts 1)
        (fun S => (VWCGraph.avail adj verts S).length) = 20 ∧
    VWCCharge.total (VWCGraph.rank adj verts 1)
        (VWCRankCount.orderedCount adj verts) = 30 := by
  decide +kernel

#print axioms coeffs
#print axioms extensions

end VWCExample
