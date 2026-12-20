import CubicRows

/-! The four-actor step used in Lemmas 9 and 17 after identification.
Fold the two x's in a full cubic, and add the contextual cubic on
the other three positions. The four uncancelled terms give exactly
the difference of the two insertion positions. -/
namespace Br4.Slide
abbrev W := List (Fin 5)
abbrev Row := List W
def fold (i : Fin 5) := if i=4 then (2 : Fin 5) else i
def four := (Marks.shuffles ([1,2,3,4] : W)).map (List.map fold)
def three := (Marks.shuffles ([1,3,2] : W)).map fun z => (z++[4]).map fold
def first : Row := [[2,2,1,3],[2,1,2,3],[1,2,2,3]]
def last : Row := [[1,2,2,3],[1,2,3,2],[1,3,2,2]]
def rows := (four++three)++(first++last)

def paired : ℕ → Row → Bool
  | _, [] => true
  | 0, _::_ => false
  | n+1, w::l => if w ∈ l then paired n (l.erase w) else false

def test := paired 24 rows
end Br4.Slide
