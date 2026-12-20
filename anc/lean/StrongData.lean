import Repetition

/-! Add the two bracket insertion rows to a single folded profile.
Rows arising by polarizing the third Engel relation are used only
modulo the images of earlier profiles. -/
namespace Br4.Eight
open Burnside Burnside.Binary Burnside.Model

def order5 : W := [2,3,4,5,6]
def bracketTail (a b c d e : Fin 8) : Row :=
  [[a,b,c,d,0,1,e],[a,b,d,c,0,1,e],[a,b,0,c,d,1,e],
   [a,b,0,d,c,1,e],[a,b,0,1,c,d,e],[a,b,0,1,d,c,e]]
def bracketEnd (a b c d e : Fin 8) : Row :=
  [[a,b,c,d,e,0,1],[a,b,c,e,d,0,1],[a,b,c,0,d,e,1],
   [a,b,c,0,e,d,1],[a,b,c,0,1,d,e],[a,b,c,0,1,e,d]]
def shiftRow (a b c d e : Fin 8) : Row :=
  [[a,b,c,d,0,1,e],[a,b,c,d,0,e,1],[a,b,c,d,e,0,1]]

def checkedMask (l : Row) :=
  if l.all (fun w => decide (w.Perm alpha)) then sum mask l else 0

def permitted (j : Fin 7) (l : List (Fin 8)) (e : Fin 8) :=
  let z := identify j e
  let u := l.map (identify j)
  decide (z < j) &&
    decide ((u++[z,z,j]).Perm (z::List.finRange 7)) &&
    decide ((u++[z,j,z]).Perm (z::List.finRange 7)) &&
    decide ((u++[j,z,z]).Perm (z::List.finRange 7))

def extrasFor (j : Fin 7) : W → List Row
  | [a,b,c,d,e] => [bracketTail a b c d e,bracketEnd a b c d e] ++
      if permitted j [7,a,b,c,d] e then [shiftRow a b c d e] else []
  | _ => []

def improve (s : System) (j : Fin 7) :=
  (order5.permutations.flatMap (extrasFor j)).foldl
    (fun z r => addRow z (checkedMask r)) s

def improved (j : Fin 7) := improve folded j
def budget (j : Fin 7) := if j = 0 then 90 else if j = 1 then 86 else 85
def strongCheck :=
  let s := folded
  (List.finRange 7).all (fun j => Lists.free (improve s j).piv number == budget j)

end Br4.Eight
