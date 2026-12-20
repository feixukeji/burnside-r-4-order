import Burnside.OrderTheorem

/-! Independent check of the finite identities in Lemma 10. Words are expanded
as products of positive powers in the rank-six group, then transferred along
the universal map. The deep Engel word uses the two-factor map into A₆. -/
namespace Br4.Laws
open Burnside Burnside.PC Burnside.Seed Burnside.High Burnside.Binary

def grow (w : PC.Word) (j : Letter) := cube w ++ [j.val,j.val,j.val] ++ w ++ [j.val]
def chain (a : Letter) (l : List Letter) : PC.Word := l.foldl grow [a.val]

def triple (a b c : Letter) (l : List Letter) : PC.Word :=
  chain b ([a,a,c]++l) ++ chain b ([a,c,a]++l) ++ chain b ([c,a,a]++l)

def relations : List (ℕ × PC.Word) :=
  let a := (0 : Letter)
  let b := (1 : Letter)
  let c := (2 : Letter)
  let d := (3 : Letter)
  [(6,([b,b,b,c] : List Letter).foldl grow [a.val,a.val]),
   (4,triple a b c [] ++ triple a c b []),
   (4,triple a b b []),
   (4,triple a b c [] ++ triple b a c [] ++ triple c a b []),
   (5,triple a b c [d] ++ triple d b c [a]),
   (5,triple a b c [b] ++ triple b c b [a]),
   (6,triple a b c [a,d]),
   (6,triple a a c [c,b]),
   (6,triple a a c [a,b]),
   (6,triple a a c [b,d] ++ triple a a b [c,d])]

def acceptsFor (fuel : ℕ) (d : Data) (n : ℕ) (w : PC.Word) : Bool :=
  match collect d.machine fuel w [] 0 with
  | none => false
  | some (l,t) =>
    l.all (fun j => decide (n < (name d j).weight ∧ 3 ≤ (name d j).weight)) &&
    decide (n ≤ 5 ∨ (n = 6 ∧ t < bit d.machine.extras))

def accepts := acceptsFor 20000000

def lawsBool := relations.all fun p => accepts input.1 p.1 p.2

def nextRep (d : Data) := get (finish (start d).system).M (col 1526 3)
def columnBool := decide (name input.1 (five.loc 1526) = Name.chain 1 [0,2,3,3] ∧
  nextRep input.1 = 0)

end Br4.Laws
