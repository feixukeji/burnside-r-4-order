import Burnside.OrderTheorem
import Mathlib.Data.List.Permutation

/-! Finite calculations for the multilinear factor on seven letters.
A string specifies the actors after a fixed root. The lower calculation
uses the affine algebra. The upper calculation transports relations from
six distinct inputs and retains only sound rows. -/
namespace Br4.Lists
open Burnside Burnside.Binary Burnside.Model
abbrev W := List Letter
abbrev SumW := List W

def five : W := [0,1,2,3,4]
def six : W := [0,1,2,3,4,5]

def feed (a : ModelData) (i v : ℕ) : W → ℕ
  | [] => v
  | j::w => feed a (i+1) (clip (i+2) (right a j v)) w

def value (a : ModelData) (n : ℕ) (w : W) :=
  feed a 0 unit w >>> cap (n+1)

def xorList (f : W → ℕ) (l : SumW) :=
  l.foldr (fun w a => f w ^^^ a) 0

def rankOf (a : ModelData) (w : W) :=
  let n := w.length
  let width := cap n - cap (n+1)
  let s := w.permutations.foldl (fun z l => addRow z (value a n l)) (empty width)
  dimension s.piv width

def parse (s : String) : List SumW :=
  ((s.splitOn "\n").filter (fun row => row != "")).map (fun row =>
    (row.splitOn " ").map (fun w => w.toList.map (fun c =>
      ⟨(c.toNat-48)%6, by omega⟩)))

def proposals6 := parse (include_str "certificates/T6.txt")
def valid (a : ModelData) (r : SumW) : Bool :=
  r.all (fun w => five.permutations.contains w) && xorList (value a 5) r == 0

/-- Acting by an extra letter at the root, at the output, or by a bracket
substitution into the actor labelled 0. -/
inductive Mode
  | first | last | split

def rename (j i : Letter) : Letter := if i < j then i else i+1
def splitWords (j : Letter) (w : W) : SumW :=
  let s := w.takeWhile (· != 0)
  let t := (w.dropWhile (· != 0)).drop 1
  let a := s.map (rename j)
  let b := t.map (rename j)
  [a ++ (0::j::b),a ++ (j::0::b)]

def transform (mode : Mode) (j : Letter) (w : W) : SumW :=
  match mode with
  | .first => [j :: w.map (rename j)]
  | .last => [w.map (rename j) ++ [j]]
  | .split => splitWords j w

def casesToUse : List (Mode × Letter) :=
  ([Mode.first,Mode.last].product six) ++ [1,2,3,4,5].map (fun j => (Mode.split,j))

def combinations (rows : List SumW) :=
  casesToUse.flatMap fun p => rows.map fun r => r.flatMap (transform p.1 p.2)

def atom (l : SumW) (w : W) := if w ∈ l then bit (l.idxOf w) else 0

def row (l : SumW) (r : SumW) :=
  if r.all (fun w => l.contains w) then xorList (atom l) r else 0

def system (l : SumW) (rows : List SumW) :=
  rows.foldl (fun s r => addRow s (row l r)) (empty l.length)

def free (p : Vec) (n : ℕ) :=
  ((List.range n).filter (fun i => !leading p i)).length

def survivors :=
  let l := six.permutations
  free (system l (combinations proposals6)).piv l.length

def lowCheck := rankOf data five == 35 && rankOf data six == 85
def sourceCheck := proposals6.all (valid data)
def upperCheck := survivors == 85

end Br4.Lists
