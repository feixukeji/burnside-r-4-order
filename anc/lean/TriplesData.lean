import PatchData

/-! The two-triple identity in the enlarged presentation. In each
row an exterior mark is mandatory. The six marks are numbered in
the two triples 1,2,3 and 4,5,6. Tag 0 is an arbitrary increment. -/
namespace Br4.Triples
abbrev Tag := Fin 7
abbrev W := List Tag
abbrev Row := List W
abbrev Cut := W × W × W
def marks : W := [1,2,3,4,5,6]
def parse (s : String) : W := s.toList.map fun c => ⟨(c.toNat - 48)%7,by omega⟩

def recipe (s : String) : List Cut := (s.splitOn "\n").filterMap fun line =>
  match line.splitOn "|" with
  | [l,w,r] => some (parse l,parse w,parse r)
  | _ => none
def emptyCuts := recipe (include_str "certificates/triple0.txt")
def blockCuts := recipe (include_str "certificates/triple1.txt")
def permitted (p : Cut) := (p.1++p.2.2).any (fun i => decide (i≠0))
def terms (p : Cut) : Row := (Marks.allocated p.2.1).map fun w => p.1++w++p.2.2
def gate (i j : Tag) (w : W) : W :=
  if w.idxOf j < w.idxOf i then w.map (Equiv.swap i j) else w
def normalize (w : W) : W :=
  gate 4 5 (gate 5 6 (gate 4 5 (gate 1 2 (gate 2 3 (gate 1 2 w)))))
def reduce (w : W) : Option W :=
  if marks.any (fun i => decide (w.count i ≠ 1)) then none
  else if [0,0,0] <:+: w then none else some (normalize w)
def key (w : W) := w.foldl (fun n i => 7*n+i.val) 1
def ordered (a b : W) := decide (key a ≤ key b)
def pairs : Row → Bool
  | [] => true
  | [_] => false
  | a::b::t => if a=b then pairs t else false

def goal (w : W) : Row :=
  [[1,2]++w++[4,5,6,3],[3]++w++[4,5,6,1,2],[4,5]++w++[1,2,3,6],[6]++w++[1,2,3,4,5]]

def check (cuts : List Cut) (target : Row) : Bool :=
  let rows := target.filterMap reduce ++ cuts.flatMap (fun p => (terms p).filterMap reduce)
  cuts.all permitted && pairs (rows.mergeSort ordered)

def noBlock := check emptyCuts (goal [])
def oneBlock := check blockCuts (goal [0])
end Br4.Triples
