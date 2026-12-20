import BlockNorm

/-! Symbolic local calculations on four marked letters X,Y,Z,T and
an arbitrary increment A. Only the marked letters are squarefree.
The check works before substitution of a concrete word for A. -/
namespace Br4.Patch
abbrev Tag := Fin 5
abbrev A : Tag := 0
abbrev X : Tag := 1
abbrev Y : Tag := 2
abbrev Z : Tag := 3
abbrev T : Tag := 4
abbrev W := List Tag
abbrev Row := List W
abbrev Cut := W × W × W

def parse (s : String) : W := s.toList.map fun c =>
  if c='x' then X else if c='y' then Y else if c='z' then Z else if c='t' then T else A

def recipe (s : String) : List Cut := (s.splitOn "\n").filterMap fun line =>
  match line.splitOn "|" with
  | [l,w,r] => some (parse l,parse w,parse r)
  | _ => none

def cyclic := recipe (include_str "certificates/cyclic.txt")
def separate := recipe (include_str "certificates/separated.txt")
def modified := recipe (include_str "certificates/modified.txt")

def flip (x : Tag) : Tag := if x=X then Y else if x=Y then X else x
def discard (marks : W) (adj : Bool) (w : W) :=
  marks.any (fun i => decide (1 < w.count i)) ||
  decide ([A,A,A] <:+: w) ||
  (adj && (decide ([X,Y] <:+: w) || decide ([Y,X] <:+: w)))
def reduce (marks : W) (adj : Bool) (w : W) : Option W :=
  if discard marks adj w then none else
  if w.idxOf Y < w.idxOf X then some (w.map flip) else some w

def key (w : W) := w.foldl (fun n i => 5*n+i.val) 1
def ordered (a b : W) := decide (key a ≤ key b)
def pairs : Row → Bool
  | [] => true
  | [_] => false
  | a::b::t => if a=b then pairs t else false

def terms (p : Cut) : Row := (Marks.allocated p.2.1).map fun w => p.1++w++p.2.2
def check (marks : W) (adj : Bool) (cuts : List Cut) (goal : Row) :=
  let red := reduce marks adj
  let rows := goal.filterMap red ++ cuts.flatMap (fun p => (terms p).filterMap red)
  pairs (rows.mergeSort ordered)

def sigma (u v w : W) : Row :=
  [u++v++w,u++w++v,v++u++w,v++w++u,w++u++v,w++v++u]
def exchange (w : W) : Row := sigma [A] [T] w ++ sigma [A] [A,T] w
def cyclicTerms : Row := [[X,A,Z,Y],[X,Z,A,Y],[A,X,Z,Y],[X,Z,Y,A],[A,X,Z,Y,A]]
def polynomial : Row :=
  [[X,Y,Z,A,T],[X,Y,A,Z,T],[Z,T,A,X,Y],[Z,A,T,X,Y],[T,X,Y,A,Z],[T,A,X,Y,Z],
   [X,Y,T,A,Z,A],[Z,X,Y,T,A,A],[A,Z,A,T,X,Y],[A,A,T,X,Y,Z]]
def modifiedTerms : Row :=
  exchange [X,Z,Y] ++ exchange [X,Y,Z] ++ exchange [Z,X,Y] ++ polynomial

def checkCycle := check [X,Y,Z] true cyclic cyclicTerms
def checkSep := check [X,Y,Z,T] true separate (exchange [X,Z,Y])
def checkMod := check [X,Y,Z,T] false modified modifiedTerms

def tinySlide := check [X,Y,Z,T] false [([X],[T,Y,Z],[]),([],[T,X,Z,Y],[]),
    ([],[X,Z,Y],[]),([],[T,Z,Y],[]),([],[T,X,Z],[]),([],[T,X,Y],[])]
    [[X,Z,Y,T],[Z,X,T,Y],[X,Y,Z,T],[Z,T,X,Y]]

end Br4.Patch
