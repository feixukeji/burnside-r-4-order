import CubicRows

/-! A certificate for the two exterior identities of the pair
reduction (Zhou and Gao, Lemma 4.2). The symbol A represents h-1
for an arbitrary positive word h avoiding X and Y. Only AAA, and
not an arbitrary repetition of A, may be discarded. -/
namespace Br4.Block
inductive Symbol where
  | X | Y | Z | A
  deriving DecidableEq, Inhabited
open Symbol
abbrev W := List Symbol
abbrev Row := List W
abbrev Cut := W × W × W
def parse (s : String) : W := s.toList.map fun c =>
  if c='x' then X else if c='y' then Y else if c='z' then Z else A
def recipe : List Cut :=
  ((include_str "certificates/pair.txt").splitOn "\n").filterMap fun line =>
    match line.splitOn "|" with
    | [l,w,r] => some (parse l,parse w,parse r)
    | _ => none

def mirror (p : Cut) : Cut := (p.2.2.reverse,p.2.1.reverse,p.1.reverse)
def terms (p : Cut) : Row := (Marks.allocated p.2.1).map fun w => p.1++w++p.2.2
def flip : Symbol → Symbol
  | X => Y
  | Y => X
  | i => i

def forbidden : Row := [[A,A,A],[X,Y],[Y,X],[X,Z,Y],[Y,Z,X]]
def bad (s : W) : Bool :=
  [X,Y,Z].any (fun i => decide (1 < s.count i)) ||
  forbidden.any (fun t => decide (t <:+: s))

def reduce (s : W) : Option W :=
  if bad s then none else if s.idxOf Y < s.idxOf X then some (s.map flip) else some s

def toggle (l : Row) (w : W) := if w ∈ l then l.erase w else w::l

def check (seq : List Cut) (goal : W) :=
  (((goal::seq.flatMap terms).filterMap reduce).foldl toggle []).isEmpty
def cert := check recipe [X,A,Y,Z] && check (recipe.map mirror) [Z,X,A,Y]
end Br4.Block
