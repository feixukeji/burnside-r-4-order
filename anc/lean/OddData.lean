import StrongData

/-! A certificate from the submitted 290-row dependence. The list
parser only proposes contextual norm relations. The check confirms
the cancellation and the final drop in the number of generators. -/
namespace Br4.Odd
open Burnside Burnside.Binary
abbrev W := List (Fin 7)
abbrev Row := List W
abbrev Piece := W × W × W
def active : W := [1,2,3,4,5,6]
def parse (s : String) : W :=
  s.toList.map fun c => ⟨(c.toNat-48)%7,by omega⟩
def proposals : List Piece :=
  ((include_str "../data/br4_exact/odd6.txt").splitOn "\n").filterMap fun line =>
    match line.splitOn "|" with
    | [s,w,t] => some (parse s,parse w,parse t)
    | _ => none

def fullActor (w : W) := active.all (fun i => w.contains i)
def raw (s w t : W) :=
  (Marks.allocated w).map fun z => s++z++t

def pieces (p : Piece) : Row :=
  ((raw p.1 p.2.1 p.2.2).filter fullActor).filter fun l => decide (l.length < 8)
def kept := proposals.flatMap pieces
def small (w : W) := w.length == 6
def short := kept.filter small
def long := kept.filter (fun w => !small w)

def shortKey (w : W) := active.permutations.idxOf w
def shortWord (i : ℕ) : W := active.permutations[i]?.getD active
def shortMask (l : Row) := l.foldl (fun a w => a ^^^ bit (shortKey w)) 0

def split : Bool → W → Eight.W
  | _, [] => []
  | used, a::w =>
    (if a=6 then (if used then 1 else 0) else ⟨a.val+1,by omega⟩) ::
      split (used || a == 6) w

def prior (w : W) := (List.finRange 7).any fun j =>
  decide (j < (6:Fin 7)) && decide ((0::w).Perm (j::List.finRange 7))

def good (w : W) : Bool :=
  prior w || (decide ((split false w).Perm Eight.alpha) &&
    ((split false w).map (Eight.identify 6) == w))
def use (w : W) := if prior w then 0 else Eight.mask (split false w)
def newMask (l : Row) := l.foldr (fun w a => use w ^^^ a) 0

def checkWords (s t : Row) :=
  s.all (fun w => shortWord (shortKey w) == w) && (shortMask s == 0) && t.all good

def check := checkWords short long
def lastSystem := addRow (Eight.improved 6) (newMask long)
def lastCheck := Lists.free lastSystem.piv Eight.number == 84
end Br4.Odd
