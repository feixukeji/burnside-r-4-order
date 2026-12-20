import CubicRows
import ListEliminate

/-! A finite check of the contextual cubic presentation. Lookups are
verified by decoding. Closure supplies a spanning bound and a separate
equivariance test supplies a matching lower witness. -/
namespace Br4.Eight
open Burnside Burnside.Binary Burnside.Model
abbrev W := List (Fin 8)
abbrev Row := List W
abbrev Cut := W × W × W
def alpha : W := [0,1,2,3,4,5,6]
def alphabet := alpha.permutations
def words := alphabet.toArray
def wordAt (i : ℕ) : W := words.getD i alpha

def hashIndex : Std.HashMap W Nat :=
  Std.HashMap.ofList (alphabet.zip (List.range alphabet.length))
def idx (w : W) := hashIndex.getD w 0

def cuts (a : W) : List Cut :=
  (List.range (a.length+1)).flatMap fun i =>
    (List.range ((a.drop i).length+1)).map fun j =>
      (a.take i, (a.drop i).take j, (a.drop i).drop j)

def contextRow (c : Cut) : Row :=
  (Marks.shuffles c.2.1).map fun w => c.1 ++ w ++ c.2.2

def sum (funct : W → ℕ) (row : Row) := row.foldr (fun w x => funct w ^^^ x) 0
def seeds := (cuts alpha).map contextRow
def number := alphabet.length
def mask (w : W) := bit (idx w)
def init := seeds.foldl (fun s l => addRow s (sum mask l)) (empty number)

def rot (j : Fin 8) : Fin 8 :=
  if j.val=7 then 7 else ⟨(j.val+1)%7,by omega⟩
def flip : Fin 8 → Fin 8 := Equiv.swap 0 1
def moved (p : Fin 8 → Fin 8) (i : ℕ) := mask ((wordAt i).map p)
def table (p : Fin 8 → Fin 8) := High.tab number (moved p)
def change (t : Vec) (i : ℕ) :=
  if i < number then get t i else get t 0

def close (a b : Vec) (i : ℕ) (s : System) : System :=
  let r := get s.queue i
  addRow (addRow s (act (change a) r)) (act (change b) r)

def echelon := Binary.run number (close (table rot) (table flip)) init

def val (t : Reduction) (w : W) := get t.M (idx w)
def freeWord (t : Reduction) (i : ℕ) := wordAt (get t.names i)

def swapOK (t : Reduction) (i j : Fin 8) : Bool :=
  let p := Equiv.swap i j
  let a := High.tab 204 (fun k => val t ((freeWord t k).map p))
  alphabet.all fun w => val t (w.map p) == act (get a) (val t w)

def checkLow (t : Reduction) : Bool :=
  (seeds.all fun l => sum (val t) l == 0) &&
  (allBelow 204 fun j => val t (freeWord t j) == bit j) &&
  (alpha.all fun i => alpha.all (swapOK t i))

def checkAll : Bool :=
  let s := echelon
  (alphabet.all fun w => wordAt (idx w) == w && decide (idx w < number)) &&
  (Lists.free s.piv number == 204) && checkLow (finish s)
end Br4.Eight
