import Burnside.Witness
import Burnside.Eliminate

/-! A binary table for an associative algebra. Bit positions run from
higher to lower degrees, with the unit at position N-1. -/
namespace Burnside.Model
open Binary

def N : Nat := 43255
def topBit := N-1
def unit := bit topBit
/-- Number of coordinates at or above each filtration level. -/
def cap (n : Nat) : Nat :=
  get #[43255,43254,43248,43212,43037,42387,40692,37451,32276,25306,
    17736,10906,5676,2457,882,237,42,6] n

structure ModelData where
  desc : Array (Nat × Nat × Letter)
  maps : Vec

def row (a : ModelData) (i : Nat) := a.desc.getD i (0,0,0)
def deg (a : ModelData) (i : Nat) := (row a i).1
def parent (a : ModelData) (i : Nat) := (row a i).2.1
def digit (a : ModelData) (i : Nat) := (row a i).2.2

def rc (a : ModelData) (x : Letter) (i : Nat) := get a.maps (x.val*N+i)
def lc (a : ModelData) (x : Letter) (i : Nat) := get a.maps ((6+x.val)*N+i)

/-- A tail-recursive implementation of linear application. -/
def walk (f : ℕ → ℕ) (v z : ℕ) : ℕ :=
  if _h : v = 0 then z
  else walk f (v ^^^ (1 <<< v.log2)) (z ^^^ f v.log2)
termination_by v
decreasing_by simpa [strip,bit,Nat.shiftLeft_eq] using strip_decrease _h

def linear (f : ℕ → ℕ) (v : ℕ) := walk f v 0
def right (a : ModelData) (x : Letter) := linear (rc a x)
def left (a : ModelData) (x : Letter) := linear (lc a x)

def alphabet : List Letter := [0,1,2,3,4,5]

def shape (a : ModelData) : Bool :=
  deg a topBit == 0 &&
  allBelow N (fun i =>
    let d := deg a i
    let p := parent a i
    let b := bit (cap (d+1))
    decide (d ≤ 17 ∧ i < cap d ∧ cap (d+1) ≤ i) &&
    (if i==topBit then true else
      decide (i < p ∧ p < N ∧ d = deg a p+1) && rc a (digit a i) p == bit i) &&
    alphabet.all fun x => decide (rc a x i < b ∧ lc a x i < b))

def parallel {α : Type} (l : List α) (f : α → Bool) :=
  (l.map (fun x => Task.spawn (fun _ => f x))).all Task.get

lemma parallel_spec {α : Type} {l : List α} {f : α → Bool} (h : parallel l f = true)
    (x : α) (hx : x ∈ l) : f x = true :=
  List.all_eq_true.mp h _ (List.mem_map_of_mem hx)

theorem letter_mem (x : Letter) : x ∈ alphabet := by fin_cases x <;> decide

def commutes (a : ModelData) : Bool :=
  parallel (alphabet.product alphabet) fun z =>
    allBelow N fun i => right a z.2 (lc a z.1 i) == left a z.1 (rc a z.2 i)

def basics (a : ModelData) : Bool :=
  (alphabet.all fun x => lc a x topBit == rc a x topBit &&
     right a x (right a x (rc a x topBit)) == 0) &&
  allBelow N fun i =>
    let t := right a 0 (lc a 0 i)
    left a 0 t == right a 0 t

inductive Mode | cycle | swap | invert | shear | star
  deriving DecidableEq

def update (a : ModelData) (m : Mode) (x : Letter) (v : Nat) :=
  match m with
  | .cycle => right a (x+1) v
  | .swap => right a (Equiv.swap 0 1 x) v
  | .invert =>
    let t := right a x v
    if x=0 then t ^^^ right a 0 t else t
  | .shear =>
    let t := right a x v
    if x=0 then t ^^^ right a 1 v ^^^ right a 1 t else t
  | .star =>
    let t := left a x v
    t ^^^ left a x t

def images (a : ModelData) (m : Mode) : Vec :=
  run topBit (fun j v =>
    let i := topBit-1-j
    v.setIfInBounds i (update a m (digit a i) (get v (parent a i))))
    ((Array.replicate N 0).setIfInBounds topBit unit)

def traceTest (a : ModelData) (v : Nat) :=
  let t := left a 0 v
  left a 0 t ^^^ right a 0 t ^^^ right a 0 (right a 0 v) == 0

def compatible (a : ModelData) (m : Mode) (p : Vec) : Bool :=
  get p topBit == unit &&
  allBelow N (fun i => decide (get p i < bit N)) &&
  (if m = .star then allBelow N (fun i => traceTest a (get p i ^^^ bit i)) else true) &&
  parallel alphabet (fun c => allBelow N (fun i =>
    linear (get p) (rc a c i) == update a m c (get p i)))

def modes : List Mode := [.cycle, .swap, .invert, .shear, .star]
def substitutions (a : ModelData) := parallel modes (fun m => compatible a m (images a m))

def numbers (s : String) : Array (Nat × Nat × Letter) := Id.run do
  let mut ar := #[]
  for l in s.splitOn "\n" do
    match (l.splitOn " ").map (fun x => x.toNat?.getD 0) with
    | [d,j,c] => ar := ar.push (d,j,⟨c%6,by omega⟩)
    | _ => pure ()
  return ar

def decode (s : String) : Vec := Id.run do
  let mut rows := #[]
  let mut v := 0
  let mut pos := 0
  for c in s.chars do
    if c.toNat == 32 then
      rows := rows.push v
      v := 0
      pos := 0
    else
      pos := pos + (c.toNat-32)
      v := v ^^^ (1 <<< (pos-1))
  return rows

end Burnside.Model
