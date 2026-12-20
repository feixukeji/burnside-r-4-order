import Burnside.Data

/-! Check a lower bound by replaying suggested group words. The labels are
a directed acyclic graph: every new word brackets a word of the preceding
weight with one of the six letters. -/
namespace Burnside.Model
open Binary

structure State where
  m : Letter → Nat
  h : Nat

def idle : State := ⟨fun _ => 0, 0⟩
def frozen (v : Vec) (i : Letter) : Nat := get v i.val
def store (f : Letter → Nat) : Vec := Array.ofFn f
def clip (b v : ℕ) := (v >>> cap b) <<< cap b

/-- The initial signed product carries the *unit*, not its increment. -/
def initialState : State := ⟨fun _ => 0,unit⟩
def attach (a : ModelData) (z : State) (c : Letter) (neg : Bool) : State :=
  let f := fun v =>
    let t := right a c v
    if neg then v ^^^ t ^^^ right a c t else v ^^^ t
  let m := store fun i =>
    let e := if c=i then unit else 0
    if neg then f (z.m i ^^^ e) else f (z.m i) ^^^ e
  ⟨frozen m, f z.h⟩

def signedTriple (a : ModelData) (i j t : Letter) : State :=
  let z := attach a initialState j true
  let z := attach a z i true
  let z := attach a z j false
  let z := attach a z i false
  let z := attach a z t true
  let z := attach a z i true
  let z := attach a z j true
  let z := attach a z i false
  let z := attach a z j false
  let z := attach a z t false
  ⟨frozen (store fun c => clip 5 (z.m c)),clip 6 (z.h ^^^ unit)⟩

/-- Precision used for a word of weight k. -/
def precision (k : Nat) := if k≤5 then 2 else if k≤9 then 1 else 0

def child (a : ModelData) (weight : Nat) (z : State) (c : Letter) : State :=
  let b := weight + precision weight
  let q := right a c z.h ^^^ left a c z.h
  let t := left a c q
  let next := q ^^^ t ^^^ left a c t
  let m := store fun i =>
    clip b (right a c (z.m i) ^^^ (if c=i then z.h ^^^ next else 0))
  ⟨frozen m, clip (b+1) next⟩

abbrev Offers := Array (Nat × Nat × Letter)
def generate (a : ModelData) (l : Offers) (weight : Nat) (s : Array State) :=
  (l.filter (fun e => e.1 == weight)).map (fun e =>
    let j := e.2.1
    let c := e.2.2
    if weight=3 then signedTriple a ⟨(j/6)%6,by omega⟩ ⟨j%6,by omega⟩ c
    else child a weight (s.getD j idle) c)

abbrev History := Array (Array State)
def stage (h : History) (i : Nat) := h.getD i #[]
def build (a : ModelData) (l : Offers) : Nat → History
  | 0 => #[#[],#[],#[],generate a l 3 #[]]
  | k+1 =>
    let h := build a l k
    h.push (generate a l (k+4) (stage h (k+3)))

def pack (lo b : Nat) (m : Letter → Nat) : Nat :=
  alphabet.foldl (fun acc i => acc ^^^ ((m i >>> cap b) <<< (i.val*(cap lo-cap b)))) 0

def block (h : History) (lo b : Nat) : List State :=
  (List.range (b-lo)).flatMap (fun i => (stage h (lo+1+i)).toList)

def leading (p : Vec) (i : Nat) : Bool := get p i != 0 && (get p i).log2 == i

def dimension (p : Vec) (n : ℕ) :=
  ((List.range n).filter (leading p)).length

def rank (h : History) (lo b : Nat) : Nat :=
  let n := 6*(cap lo-cap b)
  let s := (block h lo b).foldl (fun s z => addRow s (pack lo b z.m)) (empty n)
  dimension s.piv n

def targets : List (Nat × Nat × Nat) :=
  [(3,4,280),(4,7,4529),(7,8,2805),(8,10,6055),(10,11,2094),(11,12,1301),
    (12,13,694),(13,14,245),(14,15,70),(15,16,21)]

def ranks (a : ModelData) (l : Offers) : Bool :=
  let h := build a l 13
  parallel targets (fun z => rank h z.1 z.2.1 == z.2.2)

end Burnside.Model
