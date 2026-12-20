import Burnside.OrderTheorem
/-! A family of homomorphisms to the verified six-actor affine group.
Keep one translation coordinate and the actor increment at their respective
leading degrees. A zero in this calculation is never used as a relation. -/
namespace Br4.Probes
open Burnside Burnside.Model Burnside.Binary

/-- None gives a pure translation. A pair selects a generator of the
unit group and the presence of the translation coordinate. -/
abbrev Tag := Option (Letter × Bool)
abbrev Test (r : ℕ) := Fin r → Tag
abbrev Candidate (r : ℕ) := List (Fin r)

def start (a : ModelData) : Tag → ℕ × ℕ
  | none => (unit,0)
  | some (j,b) => (if b then unit else 0,rc a j topBit)

/-- k is the length of the prefix already evaluated. -/
def step (a : ModelData) (k : ℕ) (v : ℕ × ℕ) : Tag → ℕ × ℕ
  | none => (v.2,0)
  | some (j,b) =>
    (clip (k+1) ((right a j v.1) ^^^ (if b then v.2 else 0)), clip (k+2) (right a j v.2 ^^^ left a j v.2))

variable {r : ℕ}

def run (a : ModelData) (f : Test r) (k : ℕ) (v : ℕ × ℕ) : Candidate r → ℕ
  | [] => v.1 >>> cap k
  | i::t => run a f (k+1) (step a k v (f i)) t

def single (a : ModelData) (f : Test r) : Candidate r → ℕ
  | [] => 0
  | i::t => run a f 1 (start a (f i)) t

def spanWidth (i : ℕ) := cap i - cap (i+1)

def vector (a : ModelData) (i : ℕ) (w : Candidate r) : List (Test r) → ℕ
  | [] => 0
  | f::t => single a f w ^^^ (vector a i w t <<< spanWidth i)

def legal (w : Candidate r) (i : ℕ) : Bool :=
  w.length == i+1 && decide (∀ j : Fin r, j ∈ w)

def table (a : ModelData) (i : ℕ) (ts : List (Test r)) (ws : List (Candidate r)) :=
  ws.foldl (fun s w => if legal w i then addRow s (vector a i w ts) else s)
    (empty (ts.length * spanWidth i))

def attained (a : ModelData) (i : ℕ) (ts : List (Test r)) (ws : List (Candidate r)) :=
  dimension (table a i ts ws).piv (ts.length * spanWidth i)

def readWords (r : ℕ) [NeZero r] (s : String) : List (Candidate r) :=
  (s.splitOn "\n").map fun w => w.toList.map fun c =>
    ⟨(c.toNat-48) % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))⟩

def tests7 : List (Test 7) :=
  (List.finRange 7).map fun i j => if i=j then none else
    some (⟨if j.val < i.val then j.val else j.val-1, by split <;> omega⟩,false)

def words7 := readWords 7 (include_str "certificates/probes7.txt")

/-- Each entry (n,d) asks for a lower bound of 2^d in ordinary weight n. -/
def goals7 : List (ℕ × ℕ) :=
  [(8,600),(9,2024),(10,4430),(11,6945),(12,8224),(13,7539),
   (14,5334),(15,2835),(16,1120),(17,231),(18,42)]

def check7 (a : ModelData) (ws : List (Candidate 7)) :=
  parallel goals7 (fun z => attained a (z.1-1) tests7 ws == z.2)

def checked7 := check7 data words7
end Br4.Probes
