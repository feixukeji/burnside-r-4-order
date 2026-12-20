import Burnside.OrderTheorem

/-! Lemma 13. A color is either a filler or a selected position,
flagged precisely at the maximum of the selected labels. A two-position
contribution tests a nonadjacent inversion. For four positions, both
outer gaps must be empty and the maximum must be an inner position. -/
namespace Br4.Scalar
abbrev F := ZMod 2
abbrev Color := Option Bool
abbrev W := List Color

def bit (x : Bool) : F := if x then 1 else 0
def flags (s : W) := s.filterMap id
def occ (s : W) := (flags s).length
def hot (s : W) := ((flags s).map bit).sum
def shape (s : W) := s.map Option.isSome

/-- Count selected positions up to 5. The two bits record whether a
filler has occurred after an even or odd number of selections. -/
abbrev State := Fin 6 × Bool × Bool
def init : State := (0,false,false)
def step : State → Bool → State
  | (k,e,o), true => (if k=5 then k else k+1,e,o)
  | (k,e,o), false => if k.val % 2 = 0 then (k,true,o) else (k,e,true)
def finish : State → F
  | (k,e,o) =>
    if k=2 then bit (e || o) else if k=4 then bit (xor e o) else 0
def response (s : List Bool) : F := finish (s.foldl step init)
def score (s : W) : F :=
  let odd := ((shape s).foldl step init).2.2
  match flags s with
  | [a,_] => if odd then bit a else 0
  | [_,b,c,_] => if odd then 0 else bit b + bit c
  | _ => 0

variable {I : Type*}
abbrev Test (I : Type*) := List I → List I → List I → F
def branch (i : I) (f : Test I) : Test I := fun a b c =>
  f (i::a) b c + f a (i::b) c + f a b (i::c)
def spread : List I → Test I → F
  | [], f => f [] [] []
  | i::s, f => spread s (branch i f)

def onto (f : List I → F) : Test I := fun a b c =>
  if a.isEmpty || b.isEmpty || c.isEmpty then 0 else f (a++b++c)
def localSum (s w t : W) := spread w (onto fun z => score (s++z++t))
def answer (s w t : W) :=
  if occ s = 0 ∧ occ t = 0 then hot w * response (shape w) else 0

/-- Every list in a block has at most one filler per gap. -/
def patterns : ℕ → List W
  | 0 => [[],[none]]
  | k+1 => (patterns k).flatMap fun t =>
    [some false::t,some true::t,none::some false::t,none::some true::t]

def checkPart (i j k : ℕ) :=
  (patterns i).all fun s => (patterns j).all fun w => (patterns k).all fun t =>
    localSum s w t == answer s w t

def checkAt (m : ℕ) :=
  (List.range (m+1)).all fun i => (List.range (m-i+1)).all fun j => checkPart i j (m-i-j)

def check := checkAt 2 && checkAt 4
end Br4.Scalar
