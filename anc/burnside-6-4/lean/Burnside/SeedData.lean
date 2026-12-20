import Burnside.Transport
import Burnside.Input
import Burnside.Order

namespace Burnside.Seed
open Binary High PC

/-- The lists of names in two consecutive weights, deeper names first. -/
structure Window where
  lo : Nat
  mid : Nat
  hi : Nat

def pairs : Window := ⟨12,12,27⟩
def three : Window := ⟨27,97,377⟩
def four : Window := ⟨97,377,1196⟩
def five : Window := ⟨377,1196,2645⟩

def Window.deep (a : Window) := a.hi-a.mid
def Window.size (a : Window) := a.hi-a.lo
def Window.loc (a : Window) (i : Nat) :=
  if i<a.deep then a.mid+i else a.lo+(i-a.deep)
def Window.code (a : Window) (j : Nat) :=
  if a.mid≤j then j-a.mid else a.deep+(j-a.lo)
def Window.words (a : Window) (d : Data) : Labels :=
  fun i => if i<a.size then vals d (a.loc i) else 1

def Window.mask (a : Window) : PC.Word → Nat
  | [] => 0
  | j::l => (if j<a.hi then bit (a.code j) else 0) ^^^ a.mask l

def Window.fits (a : Window) (d : Data) (n : Nat) (l : PC.Word) : Bool :=
  l.all fun j =>
    if j<a.hi then decide (a.code j < a.size ∧ a.loc (a.code j) = j)
    else decide (n < (name d j).weight)

def Window.weights (a : Window) (d : Data) (u r : Nat) : Bool :=
  allBelow u fun i => decide (i < a.size ∧ r < (name d (a.loc i)).weight)

def column (d : Data) (a : Window) (j : Nat) :=
  let i := a.loc (j/6)
  if i<d.machine.old then head d i (letter j).val else []

def cols (d : Data) (a b : Window) :=
  tab (a.size*6) (fun j => b.mask (column d a j))

def columnsOK (d : Data) (a b : Window) (n : Nat) : Bool :=
  allBelow (a.size*6) (fun j => decide (6 ≤ a.loc (j/6)) && b.fits d n (column d a j))

def origins (d : Data) (a b : Window) :=
  let claims := run (a.size*6) (fun j ar =>
    match column d a j with
    | [z] => if tag d (a.loc (j/6)) (letter j).val == 0 then ar.setIfInBounds (b.code z) j else ar
    | _ => ar) (Array.replicate b.size 0)
  claims

def originsOK (d : Data) (a b : Window) : Bool :=
  let o := origins d a b
  o.size == b.size && allBelow b.size fun i =>
    let j := get o i
    decide (j/6 < a.size ∧
      define (name d (a.loc (j/6))) (.chain (letter j) []) false = some (name d (b.loc i)))

def norm (d : Data) (l : PC.Word) : PC.Word :=
  match collect d.machine 10000000 l [] 0 with
  | none => l
  | some (w,_) => w.reverse

def cube (l : PC.Word) := l++l++l

def scan (d : Data) (m : Letter → PC.Word) (u : PC.Word) (l : List Letter) :=
  l.foldl (fun w i => norm d (cube w ++ cube (m i) ++ w ++ m i)) u

def changeName (d : Data) (m : Letter → PC.Word) : Name → PC.Word
  | .chain i l => scan d m (m i) l
  | .square i => m i ++ m i
  | .trivial => []

def moveWord (op : Op) (i : Letter) : PC.Word :=
  match op with
  | .cycle => [(i+1).val]
  | .delete => if i=0 then [] else [i.val]
  | .shear => if i=0 then [0,1] else [i.val]

def betaWord (y : Y) (i : Letter) : PC.Word :=
  if i=0 then [0,y.val,y.val] else [i.val]

def transformed (d : Data) (op : Op) (i : Nat) :=
  changeName d (moveWord op) (name d (four.loc i))

def difference (d : Data) (y : Y) (i : Nat) :=
  let j := three.loc i
  norm d ([j,j,j] ++ changeName d (betaWord y) (name d j))

def init (d : Data) : Layer :=
  ⟨four.deep,origins d three four,cols d three four,
    recall (memo (fun t : Letter => tab four.size (fun i => four.mask (column d four (col i t))))),
    readOp (cached (fun op => tab four.size (fun i => four.mask (transformed d op i)))),
    recall (memo (fun y : Y => tab three.size (fun i => four.mask (difference d y i))))⟩

def connect (d : Data) : Reduction := ⟨cols d four five, origins d four five⟩
def start (d : Data) := (init d).advance (connect d) five.deep

def operationOK (d : Data) : Bool :=
  [.cycle, .delete, Op.shear].all (fun op =>
    allBelow four.size (fun i => four.fits d 5 (transformed d op i))) &&
  ([0,1] : List Y).all (fun y =>
    allBelow three.size (fun i => four.fits d 5 (difference d y i)))

def inspect (d : Data) : Bool :=
  columnsOK d pairs three 3 && columnsOK d three four 5 && columnsOK d four four 5 &&
  columnsOK d four five 6 && originsOK d three four && originsOK d four five &&
  operationOK d

/-- Derive and check a prescribed number of steps, checking all proposed widths. -/
def iterate (k : Nat) (s : Layer) : Nat → Bool
  | 0 => s.deep == width (k+2)
  | m+1 =>
    let u := s.system
    let r := finish u
    let t := width (k+3)
    s.deep == width (k+2) && check s u r t && iterate (k+1) (s.advance r t) m

end Burnside.Seed
