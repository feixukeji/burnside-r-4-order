import Burnside.Faithful

/-! Proposed identity on three distinguished letters and an arbitrary
fourth element. Each correction has at least five distinguished leaves. -/
namespace Br4.Cyclic
open Burnside Burnside.Model
abbrev Signed := List (Letter × Bool)
def pos (j : Letter) : Signed := [(j,false)]
def neg (w : Signed) := w.reverse.map fun p => (p.1,!p.2)
def comm (w t : Signed) := neg w ++ neg t ++ w ++ t
def chain (j : Letter) (l : List Letter) := l.foldl (fun w i => comm w (pos i)) (pos j)
def piece (l b i : Letter) :=
  let a := pos 3
  let N := pos i ++ pos i
  [N,a,pos b,a,a].foldl comm (pos l) ++ [a,pos b,N,a,a].foldl comm (pos l)

def main := piece 1 2 0 ++ piece 2 0 1 ++ piece 0 1 2

def tails : List (List Letter) :=
  [[1, 1, 2, 3, 1, 3],
   [1, 1, 2, 3, 1, 2],
   [1, 1, 2, 2, 3, 3],
   [3, 2, 1, 2, 1],
   [3, 1, 2, 1, 2],
   [3, 1, 1, 2, 1],
   [3, 1, 0, 2, 2],
   [3, 1, 0, 1, 2],
   [3, 0, 2, 1, 2],
   [2, 3, 1, 2, 2],
   [2, 3, 1, 1, 0],
   [2, 3, 1, 0, 2],
   [2, 3, 0, 2, 1],
   [2, 3, 0, 1, 2],
   [2, 3, 0, 1, 1],
   [2, 3, 0, 1, 0],
   [2, 3, 0, 0, 1],
   [2, 2, 3, 1, 2],
   [2, 2, 3, 1, 1],
   [2, 2, 3, 0, 1],
   [2, 2, 1, 3, 2],
   [2, 2, 1, 3, 0],
   [2, 1, 3, 2, 1],
   [2, 1, 3, 2, 0],
   [2, 1, 3, 1, 2],
   [2, 1, 3, 1, 1],
   [2, 1, 3, 1, 0],
   [2, 1, 3, 0, 2],
   [2, 1, 2, 3, 2],
   [2, 1, 2, 3, 1],
   [2, 1, 2, 3, 0],
   [2, 1, 1, 3, 0],
   [2, 1, 0, 3, 2],
   [2, 1, 0, 3, 1],
   [2, 0, 3, 1, 1],
   [2, 0, 3, 1, 0],
   [2, 0, 1, 3, 2],
   [2, 0, 1, 3, 1],
   [2, 0, 1, 0, 3],
   [1, 3, 2, 2, 0],
   [1, 3, 2, 1, 2],
   [1, 3, 2, 1, 1],
   [1, 3, 2, 1, 0],
   [1, 3, 1, 2, 1],
   [1, 3, 1, 2, 0],
   [1, 3, 1, 1, 2],
   [1, 3, 0, 2, 1],
   [1, 2, 3, 2, 2],
   [1, 2, 3, 1, 1],
   [1, 2, 3, 1, 0],
   [1, 2, 3, 0, 1],
   [1, 2, 2, 3, 0],
   [1, 2, 2, 2, 3],
   [1, 2, 1, 3, 1],
   [1, 2, 1, 1, 3],
   [1, 2, 1, 0, 3],
   [1, 2, 0, 3, 0],
   [1, 2, 0, 2, 3],
   [1, 1, 3, 2, 2],
   [1, 1, 3, 2, 1],
   [1, 1, 2, 3, 2],
   [1, 1, 2, 3, 1],
   [1, 1, 2, 2, 3],
   [1, 1, 1, 2, 3],
   [1, 0, 3, 2, 2],
   [1, 0, 3, 2, 0],
   [1, 0, 3, 1, 2],
   [1, 0, 3, 0, 2],
   [1, 0, 2, 3, 2],
   [1, 0, 2, 3, 1],
   [1, 0, 2, 2, 3],
   [1, 0, 2, 0, 3],
   [1, 0, 1, 3, 2],
   [1, 0, 0, 2, 3]]

def errors := tails.flatMap (chain 0)

def admissible (l : List Letter) : Prop :=
  (∀ i ∈ l, i.val < 4) ∧ 1∈l ∧ 2∈l ∧ 3∈l ∧ 4 ≤ (l.filter (fun i => i != 3)).length

instance (l : List Letter) : Decidable (admissible l) := by unfold admissible;infer_instance

def state (w : Signed) := w.foldl (fun z u => attach data z u.1 u.2) initialState
def check (z : State) := z.h == Model.unit && alphabet.all (fun i => z.m i == 0)
def correct := check (state (main ++ neg errors))
def allowed := tails.all fun w => decide (admissible w)

end Br4.Cyclic
