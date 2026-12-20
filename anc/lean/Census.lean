import Burnside.OrderTheorem
import Formulas

/-! Count precisely the selected words whose variables are all in the first
d positions. The computation follows the same retained columns as the proof
of Valid, all the way to weight 16. No ranks are read from a transcript. -/
namespace Br4
open Burnside Burnside.Binary Burnside.PC Burnside.High Burnside.Seed

def topLetter (l : List Letter) : ℕ := (l.map (fun i => i.val + 1)).foldr max 0

def bound : Name → ℕ
  | .trivial => 0
  | .square i => i.val+1
  | .chain i l => max (i.val+1) (topLetter l)

def thresholds (a : Window) (d : Data) (j : ℕ) :=
  if j < a.size then bound (name d (a.loc j)) else 0

def shift (r : Reduction) (t : ℕ → ℕ) (i : ℕ) :=
  if i < r.names.size then
    let j := get r.names i
    max (t (j/6)) ((letter j).val+1)
  else 0

def count (m : ℕ) (t : ℕ → ℕ) (d : ℕ) : ℕ :=
  ((List.range m).filter fun j => decide (t j ≤ d)).length

def agreed (n m : ℕ) (t : ℕ → ℕ) : Bool :=
  m == width n && allBelow 7 (fun d => count m t d == predicted d (n+3))

def walk (k : ℕ) (s : Layer) (t : ℕ → ℕ) : ℕ → Bool
  | 0 => agreed (k+2) s.deep t
  | l+1 =>
    let r := finish s.system
    agreed (k+2) s.deep t && walk (k+1) (s.advance r (width (k+3))) (shift r t) l

def census (d : Data) : Bool :=
  agreed 0 w3.size (thresholds w3 d) &&
  agreed 1 w4.size (thresholds w4 d) &&
  agreed 2 w5.size (thresholds w5 d) &&
  walk 1 (start d) (thresholds five d) 10

def census6 := census input.1

end Br4
