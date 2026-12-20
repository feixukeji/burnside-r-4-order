import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Sqrt

/-! Equation (1), indexed by the ordinary weight n. The empty support has
zero contribution. Natural subtraction is used only for nonnegative values. -/
namespace Br4
open Finset

def pellPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n+1 => let (a,b) := pellPair n; (b,2*b+a)

def pell (n : ℕ) := (pellPair n).1
def b (m : ℕ) := if m ≤ 1 then 0 else if m = 2 then 1 else (pell m + 1) / 2 - 1
def defect (m : ℕ) := if 6 ≤ m ∧ m % 4 ≠ 1 then 1 else 0

def H (m d k : ℕ) :=
  if k+d = 0 then defect m
  else if m = 0 ∨ m = 2 then 0
  else if 4 ≤ m ∧ m % 2 = 0 then m.choose d
  else if k = 0 ∧ d = 1 ∧ m % 4 = 1 then m
  else (m-1).choose d

def piece (m d k : ℕ) := m.choose d * b m + H m d k

def row (s n : ℕ) : ℕ :=
  if s = 0 then 0
  else if s = 1 then if n = 1 then 2 else 0
  else if s = 2 then [0,0,1,2,3,2][n]?.getD 0
  else if s = 3 then [0,0,0,2,8,15,8,6][n]?.getD 0
  else
    (if n = s+1 then s-1 else 0) + (if n = s+2 then s else 0) +
    ∑ m ∈ range (s+1), s.choose m *
      ∑ d ∈ range (m+1), if n = 3*(s-m)+m+d then piece m d (s-m) else 0

def binom (f : ℕ → ℕ) (n : ℕ) := ∑ k ∈ range (n+1), n.choose k * f k

def predicted (r n : ℕ) := binom (fun s => row s n) r

def supportTotal (s : ℕ) : ℕ :=
  if s = 0 then 0 else pell (2*s) / 2 + (2*s-1) - (if 2 ≤ s ∧ s ≤ 4 then 1 else 0)

def exponent (r : ℕ) : ℕ := binom supportTotal r

noncomputable def closed (r : ℕ) : ℝ :=
  ((4+2*Real.sqrt 2)^r - (4-2*Real.sqrt 2)^r) / (4*Real.sqrt 2) +
  ((r : ℝ) - 1)*2^r + 1 - (r.choose 2 : ℝ) - (r.choose 3 : ℝ) - (r.choose 4 : ℝ)

end Br4
