import CubicParity

/-! A seven-bit parity calculation for the three increasing sublists
in the mixed comparison. At each step one new largest letter is assigned. -/
namespace Br4.Cyclic.Scan
open Scalar

abbrev State := Bool × Bool × Bool × Bool × Bool × Bool × F

def first : State → State
  | (a,b,c,d,e,f,g) => (true,b,c,d,if a then e else c,f,g)

def middle : State → State
  | (a,b,c,d,e,_,g) => (a,true,c,d,e,c,g+(if b && !a then 1 else 0))

def last : State → State
  | (a,b,c,d,_,_,g) => (a,b,true,c || d,false,false,g+(if c then 1 else 0))

def value : State → F
  | (a,b,c,d,e,f,g) => if a && b && c then 1+(if e then g else if d && f then 1 else 0) else 0

def run : ℕ → State → F
  | 0,s => value s
  | n+1,s => run n (first s)+run n (middle s)+run n (last s)

def empty : State := (false,false,false,false,false,false,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
lemma start : ∀ s, run 6 s=run 2 s := by decide +kernel

lemma period (n : ℕ) (le : 2≤n) (s : State) : run (n+4) s=run n s := by
  induction le generalizing s with
  | refl => exact start s
  | step h ih =>
    rw [Nat.succ_add,run,ih,ih,ih];rfl

theorem zero (n : ℕ) (o : n%4=2) : run n empty=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n=2
    · subst n;decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
    rw [period k (by omega)]
    exact ih k (by omega) (by omega)

end Br4.Cyclic.Scan
