import Burnside.OrderTheorem

/-! Six-generator test for the two-factor lift in Proposition 27.
The initial windows have their deep coordinates first. Mask j represents
the prefix with j further copies of l, corrected for inverse conjugation. -/
namespace Br4.Star
open Burnside Burnside.High Burnside.PC Burnside.Binary Burnside.Seed

def push (s : Layer) (v : ℕ) (i : Letter) := act (get s.M) (High.app v i)
def pair (s t : Layer) (v : ℕ) :=
  push t (push s v 5) 4 ^^^ push t (push s v 4) 5

def seed0 := bit 282 ^^^ bit 15 ^^^ bit 16
def seed1 := bit 833 ^^^ bit 78 ^^^ bit 79
def seed2 := bit 1526 ^^^ bit 248 ^^^ bit 249

def named (d : Data) : Prop :=
  name d (three.loc 282) = Name.chain 1 [0,2] ∧
  name d (three.loc 15) = Name.chain 1 [0,2,4] ∧
  name d (three.loc 16) = Name.chain 1 [0,2,5] ∧
  name d (four.loc 833) = Name.chain 1 [0,2,3] ∧
  name d (four.loc 78) = Name.chain 1 [0,2,3,4] ∧
  name d (four.loc 79) = Name.chain 1 [0,2,3,5] ∧
  name d (five.loc 1526) = Name.chain 1 [0,2,3,3] ∧
  name d (five.loc 248) = Name.chain 1 [0,2,3,3,4] ∧
  name d (five.loc 249) = Name.chain 1 [0,2,3,3,5]

instance (d : Data) : Decidable (named d) := by unfold named; infer_instance

def readings (s4 s5 s6 s7 : Layer) :=
  (push s7 (push s6 (pair s4 s5 seed0) 3) 3,
   push s7 (pair s5 s6 seed1) 3,
   pair s6 s7 seed2)

def next (k : ℕ) (s : Layer) := s.advance (finish s.system) (width (k+3))

def test (d : Data) : Bool :=
  let s4 := init d
  let s5 := start d
  let s6 := next 1 s5
  let s7 := next 2 s6
  let (a,b,c) := readings s4 s5 s6 s7
  decide (named d) && (a ^^^ b ^^^ c == 0)

def checkedStar := test input.1
end Br4.Star
