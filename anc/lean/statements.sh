#!/usr/bin/env bash
# Called by check.sh with the two build directories on LEAN_PATH.
set -eu -o pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?run check.sh audit}"
lean -DwarningAsError=true --stdin <<'LEAN'
import AllSeedsNumbers
open Br4 Finset
local notation "G₄" => fun d : ℕ => PresentedGroup
  (Set.range (fun w : FreeGroup (Fin d) => w ^ 4))
local instance (d : ℕ) : Group.IsNilpotent (G₄ d) :=
  inferInstanceAs (Group.IsNilpotent (Burnside.B d))

example : ∀ q, 9 ≤ q → q % 2 = 1 → Br4.Face.Seed q := Br4.Face.all_seeds
example : ∀ r, Br4.Polar.FaceEquations r := Br4.Polar.all_faces

example (r : ℕ) :
    Nat.card (G₄ r) = 2 ^ exponent r ∧
    (exponent r : ℝ) =
      ((4 + 2*Real.sqrt 2)^r - (4 - 2*Real.sqrt 2)^r)/(4*Real.sqrt 2)
      + ((r:ℝ)-1)*2^r + 1 - (r.choose 2:ℝ) - (r.choose 3:ℝ) - (r.choose 4:ℝ) :=
  Br4.all_order r

example (r i : ℕ) :
    (lowerCentralSeries (G₄ r) (i+1)).relIndex
      (lowerCentralSeries (G₄ r) i) =
    2 ^ (∑ s ∈ range (r+1), r.choose s * Br4.row s (i+1)) :=
  Br4.all_factors r i

example (r : ℕ) (h : 7 ≤ r) : Group.nilpotencyClass (G₄ r) = 3*r-2 :=
  Br4.all_nilpotency r h

set_option exponentiation.threshold 7000000 in
example : Nat.card (G₄ 7) = 2^123046 ∧ Nat.card (G₄ 8) = 2^837223 ∧
    Nat.card (G₄ 9) = 2^5709579 := Br4.orders_789

example : Group.nilpotencyClass (G₄ 7)=19 ∧ Group.nilpotencyClass (G₄ 8)=22 ∧
    Group.nilpotencyClass (G₄ 9)=25 := Br4.classes_789
LEAN
echo 'Unconditional statements checked against the fourth-power presentation.'
