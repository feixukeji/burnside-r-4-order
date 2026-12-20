import StarLift
import StarRun

namespace Br4.Star
open Burnside Subgroup
attribute [local irreducible] PC.input

theorem verified : testWord ∈ L (B 6) 8 := certify baseData Seed.propagated replay

variable {A : Type*} [Group A] {a u v : A} {p i : ℕ}

/-- Direct replacement for the elementary-bracket case of the reduction
in Proposition 27. The congruence is in the group before reducing by Y. -/
theorem insertion (e : ExpFour A) (ha : a ∈ L A p) (b c l d f : A) :
    expression (bracket (bracket a b) c) l (bracket d f) ∈ L A (8+p) :=
  move verified e ha b c l d f

def append (u : A) (tail : List A) := tail.foldl bracket u

lemma append_mem (hu : u ∈ L A i) (tail : List A) :
    append u tail ∈ L A (i+tail.length) := by
  induction tail generalizing u i with
  | nil => exact hu
  | cons t tail ih =>
    rw [List.length_cons,show i+(tail.length+1)=i+1+tail.length by omega]
    exact ih (next_mem hu t)

lemma append_congr (h : q i u = q i v) (tail : List A) :
    q (i+tail.length) (append u tail) = q (i+tail.length) (append v tail) := by
  induction tail generalizing u v i with
  | nil => exact h
  | cons t tail ih =>
    rw [List.length_cons,show i+(tail.length+1)=i+1+tail.length by omega]
    exact ih (q_br_left (k:=i+1) h (all_zero t) le_rfl)

/-- Linearity of the operation of appending a tail on an actual
two-factor section. The starting weight is i+2. -/
lemma append_mul (hu : u ∈ L A (i+1)) (hv : v ∈ L A (i+1)) (t : List A) :
    q (i+3+t.length) (append (u*v) t) =
    q (i+3+t.length) (append u t) * q (i+3+t.length) (append v t) := by
  induction t generalizing u v i with
  | nil => exact map_mul _ _ _
  | cons x t ih =>
    have e : q (i+4) (bracket (u*v) x) = q (i+4) (bracket u x * bracket v x) := by
      rw [br_mul,map_mul,map_mul,map_mul,map_inv,
          (q_comm hv (next_mem hu x) (by omega)).inv_mul_cancel,map_mul]
    rw [List.length_cons,show i+3+(t.length+1)=i+4+t.length by omega]
    exact (append_congr e t).trans (ih (next_mem hu x) (next_mem hv x))

theorem insertion_with_tail (e : ExpFour A) (ha : a ∈ L A p) (b c l d f : A) (t : List A) :
    let P := bracket (bracket a b) c
    let H := bracket d f
    append (bracket (bracket (bracket P H) l) l) t *
    append (bracket (bracket (bracket P l) H) l) t *
    append (bracket (bracket (bracket P l) l) H) t ∈ L A (p+8+t.length) := by
  let P := bracket (bracket a b) c
  let H := bracket d f
  have hp : P ∈ L A (p+2) := next_mem (next_mem ha b) c
  have hh : H ∈ L A 1 := br_base _ _
  have x := next_mem (next_mem (br_weight hp hh) l) l
  have y := next_mem (br_weight (next_mem hp l) hh) l
  have z := br_weight (next_mem (next_mem hp l) l) hh
  have h := append_mem (insertion e ha b c l d f) t
  rw [Nat.add_comm 8 p] at h
  change append (expression P l H) t ∈ L A (p+8+t.length) at h
  rw [← q_kill,expression,append_mul (i:=p+5) ((L A _).mul_mem x y) z,
      append_mul (i:=p+5) x y] at h
  dsimp only
  rw [←q_kill,map_mul,map_mul]
  exact h
end Br4.Star
