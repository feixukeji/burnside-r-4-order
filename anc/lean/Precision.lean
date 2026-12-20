import Substitution
import Identities

namespace Br4
open Burnside Subgroup Finset

variable {A : Type*} [Group A] {p h : ℕ}

def E (a b c z : A) :=
  bracket (bracket (bracket (bracket (bracket a b) c) z) z) z

def testWord : B 4 := E (x 0) (x 1) (x 2) (x 3)

lemma testWord_full : testWord ∈ joint 4 := by
  intro j hj
  have z (a : B 4) : bracket 1 a = 1 := by simp [bracket]
  have t (a : B 4) : bracket a 1 = 1 := by simp [bracket]
  simp only [testWord,E,erase,br_map,subst_x]
  interval_cases j <;> simp (config := {decide := true}) only [if_true,if_false,z,t]

def args (a b c z : A) (i : Fin 4) : A :=
  if i=0 then a else if i=1 then b else if i=2 then c else z

def extra (p j : ℕ) := if j=0 then p else 0

lemma args_at (e : ExpFour A) (a b c z : A) :
    lift e (args a b c z) testWord = E a b c z := by
  simp only [testWord,E,br_map,lift_x]
  rfl

lemma args_weight (e : ExpFour A) {a : A} (ha : a ∈ L A p) (b c z : A) :
    hasWeights (extra p) (lift e (args a b c z)) := by
  intro j
  rw [lift_x]
  by_cases h : j = 0
  · subst j; exact ha
  · rw [extra,if_neg (show j.val ≠ 0 by omega)]
    exact mem_top _

/-- Lemma 11, the deeper expression after grouping a prefix of length p+1. -/
theorem deep_prefix (e : ExpFour A) {a : A} (ha : a ∈ L A p) (b c z : A) :
    E a b c z ∈ L A (7+p) := by
  have de : testWord ∈ L (B 4) 7 := Laws.engel (law 4) _ _ _ _
  have w := weighted (args_weight e ha b c z) testWord_full de
  rw [args_at, show (∑ j ∈ range 4, extra p j) = p by simp [extra]] at w
  exact w

/-- The change used at the start of Proposition 27. With |P|=p+3 and
|H|=h+1 and |P|+|H|=q-1 this is equality modulo γ_(q+3). -/
theorem change_prefix (e : ExpFour A) {a H : A} (ha : a ∈ L A p) (hH : H ∈ L A h)
    (b c z : A) :
    q (7+p+h) (E a b c (z*H)) = q (7+p+h) (E a b c z) := by
  have de : testWord ∈ L (B 4) 7 := Laws.engel (law 4) _ _ _ _
  have cng (j : Fin 4) :
      q (extra p j.val + h) (lift e (args a b c (z*H)) (x j)) =
      q (extra p j.val + h) (lift e (args a b c z) (x j)) := by
    rw [lift_x,lift_x]
    by_cases hz : j.val = 0
    · have h0 : j=0 := by omega
      subst j; rfl
    rw [extra,if_neg hz,zero_add]
    unfold args
    split_ifs <;> first | rfl | rw [map_mul,q_kill.mpr hH,mul_one]
  have w := weighted_change (args_weight e ha b c (z*H)) (args_weight e ha b c z)
    cng testWord_full de
  rw [args_at,args_at,show (∑ j ∈ range 4, extra p j) = p by simp [extra]] at w
  exact w

end Br4
