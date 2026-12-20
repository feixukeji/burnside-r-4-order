import FinalBound

namespace Br4
open Burnside Subgroup Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem full_through_eight (s i : ℕ) (h : s ≤ 6 ∨ i < 8) :
    full s i = 2 ^ row s (i+1) := by
  by_cases h7 : s ≤ 6 ∨ i < 7
  · exact full_through_seven _ _ h7
  obtain rfl : i = 7 := by omega
  by_cases e : s = 7
  · subst s
    rw [Odd.exact600,show row 7 (7+1) = 600 by decide]
  exact eighth_known _ e

theorem through_eight (r i : ℕ) (hi : i < 8) :
    (L (B r) (i+1)).relIndex (L (B r) i) = 2^predicted r (i+1) := by
  rw [layer_card]
  exact reconstruct_layer i r (fun s => row s (i+1))
    (fun s _ => full_through_eight s i (.inr hi))

theorem first_eight_index (r : ℕ) :
    (L (B r) 8).index = 2 ^ (∑ i ∈ range 8, predicted r (i+1)) :=
  index_sum r (fun i => predicted r (i+1)) 8 (through_eight r)

def eighth (r : ℕ) := 40*r.choose 4 + 264*r.choose 5 + 621*r.choose 6 +
    600*r.choose 7 + 204*r.choose 8

def bits8 (r : ℕ) := 2*r + 8*r.choose 2 + 39*r.choose 3 + 180*r.choose 4 +
    538*r.choose 5 + 871*r.choose 6 + 685*r.choose 7 + 204*r.choose 8

lemma eighth_poly (r : ℕ) : predicted r 8 = eighth r := by
  let f := fun s => r.choose s * row s 8
  have e : predicted r 8 = ∑ s ∈ range 9, f s := by
    have a : predicted r 8 = ∑ s ∈ range (r+1+9), f s := by
      rw [sum_range_add f (r+1) 9]
      have z : ∑ i ∈ range 9, f (r+1+i) = 0 := by
        apply sum_eq_zero
        intro i _
        simp [f,Nat.choose_eq_zero_of_lt (show r < r+1+i by omega)]
      rw [z,add_zero];rfl
    rw [a,add_comm (r+1),sum_range_add]
    have z : ∑ i ∈ range (r+1), f (9+i) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [show f (9+i) = r.choose (9+i) * row (9+i) 8 from rfl,
          row_short _ _ (by omega),mul_zero]
    rw [z,add_zero]
  have sizes (s) (hs : s < 9) :
      row s 8 = [0,0,0,0,40,264,621,600,204][s]?.getD 0 := by
    interval_cases s <;> decide
  have g : ∑ s ∈ range 9, f s =
      ∑ s ∈ range 9, r.choose s * ([0,0,0,0,40,264,621,600,204][s]?.getD 0) := by
    apply sum_congr rfl
    intro s hs
    unfold f
    rw [sizes s (mem_range.mp hs)]
  rw [e,g]
  norm_num [eighth,sum_range_succ]
  ring

theorem factor_eight (r : ℕ) :
    (L (B r) 8).relIndex (L (B r) 7) = 2 ^ eighth r :=
  (eighth_iff.mpr Odd.upper600 r).trans (congrArg (fun n => 2^n) (eighth_poly r))

lemma poly8 (r : ℕ) : (∑ i ∈ range 8, predicted r (i+1)) = bits8 r := by
  rw [sum_range_succ,poly7,eighth_poly]
  unfold bits7 bits8 eighth
  ring

theorem quotient_eight (r : ℕ) :
    Nat.card (B r ⧸ L (B r) 8) = 2 ^ bits8 r := by
  rw [←index_eq_card,first_eight_index,poly8]

theorem values8 : Nat.card (B 7 ⧸ L (B 7) 8) = 2 ^ 25927 ∧
    Nat.card (B 8 ⧸ L (B 8) 8) = 2 ^ 75224 := by
  rw [quotient_eight,quotient_eight,show bits8 7 = 25927 by decide,show bits8 8 = 75224 by decide]
  exact ⟨rfl,rfl⟩

end Br4
