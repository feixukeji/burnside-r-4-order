import ListEliminate
import Reduction

namespace Br4
open Burnside Subgroup Finset
set_option maxRecDepth 8000

/-- The fixed-support formula holds whenever the support has size ≤6
or the weight is at most seven, with no rank assumption. -/
theorem full_through_seven (s i : ℕ) (h : s ≤ 6 ∨ i < 7) :
    full s i = 2 ^ row s (i+1) := by
  by_cases sm : s ≤ 6
  · exact small_full s i sm
  by_cases lt : i+1 < s
  · rw [full_too_short _ _ lt,row_short _ _ lt,pow_zero]
  have es : s = 7 := by omega
  have ei : i = 6 := by omega
  subst s i
  rw [Lists.seventh_exact,show row 7 7 = 85 by decide]

theorem through_seven (r i : ℕ) (hi : i < 7) :
    (L (B r) (i+1)).relIndex (L (B r) i) = 2^predicted r (i+1) := by
  rw [layer_card]
  exact reconstruct_layer i r (fun s => row s (i+1))
    (fun s _ => full_through_seven s i (.inr hi))

theorem first_seven_index (r : ℕ) :
    (L (B r) 7).index = 2 ^ (∑ i ∈ range 7, predicted r (i+1)) :=
  index_sum r (fun i => predicted r (i+1)) 7 (through_seven r)

/-- The first new factor and cumulative order at rank seven. -/
theorem seven_seven :
    (L (B 7) 7).relIndex (L (B 7) 6) = 2^7561 ∧
    Nat.card (B 7 ⧸ L (B 7) 7) = 2^14036 := by
  constructor
  · rw [through_seven _ _ (by decide),show predicted 7 7 = 7561 by decide]
  · rw [←index_eq_card,first_seven_index]
    congr 1

/-- Exact arbitrary-rank polynomial for the order through weight seven. -/
def bits7 (r : ℕ) := 2*r + 8*r.choose 2 + 39*r.choose 3 + 140*r.choose 4 +
  274*r.choose 5 + 250*r.choose 6 + 85*r.choose 7

lemma poly7 (r : ℕ) : (∑ i ∈ range 7, predicted r (i+1)) = bits7 r := by
  let f := fun s => r.choose s * ∑ i ∈ range 7, row s (i+1)
  have eq : (∑ i ∈ range 7, predicted r (i+1)) = ∑ s ∈ range (r+1), f s := by
    unfold predicted binom f
    rw [sum_comm]
    simp only [mul_sum]
  have more : (∑ s ∈ range (r+1), f s) = ∑ s ∈ range 8, f s := by
    have same (k : ℕ) : (∑ s ∈ range (r+1), f s) = ∑ s ∈ range (r+1+k), f s := by
      rw [sum_range_add f (r+1) k]
      have z : ∑ i ∈ range k, f (r+1+i) = 0 := by
        apply sum_eq_zero
        intro i _
        simp [f,Nat.choose_eq_zero_of_lt (show r < r+1+i by omega)]
      rw [z,add_zero]
    rw [same 8,add_comm (r+1),sum_range_add]
    have z : ∑ i ∈ range (r+1), f (8+i) = 0 := by
      apply sum_eq_zero
      intro i _
      unfold f
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      exact row_short _ _ (by omega)
    rw [z,add_zero]
  rw [eq,more]
  have terms (s : ℕ) (hs : s < 8) :
      (∑ i ∈ range 7, row s (i+1)) = [0,2,8,39,140,274,250,85][s]?.getD 0 := by
    interval_cases s <;> decide
  unfold bits7
  have aux : (∑ s ∈ range 8, f s) =
      ∑ s ∈ range 8, r.choose s * ([0,2,8,39,140,274,250,85][s]?.getD 0) := by
    apply sum_congr rfl
    intro s hs
    unfold f
    rw [terms s (mem_range.mp hs)]
  rw [aux]
  norm_num [sum_range_succ, Nat.choose_one_right]
  ring

theorem quotient_seven (r : ℕ) : Nat.card (B r ⧸ L (B r) 7) = 2 ^ bits7 r := by
  rw [←index_eq_card,first_seven_index,poly7]

end Br4
