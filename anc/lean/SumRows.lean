import Pell
import Small

namespace Br4
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

lemma aggregate (s : ℕ) (hs : 5 ≤ s) :
    (∑ m ∈ range (s+1), s.choose m * ∑ d ∈ range (m+1), piece m d (s-m)) =
      pell (2*s) / 2 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [even_pell,←doubled_binom, mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [mem_range] at hm
  rw [mul_left_comm,profile_sum m (s-m) (by omega)]

lemma at_one_weight (N a z : ℕ) (ha : a ≤ N) :
    (∑ n ∈ range (N+1), if n = a then z else 0) = z := by
  rw [sum_ite_eq' _ a (fun _ => z), if_pos (mem_range.mpr (by omega))]

lemma sum_row (s : ℕ) : (∑ n ∈ range (3*s+1), row s n) = supportTotal s := by
  by_cases small : s < 5
  · interval_cases s <;> decide
  have big (n : ℕ) : row s n =
      (if n = s+1 then s-1 else 0) + (if n = s+2 then s else 0) +
      ∑ m ∈ range (s+1), s.choose m *
        ∑ d ∈ range (m+1), if n = 3*(s-m)+m+d then piece m d (s-m) else 0 := by
    unfold row
    split_ifs <;> first | rfl | omega
  simp only [big,sum_add_distrib]
  rw [at_one_weight _ (s+1) _ (by omega),at_one_weight _ (s+2) _ (by omega)]
  have all :
      (∑ n ∈ range (3*s+1), ∑ m ∈ range (s+1), s.choose m *
        ∑ d ∈ range (m+1), if n = 3*(s-m)+m+d then piece m d (s-m) else 0) =
      pell (2*s) / 2 := by
    rw [sum_comm,← aggregate s (by omega)]
    apply sum_congr rfl
    intro m hm
    rw [mem_range] at hm
    rw [←mul_sum, sum_comm]
    congr 1
    apply sum_congr rfl
    intro d hd
    rw [mem_range] at hd
    exact at_one_weight _ _ _ (by omega)
  rw [all,supportTotal,if_neg (by omega : s ≠ 0),if_neg (by omega : ¬(2 ≤ s ∧ s ≤ 4))]
  omega

lemma row_zero (s : ℕ) : row s 0 = 0 := by
  rcases s with _|_|_|_|s
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [row]
    intro i hi
    right
    intro j hj h
    omega

lemma sum_row_padded (s N : ℕ) (h : 3*s ≤ N) :
    (∑ i ∈ range N, row s (i+1)) = supportTotal s := by
  have eq := sum_range_add_sum_Ico (row s) (Nat.succ_le_succ h)
  have z : (∑ n ∈ Ico (3*s+1) (N+1), row s n) = 0 :=
    sum_eq_zero (fun n hn => row_high s n (mem_Ico.mp hn).1)
  rw [sum_row,z,add_zero,sum_range_succ',row_zero,add_zero] at eq
  exact eq.symm

theorem sum_predicted (r : ℕ) :
    (∑ i ∈ range (3*r), predicted r (i+1)) = exponent r := by
  unfold predicted exponent binom
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [mem_range] at hs
  dsimp only
  rw [← mul_sum,sum_row_padded _ _ (by omega)]
end Br4
