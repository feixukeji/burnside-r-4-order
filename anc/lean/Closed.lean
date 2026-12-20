import Pell

/-! Real-valued closed form. No rounding, asymptotic estimate or
positivity assumption on a numerical square-root approximation. -/
namespace Br4
open Finset
set_option maxHeartbeats 1600000

lemma radical_sum (r : ℕ) :
    (∑ s ∈ range (r+1), (r.choose s : ℝ) * (↑(pell (2*s)/2 : ℕ) : ℝ)) =
      ((4+2*root)^r - (4-2*root)^r)/(4*root) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) root_pos.ne')).mpr
  rw [sum_mul]
  have aux (s : ℕ) :
      (r.choose s : ℝ) * (↑(pell (2*s)/2 : ℕ) : ℝ) * (4*root) =
      (r.choose s : ℝ)*((1+root)^2)^s - (r.choose s : ℝ)*((1-root)^2)^s := by
    have hp := congrArg (Nat.cast (R:=ℝ)) (even_pell s)
    push_cast at hp
    rw [←pow_mul,←pow_mul,←mul_sub,←pell_formula,←hp]
    ring
  simp only [aux,sum_sub_distrib,shift_power]
  rw [show 1+(1+root)^2 = 4+2*root by linarith [root_sq],
      show 1+(1-root)^2 = 4-2*root by linarith [root_sq]]

lemma support_cast (s : ℕ) :
    (supportTotal s : ℝ) = (↑(pell (2*s)/2 : ℕ) : ℝ) + 2*s - 1 +
      (if s = 0 then 1 else 0) - (if s = 2 then 1 else 0) -
      (if s = 3 then 1 else 0) - (if s = 4 then 1 else 0) := by
  by_cases h : s ≤ 4
  · interval_cases s <;> norm_num [supportTotal,pell,pellPair]
  rw [supportTotal,if_neg (by omega : s ≠ 0),if_neg (by omega : ¬(2 ≤ s ∧ s ≤ 4))]
  simp only [Nat.sub_zero,Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ 2*s),
    Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  split_ifs <;> first | omega | ring

lemma spike (r a : ℕ) :
    (∑ s ∈ range (r+1), (r.choose s : ℝ) * (if s = a then 1 else 0)) = r.choose a := by
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range]
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < a),Nat.cast_zero]

lemma linear_sum (r : ℕ) :
    (∑ s ∈ range (r+1), (r.choose s : ℝ)*(2*s)) = r*(2:ℝ)^r := by
  have h := congrArg (Nat.cast (R:=ℝ)) (Nat.sum_range_mul_choose r)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [show (fun s : ℕ => (r.choose s : ℝ)*(2*s)) =
      (fun s : ℕ => 2*(s*(r.choose s : ℝ))) from funext fun s => by ring,←mul_sum,h]
  cases r with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel,pow_succ]; ring

theorem exponent_closed (r : ℕ) : (exponent r : ℝ) = closed r := by
  have c := congrArg (Nat.cast (R:=ℝ)) (Nat.sum_range_choose r)
  simp only [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] at c
  unfold exponent binom
  simp only [Nat.cast_sum,Nat.cast_mul,support_cast,mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib,spike,radical_sum,linear_sum,mul_one,c,
    Nat.choose_zero_right,Nat.cast_one]
  unfold closed root
  ring
end Br4
