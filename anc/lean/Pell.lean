import Mathlib.Tactic.IntervalCases
import Formulas

namespace Br4
open Finset
set_option maxHeartbeats 1600000

lemma pell_step (n : ℕ) : pell (n+2) = 2 * pell (n+1) + pell n := rfl

lemma pell_mod (n : ℕ) : pell n % 2 = n % 2 := by
  induction n using Nat.twoStepInduction with
  | zero | one => rfl
  | more n a _ => rw [pell_step]; omega

lemma pell_ge (n : ℕ) (h : 2 ≤ n) : 2 ≤ pell n := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    cases n with
    | zero => omega
    | succ n => rw [pell_step]; omega

lemma even_pell (n : ℕ) : 2 * (pell (2*n) / 2) = pell (2*n) := by
  have := pell_mod (2*n)
  omega

def ordinaryH (m d : ℕ) : ℕ :=
  if m = 0 ∨ m = 2 then 0
  else if 4 ≤ m ∧ m % 2 = 0 then m.choose d
  else (m-1).choose d

lemma adjust (m k : ℕ) (hs : 5 ≤ m+k) :
    (∑ d ∈ range (m+1), H m d k) = ∑ d ∈ range (m+1), ordinaryH m d := by
  by_cases hk : k = 0
  · subst k
    have hm : 5 ≤ m := by omega
    have h0 : m ≠ 0 := by omega
    have h2 : m ≠ 2 := by omega
    by_cases h : m % 4 = 1
    · have ho : m % 2 ≠ 0 := by omega
      obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
      rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
      simp [H,ordinaryH,h,ho,h2,defect,add_assoc]
    · have hm' : 6 ≤ m := by omega
      apply sum_congr rfl
      intro d _
      by_cases hd : d = 0
      · subst d
        simp [H,ordinaryH,h0,h2,defect,hm',h]
      · simp [H,ordinaryH,h,hd]
  · apply sum_congr rfl
    intro d _
    simp [H,ordinaryH,hk]

lemma profile_sum (m k : ℕ) (hs : 5 ≤ m+k) :
    2 * (∑ d ∈ range (m+1), piece m d k) = 2^m * pell m := by
  simp only [piece,sum_add_distrib,←sum_mul,Nat.sum_range_choose,adjust _ _ hs]
  by_cases h : m < 3
  · interval_cases m <;> decide
  have ge := pell_ge m (by omega)
  have par := pell_mod m
  have h0 : m ≠ 0 := by omega
  have h2 : m ≠ 2 := by omega
  by_cases even : m % 2 = 0
  · have he : 4 ≤ m := by omega
    simp only [ordinaryH,h0,h2,he,even,or_self,if_false,and_self,if_true,Nat.sum_range_choose]
    have hb : pell m = 2 * b m + 2 := by
      simp only [b,if_neg (by omega : ¬m ≤ 1),if_neg h2]
      omega
    rw [hb]
    ring
  · have odd : m % 2 = 1 := by omega
    simp only [ordinaryH,h0,h2,even,or_self,if_false,and_false]
    have hb : pell m = 2 * b m + 1 := by
      simp only [b,if_neg (by omega : ¬m ≤ 1),if_neg h2]
      omega
    rw [hb,sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : m-1 < m),add_zero]
    obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
    rw [Nat.add_sub_cancel,Nat.sum_range_choose,pow_succ]
    ring

noncomputable def root := Real.sqrt 2
lemma root_sq : root^2 = 2 := Real.sq_sqrt (by norm_num)
lemma root_pos : 0 < root := Real.sqrt_pos_of_pos (by norm_num)

lemma pell_formula (n : ℕ) : 2*root*(pell n : ℝ) = (1+root)^n - (1-root)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [show pell 0 = 0 from rfl]
  | one => rw [show pell 1 = 1 from rfl]; push_cast; ring
  | more n ih ih' =>
    have recur (x : ℝ) (h : x^2 = 2*x+1) : x^(n+2) = 2*x^(n+1)+x^n := by
      rw [pow_add,h,pow_succ x n]; ring
    rw [pell_step,recur (1+root) (by linarith [root_sq]),
        recur (1-root) (by linarith [root_sq])]
    push_cast
    linarith

lemma shift_power (r : ℕ) (a : ℝ) :
    (∑ j ∈ range (r+1), (r.choose j : ℝ) * a^j) = (1+a)^r := by
  rw [add_comm (1 : ℝ),add_pow]
  simp only [one_pow,mul_one,mul_comm]

lemma doubled_binom (s : ℕ) :
    (∑ m ∈ range (s+1), s.choose m * (2^m * pell m)) = pell (2*s) := by
  apply Nat.cast_injective (R:=ℝ)
  apply mul_left_cancel₀ (show (2:ℝ)*root ≠ 0 from mul_ne_zero (by norm_num) root_pos.ne')
  rw [pell_formula, Nat.cast_sum,mul_sum]
  have eq (m : ℕ) :
      2*root*((s.choose m * (2^m * pell m) : ℕ) : ℝ) =
      (s.choose m : ℝ)*(2*(1+root))^m - (s.choose m : ℝ)*(2*(1-root))^m := by
    push_cast
    rw [mul_pow,mul_pow]
    calc
      _ = (s.choose m : ℝ)*2^m * (2*root*(pell m : ℝ)) := by ring
      _ = _ := by rw [pell_formula]; ring
  simp only [eq,sum_sub_distrib,shift_power]
  rw [pow_mul,pow_mul (1-root)]
  rw [show (1+root)^2 = 1+2*(1+root) by linarith [root_sq],
      show (1-root)^2 = 1+2*(1-root) by linarith [root_sq]]

end Br4
