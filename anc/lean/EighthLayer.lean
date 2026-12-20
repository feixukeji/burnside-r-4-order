import CertifiedCounts
import EightExact

namespace Br4
open Burnside Finset
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

/-- At weight 8 isolate the seven-letter part, evaluated later in FinalBound.
It has an unconditional lower bound of 600 bits. -/
theorem eighth_lower_seven : 2^600 ≤ full 7 7 := seven_support_lower 7

theorem eighth_known (s : ℕ) (h : s ≠ 7) :
    full s 7 = 2^row s 8 := by
  by_cases small : s ≤ 6
  · exact small_full _ _ small
  by_cases eq : s = 8
  · subst s; rw [Eight.exact_eight,show row 8 8 = 204 by decide]
  have lt : 8 < s := by omega
  rw [full_too_short _ _ lt,row_short _ _ lt,pow_zero]

/-- In particular, any shortfall in a proposed upper bound for this
factor has to be accounted for entirely on support seven. -/
theorem eighth_formula (r : ℕ) :
    (L (B r) 8).relIndex (L (B r) 7) =
      (full 7 7)^(r.choose 7) *
        2^(binom (fun s => if s=7 then 0 else row s 8) r) := by
  let f := fun s => full s 7
  have part (k n : ℕ) :
      mass (k+n) 7 k = ∏ i ∈ range (n+1), f (k+i) ^ n.choose i := by
    induction n generalizing k with
    | zero => simp [f,full]
    | succ n ih =>
      rw [←Nat.add_assoc,mass_step 7 k (by omega),add_right_comm k n 1,
          ih (k+1),ih k,prod_range_succ' (n:=n+1)]
      simp only [Nat.choose_succ_succ',pow_add,prod_mul_distrib]
      have aux :
          (∏ i ∈ range (n+1), f (k+(i+1)) ^ n.choose (i+1)) *
            f (k+0) ^ (n+1).choose 0 =
          ∏ i ∈ range (n+1), f (k+i) ^ n.choose i := by
        rw [prod_range_succ' (fun i => f (k+i) ^ n.choose i) n,
            prod_range_succ (fun i => f (k+(i+1)) ^ n.choose (i+1)) n]
        simp
      rw [mul_assoc,aux]
      simp only [show (fun j => f (k+1+j) ^ n.choose j) =
          (fun j => f (k+(j+1)) ^ n.choose j) from by
        funext j;rw [show k+1+j=k+(j+1) by omega]]
  have e := part 0 r
  simp only [zero_add,mass_zero] at e
  rw [layer_card,e,binom,←prod_pow_eq_pow_sum]
  let g := fun i => if i=7 then full 7 7 ^ r.choose 7 else 1
  have gv : ∏ i ∈ range (r+1), g i = full 7 7 ^ r.choose 7 := by
    rw [prod_eq_single 7]
    · simp [g]
    · intro i _ h; simp [g,h]
    · intro h
      rw [mem_range] at h
      simp [g,Nat.choose_eq_zero_of_lt (show r < 7 by omega)]
  rw [←gv,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases eq : i=7
  · simp [g,f,eq]
  · simp only [f,g,if_neg eq,eighth_known i eq,one_mul,←pow_mul,Nat.mul_comm]

theorem eighth_lower (r : ℕ) :
    2^predicted r 8 ≤ (L (B r) 8).relIndex (L (B r) 7) := by
  have e : predicted r 8 = r.choose 7 * 600 +
      binom (fun s => if s=7 then 0 else row s 8) r := by
    have z : ∑ s ∈ range (r+1), (if s=7 then r.choose 7 * 600 else 0) = r.choose 7 * 600 := by
      simp only [sum_ite_eq',mem_range]
      split
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega),zero_mul]
    rw [predicted,binom,binom,←z,←sum_add_distrib]
    apply sum_congr rfl
    intro s _
    by_cases h : s=7
    · subst s; simp [show row 7 8 = 600 by decide]
    · simp [h]
  rw [e,eighth_formula,pow_add,Nat.mul_comm _ 600,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left eighth_lower_seven _)

theorem eighth_iff :
    (∀ r, (L (B r) 8).relIndex (L (B r) 7) = 2^predicted r 8) ↔
      full 7 7 ≤ 2^600 := by
  constructor
  · intro h
    have e := recover (fun s => row s 8) 7 7
      (fun r _ => (layer_card _ _ _).symm.trans (h r)) 7 le_rfl
    change full 7 7 = 2^row 7 8 at e
    rw [e,show row 7 8 = 600 by decide]
  · intro h r
    rw [layer_card]
    apply reconstruct_layer
    intro s _
    by_cases eq : s=7
    · subst s
      rw [show row 7 8 = 600 by decide]
      exact le_antisymm h eighth_lower_seven
    · exact eighth_known _ eq
end Br4
