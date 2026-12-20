import AllSignals

/-! The full lower bound in the manuscript, for every rank and every lower central factor. No face equation is needed. -/
namespace Br4
open Burnside Subgroup Finset
noncomputable section
variable {s i : ℕ}
set_option maxHeartbeats 1100000

namespace Polar

theorem collective_lower (hs : 5≤s) (lo : s < i+1) (h : 4≤ i) :
    2^aggregate s (i+1) hidden ≤ Nat.card (collective s h) := by
  rw [←basis_card lo h (NextMark.all_signals hs lo h)]
  exact card_le_of_le (candidate_sub hs h)

theorem repeated_lower (hs : 5≤s) (lo : s < i+1) (hi : i+1<3*s) :
    2^row s (i+1) ≤ full s i := by
  have h : 4≤ i := by omega
  rw [path_formula hs h,row_split (by omega),pow_add,pow_add,←prod_pow_eq_pow_sum]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ (collective_lower hs lo h))
  exact prod_le_prod' (fun p k => (repeated_exact hs lo hi h p ((in_bounded p).mp k)).ge)

end Polar

theorem all_rows_lower (s i : ℕ) : 2^row s (i+1) ≤ full s i := by
  by_cases sm : s≤6
  · exact (small_full s i sm).ge
  rcases lt_trichotomy s (i+1) with lt|eq|gt
  · by_cases g : i+1<3*s
    · exact Polar.repeated_lower (by omega) lt g
    rw [top_zero _ _ (by omega) (by omega),pow_zero];exact Nat.card_pos
  · subst s;exact (diagonal_exact i).ge
  rw [row_short s _ gt,pow_zero];exact Nat.card_pos

theorem all_support_lower (s : ℕ) : 2^supportTotal s ≤ Nat.card (joint s) := by
  rw [←sum_row_padded s (3*s) le_rfl]
  exact joint_lower s (3*s) _ (fun _ _ => all_rows_lower s _)

theorem all_order_lower (r : ℕ) :
    2^exponent r ≤ Nat.card (B r) ∧ (exponent r : ℝ)=closed r :=
  ⟨total_lower supportTotal r (fun s _ => all_support_lower s),exponent_closed r⟩

lemma mass_lower (i k n : ℕ) :
    2^binom (fun j => row (k+j) (i+1)) n ≤ mass (k+n) i k := by
  induction n generalizing k with
  | zero => simpa [binom,full] using all_rows_lower k i
  | succ n ih =>
    rw [←Nat.add_assoc,mass_step i k (by omega),binom_succ,pow_add,add_right_comm k n 1,
      show (fun j => row (k+(j+1)) (i+1))=(fun j => row (k+1+j) (i+1)) from
        funext fun j => congrArg (fun s => row s (i+1)) (by omega)]
    exact Nat.mul_le_mul (ih _) (ih _)

theorem all_factors_lower (r i : ℕ) :
    2^predicted r (i+1) ≤ (L (B r) (i+1)).relIndex (L (B r) i) := by
  rw [layer_card]
  simpa only [zero_add,mass_zero] using mass_lower i 0 r

set_option exponentiation.threshold 7000000
theorem numerical_lower :
    2^123046 ≤ Nat.card (B 7) ∧ 2^837223 ≤ Nat.card (B 8) ∧ 2^5709579 ≤ Nat.card (B 9) :=
  ⟨(all_order_lower 7).1,(all_order_lower 8).1,(all_order_lower 9).1⟩

end
end Br4
