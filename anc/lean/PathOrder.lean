import PairedDescent

/-! Order-only reduction after the path lower bounds. It suffices to
bound each image from above and count the joint kernels in aggregate.
The order statement alone does not force the individual layer orders. -/
namespace Br4.Polar
open Burnside Subgroup Finset
noncomputable section
variable {s i r : ℕ}
set_option maxHeartbeats 1250000

def kernelOrder (s i : ℕ) :=
  if hi : 4 ≤ i then Nat.card (collective s hi) else 1

def kernelProduct (s : ℕ) := ∏ i ∈ range (3*s), kernelOrder s i

def PathUpper (s : ℕ) : Prop :=
  ∀ i, ∀ hi : 4 ≤ i, i < 3*s → ∀ p : Profile s i, admissible p →
    viewSize hi p ≤ 2^atProfile detected p

lemma low_early (hs : 5 ≤ s) (lo : i < 4) : full s i = 2^visibleRow s i * kernelOrder s i := by
  have h := visible_all s i hs
  rw [full_too_short _ _ (by omega)] at h ⊢
  rw [kernelOrder,dif_neg (by omega),mul_one]
  exact le_antisymm (Nat.one_le_pow _ _ (by decide)) h

theorem factor_bound (hs : 5 ≤ s) (i : ℕ) :
    2^visibleRow s i * kernelOrder s i ≤ full s i := by
  by_cases hi : 4 ≤ i
  · rw [visibleRow,pow_add,kernelOrder,dif_pos hi,path_formula hs hi,mul_assoc,←grouped,
      ←prod_pow_eq_pow_sum]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (prod_le_prod' fun p hp =>
      detected_lower hi p ((in_bounded _).mp hp)))
  exact (low_early hs (by omega)).ge

theorem factor_eq (hs : 5 ≤ s) (up : PathUpper s) (lt : i < 3*s) :
    full s i = 2^visibleRow s i * kernelOrder s i := by
  by_cases hi : 4 ≤ i
  · rw [visibleRow,pow_add,kernelOrder,dif_pos hi,path_formula hs hi,mul_assoc,←grouped,
      ←prod_pow_eq_pow_sum]
    have e : ∀ p ∈ bounded s i, viewSize hi p = 2^atProfile detected p := by
      intro p m
      have ok := (in_bounded p).mp m
      exact le_antisymm (up i hi lt p ok) (detected_lower hi p ok)
    rw [prod_congr rfl e]
  exact low_early hs (by omega)

theorem joint_all (s : ℕ) : Nat.card (joint s) = ∏ i ∈ range (3*s), full s i := by
  have z := prefix_card s (3*s)
  have k : L (B s) (3*s) = ⊥ := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (class_upper s)
  rwa [cut,k,inf_bot_eq,relIndex_bot_left] at z

theorem joint_with_kernel (hs : 5 ≤ s) :
    2^(supportTotal s - gap s) * kernelProduct s ≤ Nat.card (joint s) := by
  rw [joint_all,←visible_total s hs,Nat.add_sub_cancel,kernelProduct,←prod_pow_eq_pow_sum,
    ←prod_mul_distrib]
  exact prod_le_prod' (fun _ _ => factor_bound hs _)

theorem support_iff (hs : 5 ≤ s) (up : PathUpper s) :
    Nat.card (joint s) = 2^supportTotal s ↔ kernelProduct s = 2^gap s := by
  rw [joint_all,prod_congr rfl (fun i hi => factor_eq hs up (mem_range.mp hi)),
    prod_mul_distrib,prod_pow_eq_pow_sum,←visible_total s hs,pow_add,
    Nat.mul_right_inj (by positivity)]
  rfl

theorem order_iff (r : ℕ) (up : ∀ s ≤ r, 7 ≤ s → PathUpper s) :
    (∀ n ≤ r, Nat.card (B n) = 2^exponent n) ↔
    (∀ s ≤ r, 7 ≤ s → kernelProduct s = 2^gap s) := by
  rw [reduction_by_support]
  exact ⟨fun h s hr hs => (support_iff (by omega) (up s hr hs)).mp (h s hr hs),
    fun h s hr hs => (support_iff (by omega) (up s hr hs)).mpr (h s hr hs)⟩

theorem order (r : ℕ) (up : ∀ s ≤ r, 7 ≤ s → PathUpper s)
    (kernels : ∀ s ≤ r, 7 ≤ s → kernelProduct s = 2^gap s) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r :=
  ⟨(order_iff r up).mpr kernels _ le_rfl,exponent_closed r⟩

end
end Br4.Polar
