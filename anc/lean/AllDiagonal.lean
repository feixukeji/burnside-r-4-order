import CubicBridge

/-! The diagonal of the proposed lower central series table at
every positive support size. -/
namespace Br4
open Burnside
variable {n s : ℕ}
set_option exponentiation.threshold 5000

theorem multilinear_order (n : ℕ) (h : 1 ≤ n) :
    full (n+1) n = 2^(b (n+1)+defect (n+1)) :=
  (Cubic.size n h).trans (LV.cubic_order _ h)

theorem diagonal_exact (n : ℕ) : full (n+1) n=2^row (n+1) (n+1) := by
  by_cases tiny : n<3
  · exact diagonal_through_eight n (by omega)
  rw [diagonal_row _ (by omega),multilinear_order _ (by omega)]

theorem diagonal_rank (n : ℕ) (h : 1≤n) : DiagonalRank n := by
  rw [DiagonalRank,←multilinear_order n h,Cubic.rank_identity n h]

namespace Plane

theorem visible_exact (n : ℕ) (h : 1≤n) : Nat.card (visible n)=2^b (n+1) := by
  rw [visible_card,LV.image_card,LV.exact_image (List.nodup_cons.mp (Cubic.nod n)).2
    (by rw [Cubic.len];exact h),Cubic.len]

theorem invisible_exact (n : ℕ) (h : 1≤n) : Nat.card (invisible n)=2^defect (n+1) := by
  have g := size h
  rw [multilinear_order n h,visible_exact n h,pow_add] at g
  exact Nat.eq_of_mul_eq_mul_left (by positivity) g.symm

end Plane

/-- Only the entries with repeated letters are inputs to this implication. -/
structure RepeatedBounds (r : ℕ) : Prop where
  upper : ∀ s, 7 ≤ s → s ≤ r → ∀ n, 9 ≤ n → s < n → n ≤ 3*s-1 →
    full s (n-1) ≤ 2^row s n
  lower : ∀ s, 7 ≤ s → s ≤ r → ∀ n, 9 ≤ n → s < n → n ≤ 3*s-2 →
    2^row s n ≤ full s (n-1)

theorem RepeatedBounds.remaining {r : ℕ} (h : RepeatedBounds r) : Remaining r := by
  refine ⟨fun i hi _ => diagonal_rank i (by omega),h.upper,?_,?_⟩
  · intro k n m
    simp [openWeights] at m
    exact h.lower 7 (by decide) k n (by omega) (by omega) (by omega)
  · intro s hs hr n lo hi
    exact h.lower s (by omega) hr n (by omega) lo hi

theorem order_from_repetitions {r : ℕ} (h : RepeatedBounds r) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r :=
  general_order h.remaining

end Br4
