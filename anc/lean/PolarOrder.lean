import ProfileSpaces
import ReducedOrders
import Remaining

/-! Connect the repeated-input calculation to the order problem.
Here n always denotes the ordinary weight and i = n - 1. -/
namespace Br4
open Burnside Subgroup Finset
variable {r s i : ℕ}

/-- The expression is valid for every additive test quotient. In
particular, its kernel factor is the cardinality of a join of subgroups,
so overlaps of individual profile kernels are retained. -/
theorem profile_formula {H : Type*} [CommGroup H] (hs : 5 ≤ s) (hi : 4 ≤ i)
    (p : Marks.multilinear (i+1) →* H) :
    full s i = 2^Engel.count s i *
      ((∏ a : Polar.Profile s i, Nat.card ((Polar.profile a).map (Polar.test hi p a))) *
       Nat.card (⨆ a : Polar.Profile s i, (Polar.profile a ⊓ (Polar.test hi p a).ker) :
         Subgroup (Polar.Space s i))) := by
  rw [Engel.decomposition _ _ hs,Polar.reduced_product hi p]

/-- The same remaining obligations, phrased entirely after removing R
from each repeated-input component. -/
structure QuotientBounds (r : ℕ) : Prop where
  diagonal : ∀ i, 8 ≤ i → i+1 ≤ r → DiagonalRank i
  upper : ∀ s, 7 ≤ s → s ≤ r → ∀ n, 9 ≤ n → s < n → n ≤ 3*s-1 →
    Engel.reduced s (n-1) ≤ 2^Engel.quotientBits s n
  lower7 : 7 ≤ r → ∀ n ∈ openWeights, 2^Engel.quotientBits 7 n ≤ Engel.reduced 7 (n-1)
  lowerBig : ∀ s, 8 ≤ s → s ≤ r → ∀ n, s < n → n ≤ 3*s-2 →
    2^Engel.quotientBits s n ≤ Engel.reduced s (n-1)

theorem from_quotient (h : QuotientBounds r) : Remaining r := by
  refine ⟨h.diagonal,?_,?_,?_⟩
  · intro s hs hr n hn lt hi
    obtain _ | k := n
    · omega
    exact (Engel.reduce_upper s k (by omega)).mpr (h.upper s hs hr (k+1) hn lt hi)
  · intro hr n hn
    obtain _ | k := n
    · exact absurd hn (by decide)
    exact (Engel.reduce_lower 7 k (by decide)).mpr (h.lower7 hr _ hn)
  · intro s hs hr n lt hi
    obtain _ | k := n
    · omega
    exact (Engel.reduce_lower s k (by omega)).mpr (h.lowerBig s hs hr (k+1) lt hi)

theorem quotient_order (h : QuotientBounds r) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r :=
  general_order (from_quotient h)

theorem quotient_factors (h : QuotientBounds r) (i : ℕ) :
    (L (B r) (i+1)).relIndex (L (B r) i) = 2^predicted r (i+1) :=
  general_factors (from_quotient h) i

set_option maxRecDepth 8000
set_option exponentiation.threshold 130000
set_option maxHeartbeats 1500000

/-- For the *order* at rank seven a single total upper estimate suffices
with the four missing lower estimates. No interval or class assumption. -/
theorem rank_seven_total (up : Nat.card (B 7) ≤ 2^123046)
    (low : ∀ n ∈ openWeights, 2^row 7 n ≤ full 7 (n-1)) : Nat.card (B 7) = 2^123046 := by
  have f (i : ℕ) (hi : i < 19) : 2^row 7 (i+1) ≤ full 7 i := by
    by_cases h : i < 8
    · exact (full_through_eight 7 i (.inr h)).ge
    by_cases m : i+1 ∈ openWeights
    · exact low _ m
    rw [met _ (by omega) (by omega) m,Nat.add_sub_cancel]
    exact seven_support_lower _
  have z := joint_lower 7 19 (fun i => row 7 (i+1)) f
  rw [show (∑ i ∈ range 19, row 7 (i+1)) = supportTotal 7 by decide] at z
  apply le_antisymm up
  have e : 123046 = binom supportTotal 7 := by decide
  rw [e]
  apply total_lower
  intro s hs
  rcases hs.eq_or_lt with rfl|lt
  · exact z
  · exact (order_to_support supportTotal s (fun i hi => (order_le_six _ (by omega)).1)).ge

end Br4
