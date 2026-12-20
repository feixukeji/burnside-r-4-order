import AllRanksEight

namespace Br4
open Burnside Finset Subgroup

/-- Exactly the four remaining weights for the lower bound on support 7.
For 19 this includes the whole predicted top component. -/
def openWeights : List ℕ := [13,15,17,19]

def floorBits (s n : ℕ) :=
  if s=7 then lower7 (n-1) else if s=8 ∧ n=8 then 204
  else if s=n ∧ 9 ≤ s then s-1 else if 8 ≤ s then Engel.count s (n-1) else 0

theorem missing_bits :
    ((openWeights.map (fun n => row 7 n - floorBits 7 n)) = [1,28,70,28]) ∧
    supportTotal 7 = 40277 + 127 := by decide

lemma met (n : ℕ) (h : 8 ≤ n) (t : n ≤ 20) (hn : n ∉ openWeights) :
    row 7 n = lower7 (n-1) := by
  interval_cases n <;> first | decide | exact absurd (by decide) hn

/-- The diagonal question concerns only the rank of an explicit finite
set of binary vectors. Every other remaining bound concerns repeated
inputs in the group. -/
structure Remaining (r : ℕ) : Prop where
  diagonal : ∀ i, 8 ≤ i → i+1 ≤ r → DiagonalRank i
  upper : ∀ s, 7 ≤ s → s ≤ r → ∀ n, 9 ≤ n → s < n → n ≤ 3*s-1 → full s (n-1) ≤ 2^row s n
  lower7 : 7 ≤ r → ∀ n ∈ openWeights, 2^row 7 n ≤ full 7 (n-1)
  lowerBig : ∀ s, 8 ≤ s → s ≤ r → ∀ n, s < n → n ≤ 3*s-2 → 2^row s n ≤ full s (n-1)

theorem complete_layers {r : ℕ} (h : Remaining r) : LargeSupport r := by
  intro s hs hr i lo hi
  by_cases early : i < 8
  · exact full_through_eight s i (.inr early)
  rcases lo.eq_or_lt with eq|lt
  · subst s
    exact (diagonal_iff i (by omega)).mpr (h.diagonal i (by omega) hr)
  have up := h.upper s hs hr (i+1) (by omega) lt hi
  rw [Nat.add_sub_cancel] at up
  refine le_antisymm up ?_
  rcases hs.eq_or_lt with he|ht
  · subst s
    by_cases e : i+1 ∈ openWeights
    · exact h.lower7 hr _ e
    · rw [met _ (by omega) hi e,Nat.add_sub_cancel]
      exact seven_support_lower _
  by_cases early : i+1 ≤ 3*s-2
  · exact h.lowerBig s ht hr _ lt early
  rw [top_zero s _ (by omega) (by omega),pow_zero]
  exact Nat.card_pos

theorem general_order {r : ℕ} (h : Remaining r) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r :=
  order_from_large r (complete_layers h)

theorem general_factors {r : ℕ} (h : Remaining r) (i : ℕ) :
    (L (B r) (i+1)).relIndex (L (B r) i) = 2^predicted r (i+1) :=
  factors_from_large r (complete_layers h) i

theorem order_only {r : ℕ} (h : ∀ s ≤ r, 7 ≤ s → Nat.card (joint s) = 2^supportTotal s) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r :=
  ⟨(reduction_by_support r).mpr h r le_rfl,exponent_closed r⟩

theorem order_by_tails {r : ℕ}
    (h : ∀ n, 6 ≤ n → n+1 ≤ r →
      Nat.card (Cubic.Space n) * Nat.card (cut (n+1) (n+1)) = 2^supportTotal (n+1)) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r := by
  apply order_only
  intro s hs lo
  obtain _ | n := s
  · omega
  rw [joint_cubic _ (by omega)]
  exact h _ (by omega) hs

/-- At rank seven the diagonal and all the small weights have been
proved. These inequalities suffice to prove the full proposed order. -/
theorem order_seven
    (up : ∀ n, 9 ≤ n → n ≤ 20 → full 7 (n-1) ≤ 2^row 7 n)
    (low : ∀ n ∈ openWeights, 2^row 7 n ≤ full 7 (n-1)) :
    Nat.card (B 7) = 2^123046 := by
  have done : Remaining 7 := by
    constructor
    · intro i hi hj;omega
    · intro s hs hr n hn _ h
      have e : s = 7 := by omega
      subst s
      exact up n hn h
    · exact fun _ => low
    · intro s hs hr;omega
  rw [(general_order done).1]
  congr 1

end Br4
