import Burnside.Upper
import Burnside.Lower

namespace Burnside
open Subgroup Group

/-- The order of the six-generator relatively free group of exponent four. -/
theorem order_B64 : Nat.card (B 6) = 2^18191 := le_antisymm upper lower

theorem class_B64 : nilpotencyClass (B 6) = 16 := by
  apply le_antisymm class_upper
  by_contra! hh
  have bot : L (B 6) 15 = ⊥ :=
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
  have low := Model.achieved (show (15,16,21) ∈ Model.targets by decide)
  rw [bot, relIndex_eq_one.mpr (show (⊥ : Subgroup (B 6)) ≤ _ from bot_le)] at low
  exact absurd low (by decide)

theorem factors_B64
    (k : ℕ) (hk : k ≤ 13) :
    (L (B 6) (k+3)).relIndex (L (B 6) (k+2)) = 2 ^ width k := by
  have complete : (L (B 6) (13+3)).index = 2^budget 13 := by
    rw [upper_addition,show 13+3=16 from rfl,terminates,index_bot,order_B64]
  have exactAt (t : ℕ) (ht : t ≤ 13) : (L (B 6) (t+3)).index = 2^budget t := by
    induction ht using Nat.decreasingInduction with
    | self => exact complete
    | of_succ t ht ih =>
      apply le_antisymm (index_upper _ ht.le)
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=width (t+1)) (by decide : 0 < 2))
      rw [← pow_add, ← budget, ← ih, ← relIndex_mul_index
        (lowerCentralSeries_antitone (show t+3 ≤ t.succ+3 by omega))]
      exact Nat.mul_le_mul_right _ (factor_upper (t+1) (by omega))
  cases k with
  | zero =>
    rw [show 0+3=3 from rfl,show 0+2=2 from rfl, third_index,triple_count];rfl
  | succ k =>
    have eq := exactAt (k+1) hk
    rw [budget,pow_add,← relIndex_mul_index
      (lowerCentralSeries_antitone (show k+3 ≤ k.succ+3 by omega)),exactAt k (by omega)] at eq
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) eq
end Burnside
