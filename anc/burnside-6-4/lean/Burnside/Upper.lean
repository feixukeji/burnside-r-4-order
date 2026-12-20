import Burnside.Bridge
import Burnside.LowRun
import Burnside.HighRun
import Burnside.Witness

namespace Burnside
open Seed PC Subgroup Group

set_option maxRecDepth 8000
attribute [local irreducible] input

theorem baseData : BaseData input.1 :=
  mk_base (Lean.ofReduceBool basicCheck true (by rfl))
    (Bool.and_eq_true_iff.mp accepts).1 six examined

theorem allBounds (i : Nat) (hi : i ≤ 14) : Bounded i := by
  rcases i with _ | _ | _ | j
  · exact ⟨_,baseData.cover3⟩
  · exact ⟨_,baseData.cover4⟩
  · exact ⟨_,baseData.cover5⟩
  · exact propagate (valid_start baseData) propagated _ (by omega) hi

theorem terminates : L (B 6) 16 = ⊥ := by
  obtain ⟨f,h⟩ := allBounds 14 le_rfl
  apply stabilize
  apply le_antisymm _ (lowerCentralSeries_antitone (by decide))
  apply h.cover.trans
  apply sup_le _ le_rfl
  rw [closure_le]
  rintro _ ⟨j,_⟩
  exact Fin.elim0 j

theorem class_upper : nilpotencyClass (B 6) ≤ 16 :=
  lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp terminates

theorem factor_upper (k : Nat) (hk : k ≤ 14) :
    (L (B 6) (k+3)).relIndex (L (B 6) (k+2)) ≤ 2 ^ width k := by
  obtain ⟨_,h⟩ := allBounds k hk
  simpa only [Nat.card_fin] using h.bound (law 6)

theorem index_upper (k : ℕ) (hk : k ≤ 13) :
    (L (B 6) (k+3)).index ≤ 2 ^ budget k := by
  induction k with
  | zero => exact order_class_three.le
  | succ k ih =>
    rw [← relIndex_mul_index (lowerCentralSeries_antitone (show k+3 ≤ k.succ+3 by omega)),
        budget, pow_add]
    exact Nat.mul_le_mul (factor_upper (k+1) (by omega)) (ih (by omega))

/-- The complete upper bound, with no certificate assumptions. -/
theorem upper : Nat.card (B 6) ≤ 2^18191 := by
  have h := index_upper 13 le_rfl
  rw [upper_addition, show 13+3=16 from rfl,terminates,index_bot] at h
  exact h

theorem order_of_blocks (w : BlockCertificate) :
    Nat.card (B 6) = 2^18191 :=
  le_antisymm upper (lower_card_of_blocks w)

theorem class_of_blocks (w : BlockCertificate) : nilpotencyClass (B 6) = 16 := by
  apply le_antisymm class_upper
  by_contra! hh
  have bot : L (B 6) 15 = ⊥ :=
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
  have low := w.w16.bound
  rw [Nat.card_fin, bot, relIndex_eq_one.mpr (show (⊥ : Subgroup (B 6)) ≤ _ from bot_le)] at low
  exact absurd low (by decide)

end Burnside
