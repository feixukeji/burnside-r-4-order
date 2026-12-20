import ListsCalc

namespace Br4.Lists
open Burnside.Model
set_option maxHeartbeats 0
set_option maxRecDepth 8000
theorem lower_checks : rankOf data five = 35 ∧ rankOf data six = 85 := by
  have h : (rankOf data five == 35 && rankOf data six == 85) = true :=
    Lean.ofReduceBool lowCheck true (by rfl)
  simpa only [Bool.and_eq_true_iff,beq_iff_eq] using h

theorem source_checks : proposals6.all (valid data) = true :=
  Lean.ofReduceBool sourceCheck true (by rfl)

theorem upper_check : survivors = 85 :=
  beq_iff_eq.mp (Lean.ofReduceBool upperCheck true (by rfl))

end Br4.Lists
