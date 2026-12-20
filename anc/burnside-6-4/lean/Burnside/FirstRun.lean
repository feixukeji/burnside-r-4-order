import Burnside.FirstRows

namespace Burnside.Model
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem first_pass : checkedFirst = true := Lean.ofReduceBool checkedFirst true (by rfl)

lemma first_counts : rank (firstRows data) 0 1 = 6 ∧
    rank (firstRows data) 1 2 = 21 ∧ rank (firstRows data) 2 3 = 70 := by
  simpa only [checkedFirst,Bool.and_eq_true_iff,beq_iff_eq,and_assoc] using first_pass

end Burnside.Model
