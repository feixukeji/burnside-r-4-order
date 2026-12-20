import ScalarData
namespace Br4.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 8000
theorem passed : checkAt 2 = true ∧ checkAt 4 = true :=
  Bool.and_eq_true_iff.mp (Lean.ofReduceBool check true (by rfl))
end Br4.Scalar
