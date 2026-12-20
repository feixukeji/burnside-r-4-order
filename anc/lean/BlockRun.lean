import BlockData
namespace Br4.Block
open Symbol
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem checked : check recipe [X,A,Y,Z] = true ∧ check (recipe.map mirror) [Z,X,A,Y] = true :=
  Bool.and_eq_true_iff.mp (Lean.ofReduceBool cert true (by rfl))
end Br4.Block
