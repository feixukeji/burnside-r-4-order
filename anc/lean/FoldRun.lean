import FoldData

namespace Br4.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem fold_passed : Lists.free folded.piv number = 120 :=
  beq_iff_eq.mp (Lean.ofReduceBool foldCheck true (by rfl))
end Br4.Eight
