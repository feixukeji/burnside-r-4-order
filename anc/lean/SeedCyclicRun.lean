import SeedCyclicData

namespace Br4.Cyclic
set_option maxHeartbeats 0
set_option maxRecDepth 9000
theorem valid : correct = true := Lean.ofReduceBool correct true (by rfl)
theorem shape : allowed = true := by decide +kernel
end Br4.Cyclic
