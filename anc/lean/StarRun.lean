import StarTable

namespace Br4.Star
set_option maxHeartbeats 0
set_option maxRecDepth 8000
theorem replay : test Burnside.PC.input.1 = true :=
  Lean.ofReduceBool checkedStar true (by rfl)
end Br4.Star
