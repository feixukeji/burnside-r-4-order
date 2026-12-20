import CommonTable

namespace Br4.Star
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem commonCheck : Laws.acceptsFor 150000000 Burnside.PC.input.1 6 edgeProduct = true :=
  Lean.ofReduceBool edgeCheck true (by rfl)

end Br4.Star
