import Census
namespace Br4
open Burnside.PC
set_option maxHeartbeats 0
set_option maxRecDepth 8000
theorem recounted : census input.1 = true := Lean.ofReduceBool census6 true (by rfl)
end Br4
