import EightData
namespace Br4.Eight
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem passed : checkAll = true := Lean.ofReduceBool checkAll true (by rfl)
end Br4.Eight
