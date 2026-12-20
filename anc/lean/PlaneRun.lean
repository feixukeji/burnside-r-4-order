import PlaneData
namespace Br4.Plane
set_option maxHeartbeats 0
set_option maxRecDepth 8000
theorem tested : shortCheck = true := Lean.ofReduceBool shortCheck true (by rfl)
end Br4.Plane
