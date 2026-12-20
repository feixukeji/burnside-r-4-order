import ProbeData
namespace Br4.Probes
open Burnside.Model
set_option maxHeartbeats 0
set_option maxRecDepth 8000
theorem all7 : check7 data words7 = true := Lean.ofReduceBool checked7 true (by rfl)
end Br4.Probes
