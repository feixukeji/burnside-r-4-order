import Burnside.SeedInputs

namespace Burnside.Seed
open PC
set_option maxRecDepth 8000
set_option maxHeartbeats 0

theorem examined : inspect input.1 = true := Lean.ofReduceBool inspected true (by rfl)

theorem propagated : iterate 1 (start input.1) 11 = true := Lean.ofReduceBool allSteps true (by rfl)

end Burnside.Seed
