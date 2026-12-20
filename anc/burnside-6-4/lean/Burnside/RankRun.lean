import Burnside.ModelInputs

namespace Burnside.Model
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem attained : ranks data proposals = true := Lean.ofReduceBool checkedRanks true (by rfl)

end Burnside.Model
