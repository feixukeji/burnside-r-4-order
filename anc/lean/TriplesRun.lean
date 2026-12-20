import TriplesData

namespace Br4.Triples
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem empty_ok : noBlock = true := Lean.ofReduceBool noBlock true (by rfl)
theorem block_ok : oneBlock = true := Lean.ofReduceBool oneBlock true (by rfl)
end Br4.Triples
