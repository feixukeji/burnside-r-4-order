import PatchData

namespace Br4.Patch
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem cycle_ok : checkCycle = true := Lean.ofReduceBool checkCycle true (by rfl)
theorem sep_ok : checkSep = true := Lean.ofReduceBool checkSep true (by rfl)
theorem mod_ok : checkMod = true := Lean.ofReduceBool checkMod true (by rfl)

theorem tiny : tinySlide = true := Lean.ofReduceBool tinySlide true (by rfl)
end Br4.Patch
