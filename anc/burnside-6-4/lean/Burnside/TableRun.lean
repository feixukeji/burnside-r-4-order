import Burnside.ModelInputs
namespace Burnside.Model
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem dimensions : shape data = true := Lean.ofReduceBool checkedShape true (by rfl)
theorem identities : basics data = true := Lean.ofReduceBool checkedBasics true (by rfl)
theorem left_right : commutes data = true := Lean.ofReduceBool checkedCommute true (by rfl)
theorem all_subs : substitutions data = true := Lean.ofReduceBool checkedSub true (by rfl)

end Burnside.Model
