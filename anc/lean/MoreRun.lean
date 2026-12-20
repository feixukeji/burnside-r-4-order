import MoreProbes
namespace Br4.Probes
open Burnside.Model
set_option maxHeartbeats 0
set_option maxRecDepth 8000
theorem extra_checks :
    mixTest data mixWords = true ∧ attained data 7 foldTests foldWords = 203 := by
  have h : (mixTest data mixWords && attained data 7 foldTests foldWords == 203) = true :=
    Lean.ofReduceBool mixedCheck true (by rfl)
  simpa only [Bool.and_eq_true_iff,beq_iff_eq] using h
end Br4.Probes
