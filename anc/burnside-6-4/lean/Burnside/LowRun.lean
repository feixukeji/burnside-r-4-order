import Burnside.Input
namespace Burnside.PC
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem accepts : accepted = true := Lean.ofReduceBool accepted true (by rfl)

theorem six : Correct input.1 6 :=
  correct_six (Bool.and_eq_true_iff.mp accepts).1
    (budget:=20000000) (l:=input.2) (Bool.and_eq_true_iff.mp accepts).2
end Burnside.PC
