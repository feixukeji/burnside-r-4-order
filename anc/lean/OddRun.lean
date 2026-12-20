import OddData
namespace Br4.Odd
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem checked : checkWords short long = true :=
  Lean.ofReduceBool check true (by rfl)
theorem last_count : Lists.free lastSystem.piv Eight.number = 84 :=
  beq_iff_eq.mp (Lean.ofReduceBool lastCheck true (by rfl))
end Br4.Odd
