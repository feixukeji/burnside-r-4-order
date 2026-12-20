import StrongData
namespace Br4.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 8000
theorem certified (j : Fin 7) : Lists.free (improved j).piv number = budget j := by
  have h := Lean.ofReduceBool strongCheck true (by rfl)
  exact beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_finRange j))
end Br4.Eight
