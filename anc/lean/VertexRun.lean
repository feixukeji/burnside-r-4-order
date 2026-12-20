import VertexData
namespace Br4.Probes
open Burnside.Model
set_option maxHeartbeats 0
set_option maxRecDepth 6000
theorem unseen_vertex (i : Fin 7) : vector data 8 (vertexWord i) tests7 = 0 := by
  have h := Lean.ofReduceBool vertexCheck true (by rfl)
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))
end Br4.Probes
