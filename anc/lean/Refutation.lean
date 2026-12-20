import Small

/-! Section 9.3: the rank-six factors and their components on all six generators. -/
namespace Br4
open Burnside Finset
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2048

theorem full_six_thirteen : full 6 12 = 2^604 := by
  rw [small_full 6 12 le_rfl,show row 6 13 = 604 by decide]

theorem whole_six_thirteen : (L (B 6) 13).relIndex (L (B 6) 12) = 2^694 :=
  factors_B64 10 (by decide)

theorem proper_six_thirteen :
    (L (B 6) 13).relIndex (L (B 6) 12) = full 6 12 * 2^(6*15) := by
  rw [whole_six_thirteen,full_six_thirteen,←pow_add]

theorem full_six_thirteen_ne : full 6 12 ≠ 2^694 := by
  rw [full_six_thirteen]
  decide

theorem full_six_fourteen : full 6 13 = 2^245 := by
  rw [small_full 6 13 le_rfl,show row 6 14 = 245 by decide]

theorem proper_seven_thirteen :
    (L (B 7) 13).relIndex (L (B 7) 12) = full 7 12 * 2^4543 := by
  rw [layer_card,proper_part (fun s => row s 13) 12 7 (fun s hs => small_full s 12 (by omega))]
  congr 2

end Br4
