import AllSeeds

/-! Individual lower central factors in ranks seven, eight and nine.
Entries are listed from gamma_1/gamma_2 through the last nonzero layer. -/
namespace Br4
open Burnside
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

noncomputable def layerOrders (r : ℕ) :=
  (List.range (3*r-2)).map fun i => (L (B r) (i+1)).relIndex (L (B r) i)

theorem layer_list (r : ℕ) :
    layerOrders r = ((List.range (3*r-2)).map fun i => predicted r (i+1)).map (2^·) := by
  simp only [layerOrders,List.map_map,Function.comp_def,all_factors]

theorem factors_7 :
    layerOrders 7 =
      [14, 21, 112, 518, 1806, 4004, 7561,
      11891, 16640, 19711, 19293, 16491, 12083, 7133,
      3591, 1561, 476, 112, 28].map (2^·) := by
  rw [layer_list]
  apply congrArg (List.map (fun k : ℕ => (2:ℕ)^k))
  decide

theorem factors_8 :
    layerOrders 8 =
      [16, 28, 168, 882, 3570, 9492, 21092,
      39976, 67055, 96272, 118048, 127232, 119056, 95096,
      66304, 40112, 20104, 8540, 3136, 840, 168,
      36].map (2^·) := by
  rw [layer_list]
  apply congrArg (List.map (fun k : ℕ => (2:ℕ)^k))
  decide

theorem factors_9 :
    layerOrders 9 =
      [18, 36, 240, 1410, 6498, 20118, 51486,
      113904, 222381, 374993, 549505, 711728, 809452, 805904,
      710200, 551312, 372007, 219852, 113508, 49392, 18186,
      5784, 1380, 240, 45].map (2^·) := by
  rw [layer_list]
  apply congrArg (List.map (fun k : ℕ => (2:ℕ)^k))
  decide

end Br4
