import EightData

namespace Br4.Eight
open Burnside Burnside.Binary

/-- Identifying actors 0 and 1 kills their interchange difference. -/
def folded : System :=
  Binary.run number (fun i s => addRow s (bit i ^^^ moved flip i)) echelon

def foldCheck := Lists.free folded.piv number == 120
end Br4.Eight
