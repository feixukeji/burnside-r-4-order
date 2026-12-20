import Burnside.Concrete
import Burnside.Replay

/-! Named closed computations allow Lean's replay tool to import the code
for the function being reduced. No result is cached in these definitions. -/
namespace Burnside.Model

def checkedShape := shape data
def checkedBasics := basics data
def checkedCommute := commutes data
def checkedSub := substitutions data
def checkedRanks := ranks data proposals

end Burnside.Model
