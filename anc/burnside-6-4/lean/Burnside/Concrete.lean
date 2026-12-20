import Burnside.Data

namespace Burnside.Model

def data : ModelData :=
  ⟨numbers (include_str "../Data/parents.txt"),decode (include_str "../Data/actions.txt")⟩

def proposals := numbers (include_str "../Data/children.txt")

end Burnside.Model
