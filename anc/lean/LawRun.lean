import LawProof

namespace Br4.Laws
open Burnside Burnside.PC Burnside.Seed
set_option maxHeartbeats 0
set_option maxRecDepth 8000
attribute [local irreducible] input

lemma valid_laws : (relations.all fun p => accepts input.1 p.1 p.2) = true :=
  Lean.ofReduceBool lawsBool true (by rfl)

lemma first_column :
    name input.1 (five.loc 1526) = Name.chain 1 [0,2,3,3] ∧ nextRep input.1 = 0 :=
  of_decide_eq_true (Lean.ofReduceBool columnBool true (by rfl))

end Br4.Laws
