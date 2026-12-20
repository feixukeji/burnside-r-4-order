import Burnside
import Lean.Util.CollectAxioms

/-! A reader may check the statement without using the local abbreviation B. -/
example :
    Nat.card (PresentedGroup (Set.range (fun w : FreeGroup (Fin 6) => w ^ 4))) = 2^18191 :=
  Burnside.order_B64

#print Burnside.rels
#print Burnside.B
#check Burnside.finiteB
#check Burnside.upper
#check Burnside.lower
#print Burnside.order_B64
#check Burnside.class_B64
#check Burnside.abEquiv
#check Burnside.second_factor
#check Burnside.higher_factors
#check Burnside.Model.faithful_affine

#print axioms Burnside.finiteB
#print axioms Burnside.nilpotentB
#print axioms Burnside.abEquiv
#print axioms Burnside.pairs_index
#print axioms Burnside.third_index
#print axioms Burnside.order_class_three
#print axioms Burnside.square_correction
#print axioms Burnside.diff_changed
#print axioms Burnside.beta_fixed
#print axioms Burnside.reach_all
#print axioms Burnside.Cubic.all_words
#print axioms Burnside.Aff.exponent
#print axioms Burnside.Aff.translation_precision
#print axioms Burnside.PC.correct_six
#print axioms Burnside.High.Valid.checked
#print axioms Burnside.Model.checks
#print axioms Burnside.Model.block_lower
#print axioms Burnside.PC.accepts
#print axioms Burnside.Seed.propagated
#print axioms Burnside.Model.all_fourth_powers
#print axioms Burnside.Model.attained
#print axioms Burnside.upper
#print axioms Burnside.lower
#print axioms Burnside.order_B64
#print axioms Burnside.class_B64
#print axioms Burnside.higher_factors
#print axioms Burnside.Model.faithful_affine

open Lean in
run_cmd do
  let env ← getEnv
  let closure := fun n => (((CollectAxioms.collect n).run env).run {}).2
  let small := [``propext, ``Classical.choice, ``Quot.sound]
  let permitted := ``Lean.ofReduceBool :: ``Lean.trustCompiler :: small
  let top := [``Burnside.PC.accepted, ``Burnside.Seed.basicCheck,
    ``Burnside.Seed.inspected, ``Burnside.Seed.allSteps]
  let bottom := [``Burnside.Model.checkedShape, ``Burnside.Model.checkedBasics,
    ``Burnside.Model.checkedCommute, ``Burnside.Model.checkedSub,
    ``Burnside.Model.checkedRanks]
  let extra := [``Burnside.Model.checkedFirst]
  for (root, required, forbidden) in [
      (``Burnside.upper, top, ``Burnside.lower :: ``Burnside.Model.data :: bottom ++ extra),
      (``Burnside.lower, bottom, ``Burnside.upper :: ``Burnside.PC.input :: top ++ extra),
      (``Burnside.order_B64, top ++ bottom, extra),
      (``Burnside.Model.faithful_affine, top ++ bottom ++ extra, [])] do
    let deps := closure root
    for ax in deps.axioms do
      unless permitted.contains ax do throwError "unexpected axiom {ax} in {root}"
    for c in required do
      unless deps.visited.contains c do throwError "missing dependency {c} in {root}"
    for c in forbidden do
      if deps.visited.contains c then throwError "unexpected dependency {c} in {root}"
    logInfo m!"{root} passed the dependency check with {required.length} required computations."
