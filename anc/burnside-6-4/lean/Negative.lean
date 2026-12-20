import Burnside.ModelInputs
import Burnside.SeedInputs

/-! Optional negative controls. This executable is independent of the proof
and uses local copies of values. It never changes the input files. -/
open Burnside

def reject (label : String) (test : Bool) : IO Unit := do
  if test then throw (IO.userError s!"unexpected acceptance of {label}")
  IO.println s!"rejected {label}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let d := PC.input.1
  reject "class-six table with no residual slots" (PC.valid {d with var := #[]})
  reject "class-six system with one selected equation removed"
    (PC.full d 20000000 PC.input.2.tail)
  let s := Seed.start d
  let z := s.system
  reject "weight-seven count reduced by one" (High.check s z (Binary.finish z) 2260)
  let a := Model.data
  let bad := a.maps.setIfInBounds (Model.N-8) Model.unit
  reject "nonzero cube of the first algebra generator" (Model.basics {a with maps := bad})
  let l := Model.proposals.filter (fun e => e.1 != 4)
  reject "weight-four rank with its proposals removed"
    (Model.rank (Model.build a l 1) 3 4 == 280)
