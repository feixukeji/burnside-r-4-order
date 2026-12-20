import Burnside.ModelInputs

/-! The order proof already has the first three factors by triangular
matrix groups. Here we check the same initial count inside the affine
image itself. Parities, then squares and pairs, then triples. -/
namespace Burnside.Model

def single (a : ModelData) (i : Letter) := attach a initialState i false
def square (a : ModelData) (i : Letter) := attach a (single a i) i false
def pairState (a : ModelData) (i j : Letter) :=
  attach a (attach a (attach a (attach a initialState i true) j true) i false) j false

def listOne (a : ModelData) := alphabet.map (single a)
def listTwo (a : ModelData) :=
  alphabet.map (square a) ++
    alphabet.flatMap (fun i => alphabet.map (pairState a i))
def listThree (a : ModelData) := alphabet.flatMap (fun i =>
    alphabet.flatMap (fun j => alphabet.map (signedTriple a i j)))
def firstRows (a : ModelData) : History :=
  #[#[],(listOne a).toArray,(listTwo a).toArray,(listThree a).toArray]

def checkedFirst :=
  let h := firstRows data
  rank h 0 1 == 6 && rank h 1 2 == 21 && rank h 2 3 == 70

end Burnside.Model
