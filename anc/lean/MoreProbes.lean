import ProbeData

namespace Br4.Probes
open Burnside Burnside.Model

def lowerIndex (i t : Fin 7) : Letter :=
  ⟨if t.val < i.val then t.val else t.val-1, by split <;> omega⟩

def collisions (k : ℕ) : List (Test 7) :=
  ((List.finRange 7).product (List.finRange 7)).filterMap fun (i,j) =>
    if i < j ∧ i.val < k then
      some (fun t => some (lowerIndex i (if t=i then j else t),t==i))
    else none

def mixWords := readWords 7 (include_str "certificates/mixed7.txt")
def extras : List (ℕ × ℕ) := [(14,84),(15,238),(16,294),(17,175),(18,70)]
def unseen (a : ModelData) (i : ℕ) (fs : List (Test 7)) (ws : List (Candidate 7)) :=
  ws.filter fun w => legal w i && vector a i w fs == 0
def mixTest (a : ModelData) (ws : List (Candidate 7)) :=
  parallel extras fun (n,d) =>
    attained a (n-1) (collisions (n-13)) (unseen a (n-1) tests7 ws) == d

def foldTests : List (Test 8) :=
  (List.finRange 7).tail.map fun i t => if t.val = 7 then none else
    some (lowerIndex i (if t.val=i.val then 0 else ⟨t.val%7,by omega⟩),false)
def foldWords := readWords 8 (include_str "certificates/fold8.txt")
def mixedCheck := mixTest data mixWords && attained data 7 foldTests foldWords == 203

end Br4.Probes
