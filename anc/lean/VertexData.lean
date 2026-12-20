import ProbeData
namespace Br4.Probes
open Burnside.Model
def second (i : Fin 7) : Fin 7 := if i=0 then 1 else 0
def rest (i : Fin 7) := ((List.finRange 7).erase i).erase (second i)
def vertexWord (i : Fin 7) := second i :: i :: i :: i :: rest i
def vertexCheck := (List.finRange 7).all (fun i => vector data 8 (vertexWord i) tests7 == 0)
end Br4.Probes
