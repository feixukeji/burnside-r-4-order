import LocalResolutions

/-! Resolved marked slots and their colors. A square on two marks and the bracket of those marks have the same reading. -/
namespace Br4.NextMark
open Burnside Forms Plane Lists
noncomputable section
variable {i r : ℕ}
set_option maxHeartbeats 1100000

inductive Tile (r : ℕ)
  | atom (j : Fin r)
  | box (a b : Fin r) (sq : Bool)

def Tile.slot : Tile r → S r
  | .atom j => unit j
  | .box a b false => merged a b
  | .box a b true => square (x a * x b)
def Tile.marks : Tile r → List (Fin r)
  | .atom j => [j]
  | .box a b _ => [a,b]
def Tile.tone (g : Fin r → Tone) : Tile r → Tone
  | .atom j => g j
  | .box a b _ => Plane.bracket (g a) (g b)

def played (o : Tone) : List Tone → F
  | [] => 0
  | a::w => Plane.comb a o w

lemma played_join (o a b : Tone) (w : List Tone) :
    played o (Plane.bracket a b::w) = played o (a::b::w) := rfl

lemma played_pair (o x a b : Tone) (s t : List Tone) :
    played o (x::(s++Plane.bracket a b::t)) = played o (x::(s++a::b::t)) +
      played o (x::(s++b::a::t)) := by
  simp only [played,Plane.comb,List.foldl_append]
  exact (Plane.comb_pair _ _ _ _ _).symm

variable (hi : 4≤ i) (P : Chart i)

lemma rated_atoms (w : List (Mark i)) (h : w.Perm (List.finRange (i+1))) :
    rated hi P (w.map unit)=total P.val.vars
      (fun c => played (c P.val.output) (w.map (colorOf P c))) := by
  have n := h.length_eq.trans List.length_finRange
  have d : cost (w.map unit)=i+1 := by
    simpa [cost,List.map_map,Function.comp_def,unit,letter] using n
  have eq : liftWord (w.map unit)=evalList w := by
    cases w with
    | nil => rfl
    | cons a w =>
      rw [List.map_cons,lift_cons,feed,Marks.act,evalList,List.foldl_map,List.foldl_map]
      rfl
  rw [rated_top hi P _ d,eq,←component_eq (Probes.eval_mem n)]
  have a := any_word hi P h
  rw [Polar.reading,Polar.coord,dif_pos n] at a
  refine a.trans ?_
  cases w with
  | nil => rfl
  | cons => rfl

lemma start_tile (s : List (Mark i)) (a b : Mark i) (m : Bool) (t : Slots (i+1)) :
    rated hi P (s.map unit++(Tile.box a b m).slot::t)=rated hi P (s.map unit++merged a b::t) := by
  cases m with
  | false => rfl
  | true => exact square_to_join ..

end
end Br4.NextMark
