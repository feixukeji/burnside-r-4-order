import ColorTiles

/-! Jacobi expands the remaining marked brackets one at a time, with a separate identity at the root. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {i : ℕ}
set_option maxHeartbeats 1100000

variable (hi : 4≤ i) (P : Chart i)
def pieceColor (P : Chart i) (c : Paint) := Tile.tone (colorOf P c)

lemma marked_tiles_aux (L : List (Tile (i+1))) (s : List (Mark i))
    (h : (s++L.flatMap Tile.marks).Perm (List.finRange (i+1))) :
    rated hi P (s.map unit++L.map Tile.slot) = total P.val.vars
      (fun c => played (c P.val.output) (s.map (colorOf P c)++L.map (pieceColor P c))) := by
  induction L generalizing s with
  | nil =>
    simp only [List.flatMap_nil,List.map_nil,List.append_nil] at h ⊢
    exact rated_atoms hi P s h
  | cons x L ih =>
    rw [List.flatMap_cons] at h
    rw [List.map_cons]
    cases x with
    | atom a =>
      have k := ih (s++[a]) (by simpa [Tile.marks] using h)
      simpa [Tile.slot,pieceColor,Tile.tone] using k
    | box a b m =>
      have k := ih (s++[a,b]) (by simpa [Tile.marks] using h)
      have o : (s++[b,a]++L.flatMap Tile.marks).Perm (List.finRange (i+1)) := by
        rw [List.append_assoc]
        exact ((List.Perm.swap a b _).append_left s).trans h
      have v := ih _ o
      simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append] at k v
      rw [start_tile]
      cases s with
      | nil =>
        simpa only [List.map_nil,List.nil_append,List.map_cons,pieceColor,Tile.tone,←played_join,
          rated,merged,←score_join] using k
      | cons x s =>
        simp only [List.map_cons,List.cons_append] at k v ⊢
        have eq := score_jac (law _) (Polar.onTop hi (read hi P)) (unit x)
          (unit a) (unit b) (s.map unit) (L.map Tile.slot)
        change rated hi P (unit x::(s.map unit++merged a b::L.map Tile.slot)) =
          rated hi P (unit x::(s.map unit++unit a::unit b::L.map Tile.slot))+
          rated hi P (unit x::(s.map unit++unit b::unit a::L.map Tile.slot)) at eq
        rw [eq,k,v,←total_add]
        simp only [pieceColor,Tile.tone,played_pair]

theorem marked_tiles (L : List (Tile (i+1))) (h : (L.flatMap Tile.marks).Perm (List.finRange (i+1))) :
    rated hi P (L.map Tile.slot)=total P.val.vars
      (fun c => played (c P.val.output) (L.map (pieceColor P c))) :=
  marked_tiles_aux hi P L [] h

end
end Br4.NextMark
