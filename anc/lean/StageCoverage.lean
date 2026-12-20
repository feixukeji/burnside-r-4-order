import StagePlaces

/-! Covering the mark set exactly once after resolving a pair. Each block can be processed independently. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

variable {p : Stages I r} {d : PairInput r}

omit [DecidableEq I] in
lemma stage_perm (p : Stages I r) (x y : I) (t : List I) :
    (x::y::LV.pack (indices p) t).Perm (LV.pack (indices p) (x::y::t)) :=
  ((LV.pack_before _ _ _).cons x).trans (LV.pack_before _ _ _)

def Complete (p : Stages I r) (t : List I) (f : I → List (Tile r)) :=
  (inputMarks p++t.flatMap (covered f)).Perm (List.finRange r)

lemma Complete.one {f : I → List (Tile r)} (h : Complete ((x,y,d)::p) t f)
    (g : LV.TwoNew x y (LV.pack (indices p) t)) {a b : Tile r} (q : (a.marks++b.marks).Perm d.leaves) :
    Complete p (x::y::t) (patch f x y a b) := by
  have e : t.flatMap (covered (patch f x y a b))=t.flatMap (covered f) := by
    apply List.flatMap_congr
    intro i m
    have z := g.apart i (LV.pack_mem _ m)
    rw [covered,patch_away _ z.1 z.2,covered]
  have m : (inputMarks p++d.leaves).Perm (d.leaves++inputMarks p) := List.perm_append_comm
  have r := (((q.append_left (inputMarks p)).trans m).append_right (t.flatMap (covered f)))
  rw [Complete,List.flatMap_cons,List.flatMap_cons,e,covered,covered,patch_left,patch_right _ g.pair.ne,
    List.flatMap_singleton,List.flatMap_singleton]
  simp only [List.append_assoc] at r
  exact r.trans (by simpa only [Complete,inputMarks,List.flatMap_cons,List.append_assoc] using h)

omit [DecidableEq I] in
lemma tile_concat (f : I → List (Tile r)) (w : List I) :
    (w.flatMap f).flatMap Tile.marks = w.flatMap (covered f) ∧
    (w.flatMap f).map Tile.slot=w.flatMap (slots f) ∧
    ∀ g, (w.flatMap f).map (Tile.tone g)=w.flatMap (shades f g) := by
  simp only [List.flatMap_assoc,List.map_flatMap]
  exact ⟨rfl,rfl,fun _ => rfl⟩

lemma PairInput.combine (z : Reading₂ r) (h : Local z) (d : PairInput r)
    {U : Plane.Env} {R : Plane.Paint → Tone → Tone → F} {coloring : Plane.Paint → Fin r → Tone}
    (k : ∀ a b : Tile r, (a.marks++b.marks).Perm d.leaves →
      z a.slot b.slot = total U (fun c => R c (a.tone (coloring c)) (b.tone (coloring c)))) :
    z d.first d.second = total U (fun c => d.run (coloring c) (R c)) := by
  cases d with
  | twice x y =>
    have a := k (.atom x) (.atom y) (.refl _)
    have b := k (.atom y) (.atom x) (.swap _ _ _)
    rw [PairInput.first,PairInput.second,h.two]
    simp only [Tile.slot,Tile.tone] at a b
    rw [a,b,←total_add];rfl
  | thrice x y z' =>
    have a := k (.box x y false) (.atom z') (.refl _)
    have b := k (.box x z' false) (.atom y) ((List.Perm.swap _ _ _).cons _)
    have d := k (.box y z' false) (.atom x) (List.perm_append_singleton _ _)
    rw [PairInput.first,PairInput.second,h.three]
    simp only [Tile.slot,Tile.tone] at a b d
    rw [a,b,d,←total_add,←total_add];rfl

end
end Br4.NextMark
