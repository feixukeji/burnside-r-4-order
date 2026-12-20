import ExteriorBlock

/-! The exterior terms in T/K vanish, including both contexts. -/
namespace Br4.Block
open Marks
variable {I D : Type*} [DecidableEq I] [CommGroup D]
variable {x y : I} {s w t : List I} {f : Marks.E I D}
set_option maxHeartbeats 600000

def frame (s t : List I) (f : Marks.E I D) : Marks.E I D :=
  ⟨fun l => f.val (s++l++t), by
    refine ⟨fun _ => f.property.1 _,fun l h => f.property.2.1 _ ?_,?_⟩
    · exact fun e => h (List.nodup_append.mp (List.nodup_append.mp e).1).2.1
    · intro u w v hw
      simpa only [List.append_assoc] using f.property.2.2 (s++u) w (v++t) hw⟩

lemma Gate.framed (g : Gate x y f) (a : Apart x y s) (b : Apart x y t) :
    Gate x y (frame s t f) := by
  constructor
  · intro l
    have z := g.swap (s++l++t)
    rw [List.map_append,List.map_append,a.fixed,b.fixed] at z
    exact z
  · intro u v
    change f.val (s++(u++x::y::v)++t) = 1
    simpa only [List.append_assoc,List.cons_append] using g.zero (s++u) (v++t)
  · intro u j v
    change f.val (s++(u++x::j::y::v)++t) = 1
    simpa only [List.append_assoc,List.cons_append] using g.one (s++u) j (v++t)

omit [DecidableEq I] in
lemma avoid (nd : (s++x::(w++y::t)).Nodup) :
    Apart x y s ∧ Apart x y w ∧ Apart x y t := by
  obtain ⟨_,last,p⟩ := List.nodup_append.mp nd
  obtain ⟨hx,k⟩ := List.nodup_cons.mp last
  obtain ⟨_,z,q⟩ := List.nodup_append.mp k
  have hy := (List.nodup_cons.mp z).1
  refine ⟨fun i hi => ⟨p i hi x (by simp),p i hi y (by simp)⟩,?_,?_⟩
  · intro i hi
    exact ⟨fun e => hx (List.mem_append_left _ (e ▸ hi)),q _ hi y (by simp)⟩
  · intro i hi
    exact ⟨fun e => hx (List.mem_append_right _ (List.mem_cons_of_mem _ (e ▸ hi))),
      fun e => hy (e ▸ hi)⟩

theorem outside (g : Gate x y f) (p : s ≠ [] ∨ t ≠ []) :
    f.val (s++x::(w++y::t)) = 1 := by
  by_cases nd : (s++x::(w++y::t)).Nodup
  case neg => exact f.property.2.1 _ nd
  obtain ⟨a,b,c⟩ := avoid nd
  rcases p with h|h
  · obtain ⟨u,z,rfl⟩ := (show ∃ u z, s=u++[z] from ⟨_,_,(List.dropLast_append_getLast h).symm⟩)
    have d := a z (by simp)
    have u' : Apart x y u := fun i hi => a _ (List.mem_append_left _ hi)
    have k := adjacent_left (g.framed u' c) d.1 d.2 w b
    change f.val (u++(z::x::(w++[y]))++t) = 1 at k
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using k
  · obtain ⟨z,v,rfl⟩ := List.exists_cons_of_ne_nil h
    have d := c z List.mem_cons_self
    have v' : Apart x y v := fun i hi => c _ (List.mem_cons_of_mem _ hi)
    have k := adjacent_right (g.framed a v') d.1 d.2 w b
    change f.val (s++(x::(w++[y,z]))++v) = 1 at k
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using k

end Br4.Block
