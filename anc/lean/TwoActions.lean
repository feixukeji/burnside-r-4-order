import ExtraReading

/-! Switching the two plane colors globally changes only the order at the reserved singleton after switching the special pair. Jacobi then gives the ordinary end test. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

open Plane.Tone
open Plane.Port (actor)

def solo (z i : I) := if i=z then [Tone.p,Tone.t] else [axis]

omit [DecidableEq I] in
lemma flip_both (w : Plane.W) :
    Plane.comb axis axis (w.map switch)=Plane.comb axis axis w := by
  have e (i) : dot (switch i) axis=dot i axis := by cases i <;> rfl
  have v := switch_fold w axis
  rw [show switch axis=axis from rfl] at v
  rw [Plane.comb,Plane.comb,v,e]

lemma plain (u v : Tone) (x y : I) (h : z∉w) :
    w.flatMap (patch (solo z) x y u v) =
    w.map (fun j => if j=x then u else if j=y then v else axis) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.mem_cons,not_or] at h
    rw [List.flatMap_cons,List.map_cons,ih h.2]
    simp only [patch,solo,if_neg (Ne.symm h.1)]
    split_ifs <;> rfl

lemma one_action (u v : Tone) (a : z≠x) (b : z≠y) (m : z∉s) (n : z∉t) :
    (s++z::t).flatMap (patch (solo z) x y u v)=
      s.map (fun j => if j=x then u else if j=y then v else axis) ++
      Tone.p::Tone.t::t.map (fun j => if j=x then u else if j=y then v else axis) := by
  rw [List.flatMap_append,List.flatMap_cons,plain _ _ _ _ m,plain _ _ _ _ n,
    patch_away _ a b,solo,if_pos rfl,List.cons_append,List.singleton_append]

lemma end_actor (a : z≠x) (b : z≠y) (m : z∉s) (n : z∉t) :
    Plane.comb axis axis ((s++z::t).flatMap (patch (solo z) x y Tone.p Tone.t)) +
    Plane.comb axis axis ((s++z::t).flatMap (patch (solo z) x y Tone.t Tone.p)) =
    Plane.comb axis axis ((s++z::t).map (simple x y ∘ actor)) := by
  let g := simple x y ∘ actor
  have e (l : List I) :
      l.map (fun j => if j=x then Tone.p else if j=y then Tone.t else axis)=l.map g := by
    simp [g,simple,polar,Plane.put,Function.comp_def]
  have q (l : List I) :
      (l.map (fun j => if j=x then Tone.t else if j=y then Tone.p else axis)).map switch=l.map g := by
    rw [←e,List.map_map]
    apply List.map_congr_left
    intro i _;simp only [Function.comp_apply];split_ifs <;> rfl
  have k : g z=axis := by simp [g,simple,polar,Plane.put,a,b]
  rw [one_action _ _ a b m n,one_action _ _ a b m n,e,e,
    ←flip_both (s.map (fun j => if j=x then Tone.t else if j=y then Tone.p else axis)++
      Tone.p::Tone.t::_),List.map_append,List.map_cons,List.map_cons,q,q]
  change _=Plane.comb axis axis ((s++z::t).map g)
  rw [List.map_append,List.map_cons,k]
  simp only [Plane.comb,List.foldl_append]
  exact Plane.comb_pair _ _ Tone.p Tone.t _

end
end Br4.NextMark
