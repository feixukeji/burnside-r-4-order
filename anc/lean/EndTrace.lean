import TwoActions

/-! The remaining contraction is exactly E. The extra line-line term vanishes, so the same calculation handles a double and a triple. -/
namespace Br4.NextMark
open Burnside Forms Plane
noncomputable section
variable {I : Type} {r i : ℕ} [DecidableEq I] {x y z : I} {w t s : List I}
set_option maxHeartbeats 1100000

open Plane.Tone

lemma line_pair (a : z≠x) (b : z≠y) (m : z∉s) (n : z∉t)
    (big : 2≤(s++z::t).length) :
    Plane.comb axis axis ((s++z::t).flatMap (patch (solo z) x y axis axis))=0 := by
  rw [one_action _ _ a b m n]
  simp only [ite_self]
  cases s with
  | cons i s =>
    rw [List.map_cons,List.cons_append]
    exact Plane.comb_zero axis axis _
  | nil =>
    simp only [List.nil_append,List.length_cons] at big
    induction t using List.reverseRecOn with
    | nil => contradiction
    | append_singleton t j _ =>
      simp only [List.map_nil,List.nil_append,List.map_append,List.map_singleton,
        ←List.cons_append]
      rw [comb_append]
      exact (show ∀ a, dot a (Plane.bracket axis axis)=0 from
        fun a => by cases a <;> rfl) _

theorem last_read {r : I} (b : I→Bool) (d : LV.Pair x y w)
    (k : z∈w) (a : z≠x) (c : z≠y) (n : r∉w) :
    normal b [(x,y)] (r::w) (solo z) = LV.ends x y (LV.wt w) := by
  have rx : r≠x := fun e => n (e.symm ▸ d.left)
  have ry : r≠y := fun e => n (e.symm ▸ d.right)
  have rz : r≠z := fun e => n (e.symm ▸ k)
  obtain ⟨o,q,_⟩ := d.expose
  have big : 2≤w.length := by rw [←q.length_eq];simp
  have v := d.read_end (LV.word w)
  rw [LV.see_wt] at v
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp k
  obtain ⟨h,g⟩ := LV.lone d.nd
  have eq (u v : Tone) :
      played axis ((r::(s++z::t)).flatMap (patch (solo z) x y u v))=
      Plane.comb axis axis ((s++z::t).flatMap (patch (solo z) x y u v)) := by
    rw [List.flatMap_cons,patch_away _ rx ry,solo,if_neg rz,List.singleton_append,played]
  rw [v,normal,contractAll,summed]
  split <;> simp only [LV.sweep,contractAll,eq]
  · rw [line_pair a c h g big,zero_add,end_actor a c h g]
  exact end_actor a c h g

end
end Br4.NextMark
