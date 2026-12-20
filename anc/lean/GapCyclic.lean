import UnitInversion
import GapDescent

/-! On cyclic differences, separated insertion agrees modulo J
with adding a letter at each end after reversing the old word. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l w : List I} {u : V I}
set_option maxHeartbeats 1100000

lemma cyclic_raw {f : Reading I} (h : Patch.Policy x y true f)
    (a : z≠x) (b : z≠y) (g : Block.Apart x y w) :
    evaluate f (wt [x]⊙(inc w⊙wt [z]+wt [z]⊙inc w)⊙wt [y]) =
    evaluate f (inc w.reverse ⊙ Patch.hole x y z + Patch.hole x y z ⊙ inc w.reverse) := by
  let p := Patch.hole x y z
  have k := h.derivative a b g
  have eq : evaluate f (inc w ⊙ p ⊙ inc w) =
      evaluate f (inc w ⊙ inc w ⊙ p + p ⊙ inc w ⊙ inc w) := by
    apply (add_zero_iff _ _).mp
    rw [map_add,←_root_.add_assoc,add_comm (evaluate f (inc w⊙p⊙inc w)),←map_add,←map_add]
    exact k
  have e := ((reverse_inc w).right p).add ((reverse_inc w).left p) f
  rw [h.bridge a b g,e,add_mul,mul_add,←mul_assoc p]
  simp only [map_add (evaluate f)]
  rw [show Patch.hole x y z=p from rfl,eq,map_add]
  ac_rfl

lemma read_trim {g : Test I} (nd : l.Nodup) (r : rel l ≤ LinearMap.ker g) (s t : List I)
    (q : (s++w++t).Perm l) (ne : w≠[]) :
    evaluate (reader nd r) (wt s⊙inc w⊙wt t) = g (wt (s++w++t)) := by
  rw [eval_select,←select_perm q,←frame_eq,select_frame,select_inc ne,frame_wt]

lemma TwoNew.cycle (h : TwoNew x y l) (q : (w++[z]).Perm l) :
    frame [x] [y] (wt (w++[z])+wt (z::w)) +
      front x y (rev (wt (w++[z])+wt (z::w))) ∈ floorJ x y (x::y::l) := by
  by_cases nw : w=[]
  · subst w;simp [two]
  have rz := (List.perm_append_singleton z w).symm.trans q
  have mz := rz.mem_iff.mp List.mem_cons_self
  have a := h.apart _ mz
  have d : Block.Apart x y w := fun i m => h.apart i (q.mem_iff.mp (List.mem_append_left _ m))
  have p := (List.Perm.cons z (List.reverse_perm w)).trans rz
  have t := ((List.reverse_perm w).append_right [z]).trans q
  have live : rev (wt (w++[z])+wt (z::w)) ∈ words l :=
    rev_mem (add_mem (atom q) (atom rz))
  apply separation
  intro g k
  have v := cyclic_raw (h.policy k) a.1 a.2 d
  have r : rel (x::y::l) ≤ LinearMap.ker g := le_trans le_sup_left k
  have f₁ := read_trim h.clean r [x] [z,y] (w:=w)
    (by simpa using ((List.perm_append_singleton y (w++[z])).trans (q.cons y)).cons x) nw
  have f₂ := read_trim h.clean r [x,z] [y] (w:=w)
    (by simpa using ((List.perm_append_singleton y (z::w)).trans (rz.cons y)).cons x) nw
  have f₃ := read_trim h.clean r [] [x,z,y] (w:=w.reverse)
    (by simpa using sep_order (s:=w.reverse) (t:=[]) x y t) (by simpa using nw)
  have f₄ := read_trim h.clean r [x,z,y] [] (w:=w.reverse)
    (by simpa using sep_order (s:=[]) (t:=w.reverse) x y p) (by simpa using nw)
  rw [nil_mul] at f₃
  rw [mul_nil] at f₄
  have k₁ : wt [x] ⊙ (inc w ⊙ wt [z]+wt [z] ⊙ inc w) ⊙ wt [y] =
      wt [x] ⊙ inc w ⊙ wt [z,y] + wt [x,z] ⊙ inc w ⊙ wt [y] := by
    rw [mul_add,add_mul,mul_assoc,mul_assoc (inc w),wt_wt,←mul_assoc _ (inc w),
      ←mul_assoc (wt [x]) (wt [z]),wt_wt]
    rfl
  rw [k₁,map_add,map_add,f₁,f₂,f₃,f₄] at v
  have off := (List.nodup_cons.mp (p.nodup_iff.mpr h.nd)).1
  rw [map_add,←h.move k mz live,map_add rev,map_add (sep x y z),rev_wt,rev_wt,
    List.reverse_append,List.reverse_singleton,List.reverse_cons,List.singleton_append,sep_wt,sep_wt,
    sep_at x y off (by simp)]
  rw [List.flatMap_cons,sep_away _ _ off,around,if_pos rfl]
  rw [map_add (frame _ _),frame_wt,frame_wt,map_add,map_add,add_zero_iff,add_comm (g (wt
      ([x,z,y]++w.reverse)))]
  simpa using v

def cycles (l : List I) : Submodule F (V I) :=
  span F {u | ∃ w z, (w++[z]).Perm l ∧ u=wt (w++[z])+wt (z::w)}

lemma TwoNew.cyclic (h : TwoNew x y l) (m : u ∈ cycles l) :
    frame [x] [y] u + front x y (rev u) ∈ floorJ x y (x::y::l) := by
  suffices z : cycles l ≤ (floorJ x y (x::y::l)).comap
      (frame [x] [y] + (front x y).comp rev) from z m
  rw [cycles,span_le]
  rintro _ ⟨w,z,p,rfl⟩;exact h.cycle p

end
end Br4.LV
