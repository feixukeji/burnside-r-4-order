import ObstructionSlide

/-! Reduce the two quadratic subwords of the obstruction polynomial
using proper relations only. Every replacement has a nonempty context. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x z t : I} {l s w r : List I} {u v : V I}
set_option maxHeartbeats 1100000

lemma replace_inside (nd : l.Nodup) (e : op u = op v) (k : s≠[] ∨ r≠[]) :
    select l (frame s r u) + select l (frame s r v) ∈ proper l := by
  rw [←map_add,←map_add]
  exact select_frame_proper nd (by rw [op_add,e,two]) k

lemma op_squares (w : List I) :
    op (inc w⊙inc w) = op (inc w+inc w.reverse) := by
  rw [op_mul,op_add,op_rev,←_root_.add_assoc,two,zero_add]

lemma op_sandwich_reduce (w : List I) (z : I) :
    op (inc w⊙wt [z]⊙inc w) =
    op ((inc w+inc w.reverse)⊙wt [z] + wt [z]⊙(inc w+inc w.reverse)) := by
  have e := deriv_legal w (single_inc z) (has (word [z]) List.mem_cons_self)
  rw [deriv,op_add,op_add,add_comm (op _) (op (inc w⊙wt [z]⊙inc w)),_root_.add_assoc,
    add_zero_iff] at e
  rw [e,LV.mul_assoc (wt [z]),op_add,op_mul,op_mul (wt [z]),op_squares,op_mul,op_mul (wt [z])]

def fourFrames (x z t : I) (a b : V I) :=
  frame [x,t] [] a + frame [z,x,t] [] b + frame [] [t,x] a + frame [] [t,x,z] b

omit [DecidableEq I] in
lemma fourFrames_eq (x z t : I) (w : List I) :
    extraP (wt [x]) (wt [z]) (wt [t]) (inc w) =
    fourFrames x z t (inc w⊙wt [z]⊙inc w) (inc w⊙inc w) := by
  simp only [extraP,fourFrames,frame_eq,nil_mul,mul_nil,wt_wt,
    List.cons_append,List.nil_append]
  simp only [show wt [t,x,z]=wt [t]⊙wt [x]⊙wt [z] by simp,
    show wt [t,x]=wt [t]⊙wt [x] by simp,LV.mul_assoc]

lemma fourFrames_mod (nd : l.Nodup) (x z t : I) {a b c d : V I} (e : op a=op c) (g : op b=op d) :
    select l (fourFrames x z t a b) + select l (fourFrames x z t c d) ∈ proper l := by
  simp only [fourFrames,map_add (select l)]
  rw [add_add_add_comm,add_add_add_comm (_+_) (select l (frame [] [t,x] a)),add_add_add_comm
    (select l (frame [x,t] [] a))]
  exact add_mem (add_mem (add_mem (replace_inside nd e (by simp)) (replace_inside nd g (by simp)))
    (replace_inside nd e (by simp))) (replace_inside nd g (by simp))

def linearExtra (x z t : I) (a : V I) :=
  frame [x,t] [z] a + frame [x,t,z] [] a + frame [z,x,t] [] a +
  (frame [] [z,t,x] a + frame [z] [t,x] a) + frame [] [t,x,z] a

omit [DecidableEq I] in
lemma linearExtra_eq (x z t : I) (a : V I) :
    fourFrames x z t (a⊙wt [z]+wt [z]⊙a) a = linearExtra x z t a := by
  have e : wt [x,t,z] = wt [x,t]⊙wt [z] := by simp
  have d : wt [z,t,x] = wt [z]⊙wt [t,x] := by simp
  simp only [linearExtra,fourFrames,frame_eq,nil_mul,mul_nil,e,d,mul_add,add_mul,LV.mul_assoc]

lemma extra_reduce (nd : l.Nodup) (x z t : I) (w : List I) :
    select l (extraP (wt [x]) (wt [z]) (wt [t]) (inc w)) +
      select l (linearExtra x z t (inc w+inc w.reverse)) ∈ proper l := by
  have e := fourFrames_mod nd x z t (op_sandwich_reduce w z) (op_squares w)
  rw [linearExtra_eq] at e
  rwa [fourFrames_eq]

end
end Br4.LV
