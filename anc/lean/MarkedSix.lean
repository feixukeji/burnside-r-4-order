import ChangeEnds

/-! Polarizing the norm on increments of marked Lie monomials
gives the six-term identity in the universal list algebra. -/
namespace Br4.LV
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {u v w : V I}
set_option maxHeartbeats 1000000

lemma repeated_symm (a : u ∈ marked x) (b : v ∈ marked x) (w : V I) :
    op (LV.symm u v w)=0 := by
  simp only [LV.symm,op_add,op_mul]
  rw [op_nil a b,op_nil b a,op_sandwich a b,op_sandwich b a,
    _root_.mul_assoc (op w),_root_.mul_assoc (op w),op_nil a b,op_nil b a]
  simp

omit [DecidableEq I] in
lemma symm_flip (u v w : V I) : LV.symm u v w = LV.symm v u w := by
  unfold LV.symm;ac_rfl

lemma six_legal (a : IsIncrement u) (b : IsIncrement v) (c : IsIncrement w)
    (hx : u ∈ marked x) (hy : v ∈ marked y) (hz : w ∈ marked z) :
    op (LV.symm u v w)=0 := by
  have m := deriv_general (a.product b) c hz
  have zr : op (deriv (u⊙v) w)=0 := op_zero_iff.mpr
    (fun f => (eval_deriv f (mul_has_left hx v) w).trans (map_zero _).symm)
  rw [deriv_add,deriv_add,symm_flip (u+v),symm_add,op_add,op_add,op_add,op_add,op_add,
    zr,deriv_general a c hz,deriv_general b c hz,
    repeated_symm (mul_has_left hx v) hx,repeated_symm (mul_has_right hy u) hy] at m
  simpa only [zero_add,add_zero] using m

lemma three_dyn (x y z : I) (r s t : List I) :
    op (LV.symm (dyn x (wt r)) (dyn y (wt s)) (dyn z (wt t))) = 0 :=
  six_legal (dyn_inc x r) (dyn_inc y s) (dyn_inc z t)
    (dyn_marked _ _) (dyn_marked _ _) (dyn_marked _ _)

lemma branch_action (x y z : I) (s t : List I) :
    op (dyn z (dyn x (wt s)⊙dyn y (wt t))) =
    op (wt [z]⊙rev (dyn x (wt s)⊙dyn y (wt t)) + dyn x (wt s)⊙dyn y (wt t)⊙wt [z]) := by
  let a := dyn x (wt s)
  let b := dyn y (wt t)
  let c := wt [z]
  have e := six_legal (single_inc z) (dyn_inc x s) (dyn_inc y t)
    (has (word [z]) List.mem_cons_self) (dyn_marked _ _) (dyn_marked _ _)
  rw [dyn,ad_mul,(prim_dyn y t).eval,(prim_dyn x s).eval,rev_mul,(prim_dyn x s).reverse,
    (prim_dyn y t).reverse]
  apply (add_zero_iff _ _).mp
  rw [←op_add]
  have eq : lie (lie c a) b + (c⊙(b⊙a)+a⊙b⊙c) = LV.symm c a b := by
    rw [lie,lie,add_mul,mul_add,←LV.mul_assoc,←LV.mul_assoc,←LV.mul_assoc,LV.symm]
    exact (show ∀ q w r u v z : V I, q+w+(r+u)+(v+z)=q+v+w+z+r+u by
      intros;ac_rfl) _ _ _ _ _ _
  exact (congrArg op eq).trans e

lemma rot_post (m : u ∈ avoid z) :
    rot z (frame [] [z] u)=dyn z u := by
  rw [frame_eq,nil_mul,←mul_nil (u⊙wt [z]),rot_mul m (avoid_last (by simp)),mul_nil]

lemma twist_action (z : I) (u : V I) :
    op (dyn z (u+rev u)) = op (wt [z]⊙rev (u+rev u) + (u+rev u)⊙wt [z]) := by
  have h := ad_reverse (single_inc z) (has (word [z]) List.mem_cons_self) u
  rw [map_add rev,rev_rev,add_comm (rev u)];exact h

end
end Br4.LV
