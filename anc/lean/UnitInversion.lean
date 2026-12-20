import PolyRead

/-! Reversing a product of involutions gives its inverse. Since the
increment A is cubic nilpotent, the inverse increment is A + A². -/
namespace Br4.LV
noncomputable section
variable {I : Type} [DecidableEq I] {u v w : V I}
set_option maxHeartbeats 1000000

def Agree (u v : V I) := ∀ f : Reading I, evaluate f u = evaluate f v

lemma Agree.refl (u : V I) : Agree u u := fun _ => rfl
lemma Agree.symm (h : Agree u v) : Agree v u := fun f => (h f).symm
lemma Agree.trans (h : Agree u v) (k : Agree v w) : Agree u w := fun f => (h f).trans (k f)
lemma Agree.add {a b : V I} (h : Agree u v) (k : Agree a b) : Agree (u+a) (v+b) := by
  intro f;rw [map_add,map_add,h f,k f]

lemma Agree.frame (h : Agree u v) (a b : List I) : Agree (LV.frame a b u) (LV.frame a b v) := by
  intro f;rw [←eval_frame,←eval_frame];exact h _

lemma Agree.left (h : Agree u v) (w : V I) : Agree (w⊙u) (w⊙v) := by
  induction w using all_ind with
  | z => simp [Agree.refl]
  | m s => rw [wt_mul,wt_mul];exact h.frame _ _
  | a _ _ p q => rw [add_mul,add_mul];exact p.add q

lemma Agree.right (h : Agree u v) (w : V I) : Agree (u⊙w) (v⊙w) := by
  induction w using all_ind with
  | z => rw [mul_zero,mul_zero];exact .refl _
  | m s => rw [after_wt,after_wt];exact h.frame _ _
  | a _ _ p q => rw [mul_add,mul_add];exact p.add q

lemma unit_cancel (a : I) : Agree (unit [a] ⊙ unit [a]) (wt []) := by
  intro f
  have k := eval_zero f [a,a] (by simp)
  rw [unit,inc_one,add_mul,nil_mul,mul_add,mul_nil,wt_wt,map_add,map_add,map_add]
  change evaluate f (wt []) + evaluate f (wt [a]) + (evaluate f (wt [a]) + evaluate f (wt [a,a])) = _
  rw [k,add_zero,_root_.add_assoc,two,add_zero]

lemma unit_inverse (s : List I) : Agree (unit s.reverse ⊙ unit s) (wt []) := by
  induction s using List.reverseRecOn with
  | nil => simp [unit,Agree.refl]
  | append_singleton s a ih =>
    rw [List.reverse_append,List.reverse_singleton,unit_app,unit_app,mul_assoc,
        ←mul_assoc (unit s.reverse)]
    have m := (ih.right (unit [a])).left (unit [a])
    rw [nil_mul] at m
    exact m.trans (unit_cancel _)

lemma inverse_expr (s : List I) : Agree (unit s ⊙ (unit s + inc s ⊙ inc s)) (wt []) := by
  intro f
  let a := inc s
  have k : unit s ⊙ (unit s + inc s ⊙ inc s) = wt [] + power (inc s) := by
    rw [unit,add_mul,nil_mul,mul_add,mul_add,mul_nil,←mul_assoc,power]
    simp only [_root_.add_assoc]
    rw [add_left_comm (_⊙_) a,←_root_.add_assoc a a,two,zero_add,
      ←_root_.add_assoc (a⊙a) (a⊙a),two,zero_add]
  rw [k,map_add,eval_power,add_zero]

theorem reverse_inc (s : List I) : Agree (inc s.reverse) (inc s + inc s ⊙ inc s) := by
  have h := ((inverse_expr s).left (unit s.reverse)).symm
  rw [mul_nil,←mul_assoc] at h
  have p := h.trans ((unit_inverse s).right _)
  rw [nil_mul] at p
  intro f
  have e := p f
  rw [unit,unit,_root_.add_assoc,map_add,map_add] at e
  exact add_left_cancel e

end
end Br4.LV
