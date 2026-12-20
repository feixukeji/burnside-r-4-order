import UnitLie

/-! Conjugation in the list algebra. The terms with a repeated
distinguished letter vanish, so a generator unit acts by 1 + ad. -/
namespace Br4.LV
noncomputable section
variable {I : Type} [DecidableEq I] {s : List I} {x : I} {u v : V I}
set_option maxHeartbeats 900000

lemma op_ad_unit (u : V I) (s : List I) :
    op (ad u (unit s)) = op (unit s.reverse) * op u * op (unit s) := by
  induction s using List.reverseRecOn with
  | nil => simp only [unit,inc_nil,add_zero,ad_wt,act_nil,List.reverse_nil,op_one,one_mul,mul_one]
  | append_singleton s a ih =>
    have step (v : V I) :
        op (ad v (unit [a])) = op (unit [a]) * op v * op (unit [a]) := by
      have m := has (word [a]) List.mem_cons_self
      rw [unit,inc_one,map_add,ad_wt,act_nil,ad_wt,act_one,lie,op_add,op_add,op_mul,op_mul,
        op_add,op_one,_root_.add_mul,_root_.add_mul,_root_.mul_add (op (wt [a]) * op v),
        op_sandwich m m,one_mul,mul_one,add_zero,_root_.mul_add, mul_one]
      ac_rfl
    rw [List.reverse_append,List.reverse_singleton,unit_app,unit_app,ad_mul,step,ih,op_mul,op_mul]
    simp only [_root_.mul_assoc]

lemma op_ad_inc (u : V I) (s : List I) :
    op (ad u (inc s)) =
      (1+op (inc s)+op (inc s)*op (inc s))*op u*(1+op (inc s)) + op u := by
  have e := op_ad_unit u s
  rw [op_unit,op_unit,op_rev,←_root_.add_assoc] at e
  rw [unit,map_add,op_add,ad_wt,act_nil] at e
  rw [←e,add_comm (op u),_root_.add_assoc,two,add_zero]

lemma op_ad_square (u : V I) (s : List I) :
    op (ad u (inc s⊙inc s)) =
      (1+op (inc s)*op (inc s))*op u*(1+op (inc s)*op (inc s)) + op u := by
  have e := op_ad_unit u (s++s)
  rw [List.reverse_append,op_unit,op_unit,inc_app,two,zero_add,inc_app,two,zero_add,
      op_mul,op_mul,op_rev] at e
  have eq : (op (inc s)+op (inc s)*op (inc s))*(op (inc s)+op (inc s)*op (inc s)) =
      op (inc s)*op (inc s) := by
    simp [_root_.add_mul,_root_.mul_add,←_root_.mul_assoc,op_cube]
  rw [eq,unit,map_add,op_add,ad_wt,act_nil,inc_app,two,zero_add] at e
  rw [←e,add_comm (op u),_root_.add_assoc,two,add_zero]

lemma ad_congr (w : V I) (h : op u=op v) : op (ad u w)=op (ad v w) :=
  op_eq.mpr ((op_eq.mp h).ad _)

lemma ad_eq_zero (w : V I) (h : op u=0) : op (ad u w)=0 :=
  (ad_congr w (h.trans op_zero.symm)).trans (by rw [ad_zero,op_zero])

end
end Br4.LV
