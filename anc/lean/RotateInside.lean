import RotateTwice

/-! A root falling within a cubic. Write the increment in the form
A + H z K with H K = 1+A. After rotation only the variation with
one z remains. Conjugation reduces it to the middle adjoint identity. -/
namespace Br4.LV
noncomputable section
variable {I : Type} [DecidableEq I] {z : I} {l s t a b : List I} {u v : V I}
set_option maxHeartbeats 1000000

omit [DecidableEq I] in
lemma power_one_mark (m : v ∈ marked z) :
    power (u+v) + (power u + deriv u v) ∈ part (repeats z) := by
  have e : power (u+v) + (power u + deriv u v) = power v + deriv v u := by
    rw [power_add]
    calc
      _ = power v + deriv v u + (power u+power u) + (deriv u v+deriv u v) := by ac_rfl
      _ = _ := by rw [two,two,add_zero,add_zero]
  rw [e,power,deriv]
  exact add_mem (part_repeat_mul (repeat_two m m) v).1
    (add_mem (add_mem (part_repeat_mul (repeat_two m m) u).1 (repeat_two (mul_has_left m u) m))
      (repeat_two (mul_has_right m u) m))

lemma rot_variation (ha : u ∈ avoid z) (hv : v ∈ marked z) (hs : z ∉ s) (ht : z ∉ t) :
    rot z (wt s ⊙ power (u+v) ⊙ wt t) = rot z (wt s ⊙ deriv u v ⊙ wt t) := by
  have m := part_repeat_mul (power_one_mark (u:=u) hv) (wt s)
  have h := rot_rep (part_repeat_mul m.2 (wt t)).1
  have g := avoid_mul (avoid_mul (avoid_last hs) (avoid_mul (avoid_mul ha ha) ha)) (avoid_last ht)
  rw [mul_add,mul_add,add_mul,add_mul,map_add,map_add,rot_out (show
    wt s⊙power u⊙wt t ∈ avoid z from g),zero_add,add_zero_iff] at h
  exact h

omit [DecidableEq I] in
lemma inc_middle (a b : List I) (z : I) :
    inc (a++z::b)=inc (a++b)+unit a⊙wt [z]⊙unit b := by
  have k : unit (a++z::b)=unit (a++b)+unit a⊙wt [z]⊙unit b := by
    rw [show a++z::b = a++[z]++b by simp,unit_app,unit_app,unit_app,
      show unit [z] = wt [] + wt [z] by rw [unit,inc_one],
      mul_add,mul_nil,add_mul]
  rw [unit,unit,_root_.add_assoc] at k
  exact add_left_cancel k

lemma op_context (a b : List I) (z : I) {s t : List I} (u v : V I)
    (hs : z∉s) (ht : z∉t) (ha : z∉a) (hb : z∉b)
    (hu : u ∈ avoid z) (hv : v ∈ avoid z) :
    op (rot z (wt s ⊙ (u ⊙ (unit a⊙wt [z]⊙unit b) ⊙ v) ⊙ wt t)) =
    op (unit a.reverse) * (op (ad (dyn z (wt s)) u) * (1+op (inc (a++b))) * op v) * op (wt t) := by
  have g := avoid_mul (avoid_mul (avoid_last hs) hu) (avoid_unit ha)
  have k := avoid_mul (avoid_mul (avoid_unit hb) hv) (avoid_last ht)
  have e : wt s ⊙ (u ⊙ (unit a⊙wt [z]⊙unit b) ⊙ v) ⊙ wt t =
      wt s⊙u⊙unit a⊙wt [z]⊙(unit b⊙v⊙wt t) := by simp only [LV.mul_assoc]
  rw [e,rot_mul g k,dyn,ad_mul,ad_mul,op_mul,op_ad_unit,op_mul,op_mul,
    ←op_unit,unit_app,op_mul]
  simp only [_root_.mul_assoc]

lemma commute_inc (a b p q r t : Op I)
    (e : p+q*a+r*a*a=0) :
    b*(p*(1+a)*1)*t + b*(q*(1+a)*a)*t + b*(r*(1+a)*(a*a))*t = 0 := by
  have g : (1+a)*a=a*(1+a) := by simp [_root_.mul_add,_root_.add_mul,add_comm]
  have k : (1+a)*(a*a)=(a*a)*(1+a) := by rw [←_root_.mul_assoc,g,_root_.mul_assoc,g,_root_.mul_assoc]
  rw [mul_one,_root_.mul_assoc q,g,←_root_.mul_assoc q,
    _root_.mul_assoc r,k,←_root_.mul_assoc r,←_root_.mul_assoc r,
    ←_root_.add_mul,←_root_.add_mul,←_root_.mul_add,←_root_.mul_add,←_root_.add_mul,←_root_.add_mul,e]
  simp

theorem rotate_inside (z : I) (hs : z∉s) (ht : z∉t) (ha : z∉a) (hb : z∉b) :
    op (rot z (wt s ⊙ power (inc (a++z::b)) ⊙ wt t))=0 := by
  let w := a++b
  have v := avoid_inc (show z∉w by simp [w,ha,hb])
  have q := avoid_mul v v
  have m : unit a⊙wt [z]⊙unit b ∈ marked z :=
    mul_has_left (mul_has_right (has (word [z]) List.mem_cons_self) _) _
  have n : wt [] ∈ avoid z := avoid_last (by simp)
  have first := op_context a b z _ _ hs ht ha hb q n
  have mid := op_context a b z _ _ hs ht ha hb v v
  have last := op_context a b z _ _ hs ht ha hb n q
  rw [mul_nil,op_one] at first
  rw [nil_mul,←LV.mul_assoc _ (inc w) (inc w),ad_wt,act_nil,op_mul] at last
  rw [inc_middle,rot_variation v m hs ht,deriv,mul_add,mul_add,add_mul,add_mul,map_add,map_add,
    op_add,op_add,first,mid,last]
  exact commute_inc _ _ _ _ _ _ (ad_middle (dyn_inc z s) (dyn_marked z _) w)

end
end Br4.LV
