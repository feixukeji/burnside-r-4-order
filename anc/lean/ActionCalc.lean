import ActionNorm

/-! Reduction of adjoints of the square and cube of an increment. -/
namespace Br4.ActionCalc
variable {R : Type} [Ring R] [Module LV.F R]
variable {a p : R}
set_option maxHeartbeats 800000

structure Laws (a p : R) : Prop where
  cube : a*a*a=0
  norm : a*a*p+a*p*a+p*a*a=0

lemma Laws.cross (h : Laws a p) : a*a*p*a = a*p*a*a := by
  have e := congrArg (· * a) h.norm
  simp only [add_mul,zero_mul,show p*a*a*a=0 by
    rw [mul_assoc p a a,mul_assoc,h.cube,mul_zero],add_zero] at e
  exact (LV.add_zero_iff _ _).mp e

lemma Laws.five (h : Laws a p) : a*a*p*a*a=0 := by
  rw [h.cross,mul_assoc (a*p) a a,mul_assoc,h.cube,mul_zero]

lemma Laws.square (h : Laws a p) :
    (1+a*a)*p*(1+a*a)+p=a*p*a := by
  simp only [add_mul,mul_add,one_mul,mul_one,←mul_assoc,h.five,add_zero]
  calc
    _ = (a*a*p+a*p*a+p*a*a) + a*p*a + (p+p) := by
      rw [add_right_comm (a*a*p),add_assoc (a*a*p+p*a*a),LV.two,add_zero]
      ac_rfl
    _ = _ := by rw [h.norm,zero_add,LV.two,add_zero]

lemma Laws.between (h : Laws a p) :
    a*p*a + ((1+a+a*a)*p*(1+a)+p)*a + p*a*a = 0 := by
  have five : a*p*a*a*a=0 := by rw [←h.cross,h.five]
  simp only [add_mul,mul_add,one_mul,mul_one,h.cross,five,add_zero]
  calc
    _ = (a*p*a+a*p*a)+(p*a+p*a)+(p*a*a+p*a*a)+(a*p*a*a+a*p*a*a) := by ac_rfl
    _ = _ := by simp [LV.two]

lemma Laws.cubed (h : Laws a p) :
    (1+a+a*a)*(a*p*a)*(1+a)+a*p*a=0 := by
  have g : a*a*(a*p*a)=0 := by simp only [←mul_assoc,h.cube,zero_mul]
  rw [add_mul,g,add_zero,add_mul,one_mul,←mul_assoc a,←mul_assoc a,h.cross,add_mul,
    mul_add,mul_one,mul_add,mul_one]
  have r : a*p*a*a*a=0 := h.cross ▸ h.five
  rw [r,add_zero,add_assoc (a*p*a),LV.two,add_zero,LV.two]

lemma Laws.reversed (h : Laws a p) :
    (1+a+a*a)*p*(1+a)+p+((1+a)*p*(1+a+a*a)+p) = p*(a*a)+a*a*p := by
  rw [add_mul (1+a) (a*a),add_mul,mul_add ((1+a)*p) (1+a) (a*a)]
  have g : a*a*p*(1+a)+(1+a)*p*(a*a) = p*(a*a)+a*a*p := by
    rw [mul_add,mul_one,add_mul,one_mul,add_mul,←mul_assoc (a*p),h.cross]
    rw [add_add_add_comm,LV.two,add_zero,add_comm]
  rw [←g,add_add_add_comm ( _ + _ ) p,LV.two,add_zero,add_add_add_comm,LV.two,zero_add]

end Br4.ActionCalc
