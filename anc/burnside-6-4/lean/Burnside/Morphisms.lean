import Burnside.Degree

namespace Burnside.Model
open Binary
attribute [local irreducible] Binary.bit topBit

class Stable (a : ModelData) : Prop where
  subs : substitutions a = true

variable {a : ModelData} [Correct a] [Stable a]

omit [Correct a] in
lemma verified (a : ModelData) [Stable a] (m : Mode) :
    compatible a m (images a m) = true :=
  parallel_spec (Stable.subs (a:=a)) m (by cases m <;> simp [modes])

omit [Correct a] in
lemma fits (a : ModelData) [Stable a] (m : Mode) (i : Nat) (hi : i<N) :
    get (images a m) i < bit N :=
  of_decide_eq_true (allBelow_spec
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (verified a m)).1).1).2 _ hi)

def P (a : ModelData) [Stable a] (m : Mode) : V a →+ V a :=
  extend a _ (fits a m)

omit [Correct a] in
lemma p_one (a : ModelData) [Stable a] (m : Mode) : P a m 1 = 1 := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (verified a m)).1).1).1
  exact V.ext ((extend_basis _ (fits a m) _ top_lt).trans (beq_iff_eq.mp h))

def imageX (a : ModelData) [Correct a] (m : Mode) (c : Letter) : V a :=
  match m with
  | .cycle => X a (c+1)
  | .swap => X a (Equiv.swap 0 1 c)
  | .invert => if c=0 then X a c + X a c ^ 2 else X a c
  | .shear => if c=0 then X a c + X a 1 + X a c * X a 1 else X a c
  | .star => X a c + X a c ^ 2

omit [Stable a] in
lemma update_eq (m : Mode) (c : Letter) (z : V a) :
    update a m c z.val =
    (if m = .star then imageX a m c * z else z * imageX a m c).val := by
  cases m with
  | cycle => simp [imageX,update,mul_X]
  | swap => simp [imageX,update,mul_X]
  | invert =>
    by_cases h : c=0
    · simp only [h,imageX,update,if_true,reduceCtorEq,if_false,pow_two,mul_add,
        ← mul_assoc]
      simp only [mul_X,V.add,rc_val]
    · simp [imageX,update,h,mul_X]
  | shear =>
    by_cases h : c=0
    · simp only [h,imageX,update,if_true,reduceCtorEq,if_false,mul_add,
        ← mul_assoc]
      simp only [mul_X,V.add,rc_val]
    · simp [imageX,update,h,mul_X]
  | star =>
    simp only [imageX,update,if_true,pow_two,add_mul,mul_assoc]
    simp only [X_mul,V.add,lc_val]

lemma p_step (m : Mode) (c : Letter) (v : V a) :
    P a m (v * X a c) =
    if m=.star then imageX a m c * P a m v else P a m v * imageX a m c := by
  induction v using linear_ind with
  | hz => simp
  | ha u v hu hv =>
    rw [add_mul,map_add,hu,hv,map_add]
    split <;> simp only [mul_add,add_mul]
  | hs i hi =>
    have e := parallel_spec (Bool.and_eq_true_iff.mp (verified a m)).2 c (letter_mem c)
    have eq := beq_iff_eq.mp (allBelow_spec e _ hi)
    apply V.ext
    rw [mul_X,←update_eq]
    unfold P
    rw [extend_val,rc_basis,extend_basis]
    exact eq

lemma p_x (a : ModelData) [Correct a] [Stable a] (m : Mode) (c : Letter) :
    P a m (X a c) = imageX a m c := by
  simpa [p_one] using p_step (a:=a) m c 1

lemma p_mul (m : Mode) (u v : V a) :
    P a m (u*v) = if m=.star then P a m v * P a m u else P a m u * P a m v := by
  induction v using right_ind with
  | hz => simp
  | h1 => simp [p_one]
  | ha x y hx hy =>
    rw [mul_add,map_add,hx,hy,map_add]
    split <;> simp only [mul_add,add_mul]
  | hr x c ih =>
    rw [←mul_X,←mul_assoc,p_step,ih,p_step]
    split <;> simp [mul_assoc]

def morph (a : ModelData) [Correct a] [Stable a] (m : Mode) (hm : m ≠ .star) : V a →+* V a where
  toFun := P a m
  map_one' := p_one _ _
  map_zero' := map_zero _
  map_mul' _ _ := (p_mul _ _ _).trans (if_neg hm)
  map_add' := map_add _

lemma trace (u : V a) :
    Cubic.D (X a 0) (u + P a .star u) = 0 := by
  induction u using linear_ind with
  | hz => simp [Cubic.D]
  | ha u v hu hv =>
    rw [map_add,add_add_add_comm]
    have aux (x y : V a) : Cubic.D (X a 0) (x+y) = Cubic.D (X a 0) x + Cubic.D (X a 0) y := by
      simp only [Cubic.D,mul_add,add_mul]
      abel
    rw [aux,hu,hv,zero_add]
  | hs i hi =>
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (verified a .star)).1).2
    rw [if_pos rfl] at h
    have e := beq_iff_eq.mp (allBelow_spec h i hi)
    rw [add_comm]
    unfold Cubic.D
    rw [pow_two,mul_assoc,←mul_assoc _ (X a 0) (X a 0),X_mul,X_mul,mul_X,mul_X,mul_X]
    apply V.ext
    simp only [V.add,V.zero,lc_val,rc_val,P,extend_basis]
    exact e

end Burnside.Model
