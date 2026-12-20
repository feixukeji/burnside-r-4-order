import ListProduct
import PatchPolicy

/-! The symmetric cubic and its first variation in the formal word
space. These formulas keep multiplication in list order. -/
namespace Br4.LV
noncomputable section
variable {I : Type}
set_option maxHeartbeats 1000000

def power (a : V I) := a⊙a⊙a
def deriv (a p : V I) := a⊙a⊙p + a⊙p⊙a + p⊙a⊙a
def symm (a b c : V I) := a⊙b⊙c + a⊙c⊙b + b⊙a⊙c + b⊙c⊙a + c⊙a⊙b + c⊙b⊙a

lemma deriv_add (a b c : V I) :
    deriv (a+b) c = deriv a c + deriv b c + symm a b c := by
  simp only [deriv,symm,add_mul,mul_add]
  ac_rfl

lemma power_add (a b : V I) :
    power (a+b) = power a + power b + deriv a b + deriv b a := by
  simp only [deriv,power,add_mul,mul_add]
  ac_rfl

lemma symm_add (a b c d : V I) : symm a (b+c) d = symm a b d + symm a c d := by
  have r (a b c d e f g h i j k l : V I) : a+b+(c+d)+(e+f)+(g+h)+(i+j)+(k+l) =
      a+c+e+g+i+k+(b+d+f+h+j+l) := by ac_rfl
  simp only [symm,add_mul,mul_add];exact r _ _ _ _ _ _ _ _ _ _ _ _

lemma deriv_right (a b c : V I) : deriv a (b+c) = deriv a b + deriv a c := by
  simp only [deriv,add_mul,mul_add];ac_rfl

lemma deriv_times (a b : V I) : deriv a (a⊙b) = a⊙deriv a b := by
  simp only [deriv,mul_add,mul_assoc]

lemma power_app (s : List I) (a : I) :
    power (inc (s++[a])) =
      power (inc s) + power (wt [a]+inc s⊙wt [a]) +
      (deriv (inc s) (wt [a]) + inc s ⊙ deriv (inc s) (wt [a])) +
      deriv (wt [a]+inc s⊙wt [a]) (inc s) := by
  rw [inc_app,inc_one,_root_.add_assoc,power_add,deriv_right,deriv_times]

def evaluate [DecidableEq I] (f : Marks.E I Patch.B) : Test I :=
  applyTo fun w => (f.val w).toAdd
lemma eval_wt [DecidableEq I] (f : Marks.E I Patch.B) (w : List I) :
    evaluate f (wt w) = (f.val w).toAdd := app_wt ..

end
end Br4.LV
namespace Br4.Patch
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {x y z t : I}
variable (b : Tag → List I) (f : Marks.E I B)

def poly (w : W) := total (choices b w)

lemma val_poly (w : W) : val b f w=evaluate f (poly b w) := by
  simp only [val_eq,poly,total,map_list_sum,List.map_map,Function.comp_def,eval_wt]

omit [DecidableEq I] in
lemma poly_cons (j : Tag) (w : W) : poly b (j::w)=inc (b j)⊙poly b w := by
  rw [poly,choices,total_concat];rfl

omit [DecidableEq I] in
@[simp] lemma poly_nil : poly b []=wt [] := by simp [poly,choices,total]

omit [DecidableEq I] in
lemma poly_append (s t : W) : poly b (s++t) = poly b s ⊙ poly b t := by
  induction s with
  | nil => simp
  | cons a s ih => rw [List.cons_append,poly_cons,poly_cons,ih,LV.mul_assoc]

lemma sigma_val (p q r : W) :
    ((sigma p q r).map (val b f)).sum = evaluate f (symm (poly b p) (poly b q) (poly b r)) := by
  simp only [sigma,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,val_poly,
    poly_append,LV.symm,map_add,_root_.add_assoc]

lemma exchange_val (p : W) :
    ((exchange p).map (val b f)).sum =
    evaluate f (symm (inc (b A)) (inc (b T) + inc (b A) ⊙ inc (b T)) (poly b p)) := by
  rw [exchange,List.map_append,List.sum_append,sigma_val,sigma_val,symm_add,map_add]
  simp only [poly_cons,poly_nil,mul_nil]

end
end Br4.Patch
