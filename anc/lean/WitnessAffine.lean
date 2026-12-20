import ScalarModule
import Mathlib.Tactic.Abel

/-! Affine pairs with a positive word as linear part. The module norm
forces the fourth power of every pair to be the identity. -/
namespace Br4.Witness
open Burnside Scalar
variable {r : ℕ}

lemma action_append (s t : Letters r) (f : E r) :
    action (s++t) f = action t (action s f) := by
  induction s generalizing f with
  | nil => rw [action_nil,List.nil_append]
  | cons i l ih => rw [List.cons_append,action_cons,action_cons i l,ih]

@[ext] structure Pair (r : ℕ) where
  lin : E r →+ E r
  tr : E r
  positive : ∃ w, lin = action w

namespace Pair
variable (g h : Pair r)

instance : One (Pair r) := ⟨⟨AddMonoidHom.id _,0,[],AddMonoidHom.ext (fun f => (action_nil f).symm)⟩⟩
instance : Mul (Pair r) := ⟨fun g h =>
  ⟨g.lin.comp h.lin, g.lin h.tr + g.tr, by
    obtain ⟨a,ha⟩ := g.positive
    obtain ⟨b,hb⟩ := h.positive
    exact ⟨b++a,AddMonoidHom.ext (fun f => by rw [AddMonoidHom.comp_apply,ha,hb,action_append])⟩⟩⟩

@[simp] lemma lin_one (v : E r) : (1 : Pair r).lin v = v := rfl
@[simp] lemma tr_one : (1 : Pair r).tr = 0 := rfl
@[simp] lemma lin_mul (v : E r) : (g*h).lin v = g.lin (h.lin v) := rfl
@[simp] lemma tr_mul : (g*h).tr = g.lin h.tr + g.tr := rfl

instance : Monoid (Pair r) where
  mul_assoc a b c := by apply Pair.ext <;> first | rfl | simp [add_assoc]
  one_mul a := by apply Pair.ext <;> first | rfl | simp
  mul_one a := by apply Pair.ext <;> first | rfl | simp

def applyTo (f : E r) := g.lin f + g.tr
lemma apply_mul (f : E r) : (g*h).applyTo f = g.applyTo (h.applyTo f) := by
  simp [applyTo,add_assoc]

theorem fourth : g^4=1 := by
  have all (v : E r) : (g^4).applyTo v = v := by
    rw [show g^4=g*(g*(g*g)) by simp [pow_succ,mul_assoc],apply_mul,apply_mul,apply_mul]
    obtain ⟨w,h⟩ := g.positive
    simp only [applyTo,h]
    exact four_iter w g.tr v
  have t : (g^4).tr=0 := by simpa [applyTo] using all 0
  apply Pair.ext
  · apply AddMonoidHom.ext
    intro v
    simpa [applyTo,t] using all v
  · exact t

instance : Group (Pair r) where
  inv g := g^3
  inv_mul_cancel g := by change g^3*g=1;rw [←pow_succ,fourth]

theorem exponent (r : ℕ) : ExpFour (Pair r) := fourth

lemma cancel_lin (f : E r) : (g⁻¹).lin (g.lin f) = f := by
  rw [←lin_mul,inv_mul_cancel,lin_one]

def inc : E r →+ E r := g.lin - AddMonoidHom.id _
lemma inc_apply (f : E r) : g.inc f = g.lin f - f := rfl
lemma linear (f : E r) : g.lin f = f + g.inc f := by rw [inc_apply];abel

lemma br_lin (f : E r) :
    (bracket g h).inc f = ((h*g)⁻¹).lin (g.inc (h.inc f) + h.inc (g.inc f)) := by
  have eq : (h*g)*(bracket g h) = g*h := by unfold bracket;group
  have hlin : (h*g).lin ((bracket g h).inc f) = g.inc (h.inc f) + h.inc (g.inc f) := by
    rw [inc_apply,map_sub,←lin_mul,eq,lin_mul,lin_mul]
    simp only [inc_apply,map_sub]
    have t := neg_eq_of_add_eq_zero_left (invol (h.lin (g.lin f) - h.lin f - (g.lin f - f)))
    calc
      _ = (g.lin (h.lin f) - g.lin f - (h.lin f - f)) +
          -(h.lin (g.lin f) - h.lin f - (g.lin f - f)) := by abel
      _ = _ := by rw [t];abel
  rw [←hlin,cancel_lin]

lemma br_tr : (bracket g h).tr = ((h*g)⁻¹).lin (g.inc h.tr + h.inc g.tr) := by
  have eq : (h*g)*(bracket g h) = g*h := by unfold bracket;group
  have a := congrArg tr eq
  rw [tr_mul,tr_mul,tr_mul] at a
  have b : (h*g).lin (bracket g h).tr = g.inc h.tr + h.inc g.tr := by
    rw [inc_apply,inc_apply]
    have z := eq_sub_of_add_eq a
    rw [z]
    have e := invol (h.lin g.tr - g.tr)
    have neg := neg_eq_of_add_eq_zero_left e
    calc
      _ = (g.lin h.tr - h.tr) + -(h.lin g.tr - g.tr) := by abel
      _ = _ := by rw [neg]
  rw [←b,cancel_lin]

end Pair
end Br4.Witness
