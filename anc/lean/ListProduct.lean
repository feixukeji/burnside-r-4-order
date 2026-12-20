import ListDual

/-! Concatenation and ordered products of units on the word space.
All equalities in this file hold before imposing any relations. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I J D : Type} [AddCommGroup D] [Module F D]
set_option maxHeartbeats 1100000

def times : V I →ₗ[F] V I →ₗ[F] V I := applyTo fun w => frame w []
scoped infixl:72 " ⊙ " => Br4.LV.times

lemma mul_add (u v w : V I) : u ⊙ (v+w)=u⊙v + u⊙w := map_add _ _ _
lemma add_mul (u v w : V I) : (u+v) ⊙ w=u⊙w + v⊙w := by
  rw [map_add,LinearMap.add_apply]
@[simp] lemma mul_zero (u : V I) : u ⊙ 0=0 := map_zero _
@[simp] lemma zero_mul (u : V I) : 0 ⊙ u=0 := by rw [map_zero];rfl

lemma wt_mul (s : List I) (v : V I) : wt s ⊙ v = frame s [] v := by rw [times,app_wt]
@[simp] lemma wt_wt (s t : List I) : wt s ⊙ wt t = wt (s++t) := by
  rw [wt_mul,frame_wt,List.append_nil]

def after (v : V I) : End I := times.flip v
lemma after_eq (v u : V I) : after v u = u⊙v := rfl

lemma all_ind {p : V I → Prop} (v : V I) (z : p 0) (m : ∀ w, p (wt w))
    (a : ∀ u v, p u → p v → p (u+v)) : p v := by
  induction v using Finsupp.induction_linear with
  | zero => exact z
  | add u v hu hv => exact a _ _ hu hv
  | single w c =>
    rcases cases₂ c with rfl|rfl
    · rw [Finsupp.single_zero];exact z
    · exact m w

lemma after_wt (s : List I) (u : V I) : u ⊙ wt s = frame [] s u := by
  have e : after (wt s) = frame [] s := by apply lin_ext;intro w;simp [after_eq]
  exact LinearMap.congr_fun e u

lemma frame_eq (s t : List I) (u : V I) : frame s t u = wt s ⊙ u ⊙ wt t := by
  have e : frame s t = (after (wt t)).comp (times (wt s)) := by
    apply lin_ext;intro w;simp [after_eq]
  exact LinearMap.congr_fun e u

lemma mul_assoc (u v w : V I) : (u ⊙ v) ⊙ w = u ⊙ (v ⊙ w) := by
  induction u using all_ind with
  | z => simp
  | a _ _ h k => rw [add_mul,add_mul,add_mul,h,k]
  | m a =>
    induction v using all_ind with
    | z => simp
    | a _ _ h k => rw [mul_add,add_mul,add_mul,mul_add,h,k]
    | m b =>
      induction w using all_ind with
      | z => simp
      | a _ _ h k => rw [mul_add,mul_add,mul_add,h,k]
      | m c => simp

@[simp] lemma nil_mul (w : V I) : wt [] ⊙ w = w := by
  induction w using all_ind with
  | z => simp
  | a _ _ h k => rw [mul_add,h,k]
  | m _ => simp

@[simp] lemma mul_nil (w : V I) : w ⊙ wt [] = w := by
  induction w using all_ind with
  | z => simp
  | a _ _ h k => rw [add_mul,h,k]
  | m _ => simp

lemma sub_mul (f : I → List J) (u v : V I) : sub f (u⊙v) = sub f u ⊙ sub f v := by
  induction u using all_ind with
  | z => simp
  | a _ _ h k => rw [add_mul,map_add,map_add,add_mul,h,k]
  | m s =>
    induction v using all_ind with
    | z => simp
    | a _ _ h k => rw [mul_add,map_add,map_add,mul_add,h,k]
    | m t => simp

lemma rev_mul (u v : V I) : rev (u⊙v) = rev v ⊙ rev u := by
  induction u using all_ind with
  | z => simp
  | a _ _ h k => rw [add_mul,map_add,map_add,mul_add,h,k]
  | m s =>
    induction v using all_ind with
    | z => simp
    | a _ _ h k => rw [mul_add,map_add,map_add,add_mul,h,k]
    | m t => simp

def total (l : List (List I)) := (l.map wt).sum

lemma total_concat (u v : List (List I)) : total (Marks.concat u v)=total u ⊙ total v := by
  induction u with
  | nil => simp [Marks.concat,total]
  | cons a u ih =>
    have k : total (a::u) = wt a + total u := rfl
    rw [k,add_mul,←ih,wt_mul,total,total,map_list_sum]
    simp only [total,Marks.concat,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,frame_wt,List.append_nil]

def inc (w : List I) : V I := total (Marks.subs w)
def unit (w : List I) : V I := wt [] + inc w
lemma inc_cons (a : I) (w : List I) : inc (a::w) = inc w + wt [a] + wt [a] ⊙ inc w := by
  rw [wt_mul,inc,inc,total,total,map_list_sum]
  simp [Marks.subs,List.map_map,Function.comp_def,add_assoc]

@[simp] lemma inc_nil : inc ([] : List I)=0 := rfl
@[simp] lemma inc_one (a : I) : inc [a] = wt [a] := by simp [inc_cons]
lemma unit_app (s t : List I) : unit (s++t) = unit s ⊙ unit t := by
  induction s with
  | nil => simp [unit]
  | cons a s ih =>
    have g (v : List I) : unit (a::v) = unit [a] ⊙ unit v := by
      rw [unit,unit,unit,inc_one,inc_cons]
      simp only [add_mul,mul_add,mul_nil,nil_mul]
      ac_rfl
    rw [List.cons_append,g,g s,ih,mul_assoc]

lemma inc_app (s t : List I) : inc (s++t) = inc s + inc t + inc s ⊙ inc t := by
  have k := unit_app s t
  simp only [unit,mul_add,add_mul,mul_nil,nil_mul] at k
  exact add_left_cancel (k.trans (by simp [add_assoc]))

lemma allocated (w : List I) :
    total (Marks.allocated w) = inc w ⊙ inc w ⊙ inc w := by
  rw [Marks.allocated,total_concat,total_concat];rfl

lemma sub_inc (f : I → List J) (w : List I) :
    sub f (inc w)=total ((Marks.subs w).map (List.flatMap f)) := by
  simp only [inc,total,map_list_sum,List.map_map,Function.comp_def,sub_wt]

end
end Br4.LV
