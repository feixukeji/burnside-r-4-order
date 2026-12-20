import PolyCalc
import WordParts

/-! Norms, repeats and contexts when evaluating formal words. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {l r s w t : List I} {u v : V I} {z : I}
set_option maxHeartbeats 1050000
abbrev Reading (I : Type) [DecidableEq I] := Marks.E I Patch.B

lemma eval_reader {g : Test I} (m : u ∈ words l) (n : l.Nodup) (h : rel l ≤ LinearMap.ker g) :
    evaluate (reader n h) u = g u := trimmed m _

lemma eval_out {g : Test I} (n : l.Nodup) (h : rel l ≤ LinearMap.ker g)
    (w : List I) (off : ¬w.Perm l) : evaluate (reader n h) (wt w) = 0 := by
  change applyTo (trim l g) (wt w) = _
  rw [app_wt,trim,if_neg off]

lemma eval_frame (f : Reading I) (s t : List I) (u : V I) :
    evaluate (Block.frame s t f) u = evaluate f (frame s t u) := by
  have g : evaluate (Block.frame s t f) = (evaluate f).comp (frame s t) := by
    apply lin_ext
    intro w
    rw [LinearMap.comp_apply,frame_wt,eval_wt,eval_wt];rfl
  exact LinearMap.congr_fun g u

lemma eval_zero (f : Reading I) (w : List I) (off : ¬w.Nodup) :
    evaluate f (wt w) = 0 := by rw [eval_wt,f.property.2.1 _ off,toAdd_one]

lemma eval_repeat (f : Reading I) (m : u ∈ part (repeats z)) : evaluate f u=0 := by
  apply part_zero m
  rintro _ ⟨a,b,c,rfl⟩
  apply eval_zero
  intro h
  exact (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1
    (List.mem_append_right _ List.mem_cons_self)

lemma eval_power (f : Reading I) (w : List I) : evaluate f (power (inc w))=0 := by
  rw [power,←allocated,total,map_list_sum,List.map_map]
  simp only [Function.comp_def,eval_wt]
  exact congrArg Multiplicative.toAdd (Marks.norm_arbitrary f.val f.property.2.1
    (fun z hz => by simpa using f.property.2.2 [] z [] hz) w)

omit [DecidableEq I] in
lemma mul_has_left (h : u ∈ part (fun w => z ∈ w)) (v : V I) :
    u⊙v ∈ part (fun w => z ∈ w) := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [mul_add];exact add_mem h k
  | m w => exact part_mul h (part_atom (p:=fun a => a=w) rfl) (fun _ _ h _ => List.mem_append_left _ h)

omit [DecidableEq I] in
lemma mul_has_right (h : u ∈ part (fun w => z ∈ w)) (v : V I) :
    v⊙u ∈ part (fun w => z ∈ w) := by
  induction v using all_ind with
  | z => simp
  | a _ _ h k => rw [add_mul];exact add_mem h k
  | m w => exact part_mul (part_atom (p:=fun a => a=w) rfl) h (fun _ _ _ h => List.mem_append_right _ h)

lemma eval_deriv (f : Reading I) (m : u ∈ part (fun w => z ∈ w)) (v : V I) :
    evaluate f (deriv u v)=0 := by
  rw [deriv,map_add,map_add,eval_repeat f (part_repeat_mul (repeat_two m m) v).1,
    eval_repeat f (repeat_two (mul_has_left m v) m),eval_repeat f (repeat_two (mul_has_right m v) m),
    add_zero,add_zero]

lemma eval_power_add (f : Reading I) (m : v ∈ part (fun w => z ∈ w)) (u : V I) :
    evaluate f (power (u+v))=evaluate f (power u)+evaluate f (deriv u v) := by
  have p : evaluate f (power v)=0 := eval_repeat f (part_repeat_mul (repeat_two m m) v).1
  rw [power_add,map_add,map_add,map_add,p,eval_deriv f m,add_zero,add_zero]

lemma eval_select (g : Test I) (n : l.Nodup) (h : rel l ≤ LinearMap.ker g) (u : V I) :
    evaluate (reader n h) u = g (select l u) := by
  have eq : evaluate (reader n h) = g.comp (select l) := by
    apply lin_ext;intro w
    change applyTo (trim l g) (wt w) = _
    rw [app_wt,trim,LinearMap.comp_apply,select_wt]
    split <;> simp
  exact LinearMap.congr_fun eq u

end
end Br4.LV
