import ProperNorm

/-! Substitution of a unit product at a formal operator label. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I J : Type} {w : List J} {i : J} {x : I}
set_option maxHeartbeats 1000000

def mon (b : J → List I) (w : List J) :=
  w.foldr (fun j v => inc (b j)⊙v) (wt [])
def insertUnits (b : J → List I) := applyTo (mon b)

variable (b : J → List I)
@[simp] lemma mon_nil : mon b []=wt [] := rfl
lemma mon_cons (j : J) (w : List J) : mon b (j::w) = inc (b j)⊙mon b w := rfl
@[simp] lemma mon_one (j : J) : mon b [j]=inc (b j) := by rw [mon_cons,mon_nil,mul_nil]
lemma mon_app (s t : List J) : mon b (s++t)=mon b s⊙mon b t := by
  induction s with
  | nil => simp
  | cons j s ih => rw [List.cons_append,mon_cons,mon_cons,ih,LV.mul_assoc]

lemma sub_unit (w : List J) : insertUnits b (wt w)=mon b w := app_wt ..
lemma sub_prod (u v : V J) : insertUnits b (u⊙v)=insertUnits b u ⊙ insertUnits b v := by
  induction u using all_ind with
  | z => simp
  | a _ _ h k => rw [add_mul,map_add,h,k,map_add,add_mul]
  | m s =>
    induction v using all_ind with
    | z => simp
    | a _ _ h k => rw [mul_add,map_add,h,k,map_add,mul_add]
    | m t => rw [wt_wt,sub_unit,sub_unit,sub_unit,mon_app]

lemma sub_increment (w : List J) : insertUnits b (inc w)=inc (w.flatMap b) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [inc_cons,map_add,map_add,sub_prod,ih,sub_unit,mon_one,List.flatMap_cons,inc_app,
      add_comm (inc (b a)) (inc (w.flatMap b))]

lemma sub_norm (s w t : List J) :
    ((Marks.allocated w).map (fun v => mon b (s++v++t))).sum =
    mon b s ⊙ power (inc (w.flatMap b)) ⊙ mon b t := by
  have k := congrArg (insertUnits b) (allocated w)
  rw [sub_prod b,sub_prod b,sub_increment b,total,map_list_sum,List.map_map] at k
  have r : ((Marks.allocated w).map (mon b)).sum=power (inc (w.flatMap b)) := by
    simpa only [Function.comp_def,sub_unit,power] using k
  rw [←r,←after_eq,map_list_sum,map_list_sum]
  simp only [List.map_map,Function.comp_def,after_eq,mon_app]

lemma mon_hit (g : b i=[x]) (m : i∈w) : mon b w ∈ marked x := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
  rw [mon_app,mon_cons,g,inc_one]
  exact mul_has_right (mul_has_left (has (word _) List.mem_cons_self) _) _

lemma mon_avoid (g : ∀ a, x∈b a → a=i) (m : i ∉ w) : mon b w ∈ avoid x := by
  induction w with
  | nil => exact avoid_last (by simp)
  | cons a w ih =>
    rw [mon_cons]
    simp only [List.mem_cons,not_or] at m
    exact avoid_mul (avoid_inc (fun r => m.1 (g a r).symm)) (ih m.2)

lemma mon_repeat [DecidableEq J] (g : b i=[x]) (h : 1 < w.count i) :
    mon b w ∈ part (repeats x) := by
  obtain ⟨s,t,r,rfl⟩ := Forms.extract_two i w h
  have e : s++i::(t++i::r)=(s++[i])++(t++i::r) := by simp
  rw [e,mon_app]
  exact repeat_two (mon_hit b g (by simp)) (mon_hit b g (by simp))

lemma mon_map (f : I → I) (p : J → J) (k : ∀ i, (b i).map f=b (p i)) (w : List J) :
    rename f (mon b w) = mon b (w.map p) := by
  have incMap (v : List I) : rename f (inc v)=inc (v.map f) := by
    simp only [inc,total,map_list_sum,Marks.subs_map,List.map_map,Function.comp_def,rename_wt]
  induction w with
  | nil => simp
  | cons i w ih => rw [mon_cons,rename_mul,incMap,ih,k,List.map_cons,mon_cons]

lemma rename_select [DecidableEq I] (f : I → I) (hf : Function.Involutive f) (l : List I) (u : V I) :
    rename f (select l u)=select (l.map f) (rename f u) := by
  induction u using all_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | m w =>
    have g : (w.map f).Perm (l.map f) ↔ w.Perm l := by
      refine ⟨fun p => ?_,fun p => p.map _⟩
      have k := p.map f
      rwa [List.map_map,List.map_map,show f ∘ f=id from funext hf,List.map_id,List.map_id] at k
    rw [select_wt,rename_wt,select_wt]
    simp only [g,apply_ite (rename f),map_zero,rename_wt]

end
end Br4.LV
