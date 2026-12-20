import BlockRun
import WordTests

/-! Formal symbols act by augmentation increments of arbitrary
positive words. Consequently every contextual norm is sound after
the substitution, including norms involving repeated symbols. -/
namespace Br4.Block
open Marks
variable {I J D : Type*} [DecidableEq I] [CommGroup D]
variable (b : J → List I)
set_option maxHeartbeats 700000

def run (s : List J) : E I D →* E I D where
  toFun f := s.foldl (fun v i => diff (b i) v) f
  map_one' := by
    induction s with
    | nil => rfl
    | cons i s ih => rw [List.foldl_cons,map_one];exact ih
  map_mul' f g := by
    induction s generalizing f g with
    | nil => rfl
    | cons i s ih => rw [List.foldl_cons,map_mul];exact ih _ _

lemma run_append (f : E I D) (l s : List J) :
    run b (l++s) f = run b s (run b l f) := List.foldl_append

lemma run_cons (f : E I D) (i : J) (s : List J) :
    run b (i::s) f = run b s (diff (b i) f) := rfl

def sum (l : List (List J)) : E I D →* E I D where
  toFun f := (l.map (fun w => run b w f)).prod
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul,List.prod_map_mul]

lemma sum_concat (f : E I D) (l r : List (List J)) :
    sum b (concat l r) f = sum b r (sum b l f) := by
  induction l with
  | nil => simp [sum,concat]
  | cons w l ih =>
    have eq : sum b (w::l) f = run b w f * sum b l f := rfl
    rw [eq,map_mul,←ih]
    simp only [concat,List.flatMap_cons,sum,MonoidHom.coe_mk,OneHom.coe_mk,
      List.map_map,List.map_append,List.prod_append,Function.comp_def,run_append]

lemma action_cat (s t : List I) (f : E I D) :
    action (s++t) f = action t (action s f) := by
  induction s generalizing f with
  | nil => rw [action_nil,List.nil_append]
  | cons i s ih => rw [List.cons_append,action_cons,action_cons i s,ih]

lemma subs_operator (s : List J) (f : E I D) :
    sum b (subs s) f = diff (s.flatMap b) f := by
  suffices eq : f * sum b (subs s) f = action (s.flatMap b) f from mul_left_cancel eq
  induction s generalizing f with
  | nil => simp [sum,subs,action_nil]
  | cons i s ih =>
    rw [List.flatMap_cons,action_cat,←ih]
    have roll : action (b i) f = f * diff (b i) f := rfl
    rw [roll,map_mul]
    simp only [subs,sum,MonoidHom.coe_mk,OneHom.coe_mk,List.map_append,List.map_cons,
      List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,List.map_map,
      Function.comp_def,run_cons,mul_one]
    rw [show run b [] (diff (b i) f) = diff (b i) f from rfl]
    ac_rfl

theorem allocated_one (s : List J) (f : E I D) :
    sum b (allocated s) f = 1 := by
  rw [allocated,sum_concat,sum_concat,subs_operator,subs_operator,subs_operator,operator_cube]

def read (f : E I D) (w : List J) := atWord [] (run b w f)

lemma read_two (f : E I D) (w : List J) : read b f w * read b f w = 1 :=
  (run b w f).property.1 _

theorem relation (f : E I D) (s w t : List J) :
    ((allocated w).map (fun z => read b f (s++z++t))).prod = 1 := by
  have eq := congrArg ((atWord []).comp (run b t)) (allocated_one b w (run b s f))
  rw [map_one,MonoidHom.comp_apply] at eq
  change atWord [] (run b t (((allocated w).map (fun l => run b l (run b s f))).prod)) = 1 at eq
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map] at eq
  simp only [read,run_append,Function.comp_def] at eq ⊢
  exact eq

end Br4.Block
