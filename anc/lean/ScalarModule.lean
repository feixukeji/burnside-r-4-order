import ScalarNorm

/-! A module of contextual tests. Shifts are the augmentation
operators. The two-sided norm condition descends directly to the
module, so building a basis for the associative quotient is unnecessary. -/
namespace Br4.Witness
open Scalar
open Marks (subs concat allocated)
variable {r : ℕ}
def Legal (f : Letters r → F) :=
  (∀ w, r+1 < w.length → f w = 0) ∧
  ∀ s w t : Letters r, ((allocated w).map (fun z => f (s++z++t))).sum = 0

def tests (r : ℕ) : AddSubgroup (Letters r → F) where
  carrier := {f | Legal f}
  zero_mem' := by simp [Legal]
  add_mem' := by
    intro f g a b
    exact ⟨fun w h => by rw [Pi.add_apply,a.1 w h,b.1 w h,add_zero],
      fun s w t => by simp only [Pi.add_apply,List.sum_map_add,a.2 s w t,b.2 s w t,add_zero]⟩
  neg_mem' := by
    intro f hf
    have eq : -f=f := funext (fun _ => neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _))
    rwa [eq]

abbrev E (r : ℕ) := ↥(tests r)
def seed (r : ℕ) : E r := ⟨extension,by
  refine ⟨?_,Scalar.norm⟩
  intro w h
  simp [extension,show w.length≠r by omega,h.ne']⟩

lemma invol (f : E r) : f+f=0 := Subtype.ext (funext (fun _ => CharTwo.add_self_eq_zero _))

def shift (s : Letters r) : E r →+ E r where
  toFun f := ⟨fun v => f.val (s++v),by
    refine ⟨fun w h => f.property.1 _ (by rw [List.length_append];omega),?_⟩
    intro u w t
    simpa only [List.append_assoc] using f.property.2 (s++u) w t⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma shift_comp (s t : Letters r) (f : E r) :
    shift t (shift s f) = shift (s++t) f := by
  apply Subtype.ext;funext w
  change f.val (s++(t++w)) = f.val (s++t++w)
  rw [List.append_assoc]

def multiple (l : List (Letters r)) : E r →+ E r where
  toFun f := (l.map (fun v => shift v f)).sum
  map_zero' := by simp
  map_add' f g := by simp only [map_add,List.sum_map_add]

lemma shift_multiple (s : Letters r) (l : List (Letters r)) (f : E r) :
    shift s (multiple l f) = multiple (l.map (· ++ s)) f := by
  change shift s (l.map (fun v => shift v f)).sum = _
  rw [map_list_sum,List.map_map]
  simp only [Function.comp_def,shift_comp,multiple,AddMonoidHom.coe_mk,ZeroHom.coe_mk,List.map_map]

lemma multiple_concat (s t : List (Letters r)) (f : E r) :
    multiple t (multiple s f) = multiple (concat s t) f := by
  induction s with
  | nil => simp [multiple,concat]
  | cons w s ih =>
    have h : multiple (w::s) f = shift w f + multiple s f := rfl
    rw [h,map_add,ih]
    simp only [concat,List.flatMap_cons,multiple,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      List.map_append,List.sum_append,List.map_map,Function.comp_def,shift_comp]

def diff (w : Letters r) : E r →+ E r := multiple (subs w)

def atWord (t : Letters r) : E r →+ F where
  toFun f := f.val t
  map_zero' := rfl
  map_add' _ _ := rfl

theorem operator_cube (w : Letters r) (f : E r) : diff w (diff w (diff w f)) = 0 := by
  rw [diff,multiple_concat _ _ f,multiple_concat]
  apply Subtype.ext;funext t
  change atWord t (((allocated w).map fun v => shift v f).sum) = 0
  rw [map_list_sum,List.map_map]
  exact f.property.2 [] w t

def action (w : Letters r) : E r →+ E r where
  toFun f := f + diff w f
  map_zero' := by simp
  map_add' f g := by rw [map_add,add_add_add_comm]

lemma action_nil (f : E r) : action [] f = f := by
  simp [action,diff,subs,multiple]

lemma action_one (i : Fin r) (f : E r) : action [i] f = f + shift [i] f := by
  simp [action,diff,subs,multiple]

lemma action_cons (i : Fin r) (w : Letters r) (f : E r) :
    action (i::w) f = action w (action [i] f) := by
  rw [action_one,map_add]
  simp only [action,diff,multiple,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    subs,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_nil,List.sum_cons,add_zero,List.map_map,Function.comp_def,shift_comp,List.singleton_append]
  simp only [add_assoc,add_left_comm,add_comm]

lemma four_iter (w : Letters r) (b f : E r) :
    let R := fun v => action w v + b
    R (R (R (R f))) = f := by
  let R := fun v => action w v + b
  have twice (v) : R (R v) = v + diff w (diff w v) + diff w b := by
    change action w (action w v + b) + b = _
    rw [map_add]
    change ((v + diff w v) + diff w (v + diff w v)) + (b + diff w b) + b = _
    rw [map_add]
    calc
      _ = v + diff w (diff w v) + diff w b + (diff w v + diff w v) + (b+b) := by simp only [add_assoc,add_left_comm,add_comm]
      _ = _ := by rw [invol,invol,add_zero,add_zero]
  change R (R (R (R f))) = f
  rw [twice,twice]
  simp only [map_add,operator_cube,add_zero]
  calc
    _ = f + (diff w (diff w f) + diff w (diff w f)) + (diff w b + diff w b) := by simp only [add_left_comm,add_comm]
    _ = f := by rw [invol,invol,add_zero,add_zero]

end Br4.Witness
