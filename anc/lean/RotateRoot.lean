import AdjointNorm

/-! Exchange the initial letter with a specified actor. On s z t
the new actor expression is the associative commutator [z,s] followed
by t. We set the extension to zero unless z occurs exactly once. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {z : I} {s t l w : List I} {a b u v : V I}
set_option maxHeartbeats 900000

def seek (z : I) (p : List I) : List I → V I
  | [] => 0
  | i::w => if i=z then (if z ∈ w then 0 else dyn z (wt p)⊙wt w)
    else seek z (p++[i]) w

def rot (z : I) := applyTo (seek z [])

lemma seek_start (h : z ∉ s) (p t : List I) : seek z p (s++t) = seek z (p++s) t := by
  induction s generalizing p with
  | nil => simp
  | cons a s ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.cons_append,seek,if_neg (Ne.symm h.1),ih h.2,List.append_assoc,List.singleton_append]

lemma rot_at (m : z ∉ s) (n : z ∉ t) :
    rot z (wt (s++z::t)) = dyn z (wt s)⊙wt t := by
  rw [rot,app_wt,seek_start m,List.nil_append,seek,if_pos rfl,if_neg n]

lemma rot_off (m : z ∉ w) : rot z (wt w)=0 := by
  have h := seek_start m [] []
  rw [List.append_nil] at h
  rw [rot,app_wt,h,seek]

lemma seek_repeat (h : 1 < w.count z) (p : List I) : seek z p w=0 := by
  induction w generalizing p with
  | nil => simp at h
  | cons a w ih =>
    by_cases e : a=z
    · subst a
      rw [List.count_cons_self] at h
      rw [seek,if_pos rfl,if_pos (List.count_pos_iff.mp (by omega))]
    rw [List.count_cons_of_ne e] at h
    rw [seek,if_neg e];exact ih h _

lemma rot_rep (m : u ∈ part (repeats z)) : rot z u=0 := by
  apply part_zero m
  rintro _ ⟨a,b,c,rfl⟩
  rw [rot,app_wt]
  exact seek_repeat (by rw [List.count_append,List.count_cons_self,List.count_append,
    List.count_cons_self];omega) _

lemma rot_out (m : u ∈ avoid z) : rot z u=0 := part_zero m (fun _ p => rot_off p)

lemma rot_mul (ha : a ∈ avoid z) (hb : b ∈ avoid z) :
    rot z (a⊙wt [z]⊙b) = dyn z a⊙b := by
  refine part_ind (d:=fun r => rot z (r⊙wt [z]⊙b)=dyn z r⊙b) ha (by simp) ?_ ?_
  · intro p off
    refine part_ind (d:=fun r => rot z (wt p⊙wt [z]⊙r)=dyn z (wt p)⊙r) hb (by simp) ?_ ?_
    · intro q live
      rw [wt_wt,wt_wt,List.append_assoc,List.singleton_append,rot_at off live]
    · intro _ _ h k;rw [mul_add,map_add,mul_add,h,k]
  · intro _ _ h k;rw [add_mul,add_mul,map_add,h,k,map_add (dyn z),add_mul]

lemma rot_words (m : u ∈ words l) (z : I) : rot z u ∈ words l := by
  apply maps_to m
  intro w q
  by_cases k : z ∈ w
  · by_cases r : 1 < w.count z
    · rw [rot,app_wt,seek_repeat r];exact zero_mem _
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp k
    rw [List.count_append,List.count_cons_self] at r
    have a : z ∉ s := List.count_eq_zero.mp (by omega)
    have b : z ∉ t := List.count_eq_zero.mp (by omega)
    rw [rot_at a b]
    have h : ((z::s)++t).Perm l := List.perm_middle.symm.trans q
    rw [←words_perm h];exact words_mul (dyn_words z (word _)) (word _)
  rw [rot_off k];exact zero_mem _

lemma rot_select (l : List I) (z : I) (u : V I) :
    rot z (select l u)=select l (rot z u) := by
  induction u using all_ind with
  | z => simp
  | a _ _ h k => simp only [map_add,h,k]
  | m w =>
    rw [select_wt]
    split
    · rename_i p;exact (select_of (rot_words (atom p) z)).symm
    · rename_i p
      rw [map_zero]
      symm
      apply zero_on (rot_words (word w) z)
      intro r h
      rw [select_wt,if_neg (fun e => p (h.symm.trans e))]

omit [DecidableEq I] in
lemma avoid_last (m : z ∉ s) : wt s ∈ avoid z := part_atom m
omit [DecidableEq I] in
lemma avoid_letter (m : z ≠ x) : wt [x] ∈ avoid z := part_atom (by simpa using m)

end
end Br4.LV
