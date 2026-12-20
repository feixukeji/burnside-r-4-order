import ProperEnding

/-! Replace a single occurrence by any ordering of three fixed
actors. Projection to the new support commutes with this substitution. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z t : I} {l w p s r : List I} {v : V I}
set_option maxHeartbeats 1150000

def fill (z : I) (p : List I) (a : I) := if a=z then p else [a]
def plug (z : I) (p : List I) := sub (fill z p)
lemma fill_else (p : List I) (m : z ∉ s) : s.flatMap (fill z p)=s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.mem_cons,not_or] at m
    rw [List.flatMap_cons,ih m.2,fill,if_neg (Ne.symm m.1),List.singleton_append]

lemma plug_away (p : List I) (m : z ∉ l) (g : v ∈ words l) : plug z p v=v := by
  refine eq_on g (g:=LinearMap.id) ?_
  intro w q
  rw [plug,sub_wt,fill_else p (mt q.mem_iff.mp m)];rfl

lemma plug_at (p : List I) (m : z ∉ s) (n : z ∉ r) :
    plug z p (wt (s++z::r))=wt (s++(p++r)) := by
  rw [plug,sub_wt,List.flatMap_append,List.flatMap_cons,fill_else _ m,fill_else _ n,fill,if_pos rfl]

lemma fill_perm (q : p.Perm [x,z,y]) (w : List I) :
    (w.flatMap (fill z p)).Perm (w.flatMap (around x y z)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons,List.flatMap_cons,fill,around]
    split
    · exact q.append ih
    · exact ih.cons _

lemma plugged (h : TwoNew x y l) (mz : z∈l) (q : p.Perm [x,z,y]) (m : v ∈ words l) :
    plug z p v ∈ words (x::y::l) := by
  apply maps_to m
  intro w g
  rw [plug,sub_wt]
  exact atom ((fill_perm q w).trans (sep_perm h.nd mz _ _ g))

lemma plug_select (h : TwoNew x y l) (mz : z∈l) (q : p.Perm [x,z,y]) (v : V I) :
    plug z p (select l v)=select (x::y::l) (plug z p v) := by
  induction v using all_ind with
  | z => simp
  | a _ _ g k => rw [map_add,map_add,map_add,map_add,g,k]
  | m w =>
    have e : (w.flatMap (fill z p)).Perm (x::y::l) ↔ w.Perm l := by
      rw [←sep_full h.clean mz]
      exact ⟨fun g => (fill_perm q w).symm.trans g,fun g => (fill_perm q w).trans g⟩
    rw [select_wt,plug,sub_wt,select_wt]
    simp only [e,apply_ite (sub _),sub_wt,map_zero]

lemma plug_row (h : TwoNew x y l) (mz : z∈l) (q : p.Perm [x,z,y])
    (g : (s++w++r).Perm l) (off : z ∉ w) :
    plug z p (row s w r) ∈ rel (x::y::l) := by
  have d := (fill_perm q _).trans (sep_perm h.nd mz _ _ g)
  rw [List.flatMap_append,List.flatMap_append,fill_else _ off] at d
  have e := plug_away p off (cubic_words w)
  rw [row,frame_eq,plug,sub_mul,sub_mul,sub_wt,sub_wt]
  rw [plug] at e
  rw [e,←frame_eq]
  exact row_mem d

lemma plug_inc (p : List I) (g : z ∉ w) : plug z p (inc w)=inc w := by
  refine part_eq (part_inc w) (k:=LinearMap.id) ?_
  intro s m
  rw [plug,sub_wt,fill_else _ (fun h => g (m h))];rfl

lemma plug_final (p : List I) (g : z ∉ w) (n : t≠z) :
    plug z p (finalPart w t (wt [z]))=finalPart w t (wt p) := by
  have a := plug_inc p g
  have b : plug z p (wt [t])=wt [t] := by rw [plug,sub_wt,fill_else _ (by simp [n.symm])]
  have c : plug z p (wt [z])=wt p := by simp [plug,fill]
  unfold plug at *
  simp only [finalPart,LV.symm,map_add (sub _),sub_mul,a,b,c]

def modify (x y z : I) : End I := plug z [x,z,y] + plug z [x,y,z] + plug z [z,x,y]
lemma mod_apply (x y z : I) (u : V I) :
    modify x y z u=plug z [x,z,y] u + plug z [x,y,z] u + plug z [z,x,y] u := rfl
lemma mod_at (x y : I) (m : z ∉ s) (n : z ∉ r) :
    modify x y z (wt (s++z::r)) =
    wt (s++x::z::y::r)+wt (s++x::y::z::r)+wt (s++z::x::y::r) := by
  rw [mod_apply,plug_at _ m n,plug_at _ m n,plug_at _ m n];rfl

lemma mod_words (h : TwoNew x y l) (mz : z ∈ l) (m : v ∈ words l) :
    modify x y z v ∈ words (x::y::l) :=
  add_mem (add_mem (plugged h mz (.refl _) m) (plugged h mz (.cons _ (.swap _ _ _)) m))
    (plugged h mz (.swap _ _ _) m)

end
end Br4.LV
