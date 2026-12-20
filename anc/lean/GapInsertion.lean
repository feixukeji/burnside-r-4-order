import SeparatedNorm

/-! Replacing one actor z with xzy. In particular this operation
commutes with full-support projection when x and y are fresh. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {x y z : I} {l s t w : List I} {u : V I}
set_option maxHeartbeats 1200000

def around (x y z i : I) := if i=z then [x,z,y] else [i]
def sep (x y z : I) := sub (around x y z)
def front (x y : I) : End I := applyTo fun w => match w with
  | [] => wt []
  | a::s => wt (x::a::y::s)

lemma sep_wt (x y z : I) (w : List I) : sep x y z (wt w) = wt (w.flatMap (around x y z)) :=
  sub_wt ..

lemma sep_away (x y : I) (m : z ∉ w) : w.flatMap (around x y z) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.mem_cons,not_or] at m
    rw [List.flatMap_cons,ih m.2,around,if_neg (Ne.symm m.1),List.singleton_append]

lemma sep_at (x y : I) (m : z ∉ s) (n : z ∉ t) :
    (s++z::t).flatMap (around x y z) = s++x::z::y::t := by
  rw [List.flatMap_append,List.flatMap_cons,sep_away _ _ m,sep_away _ _ n,around,if_pos rfl]
  rfl

omit [DecidableEq I] in
lemma sep_order (x y : I) (q : (s++z::t).Perm l) :
    (s++x::z::y::t).Perm (x::y::l) := by
  refine List.perm_middle.trans (List.Perm.cons _ ?_)
  simpa using (List.perm_middle (l₁:=s++[z]) (l₂:=t) (a:=y)).trans
    ((show (s++[z]++t).Perm l by simpa using q).cons y)

omit [DecidableEq I] in
lemma lone (nd : (s++z::t).Nodup) : z ∉ s ∧ z ∉ t := by
  have m := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp nd)).1
  simpa using m

lemma sep_perm (nd : l.Nodup) (mz : z ∈ l) (x y : I) (q : w.Perm l) :
    (w.flatMap (around x y z)).Perm (x::y::l) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr mz)
  obtain ⟨i,j⟩ := lone (q.nodup_iff.mpr nd)
  rw [sep_at _ _ i j]
  exact sep_order _ _ q

lemma sep_mem (nd : l.Nodup) (mz : z ∈ l) (x y : I) (h : u ∈ words l) :
    sep x y z u ∈ words (x::y::l) :=
  maps_to h fun _ q => by rw [sep_wt];exact atom (sep_perm nd mz _ _ q)

lemma flat_z (x y z : I) (w : List I) :
    z ∈ w.flatMap (around x y z) ↔ z ∈ w := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a,h,m⟩
    by_cases e : a=z
    · exact e ▸ h
    simp [around,e,Ne.symm e] at m
  · exact fun h => ⟨z,h,by simp [around]⟩

lemma sep_full (nd : (x::y::l).Nodup) (mz : z ∈ l) :
    (w.flatMap (around x y z)).Perm (x::y::l) ↔ w.Perm l := by
  refine ⟨?_,sep_perm (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2 mz _ _⟩
  intro q
  have m := (flat_z _ _ z _).mp (q.mem_iff.mpr (by simp [mz]))
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp m
  have d := q.nodup_iff.mpr nd
  rw [List.flatMap_append,List.flatMap_cons,around,if_pos rfl] at d
  have n : ((a.flatMap (around x y z)++[x])++z::y::(b.flatMap (around x y z))).Nodup :=
    by simpa using d
  obtain ⟨left,right⟩ := lone n
  have ax : z ∉ a := fun h => left (List.mem_append_left _ ((flat_z _ _ _ _).mpr h))
  have bx : z ∉ b := fun h => right (List.mem_cons_of_mem _ ((flat_z _ _ _ _).mpr h))
  rw [sep_at _ _ ax bx] at q
  exact ((sep_order x y (List.Perm.refl (a++z::b))).symm.trans q).cons_inv.cons_inv

lemma sep_select (nd : (x::y::l).Nodup) (mz : z ∈ l) (u : V I) :
    select (x::y::l) (sep x y z u) = sep x y z (select l u) := by
  induction u using all_ind with
  | z => simp
  | a _ _ h k => simp only [map_add,h,k]
  | m w =>
    rw [sep_wt,select_wt,select_wt]
    simp only [sep_full nd mz,apply_ite (sep x y z),sep_wt,map_zero]

lemma sep_inc (x y : I) (m : z ∉ l) : sep x y z (inc l)=inc l := by
  refine part_eq (part_inc l) (k:=LinearMap.id) ?_
  intro w sub
  rw [sep_wt,sep_away _ _ (fun h => m (sub h))];rfl

end
end Br4.LV
