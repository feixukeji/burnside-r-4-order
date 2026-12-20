import FacePlane
import CubicRows
import RootSpan

/-! Deleted contextual norms, truncated after the first repeated weight.
Only the initial generator has elementary abelian normal closure here. -/
namespace Br4.Face.Root
open Burnside Subgroup Finset
variable {r : ℕ} [NeZero r]
set_option maxHeartbeats 1200000

def raw (s w t : W r) := (Marks.allocated w).map fun z => s++z++t

lemma delete_ok (i : Fin r) : bad (∅ : Finset (Fin r)) ≤ (bad (∅ : Finset (Fin r))).comap (Br4.erase r i.val) := by
  apply (closure_le _).mpr
  rintro z ⟨s,e,h,m⟩
  rw [SetLike.mem_coe,mem_comap,h i]
  split
  · exact one_mem _
  · exact Subgroup.subset_closure ⟨s,e,h,m⟩

def delete (i : Fin r) := QuotientGroup.map (bad (∅ : Finset (Fin r))) (bad (∅ : Finset (Fin r))) (Br4.erase r i.val) (delete_ok i)

lemma del_at (i j : Fin r) : delete i (y j) = if j=i then 1 else y j := by
  change π (Br4.erase r i.val (x j)) = _
  simp only [Br4.erase,subst_x,y,Fin.ext_iff,apply_ite π,map_one]

lemma project_actors (l : List (W r)) (zero : (l.map col).prod = 1)
    (s : W r) (avail : (0:Fin r) ∉ s) :
    ((l.filter fun w => s.all (fun j => w.contains j)).map col).prod = 1 := by
  induction s generalizing l with
  | nil => simpa using zero
  | cons i s ih =>
    have hi : (0:Fin r) ≠ i ∧ (0:Fin r) ∉ s := by simpa using avail
    have fixed := (del_at i 0).trans (if_neg hi.1)
    have e := Marks.sieve elementary (delete i) col member
      (fun w => w.contains i) (fun w => by
        simpa [col] using
          Marks.act_deleted y (delete i) i (y 0) fixed (del_at i) w) l
    rw [zero,map_one,mul_one] at e
    have h := ih _ e.symm hi.2
    simpa only [List.filter_filter,List.all_cons,Bool.and_comm] using h

lemma lawQ : ExpFour (Q r) := by
  intro u
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (bad (∅ : Finset (Fin r))) u
  rw [←map_pow,law,map_one]

lemma raw_one (s w t : W r) : ((raw s w t).map col).prod = 1 := by
  have base := Marks.allocated_eq lawQ elementary (member s) y w
  have tail := Marks.act_prod elementary (Marks.act y (col s))
    (fun _ => Marks.act_mem (member s) _ _) y t (Marks.allocated w)
  unfold Marks.combine at base
  rw [base,Marks.act_one] at tail
  unfold raw
  simp only [List.map_map,Function.comp_def,col,Marks.act_append] at tail ⊢
  exact tail.symm

lemma high_zero (w : W r) (h : r+1 ≤ w.length) : col w = 1 := by
  rw [←read_comb,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
  apply Subgroup.subset_closure
  refine ⟨_,empty_subset _,exact_act (Marks.gen 0) w,Or.inr (Or.inl ?_)⟩
  have b := card_le_univ (({0} : Finset (Fin r)) ∪ w.toFinset)
  rw [Fintype.card_fin] at b
  exact down (Marks.act_weight x w (all_zero root)) (by omega)

lemma truncate (l : List (W r)) :
    ((l.filter fun w => decide (w.length < r+1)).map col).prod = (l.map col).prod := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.filter_cons]
    split
    · rw [List.map_cons,List.prod_cons,ih];rfl
    · rename_i e
      rw [List.map_cons,List.prod_cons,high_zero _ (by simpa using e),one_mul,ih]


def keepRow (actors : W r) (L : List (W r)) :=
  (L.filter fun w => actors.all (fun j => w.contains j)).filter fun w => decide (w.length < r+1)

theorem projected (actors : W r) (avoid : (0 : Fin r) ∉ actors) (s w t : W r) :
    ((keepRow actors (raw s w t)).map col).prod = 1 := by
  rw [keepRow,truncate]
  exact project_actors _ (raw_one _ _ _) actors avoid

/-- Restore the initial letter after summing rows with cancelling
lowest component. The only remaining error comes from doubling it. -/
theorem lift_relation (hr : 2 ≤ r) (l : List (W r))
    (h : (l.map col).prod = 1) (full : ∀ w ∈ l, ∀ j, j = 0 ∨ j ∈ w) :
    ∃ u ∈ joint (r+1), q (r+1) (dbl u) = q (r+1) (l.map comb).prod := by
  apply correction hr
  · rw [←QuotientGroup.ker_mk' (bad (∅ : Finset (Fin r))),MonoidHom.mem_ker,map_list_prod,List.map_map]
    exact (congrArg List.prod (List.map_congr_left (fun w _ => read_comb w))).trans h
  apply Subgroup.list_prod_mem
  intro z hz
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp hz
  intro j hj
  have k : (⟨j,hj⟩ : Fin r) ∈ ({0} : Finset (Fin r)) ∪ w.toFinset := by
    simpa using full _ m ⟨j,hj⟩
  exact (exact_act (Marks.gen 0) w ⟨j,hj⟩).trans (if_pos k)

end Br4.Face.Root
