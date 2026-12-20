import OddPlane
import OddRun

namespace Br4.Odd
open Burnside Subgroup Finset
attribute [local irreducible] proposals kept short long
set_option maxHeartbeats 1000000

lemma delete_ok (i : Fin 7) : bad ∅ ≤ (bad ∅).comap (Br4.erase 7 i.val) := by
  apply (closure_le _).mpr
  rintro z ⟨s,e,h,m⟩
  rw [SetLike.mem_coe,mem_comap,h i]
  split
  · exact one_mem _
  · exact Subgroup.subset_closure ⟨s,e,h,m⟩

def delete (i : Fin 7) := QuotientGroup.map (bad ∅) (bad ∅) (Br4.erase 7 i.val) (delete_ok i)

lemma del_at (i j : Fin 7) : delete i (y j) = if j=i then 1 else y j := by
  change π (Br4.erase 7 i.val (x j)) = _
  simp only [Br4.erase,subst_x,y,Fin.ext_iff,apply_ite π,map_one]

lemma project_actors (l : Row) (zero : (l.map col).prod = 1)
    (s : W) (avail : (0:Fin 7) ∉ s) :
    ((l.filter fun w => s.all (fun j => w.contains j)).map col).prod = 1 := by
  induction s generalizing l with
  | nil => simpa using zero
  | cons i s ih =>
    have hi : (0:Fin 7) ≠ i ∧ (0:Fin 7) ∉ s := by simpa using avail
    have fixed := (del_at i 0).trans (if_neg hi.1)
    have e := Marks.sieve elementary (delete i) col member
      (fun w => w.contains i) (fun w => by
        simpa [col] using
          Marks.act_deleted y (delete i) i (y 0) fixed (del_at i) w) l
    rw [zero,map_one,mul_one] at e
    have h := ih _ e.symm hi.2
    simpa only [List.filter_filter,List.all_cons,Bool.and_comm] using h

lemma lawQ : ExpFour Q := by
  intro u
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (bad ∅) u
  rw [←map_pow,law,map_one]

lemma raw_one (s w t : W) : ((raw s w t).map col).prod = 1 := by
  have base := Marks.allocated_eq lawQ elementary (member s) y w
  have tail := Marks.act_prod elementary (Marks.act y (col s))
    (fun _ => Marks.act_mem (member s) _ _) y t (Marks.allocated w)
  unfold Marks.combine at base
  rw [base,Marks.act_one] at tail
  unfold raw
  simp only [List.map_map,Function.comp_def,col,Marks.act_append] at tail ⊢
  exact tail.symm

lemma high_zero (w : W) (h : 8 ≤ w.length) : col w = 1 := by
  rw [←read_comb,←MonoidHom.mem_ker,QuotientGroup.ker_mk']
  apply Subgroup.subset_closure
  refine ⟨_,empty_subset _,exact_act (Marks.gen 0) w,Or.inr (Or.inl ?_)⟩
  have b := card_le_univ (({0} : Support) ∪ w.toFinset)
  rw [Fintype.card_fin] at b
  exact down (Marks.act_weight x w (all_zero root)) (by omega)

lemma truncate (l : Row) :
    ((l.filter fun w => decide (w.length < 8)).map col).prod = (l.map col).prod := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.filter_cons]
    split
    · rw [List.map_cons,List.prod_cons,ih];rfl
    · rename_i e
      rw [List.map_cons,List.prod_cons,high_zero _ (by simpa using e),one_mul,ih]

lemma piece_one (p : Piece) : ((pieces p).map col).prod = 1 := by
  rw [pieces,truncate]
  exact project_actors _ (raw_one _ _ _) active (by decide)

theorem total_zero : (kept.map col).prod = 1 := by
  unfold kept
  induction proposals with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,piece_one,ih,one_mul]

end Br4.Odd
