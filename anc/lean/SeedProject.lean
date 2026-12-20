import SeedBalance

/-! Deleted positive word products and their first repeated part.
The deletion order is arbitrary and may include the root. -/
namespace Br4.Cyclic
open Burnside LV Face.Root
noncomputable section
variable {r : ℕ} [NeZero r] {l w s : W r} {i b : Fin r} {g : B r}
set_option maxHeartbeats 1400000

lemma kept_zero (nd : (0::i::b::w).Nodup) (len : (i::b::w).length+1=r)
    (a : List (Cut (i::b::w))) (h : (a.map Cut.first).sum=lead i b w) :
    ((residual a).map Face.Root.col).prod =
      ((keepRow (i::b::w) (lists i b w)).map Face.Root.col).prod := by
  let l := i::b::w
  let L := keepRow l (lists i b w) ++ a.flatMap Cut.lift
  have first : select l (total L)=0 := by
    rw [show L=keepRow l (lists i b w) ++ a.flatMap Cut.lift from rfl,total_append,map_add,
      select_kept _ len,lists_poly,balanced_first len,h]
    exact two _
  rw [select_total] at first
  have k := separate L (fun v => decide (v.Perm l))
  rw [total_zero _ first,one_mul] at k
  have z := norm_rows a (List.nodup_cons.mp nd).1
  exact k.symm.trans (by rw [show L=keepRow l (lists i b w) ++ a.flatMap Cut.lift from rfl,
    List.map_append,List.prod_append,z,mul_one])

omit [NeZero r] in
lemma erase_remove {j : Fin r} (h : Br4.erase r j.val g=1) (s : W r) :
    Br4.erase r j.val (remove s g)=1 := by
  induction s generalizing g with
  | nil => exact h
  | cons a s ih =>
    apply ih
    rw [map_mul,map_inv,NextMark.del_comm,h,map_one,inv_one,one_mul]

omit [NeZero r] in
lemma remove_full (s : W r) (g : B r) (all : ∀ j, j ∈ s) : remove s g ∈ joint r := by
  intro j m
  obtain ⟨a,b,p⟩ := List.mem_iff_append.mp (all ⟨j,m⟩)
  rw [p,remove,List.foldl_append,List.foldl_cons]
  apply erase_remove (j:=⟨j,m⟩)
  rw [map_mul,map_inv,NextMark.del_idem,mul_inv_cancel]

lemma skip_root (h : Br4.erase r 0 g=1) (s : W r) :
    remove s g = remove (s.erase 0) g := by
  induction s generalizing g with
  | nil => rfl
  | cons a s ih =>
    by_cases k : a=0
    · subst a;rw [List.erase_cons_head,remove,List.foldl_cons,Fin.val_zero,h,inv_one,mul_one];rfl
    rw [List.erase_cons_tail (by simp [k])]
    apply ih
    rw [map_mul,map_inv,NextMark.del_comm,h,map_one,inv_one,one_mul]

def front (i b : Fin r) (w : W r) := basic Face.Root.root (x b) (x i) (w.map x).prod

lemma delete_front (i b : Fin r) (w : W r) : Br4.erase r 0 (front i b w)=1 := by
  have j : Br4.erase r 0 (Face.Root.root : B r) = 1 := by simp [Face.Root.root,Br4.erase]
  rw [front,basic,map_mul,Marks.act_map,Marks.act_map,j,Marks.act_one,Marks.act_one,one_mul]

lemma front_read (nd : (0::l).Nodup) (_all : ∀ j, j=0 ∨ j∈l)
    (p : s.Perm (0::l)) (i b : Fin r) (w : W r) :
    π (remove s (front i b w)) = ((keepRow l (lists i b w)).map Face.Root.col).prod := by
  have k := p.erase 0
  rw [List.erase_cons_head] at k
  have q : (0:Fin r)∉s.erase 0 := fun h => (List.nodup_cons.mp nd).1 (k.mem_iff.mp h)
  rw [skip_root (delete_front _ _ _),front,remove_actor _ (basic_eval i b w) _ q,keepRow,truncate]
  have t (v : W r) : (s.erase 0).all (fun j => v.contains j) = l.all (fun j => v.contains j) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true,List.all_eq_true];simp only [k.mem_iff]
  simp only [t]

theorem relative (nd : (0::i::b::w).Nodup) (len : (i::b::w).length+1=r)
    (all : ∀ j, j=0 ∨ j∈i::b::w) (p : s.Perm (0::i::b::w))
    (a : List (Cut (i::b::w))) (h : (a.map Cut.first).sum=lead i b w) :
    let g := remove s (front i b w)
    let z := ((residual a).map Face.Root.comb).prod
    g ∈ joint r ∧ z ∈ joint r ∧ z ∈ L (B r) r ∧ g*z⁻¹ ∈ bad ∅ := by
  let g := remove s (front i b w)
  let z := ((residual a).map Face.Root.comb).prod
  have gm : g∈joint r := remove_full _ _ (fun j => p.mem_iff.mpr (List.mem_cons.mpr (all j)))
  refine ⟨gm,?_,?_,?_⟩
  · apply Marks.in_joint
    intro v m j
    exact (all j).imp_right (fun k => (residual_shape (List.nodup_cons.mp nd).2 len a m).2.1 k)
  · apply Subgroup.list_prod_mem
    intro v m
    obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
    have r := Marks.act_weight x t (all_zero (Face.Root.root : B r))
    rw [zero_add,(residual_shape (List.nodup_cons.mp nd).2 len a k).2.2] at r;exact r
  · change g*z⁻¹∈bad ∅
    have k : π z = π g := by
      rw [show z=((residual a).map Face.Root.comb).prod from rfl,map_list_prod,List.map_map,show (⇑π ∘ Face.Root.comb) =
        Face.Root.col (r:=r) from funext read_comb,kept_zero nd len a h]
      exact (front_read nd all p _ _ _).symm
    rw [←QuotientGroup.ker_mk' (bad (∅ : Finset (Fin r))),MonoidHom.mem_ker,map_mul,map_inv,
      mul_inv_eq_one]
    exact k.symm

end
end Br4.Cyclic
