import SeedInvisible

/-! On an ordinary actor j the endpoint coefficient of the mixed row
is the full cubic coefficient on the complement of the two special slots. -/
namespace Br4.Cyclic
open LV Face.Root
noncomputable section
variable {I : Type} [DecidableEq I] {s t w l : List I} {x b j : I}
set_option maxHeartbeats 1300000

lemma count_insert (l : List I) (i : I) (u : V I) :
    countAt (i::l) (wt [i]⊙u)=countAt l u := by
  induction u using all_ind with
  | z => simp
  | a _ _ p q => rw [LV.mul_add,map_add,map_add,p,q]
  | m s =>
    rw [wt_wt,List.singleton_append,count_wt,count_wt]
    exact if_congr ⟨fun p => p.cons_inv,fun p => p.cons _⟩ rfl rfl

lemma count_pair (l : List I) (x b : I) (u v : V I) :
    countAt (x::b::l) (u⊙wt [b]⊙wt [x]⊙v)=countAt l (u⊙v) := by
  rw [LV.mul_assoc,count_comm,LV.mul_assoc,count_insert,←LV.mul_assoc,count_comm,
      count_insert,count_comm l]

lemma edge_mixed (nd : (x::b::w).Nodup) (m : j∈w) (ne : 2 ≤ w.length) :
    edge j ((x::b::w).erase j) (poly x b w)=1 := by
  have k := List.nodup_cons.mp nd
  have g := List.nodup_cons.mp k.2
  have xj : x≠j := fun z => k.1 (List.mem_cons_of_mem _ (z ▸ m))
  have bj : b≠j := fun z => g.1 (z ▸ m)
  have erase : (x::b::w).erase j = x::b::(w.erase j) := by
    simp [xj,bj]
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
  obtain ⟨a,c⟩ := lone g.2
  let w := s++j::t
  have p : (t++s).Perm (w.erase j) := by
    have q := (List.perm_middle (l₁:=s) (l₂:=t) (a:=j)).symm.erase j
    rw [List.erase_cons_head] at q
    exact List.perm_append_comm.trans q
  have nz : w.erase j≠[] := by
    have z := List.length_erase_of_mem (show j∈w by simp [w])
    intro h;rw [h,List.length_nil] at z;unfold w at z;omega
  have R : rev (pop j (rev (inc w))) = unit s := by
    unfold w
    rw [rev_inc,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      pop_inc _ (by simpa) (by simpa),unit,map_add,rev_inc,List.reverse_reverse,rev_wt,List.reverse_nil]
    rfl
  have H : pop j (inc w)=unit t := pop_inc _ a c
  have Z := edge_cube g.2 p nz
  rw [edge_eq,power,LV.mul_assoc,pop_mul _ (positive w),H,←LV.mul_assoc,rev_mul,
    rev_inc,pop_mul _ (positive _),rev_mul,rev_rev,←rev_inc,R] at Z
  rw [erase,poly,pairPoly,map_add]
  have first : edge j (x::b::w.erase j) (wt [x]⊙inc w⊙wt [b]⊙inc w⊙inc w)=0 := by
    rw [edge_eq]
    simp only [LV.mul_assoc]
    rw [pop_mul _ (part_atom (by simp : [x]≠[])),pop_cons,if_neg xj];simp
  rw [first,zero_add,edge_eq]
  simp only [LV.mul_assoc]
  rw [pop_mul _ (positive w),H]
  simp only [←LV.mul_assoc]
  rw [rev_mul,rev_inc,pop_mul _ (positive _),rev_mul,rev_rev,←rev_inc,R,LV.mul_assoc _ (inc w),
    count_pair,←LV.mul_assoc]
  exact Z

end
end Br4.Cyclic
