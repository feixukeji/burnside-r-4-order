import FaceLeading
import ReverseLists

/-! Opposite ends of a cubic allocation. A square has coefficient zero
on every nonempty squarefree support after summing over orders. -/
namespace Br4.Face.Root
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {s t w l : List I} {j : I} {u v : V I}
set_option maxHeartbeats 1200000

def countAt (l : List I) : Test I := applyTo (fun w => if w.Perm l then 1 else 0)
lemma count_wt (l w : List I) : countAt l (wt w) = if w.Perm l then 1 else 0 := app_wt ..

lemma count_comm (l : List I) (u v : V I) : countAt l (u⊙v) = countAt l (v⊙u) := by
  induction u using all_ind with
  | z => simp
  | a _ _ h k => rw [LV.add_mul,LV.mul_add,map_add,map_add,h,k]
  | m s =>
    induction v using all_ind with
    | z => simp
    | a _ _ h k => rw [LV.add_mul,LV.mul_add,map_add,map_add,h,k]
    | m t =>
      have p : (s++t).Perm (t++s) := List.perm_append_comm
      rw [wt_wt,wt_wt,count_wt,count_wt]
      exact if_congr ⟨p.symm.trans,p.trans⟩ rfl rfl

lemma count_sq (nd : l.Nodup) (ne : l ≠ []) (u : V I) : countAt l (u⊙u)=0 := by
  induction u using all_ind with
  | z => simp
  | m w =>
    rw [wt_wt,count_wt,if_neg]
    intro p
    have k := List.nodup_append.mp (p.nodup_iff.mpr nd)
    cases w with
    | nil => exact ne (List.Perm.nil_eq p).symm
    | cons a w => exact k.2.2 _ List.mem_cons_self _ List.mem_cons_self rfl
  | a u v h k =>
    rw [LV.add_mul,LV.mul_add,LV.mul_add,map_add,map_add,map_add,h,k,zero_add,add_zero,count_comm,two]

lemma count_unit (p : w.Perm l) (ne : l≠[]) : countAt l (unit w)=1 := by
  have k (a : V I) : countAt l (select l a)=countAt l a := by
    induction a using all_ind with
    | z => simp
    | a _ _ ih ik => rw [map_add,map_add,map_add,ih,ik]
    | m w => rw [select_wt];split <;> simp_all [count_wt]
  have nz : w≠[] := by rintro rfl;exact ne (List.Perm.nil_eq p).symm
  rw [unit,map_add,count_wt,if_neg (fun q => ne (List.Perm.nil_eq q).symm),zero_add,
    ←k,←select_perm p,select_inc nz,count_wt,if_pos p]

lemma count_drop (h : j ∉ l) (u v : V I) : countAt l (u⊙wt [j]⊙v)=0 := by
  apply part_zero (p:=fun w => j∈w)
  · exact mul_has_left (mul_has_right (has (LV.word [j]) List.mem_cons_self) _) _
  intro w m
  rw [count_wt,if_neg (fun p => h (p.mem_iff.mp m))]

def pop (j : I) : End I := applyTo fun w => match w with
  | [] => 0
  | a::s => if a=j then wt s else 0

lemma pop_cons (j a : I) (w : List I) : pop j (wt (a::w)) = if a=j then wt w else 0 := app_wt ..
lemma pop_nil (j : I) : pop j (wt [])=0 := app_wt ..

lemma pop_mul (j : I) (h : u ∈ part (· ≠ [])) (v : V I) :
    pop j (u⊙v)=pop j u⊙v := by
  refine part_ind (d:=fun z => pop j (z⊙v)=pop j z⊙v) h (by simp) ?_ ?_
  · rintro (_|⟨a,l⟩) m
    · contradiction
    induction v using all_ind with
    | z => simp
    | a _ _ h k => rw [LV.mul_add,map_add,LV.mul_add,h,k]
    | m w => rw [wt_wt,List.cons_append,pop_cons,pop_cons];split <;> simp
  intro u v p q;rw [LV.add_mul,map_add,p,q,map_add,LV.add_mul]

omit [DecidableEq I] in
lemma positive (w : List I) : inc w ∈ part (· ≠ []) :=
  part_total (fun _ h => Cubic.nonempty_sub h)

lemma pop_off (h : j∉s) : pop j (inc s)=0 := by
  apply part_zero (part_inc s)
  rintro (_|⟨a,w⟩) k
  · exact pop_nil _
  rw [pop_cons,if_neg (fun e => h (k (List.mem_cons.mpr (Or.inl e.symm))))]

lemma pop_inc (t : List I) (h : j∉s) (k : j∉t) : pop j (inc (s++j::t))=unit t := by
  rw [inc_app,map_add,map_add,pop_mul _ (positive s),pop_off h,zero_add,zero_mul,add_zero,
    inc_cons,map_add,map_add,pop_off k,pop_mul _ (part_atom (by simp : [j] ≠ [])),
    pop_cons,if_pos rfl,nil_mul,zero_add,unit]

def edge (j : I) (l : List I) : Test I :=
  ((countAt l).comp rev).comp ((pop j).comp (rev.comp (pop j)))

lemma edge_eq (j : I) (l : List I) (u : V I) :
    edge j l u = countAt l (rev (pop j (rev (pop j u)))) := rfl

lemma edge_cube (nd : (s++j::t).Nodup) (p : (t++s).Perm l) (ne : l ≠ []) :
    edge j l (power (inc (s++j::t))) = 1 := by
  obtain ⟨a,b⟩ := lone nd
  have off : j ∉ l := fun h => (List.mem_append.mp (p.mem_iff.mpr h)).elim b a
  have r : rev (pop j (rev (inc (s++j::t)))) = unit s := by
    rw [rev_inc,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      pop_inc _ (by simpa) (by simpa),unit,map_add,rev_inc,List.reverse_reverse,rev_wt,List.reverse_nil]
    rfl
  let w := s++j::t
  have z : rev (pop j (rev (inc w))) = unit s := r
  rw [edge_eq,power,LV.mul_assoc,pop_mul _ (positive w),pop_inc _ a b,
    ←LV.mul_assoc,rev_mul,rev_inc,pop_mul _ (positive _),rev_mul,rev_rev,←rev_inc,z]
  have mid : inc w = unit w + wt [] := by rw [unit,add_comm (wt []),add_assoc,two,add_zero]
  rw [mid,LV.mul_add,LV.add_mul,mul_nil,map_add,←unit_app t s,count_unit p ne]
  suffices k : countAt l (unit t ⊙ unit w ⊙ unit s)=0 by rw [k,zero_add]
  rw [show w=s++[j]++t by simp [w],unit_app,unit_app,←LV.mul_assoc,←LV.mul_assoc,
    LV.mul_assoc _ (unit t),←unit_app t s]
  let v := unit (t++s)
  change countAt l (v⊙unit [j]⊙v) = 0
  have clean : l.Nodup := p.nodup_iff.mp (List.perm_append_comm.nodup_iff.mp
    (List.nodup_cons.mp (List.perm_middle.symm.nodup_iff.mpr nd)).2)
  rw [show unit [j]=wt []+wt [j] by rw [unit,inc_one],LV.mul_add,LV.add_mul,mul_nil,map_add,count_drop off,count_sq clean ne,add_zero]

end
end Br4.Face.Root
