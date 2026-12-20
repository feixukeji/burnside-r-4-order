import SplitPlus

/-! A polynomial with at least one nonconstant context multiplies
an arbitrary cubic norm to a proper relation after projection.
This excludes the common full cubic from the reduction. -/
namespace Br4.LV
open Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {i : I} {l s t : List I} {a b u v : V I}
set_option maxHeartbeats 900000

lemma select_frame_proper (nd : l.Nodup) (k : op v=0) (n : s≠[] ∨ t≠[]) :
    select l (frame s t v) ∈ proper l := by
  by_cases m : ∃ w, (s++w++t).Perm l
  · obtain ⟨w,q⟩ := m
    rw [←select_perm q,select_frame]
    have h := frame_rel (select_rel k (nodup_inner (q.nodup_iff.mpr nd))) s t n
    rw [proper] at h ⊢
    refine (show span F _ ≤ _ from ?_) h
    rw [span_le]
    rintro _ ⟨i,j,c,p,g,rfl⟩
    exact subset_span ⟨_,_,_,p.trans q,g,rfl⟩
  · have off : ∀ w : List I, ¬(s++w++t).Perm l := fun w g => m ⟨w,g⟩
    have r (w : V I) : select l (frame s t w)=0 := by
      induction w using all_ind with
      | z => simp
      | a _ _ h k => rw [map_add,map_add,h,k,zero_add]
      | m w => rw [frame_wt,select_wt,if_neg (off _)]
    rw [r];exact zero_mem _

lemma proper_left (nd : l.Nodup) (m : a ∈ marked i) (k : op v=0) :
    select l (a⊙v) ∈ proper l := by
  refine part_ind (d:=fun a => select l (a⊙v) ∈ proper l) m (by simp) ?_ ?_
  · intro s g;rw [wt_mul];exact select_frame_proper nd k (.inl (by rintro rfl;contradiction))
  · intro _ _ p q;rw [add_mul,map_add];exact add_mem p q

lemma proper_right (nd : l.Nodup) (m : b ∈ marked i) (k : op v=0) :
    select l (v⊙b) ∈ proper l := by
  refine part_ind (d:=fun b => select l (v⊙b) ∈ proper l) m (by simp) ?_ ?_
  · intro t g;rw [after_wt];exact select_frame_proper nd k (.inr (by rintro rfl;contradiction))
  · intro _ _ p q;rw [mul_add,map_add];exact add_mem p q

lemma proper_context (nd : l.Nodup) (m : a ∈ marked i ∨ b ∈ marked i) (k : op v=0) :
    select l (a⊙v⊙b) ∈ proper l := by
  rcases m with p|p
  · rw [LV.mul_assoc];exact proper_left nd p (by simp [k])
  exact proper_right nd p (by simp [k])

lemma omit_mark (h : i∈l) (m : u ∈ avoid i) : select l u=0 := by
  apply part_zero m
  intro w hw
  rw [select_wt,if_neg (fun p => hw (p.mem_iff.mpr h))]

lemma omit_repeat (nd : l.Nodup) (m : u ∈ part (repeats i)) : select l u=0 := by
  apply part_zero m
  rintro _ ⟨s,t,w,rfl⟩
  rw [select_wt,if_neg]
  intro p
  have k := p.nodup_iff.mpr nd
  exact (List.nodup_cons.mp (List.nodup_append.mp k).2.1).1
    (List.mem_append_right _ List.mem_cons_self)

end
end Br4.LV
