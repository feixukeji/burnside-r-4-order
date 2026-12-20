import SeedProbe

/-! Two copies of i are split by giving its first occurrence the unused
actor label zero. The two possible orders account for the difference. -/
namespace Br4.Face.Root
open LV
noncomputable section
variable {r : ℕ} [NeZero r] {l w s t u : W r} {i j : Fin r}
set_option maxHeartbeats 1500000

def fuse (i a : Fin r) := if a=0 then i else a

omit [NeZero r] in
lemma bring (s t u : W r) (i j : Fin r) :
    (s++i::(t++j::u)).Perm (i::j::(s++t++u)) := by
  rw [List.append_assoc]
  exact List.perm_middle.trans (by
    rw [←List.append_assoc,←List.append_assoc]
    exact List.perm_middle.cons _)

lemma lifted_order (h : (s++i::(t++i::u)).Perm (i::l)) :
    (s++0::(t++i::u)).Perm (0::l) :=
  (bring s t u 0 i).trans ((((bring _ _ _ _ _).symm.trans h).cons_inv).cons _)

lemma clean_blocks (h : (s++0::(t++i::u)).Nodup) :
    Block.Apart 0 i s ∧ Block.Apart 0 i t ∧ Block.Apart 0 i u := by
  have a : TwoNew (0:Fin r) i (s++t++u) := ⟨(bring _ _ _ _ _).nodup_iff.mp h⟩
  exact ⟨fun j m => a.apart j (by simp [m]),fun j m => a.apart j (by simp [m]),
    fun j m => a.apart j (by simp [m])⟩

lemma fuse_off (h : Block.Apart 0 i s) : s.map (fuse i) = s := by
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro a m;exact if_neg (h _ m).1

lemma fuse_at (h : (s++0::(t++i::u)).Nodup) :
    (s++0::(t++i::u)).map (fuse i) = s++i::(t++i::u) := by
  obtain ⟨a,b,c⟩ := clean_blocks h
  simp only [List.map_append,List.map_cons,fuse_off a,fuse_off b,fuse_off c]
  simp [fuse]

lemma mon_off (h : Block.Apart 0 i s) : mon (splitAt i) s = wt s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have m : splitAt i a=[a] := if_neg (h a List.mem_cons_self).2
    rw [mon_cons,m,inc_one,ih (fun j k => h j (List.mem_cons_of_mem _ k)),wt_wt,List.singleton_append]

lemma probe_at (nd : (0::l).Nodup) (h : (s++i::(t++i::u)).Perm (i::l)) :
    probe l i (wt (s++i::(t++i::u))) = diff 0 i (wt (s++0::(t++i::u))) := by
  have p := lifted_order h
  have n := p.nodup_iff.mpr nd
  obtain ⟨a,b,c⟩ := clean_blocks n
  have e : (s++0::(t++i::u)).map (Equiv.swap 0 i) = s++i::(t++0::u) := by
    simp only [List.map_append,List.map_cons,a.fixed,b.fixed,c.fixed,Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  have k : Pair 0 i (s++0::(t++i::u)) :=
    ⟨n,by simp,by simp,(TwoNew.pair (show TwoNew 0 i (s++t++u) from
      ⟨(bring _ _ _ _ _).nodup_iff.mp n⟩)).ne⟩
  have q := (k.reorder (List.Perm.refl _)).trans p
  rw [e] at q
  have z (x : Fin r) : ¬ (s++x::(t++x::u)).Perm (0::l) := by
    intro g
    have d := List.nodup_cons.mp ((bring _ _ _ _ _).nodup_iff.mp (g.nodup_iff.mpr nd))
    exact d.1 List.mem_cons_self
  have len := h.length_eq
  simp only [List.length_append,List.length_cons] at len
  have miss (v : W r) (g : l.length+1 < v.length) : select (0::l) (wt v) = 0 := by
    rw [select_wt,if_neg]
    intro r';exact (Nat.ne_of_gt g) r'.length_eq
  have one : inc (splitAt i i) = wt [i] + wt [0] + wt [0,i] := by
    rw [splitAt,if_pos rfl,inc_cons,inc_one,wt_wt];rfl
  rw [diff_wt,e,probe_wt,mon_app,mon_cons,mon_app,mon_cons,
    mon_off a,mon_off b,mon_off c,one]
  simp only [LV.mul_add,LV.add_mul,wt_wt,List.cons_append,List.nil_append]
  simp only [map_add]
  rw [show select (0::l) (wt (s++i::(t++i::u)))=0 by rw [select_wt,if_neg (z i)],
      show select (0::l) (wt (s++0::(t++0::u)))=0 by rw [select_wt,if_neg (z 0)],
      select_of (LV.atom p),select_of (LV.atom q)]
  repeat' rw [miss _ (by simp only [List.length_append,List.length_cons];omega)]
  simp [add_comm]

omit [NeZero r] in
lemma edge_before (j : Fin r) (l w : W r) (m : i ∉ s) (ne : s ≠ []) :
    edge i l (wt (s++j::w)) = 0 := by
  by_contra h
  obtain ⟨_,e,_⟩ := edge_hit h
  exact ne (outer_left m e)

lemma edge_after (b : W r) (m : Block.Apart 0 i u) (ne : u ≠ []) :
    edge i b (wt (i::(t++i::u))) = 0 := by
  by_contra h
  obtain ⟨v,e,_⟩ := edge_hit h
  have a := congrArg List.reverse (List.cons.inj e).2
  simp only [List.reverse_append,List.reverse_cons,List.singleton_append,
    List.append_assoc] at a
  have k : i∉u.reverse := by
    rw [List.mem_reverse];intro b;exact (m i b).2 rfl
  exact ne (List.reverse_eq_nil_iff.mp (outer_left k a))

lemma edge_read (nd : (0::l).Nodup) (h : (s++i::(t++i::u)).Perm (i::l)) :
    edge i (l.erase i) (wt (s++i::(t++i::u))) = ends 0 i (wt (s++0::(t++i::u))) := by
  have n := (lifted_order h).nodup_iff.mpr nd
  obtain ⟨a,_,c⟩ := clean_blocks n
  rw [ends_wt,EndTest.exact_test n]
  split
  · rename_i k;obtain ⟨rfl,rfl⟩ := k
    simp only [List.nil_append] at h ⊢
    have p := (List.perm_middle.symm.trans h.cons_inv).erase i
    rw [List.erase_cons_head,List.append_nil] at p
    rw [edge_at,if_pos ⟨rfl,rfl,p⟩];rfl
  · rename_i k
    rw [toAdd_one]
    by_cases e : s=[]
    · subst s;exact edge_after _ c (by tauto)
    exact edge_before _ _ _ (fun m => (a i m).2 rfl) e

end
end Br4.Face.Root
