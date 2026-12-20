import SeedEnds

/-! Evaluation of the repeated end coefficient on the surviving lists. -/
namespace Br4.Face.Root
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {s t w l : List I} {j : I}
set_option maxHeartbeats 1100000

lemma edge_at (a b : I) (l w : List I) (j : I) :
    edge j l (wt (a::(w++[b]))) =
    if a=j ∧ b=j ∧ w.Perm l then 1 else 0 := by
  rw [edge_eq,pop_cons]
  by_cases p : a=j
  · rw [if_pos p,rev_wt,List.reverse_append,List.reverse_singleton,List.singleton_append,pop_cons]
    by_cases q : b=j
    · rw [if_pos q,rev_wt,List.reverse_reverse,count_wt];simp [p,q]
    simp [p,q]
  simp [p]

lemma edge_hit (h : edge j l (wt w) ≠ 0) :
    ∃ z, w=j::(z++[j]) ∧ z.Perm l := by
  cases w with
  | nil => simp [edge_eq,pop_nil] at h
  | cons a w =>
    induction w using List.reverseRecOn with
    | nil =>
      rw [edge_eq,pop_cons] at h
      split at h <;> simp [pop_nil] at h
    | append_singleton w b _ =>
      rw [edge_at] at h
      split at h
      · rename_i m;exact ⟨w,by rw [m.1,m.2.1],m.2.2⟩
      contradiction

lemma edge_order (p : s.Perm l) (j : I) : edge j s=edge j l := by
  have k : countAt s=countAt l := by
    apply lin_ext;intro a
    rw [count_wt,count_wt];exact if_congr ⟨fun g => g.trans p,fun g => g.trans p.symm⟩ rfl rfl
  rw [edge,edge,k]

omit [DecidableEq I] in
lemma outer_left {u v : List I} (m : j ∉ s) (e : s++u=j::v) : s=[] := by
  cases s with
  | nil => rfl
  | cons a l =>
    have t := (List.cons.inj e).1
    exact (m (List.mem_cons.mpr (.inl t.symm))).elim

lemma edge_proper (nd : (s++w++t).Nodup) (off : s≠[] ∨ t≠[])
    (j : I) (l : List I) {z : List I} (g : z ⊆ w) :
    edge j l (wt (s++z++t))=0 := by
  by_contra h
  obtain ⟨b,e,_⟩ := edge_hit h
  have c := List.nodup_iff_count_le_one.mp nd j
  have m : j ∈ w := by
    by_contra n
    have d := congrArg (List.count j) e
    simp only [List.count_append,List.count_cons_self,List.count_nil,
      List.count_eq_zero_of_not_mem (fun h => n (g h) : j∉z)] at d c
    omega
  have sw := List.nodup_append.mp (List.nodup_append.mp nd).1
  have left : j ∉ s := fun k => sw.2.2 _ k _ m rfl
  have right : j ∉ t := fun k => (List.nodup_append.mp nd).2.2 _
    (List.mem_append_right _ m) _ k rfl
  rw [List.append_assoc] at e
  have u := outer_left left e
  have v := congrArg List.reverse e
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at v
  have y := outer_left (show j∉t.reverse by simpa using right) v
  exact off.elim (fun g => g u) (fun g => g (List.reverse_eq_nil_iff.mp y))

omit [DecidableEq I] in
lemma total_kept {L : List (List I)} (f : Test I) (p : List I → Bool)
    (ok : ∀ w, f (wt w) ≠ 0 → p w = true) : f (total (L.filter p)) = f (total L) := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    rw [List.filter_cons,show total (w::L)=wt w + total L from rfl,map_add]
    split
    · rw [show total (w::L.filter p)=wt w + total (L.filter p) from rfl,map_add,ih]
    · rename_i k
      rw [show f (wt w)=0 by by_contra a;exact k (ok _ a),zero_add,ih]

variable {r : ℕ} {L : W r} {i : Fin r}

lemma edge_row (nd : L.Nodup) (len : L.length+1=r) (big : 3 ≤ r)
    (m : i∈L) (a : Cut L) : edge i (L.erase i) (total a.lift) = a.full := by
  have size := List.length_erase_of_mem m
  rw [Cut.lift,keepRow,total_kept _ _ (by
    intro w h
    obtain ⟨z,rfl,p⟩ := edge_hit h
    simp only [decide_eq_true_eq,List.length_cons,List.length_append,List.length_nil,p.length_eq]
    omega),total_kept _ _ (by
    intro w h
    obtain ⟨z,rfl,p⟩ := edge_hit h
    apply List.all_eq_true.mpr;intro j hj
    by_cases e : j=i
    · simp [e]
    have v := p.mem_iff.mpr ((List.mem_erase_of_ne e).mpr hj)
    simp [v])]
  obtain ⟨s,w,t,q⟩ := a
  change edge i (L.erase i) (total (raw s w t)) = if s=[] ∧ t=[] then 1 else 0
  split
  · rename_i k;obtain ⟨rfl,rfl⟩ := k
    simp only [List.nil_append,List.append_nil] at q
    obtain ⟨b,c,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr m)
    have d := q.nodup_iff.mpr nd
    have p : (c++b).Perm (L.erase i) := by
      have k := (List.perm_middle.symm.trans q).erase i
      rw [List.erase_cons_head] at k
      exact List.perm_append_comm.trans k
    rw [show raw [] (b++i::c) []=Marks.allocated (b++i::c) by simp [raw],allocated]
    exact edge_cube d p (by intro h;rw [h,List.length_nil] at size;omega)
  · rename_i k
    rw [total,map_list_sum]
    apply List.sum_eq_zero
    intro z hz
    simp only [List.mem_map,raw] at hz
    obtain ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩ := hz
    exact edge_proper (q.nodup_iff.mpr nd) (by tauto) _ _ (Marks.allocated_subset hv)

theorem excess_end (nd : L.Nodup) (len : L.length+1=r) (big : 3 ≤ r)
    (m : i∈L) (a : List (Cut L)) :
    edge i (L.erase i) (total (excess a)) = (a.map Cut.full).sum := by
  rw [excess,total_kept _ _ (by
    intro w h
    obtain ⟨z,rfl,p⟩ := edge_hit h
    have k := List.length_erase_of_mem m
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    intro q
    have g := q.length_eq
    simp only [List.length_cons,List.length_append,p.length_eq] at g
    omega)]
  induction a with
  | nil => simp [total]
  | cons b a ih =>
    rw [List.flatMap_cons,show ∀ s t : List (W r), total (s++t)=total s+total t by
      intros;simp [total],map_add,edge_row nd len big m,ih,List.map_cons,List.sum_cons]

end
end Br4.Face.Root
