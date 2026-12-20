import MatchSum

/-! The restrictions of B and L to the common kernel do not depend
on the order of the actors. Their changes are path readings. -/
namespace Br4.Compare
open LV Plane
noncomputable section
variable {I : Type} [DecidableEq I] {l o s t w : List I} {x y a d : I} {u : V I}
set_option maxHeartbeats 1050000

omit [DecidableEq I] in
lemma wedge_map {J : Type} (w : List J) (t : List I) (f : J → I → I → LV.F) :
    (w.map (fun v => wedge t (f v))).sum =
    wedge t (fun i j => (w.map (fun v => f v i j)).sum) := by
  induction w with
  | nil => simp [wedge_zero]
  | cons v w ih => simp only [List.map_cons,List.sum_cons,wedge_add,ih]

omit [DecidableEq I] in
lemma lower_four (nd : (s++x::y::t).Nodup) (i : I) (hi : i ∈ t) (j : I)
    (hj : j ∈ t) (ne : i≠j) : Four x y i j (s++x::y::t) := by
  have a := (pair_apart nd).2
  have b : x≠y := fun e => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by simp [e])
  exact ⟨nd,by simp [b,(a _ hi).1.symm,(a _ hj).1.symm,(a _ hi).2.symm,(a _ hj).2.symm,ne],
    by simp [hi,hj]⟩

lemma L_change_word (nd : (s++x::y::t).Nodup) (q : w.Perm (s++x::y::t)) :
    compL (s++x::y::t) w + compL (s++y::x::t) w =
    wedge t (fun i j => M x y i j (wt w)) := by
  have len := q.length_eq
  have tn := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2).2
  obtain ⟨a,r,d,rfl⟩ := outside (w:=w) (by simp at len;omega)
  let f := fun k : I×I => fun i j => crossing x y i j a k.1 k.2 d
  rw [L_eq,L_eq,cuts,cuts,←List.sum_map_add]
  refine Eq.trans ?_ ((wedge_map (edges r) t f).trans ?_)
  · apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨b,c⟩ h
    have m := edge_sub h
    apply win_four nd (edge_local (q.nodup_iff.mpr nd) h)
    intro i hi
    apply q.mem_iff.mp
    simp at hi ⊢
    rcases hi with rfl|rfl|rfl|rfl <;> simp [m.1,m.2]
  · apply wedge_eq tn
    intro i hi j hj ne
    exact (Four.cut_sum a d ((lower_four nd i hi j hj ne).perm q)).symm

theorem L_change (nd : (s++x::y::t).Nodup) (m : u ∈ words (s++x::y::t)) :
    L (s++x::y::t) u + L (s++y::x::t) u = wedge t (fun i j => M x y i j u) := by
  refine induction (p:=fun z => L (s++x::y::t) z + L (s++y::x::t) z =
    wedge t (fun i j => M x y i j z)) m ?_ ?_ ?_
  · simp [wedge_zero]
  · intro w q;rw [L_word,L_word];exact L_change_word nd q
  · intro v w _ _ p q
    simp only [map_add,wedge_add]
    rw [add_add_add_comm,p,q]

lemma ordered_swap (nd : (s++x::y::t).Nodup) (m : u ∈ Q (s++x::y::t)) :
    B (s++x::y::t) u = B (s++y::x::t) u ∧ L (s++x::y::t) u = L (s++y::x::t) u := by
  have p : Pair x y (s++x::y::t) :=
    ⟨nd,by simp,by simp,fun e => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by simp [e])⟩
  rw [←LV.add_zero_iff,←LV.add_zero_iff (L _ u),B_change nd (Q_sub _ m),L_change nd (Q_sub _ m)]
  refine ⟨p.end_zero m,?_⟩
  have tn := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2).2
  exact (wedge_eq tn (g:=fun _ _ => 0)
    (fun i a j b n => (lower_four nd i a j b n).on_Q m)).trans (wedge_zero _)

theorem on_Q (nd : l.Nodup) (m : u ∈ Q l) (p : o.Perm l) : B l u=B o u ∧ L l u=L o u := by
  suffices g : ∀ w r : List I, w.Perm r → ∀ a, (a++w).Perm l →
      B (a++w) u = B (a++r) u ∧ L (a++w) u = L (a++r) u from g _ _ p.symm [] (.refl _)
  intro w r q
  induction q with
  | nil => exact fun _ _ => ⟨rfl,rfl⟩
  | cons i q ih =>
    intro a h;simpa using ih (a++[i]) (by simpa)
  | swap i j s =>
    intro a h
    exact ordered_swap (h.nodup_iff.mpr nd) ((Q_perm h).symm ▸ m)
  | trans q k h r =>
    intro a g
    have e := h a g
    have d := r a ((q.symm.append_left _).trans g)
    exact ⟨e.1.trans d.1,e.2.trans d.2⟩

end
end Br4.Compare
