import WitnessOrder

/-! With priorities Z,T,N before the variable block, the two
orientations of the quadratic part cancel. Among the linear terms
the first cut of N Z w T contributes the remaining one. -/
namespace Br4.Compare
open LV
noncomputable section
variable {I : Type} [DecidableEq I] {x z t : I} {w o : List I}
set_option maxHeartbeats 1200000

omit [DecidableEq I] in
lemma left_internal {s : List I} {a b : I} (m : (a,b) ∈ edges (s++[z])) : a∈s := by
  obtain ⟨r,v,e⟩ := edge_mem.mp m
  have g := congrArg List.dropLast e
  simp at g
  rw [g];simp

lemma lose (xz : x≠z) (xt : x≠t) (hz : z∉w) (ht : t∉w) (o : List I) :
    cuts (z::t::o) x t w = 0 ∧ cuts (z::t::o) x t (w++[z])=0 := by
  have e (s : List I) (m : ∀ a b, (a,b)∈edges s → a∈w) : cuts (z::t::o) x t s=0 := by
    unfold cuts
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨⟨a,b⟩,g,rfl⟩ := List.mem_map.mp hv
    have za : z≠a := fun p => hz (p.symm ▸ m _ _ g)
    have ta : t≠a := fun p => ht (p.symm ▸ m _ _ g)
    simp [win,xz.symm,xt.symm,za,ta]
  exact ⟨e _ (fun _ _ g => (edge_sub g).1),e _ (fun _ _ g => left_internal g)⟩

lemma special (xz : x≠z) (xt : x≠t) (hz : z∉w) (ht : t∉w) (ne : w≠[]) (o : List I) :
    pair (z::t::o) (frame [x,z] [t] (wt w))=(0,1) ∧
    pair (z::t::o) (frame [x] [z,t] (wt w))=(0,0) := by
  obtain ⟨p,r⟩ := lose xz xt hz ht o
  have g : win [x] [t] (z::t::o)=0 := by simp [win,xz.symm,xt.symm]
  have a : cuts (z::t::o) x t (z::w)=1 := by
    obtain ⟨u,w,rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [cuts_front,p];simp [win]
  rw [frame_wt,frame_wt,show [x,z]++w++[t]=(x::z::w)++[t] by rfl,
    show [x]++w++[z,t]=(x::(w++[z]))++[t] by simp,
    pair_word,pair_word,B_eq,B_eq,L_eq,L_eq,a,g,r]
  exact ⟨rfl,rfl⟩

lemma six_value (h : (support3 x z t w).Nodup) (ne : w≠[]) :
    pair (z::t::x::w) (linearSix x z t (wt w)) = (0,1) := by
  have g := (support3_order x z t w).nodup_iff.mpr h
  have f₁ : (t::x::w++[z]).Nodup := by
    exact (List.perm_append_singleton z (t::x::w)).nodup_iff.mpr g
  have f₂ : (t::(w++[x])++[z]).Nodup :=
    ((List.perm_append_singleton x w).cons t |>.append_right [z]).nodup_iff.mpr f₁
  have a := priority_right (t::x::w) f₁
  have b := priority_right (t::x::w) f₂
  have k := priority_left (w:=t::w++[x]) z (t::x::w) (by simp)
  have q := priority_left (w:=w++[t,x]) z (t::x::w) (by simp)
  have e : pair (z::t::x::w) (frame [z,t] [x] (wt w)) =
      pair (z::t::x::w) (frame [z] [t,x] (wt w)) := by
    rw [frame_wt,frame_wt,pair_apply,pair_apply]
    simp only [List.cons_append,List.nil_append] at k q ⊢
    rw [k.1,k.2,q.1,q.2];simp
  have z₁ : pair (z::t::x::w) (frame [t,x] [z] (wt w)) = 0 := by
    rw [frame_wt,pair_apply];exact Prod.ext a.1 a.2
  have z₂ : pair (z::t::x::w) (frame [t] [x,z] (wt w)) = 0 := by
    rw [frame_wt,show [t]++w++[x,z]=(t::(w++[x]))++[z] by simp,pair_apply]
    exact Prod.ext b.1 b.2
  simp only [List.nodup_cons,List.mem_cons,not_or] at g
  obtain ⟨r,s⟩ := special (Ne.symm g.1.2.1) (Ne.symm g.2.1.1) g.1.2.2 g.2.1.2 ne (x::w)
  rw [linearSix,map_add,map_add,map_add,map_add,map_add,r,s,e,z₁,z₂,
    _root_.add_assoc _ (pair _ _) (pair _ _),two]
  simp

lemma order_witness (nd : (support3 x z t w).Nodup) (ne : w≠[])
    (q : witness x z t w ∈ Q (support3 x z t w)) :
    B (support3 x z t w) (witness x z t w)=0 ∧
    L (support3 x z t w) (witness x z t w)=1 := by
  let p := support3_order x z t w
  have m : [z,t,x].Disjoint w :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp (show ([z,t,x]++w).Nodup from p.nodup_iff.mpr nd)).2.2
  have r := witness_lists nd ne
  have y : proper (support3 x z t w) ≤ plus (z::t::x::w) := by rw [plus_perm p];exact prop_plus _
  have e := plus_zero (p.nodup_iff.mpr nd) (by simp) (y r)
  have g : pair (z::t::x::w) _ = 0 := Prod.ext e.1 e.2
  rw [map_add,map_add,map_add,six_value nd ne,extra_same m ne,two,add_zero,LV.add_zero_iff] at g
  have k := on_Q nd q p
  rw [k.1,k.2]
  exact ⟨congrArg Prod.fst g,congrArg Prod.snd g⟩

end
end Br4.Compare
