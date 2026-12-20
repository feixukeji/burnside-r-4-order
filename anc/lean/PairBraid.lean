import ListRename

/-! Relations between changes of initial letter and transpositions
of actors. No quotient relation is used here. -/
namespace Br4.LV
noncomputable section
variable {I : Type} [DecidableEq I] {x y : I} {l s t r w : List I} {v : V I}
set_option maxHeartbeats 900000

lemma Pair.both_orders (p : Pair x y l) (q : w.Perm l) :
    ∃ s t r, (s++x::(t++y::r)).Perm l ∧
      (w=s++x::(t++y::r) ∨ w=(s++x::(t++y::r)).map (Equiv.swap x y)) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr p.left)
  have m := q.mem_iff.mpr p.right
  simp only [List.mem_append,List.mem_cons,p.ne.symm,false_or] at m
  rcases m with k|k
  · obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp k
    have e := p.reorder q
    rw [List.map_append,List.map_append,List.map_cons,List.map_cons,Equiv.swap_apply_left,
      Equiv.swap_apply_right] at e
    simp only [List.append_assoc,List.cons_append] at e
    refine ⟨_,_,_,e,Or.inr ?_⟩
    simp [List.map_map,Function.comp_def]
  · obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp k
    exact ⟨a,s,t,q,Or.inl rfl⟩

omit [DecidableEq I] in
lemma split_support (p : Pair x y l) (q : (s++x::(t++y::r)).Perm l) :
    x ∉ s ∧ y ∉ s ∧ x ∉ t ∧ y ∉ t ∧ x ∉ r ∧ y ∉ r := by
  obtain ⟨a,b,c⟩ := Block.avoid (q.nodup_iff.mpr p.nd)
  exact ⟨fun h => (a _ h).1 rfl,fun h => (a _ h).2 rfl,fun h => (b _ h).1 rfl,
    fun h => (b _ h).2 rfl,fun h => (c _ h).1 rfl,fun h => (c _ h).2 rfl⟩

lemma tau_layout (p : Pair x y l) (q : (s++x::(t++y::r)).Perm l) :
    (s++x::(t++y::r)).map (Equiv.swap x y) = s++y::(t++x::r) := by
  obtain ⟨a,b,c⟩ := Block.avoid (q.nodup_iff.mpr p.nd)
  rw [List.map_append,List.map_cons,List.map_append,List.map_cons,a.fixed,b.fixed,c.fixed,
    Equiv.swap_apply_left,Equiv.swap_apply_right]

omit [DecidableEq I] in
lemma dyn_switch (x y : I) (s t : List I) :
    dyn x (wt (s++y::t)) = dyn y (dyn x (wt s) ⊙ wt t) := by
  rw [dyn,ad_wt,act_app,act_cons,dyn,ad_mul,(prim_dyn x s).eval,lie_comm,
    ad_wt,ad_wt]

omit [DecidableEq I] in
lemma avoid_dyn (k : y ∉ s) (ne : x≠y) : dyn x (wt s) ∈ avoid y :=
  lacks (dyn_words _ (word _)) (by simp [ne.symm,k])

lemma rotate_block (p : Pair x y l) (q : (s++x::(t++y::r)).Perm l) :
    rot y (rot x (wt (s++x::(t++y::r)))) = dyn y (dyn x (wt s) ⊙ wt t) ⊙ wt r := by
  obtain ⟨a,b,c,d,e,g⟩ := split_support p q
  have z : wt (t++y::r)=wt t⊙wt [y]⊙wt r := by simp
  rw [rot_at a (by simp [c,p.ne,e]),z,←mul_assoc,←mul_assoc,
    rot_mul (avoid_mul (avoid_dyn b p.ne) (avoid_last d)) (avoid_last g)]

lemma rotate_exchange (p : Pair x y l) (q : (s++x::(t++y::r)).Perm l) :
    rot x (wt ((s++x::(t++y::r)).map (Equiv.swap x y))) =
    dyn y (dyn x (wt s) ⊙ wt t) ⊙ wt r := by
  obtain ⟨a,b,c,d,e,g⟩ := split_support p q
  rw [tau_layout p q,show s++y::(t++x::r)=(s++y::t)++x::r by simp,
    rot_at (by simp [a,p.ne,c]) e,dyn_switch]

lemma Pair.braid (p : Pair x y l) (m : v ∈ words l) :
    rot x (tau x y v) = rot y (rot x v) := by
  refine eq_on (f:=(rot x).comp (tau x y)) (g:=(rot y).comp (rot x)) m ?_
  intro w q
  obtain ⟨s,t,r,g,k⟩ := p.both_orders q
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  have e := (rotate_exchange p g).trans (rotate_block p g).symm
  rcases k with rfl|rfl
  · rw [tau_wt,e]
  rw [←tau_wt,tau_sq,tau_wt,e,rot_sq p.nd p.right (rot_words (atom g) _)]

lemma Pair.conjugate (p : Pair x y l) (m : v ∈ words l) :
    rot x (tau x y (rot x v)) = rot y v := by
  rw [p.braid (rot_words m _),rot_sq p.nd p.left m]

end
end Br4.LV
