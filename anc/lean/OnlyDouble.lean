import ProfileFloor

/-! With exactly one ordinary double, the entire difference space
occurs among the bundle readings. -/
namespace Br4.Plane
open Finset Subgroup
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x y : I} {l w r a b : List I}
  {f : I → J}
set_option maxHeartbeats 1000000

omit [DecidableEq J] in
lemma Double.swap_map (h : Double x y l f) (w : List I) :
    (w.map (Equiv.swap x y)).map f = w.map f := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases p : i=x
  · subst i;simp [h.same]
  by_cases q : i=y
  · subst i;simp [h.same]
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne p q]

omit [DecidableEq I] [DecidableEq J] in
lemma Double.unique_slot (h : Double x y l f) (nd : (l.map f).Nodup)
    (q : (a++x::b).Perm (x::y::l)) {u v : List I} (m : (u++x::v).Perm (x::y::l))
    (e : u.map f = a.map f) (k : v.map f=b.map f) : u++x::v=a++x::b := by
  have ok : ((y::l).map f).Nodup := by simp [h.same,h.absent,nd]
  have p := (List.perm_middle.symm.trans q).cons_inv
  have z := (List.perm_middle.symm.trans m).cons_inv
  have g : u++v=a++b := map_unique ok z p (by rw [List.map_append,e,k,List.map_append])
  have len : u.length=a.length := by simpa using congrArg List.length e
  have r := List.append_inj_left g len
  subst u
  rw [List.append_cancel_left g]

lemma Double.two_words (h : Double x y l f) (nd : (l.map f).Nodup)
    (q : w.Perm (x::y::l)) (m : r ∈ lifts (x::y::l) f (w.map f)) :
    r = w ∨ r = w.map (Equiv.swap x y) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mpr List.mem_cons_self)
  obtain ⟨u,e⟩ := lifts_iff.mp m
  rw [List.map_append,List.map_cons] at e
  obtain ⟨s,t,rfl,es,eg⟩ := List.map_eq_append_iff.mp e
  obtain ⟨i,t,rfl,ei,et⟩ := List.map_eq_cons_iff.mp eg
  have hit := u.mem_iff.mp (show i ∈ s++i::t by simp)
  simp only [List.mem_cons] at hit
  rcases hit with ix|iy|off
  · subst i;exact Or.inl (h.unique_slot nd q u es et)
  · subst i;right
    have k := (u.map (Equiv.swap x y)).trans h.toFresh.swap
    rw [List.map_append,List.map_cons,Equiv.swap_apply_right] at k
    have z := h.unique_slot nd q k ((h.swap_map _).trans es) ((h.swap_map _).trans et)
    have b := congrArg (List.map (Equiv.swap x y)) z
    simpa [List.map_map,Function.comp_def] using b
  · exact (h.absent (List.mem_map.mpr ⟨i,off,ei⟩)).elim

lemma Double.all_D (h : Double x y l f) (nd : (l.map f).Nodup) :
    (span (x::y::l)).map h.toFresh.D ≤ bundles (x::y::l) f := by
  rw [Subgroup.map_le_iff_le_comap]
  apply span_le
  intro w q
  have eq : lifts (x::y::l) f (w.map f) = {w,w.map (Equiv.swap x y)} := by
    ext r
    rw [mem_insert,mem_singleton]
    exact ⟨h.two_words nd q,by
      rintro (rfl|rfl)
      · exact lifts_iff.mpr ⟨q,rfl⟩
      · exact lifts_iff.mpr ⟨(q.map _).trans h.toFresh.swap,h.swap_map _⟩⟩
  have ne : w ≠ w.map (Equiv.swap x y) := by
    intro e
    have r : w.map id = w.map (Equiv.swap x y) := (List.map_id w).trans e
    have z := List.map_inj_left.mp r x (q.mem_iff.mpr List.mem_cons_self)
    exact h.diff (by simpa using z)
  have z := in_bundle (q.map f)
  rw [bundle,eq,prod_insert (by simp [ne]),prod_singleton] at z
  rw [mem_comap,Fresh.apply_D,Fresh.tau_col]
  exact z

theorem Double.bonus (h : Double x y l f) (nd : (l.map f).Nodup) (big : 2 ≤ l.length)
    (even : l.length%2=0) :
    2^(Br4.b (l.length+2)+1) ≤ Nat.card (bundles (x::y::l) f) := by
  let g := h.toFresh
  have r := (g.lifts big).smaller
  have z := span_lower (x::l) (List.nodup_cons.mpr ⟨h.left,h.toFresh.nd⟩)
  have strict := g.strict even
  haveI := finite_im (span (x::y::l)) g.D
  rw [pow_succ]
  exact (Nat.mul_le_mul_right 2 (z.trans r)).trans
    ((proper_double strict).trans (card_le_of_le (h.all_D nd)))

end
end Br4.Plane
