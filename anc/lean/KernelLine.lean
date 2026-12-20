import InvisibleLine

/-! Description of the path kernel in the ordinary and enlarged
presentations. The arity for a list of m actors is m+1. -/
namespace Br4.LV
open Compare Submodule
noncomputable section
variable {I : Type} [DecidableEq I] {l : List I} {u v : V I}
set_option maxHeartbeats 1050000

lemma first_scalar (nd : l.Nodup) (big : 4 ≤ l.length) (m : u ∈ Q l)
    (e : Compare.B l u = 0) (h : Special l v) :
    u ∈ plus l ∨ u+v ∈ plus l := by
  rcases cases₂ (Compare.L l u) with k|k
  · exact .inl (separate_plus nd big m e k)
  exact .inr ((compare_plus nd big m h.1).mpr ⟨e.trans h.2.1.symm,k.trans h.2.2.symm⟩)

lemma ordinary_cases (nd : l.Nodup) (big : 4 ≤ l.length) (m : u ∈ Q l) (h : Special l v) :
    u ∈ rel l ∨ u+v ∈ rel l := by
  rcases cases₂ (Compare.B l u) with a|a
  · exact (first_scalar nd big m a h).imp (fun k => plus_rel _ k) (fun k => plus_rel _ k)
  have odd : l.length%2=1 := by
    by_contra e
    have z := (odd_scalar nd big (by omega) m).1
    exact zero_ne_one (z.symm.trans a)
  have b := (same_order nd (by omega)).1
  rw [bVal,if_pos odd] at b
  have r := cubic_mem (List.Perm.refl l)
  have k := add_mem m (rel_Q nd r)
  have z : Compare.B l (u+cubic l)=0 := by rw [map_add,a,b,two]
  rcases first_scalar nd big k z h with p|p
  · exact .inl ((aff_eq (plus_rel _) p).mpr r)
  rw [add_right_comm] at p
  exact .inr ((aff_eq (plus_rel _) p).mpr r)

omit [DecidableEq I] in
lemma surviving (_big : 4≤l.length) (h : defect (l.length+1)=1) :
    5≤l.length ∧ l.length%4≠0 := by
  simp only [defect] at h;split_ifs at h ; omega

theorem Special.nonzero (h : Special l v) (nd : l.Nodup) (big : 4≤l.length)
    (keep : defect (l.length+1)=1) : v ∉ rel l := by
  obtain ⟨gt,ne⟩ := surviving big keep
  intro m
  have z (e : v ∈ plus l) : False := one_ne_zero (h.2.2.symm.trans (plus_zero nd (by omega) e).2)
  by_cases g : l.length%2=1
  · exact z (odd_read nd (by omega) g m h.2.1)
  exact z (kill_rel m (cube_zero_three nd big (by omega)))

theorem Q_trivial (nd : l.Nodup) (big : 4≤l.length) (k : defect (l.length+1)=0) :
    Q l=rel l := by
  apply Q_one_mod_four nd big
  simp only [defect] at k;split_ifs at k ; omega

lemma Q_bound (nd : l.Nodup) (big : 4≤l.length) (h : Special l v) :
    Q l = rel l ⊔ span F {v} := by
  refine le_antisymm ?_ (sup_le (rel_Q nd) (span_le.mpr (Set.singleton_subset_iff.mpr h.1)))
  intro u m
  rcases ordinary_cases nd big m h with e|e
  · exact mem_sup_left e
  exact (aff_eq le_sup_left e).mpr (mem_sup_right (subset_span (Set.mem_singleton _)))

lemma rel_cubic (l : List I) : rel l = plus l ⊔ span F {cubic l} :=
  le_antisymm (rel_of_plus le_sup_left (mem_sup_right (subset_span (Set.mem_singleton _))))
    (sup_le (plus_rel _) (span_le.mpr (Set.singleton_subset_iff.mpr (cubic_mem (.refl _)))))

end
end Br4.LV
