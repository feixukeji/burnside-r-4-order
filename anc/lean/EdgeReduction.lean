import EdgeNames

namespace Br4.Engel
open Burnside Subgroup
variable {r n : ℕ} {o a b c : Fin r} {t : W r}
set_option maxHeartbeats 700000

lemma vertex_case (o : Fin r) (hr : 5 ≤ r) (h : covers (a::c::t)) (eq : 3+t.length=n) :
    value n a a c t ∈ names o n := by
  have ht := long_enough (a:=a) (b:=a) (c:=c)
    (fun i => List.mem_cons_of_mem a (h i)) hr
  by_cases ac : a=c
  · subst c;rw [same_last _ _ eq];exact one_mem _
  by_cases ha : a ∈ t
  · rw [first_inside _ _ ha ht eq];exact one_mem _
  by_cases hc : c ∈ t
  · rw [last_inside _ hc ht eq];exact one_mem _
  by_cases nd : t.Nodup
  · have p := covers_perm h (by simp [ac,ha,hc,nd])
    have l := len p
    simp only [List.length_cons] at l
    exact named_mem (i:=a) hr (Or.inr ⟨by omega,c,t,p,rfl⟩)
  · rw [value_rep _ _ _ nd eq];exact one_mem _

lemma become_vertex (o : Fin r) (hr : 5 ≤ r) (h : covers (b::c::a::t))
    (eq : 3+t.length=n) (hb : b ∈ a::t) : value n a b c t ∈ names o n := by
  let s := (a::t).erase b
  have p : (a::t).Perm (b::s) := List.perm_cons_erase hb
  have l := p.length_eq
  simp only [List.length_cons] at l
  rw [move_first b c p eq]
  apply vertex_case o hr _ (by omega)
  intro j
  have m := ((p.cons c).cons b).mem_iff.mp (h j)
  simp only [List.mem_cons] at m ⊢
  tauto

lemma star_case (hr : 5 ≤ r) (h : (b::c::a::t).Perm (List.finRange r))
    (eq : 3+t.length=n) (bc : b ≠ c) (o : Fin r) :
    value n a b c t ∈ names o n := by
  have l := len h
  simp only [List.length_cons] at l
  have nr : n=r := by omega
  by_cases bo : b=o
  · subst b;exact named_mem (i:=c) hr (Or.inl ⟨nr,bc.symm,a,t,h,rfl⟩)
  by_cases co : c=o
  · subst c
    rw [symm_last _ _ _ eq]
    exact named_mem (i:=b) hr (Or.inl ⟨nr,bc,a,t,(List.Perm.swap _ _ _).trans h,rfl⟩)
  have ho : o ∈ a::t := by
    have m := h.mem_iff.mpr (List.mem_finRange o)
    simpa only [List.mem_cons,Ne.symm bo,Ne.symm co,false_or] using m
  let s := (a::t).erase o
  have p : (a::t).Perm (o::s) := List.perm_cons_erase ho
  have z := p.length_eq
  simp only [List.length_cons] at z
  have h' : (b::c::o::s).Perm (List.finRange r) := ((p.cons c).cons b).symm.trans h
  have h1 : (o::b::c::s).Perm (List.finRange r) :=
    (List.perm_middle (l₁:=[b,c])).symm.trans h'
  have h2 : (o::c::b::s).Perm (List.finRange r) := ((List.Perm.swap _ _ _).cons o).trans h1
  rw [move_first b c p eq,value_tri o b c (by omega)]
  exact (names o n).mul_mem (named_mem (i:=c) hr (Or.inl ⟨nr,co,b,s,h2,rfl⟩))
    (named_mem (i:=b) hr (Or.inl ⟨nr,bo,c,s,h1,rfl⟩))

/-- All full-support terms reduce to the stated star and vertex names.
The length bound supplies a second tail actor wherever one is needed. -/
theorem reduce_item (o : Fin r) (hr : 5 ≤ r) (h : covers (b::c::a::t))
    (eq : 3+t.length=n) : value n a b c t ∈ names o n := by
  by_cases bc : b=c
  · subst c;rw [same_last _ _ eq];exact one_mem _
  by_cases hb : b ∈ a::t
  · exact become_vertex o hr h eq hb
  by_cases hc : c ∈ a::t
  · rw [symm_last _ _ _ eq]
    exact become_vertex o hr (fun i => (List.Perm.swap _ _ _).mem_iff.mp (h i)) eq hc
  by_cases ha : a ∈ t
  · rw [first_inside _ _ ha (long_enough h hr) eq];exact one_mem _
  by_cases nd : t.Nodup
  · have p : (b::c::a::t).Nodup := List.nodup_cons.mpr
      ⟨by rw [List.mem_cons,not_or]; exact ⟨bc,hb⟩,
        List.nodup_cons.mpr ⟨hc,List.nodup_cons.mpr ⟨ha,nd⟩⟩⟩
    exact star_case hr (covers_perm h p) eq bc o
  · rw [value_rep _ _ _ nd eq];exact one_mem _

end Br4.Engel
