import DoubleRecovery
import TripleRecovery

/-! Remove whole triples and shorten doubles. The labels of the list
are the actors, so the initial letter is counted separately. -/
namespace Br4.Plane
open Finset
noncomputable section
variable {I J : Type} [DecidableEq I] [DecidableEq J] {x y z : I} {l r : List I}
  {f : I → J} {u v : List J} {a : J}
set_option maxHeartbeats 1500000

def light (u : List J) := u.toFinset.filter (fun j => u.count j < 3)
def bounded (u : List J) := ∀ j, u.count j ≤ 3

lemma light_mem (u : List J) (j : J) : j ∈ light u ↔ 0 < u.count j ∧ u.count j < 3 := by
  simp [light,List.count_pos_iff]

lemma light_perm (q : u.Perm v) : light u = light v := by
  ext j;rw [light_mem,light_mem,q.count_eq]

lemma light_nodup (nd : u.Nodup) : (light u).card = u.length := by
  have a : light u = u.toFinset := by
    ext j
    have := List.nodup_iff_count_le_one.mp nd j
    rw [light_mem,List.mem_toFinset,←List.count_pos_iff];omega
  rw [a,List.toFinset_card_of_nodup nd]

lemma shorten_two (m : a ∉ u) : light (a::a::u) = light (a::u) := by
  ext j
  rw [light_mem,light_mem]
  by_cases e : a=j
  · subst j;rw [List.count_cons_self,List.count_cons_self,List.count_eq_zero.mpr m];decide
  · rw [List.count_cons_of_ne e]

lemma shorten_three (m : a ∉ u) : light (a::a::a::u) = light u := by
  ext j
  rw [light_mem,light_mem]
  by_cases e : a=j
  · subst j;rw [List.count_cons_self,List.count_cons_self,List.count_cons_self,
      List.count_eq_zero.mpr m];decide
  · rw [List.count_cons_of_ne e,List.count_cons_of_ne e,List.count_cons_of_ne e]

lemma bounded_perm (h : bounded u) (p : v.Perm u) : bounded v :=
  fun j => by rw [p.count_eq];exact h j

lemma bounded_tail (h : bounded (a::u)) : bounded u := by
  intro j
  have z := h j
  rw [List.count_cons] at z;omega

omit [DecidableEq I] in
lemma pick (h : 0 < (l.map f).count a) :
    ∃ x r, (x::r).Perm l ∧ f x=a ∧ (r.map f).count a + 1 = (l.map f).count a := by
  obtain ⟨x,m,e⟩ := List.mem_map.mp (List.count_pos_iff.mp h)
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
  have p : (x::(s++t)).Perm (s++x::t) := List.perm_middle.symm
  exact ⟨_,_,p,e,by rw [←(p.map f).count_eq,List.map_cons,e,List.count_cons_self]⟩

omit [DecidableEq I] in
lemma peel (nd : l.Nodup) (bd : bounded (l.map f)) (n : ¬ (l.map f).Nodup) :
    (∃ x y t, (x::y::t).Perm l ∧ Double x y t f) ∨
    (∃ x y z t, (x::y::z::t).Perm l ∧ Three x y z t f) := by
  rw [List.nodup_iff_count_le_one] at n
  push Not at n
  obtain ⟨j,h⟩ := n
  have k := bd j
  obtain ⟨x,r,p,rfl,e⟩ := pick (f:=f) (l:=l) (a:=j) (by omega)
  obtain ⟨y,t,q,ey,d⟩ := pick (f:=f) (l:=r) (a:=f x) (by omega)
  have q' := (q.cons x).trans p
  have m := q'.nodup_iff.mpr nd
  by_cases ne : (t.map f).count (f x) = 0
  · simp only [List.nodup_cons,List.mem_cons,not_or] at m
    exact Or.inl ⟨x,y,t,q',⟨⟨m.1.1,m.1.2,m.2.1,m.2.2⟩,ey,List.count_eq_zero.mp ne⟩⟩
  obtain ⟨z,u,g,ez,c⟩ := pick (f:=f) (l:=t) (a:=f x) (by omega)
  have v := ((g.cons y).cons x).trans q'
  exact Or.inr ⟨x,y,z,u,v,⟨v.nodup_iff.mpr nd,ey,ez,List.count_eq_zero.mp (by omega)⟩⟩

theorem bundles_lower (l : List I) (f : I → J) (nd : l.Nodup)
    (bd : bounded (l.map f)) (pos : 0 < (light (l.map f)).card) :
    2^b ((light (l.map f)).card+1) ≤ Nat.card (bundles l f) := by
  induction l using WellFounded.induction (InvImage.wf List.length Nat.lt_wfRel.wf) with
  | h l ih =>
    by_cases p : (l.map f).Nodup
    · rw [distinct_bundles p,light_nodup p,List.length_map];exact span_lower l nd
    rcases peel nd bd p with ⟨x,y,t,q,h⟩|⟨x,y,z,t,q,h⟩
    · have g := q.map f
      rw [List.map_cons,List.map_cons,h.same] at g
      have eq : light (l.map f) = light ((x::t).map f) :=
        (light_perm g.symm).trans (shorten_two h.absent)
      rw [eq] at pos ⊢
      have un : (x::t).Nodup := List.nodup_cons.mpr ⟨h.left,h.toFresh.nd⟩
      have lt : (x::t).length < l.length := by rw [←q.length_eq];simp
      exact (ih _ lt un (bounded_tail (bounded_perm bd g)) pos).trans
        (h.lower.trans (reorder_lower q f))
    · have g := q.map f
      simp only [List.map_cons,h.second,h.third] at g
      have eq : light (l.map f) = light (t.map f) :=
        (light_perm g.symm).trans (shorten_three h.absent)
      rw [eq] at pos ⊢
      have ne : t ≠ [] := by intro r; simp [r,light] at pos
      have un := (List.nodup_cons.mp h.fresh.nd).2
      have lt : t.length < l.length := by rw [←q.length_eq];simp;omega
      exact (ih _ lt un (bounded_tail (bounded_tail (bounded_tail (bounded_perm bd g)))) pos).trans
        ((h.lower ne).trans (reorder_lower q f))

end
end Br4.Plane
