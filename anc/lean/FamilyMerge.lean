import LastPair

/-! Removing occurrences by merging ordinary pairs in families of arbitrary homogeneous inputs. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

open Module
variable {L : List (Slot A)} {b' : A}

omit [AddCommGroup C] [Module F C] in
lemma tag_pair (u r : Slot A) (L : List (Slot A)) :
    ∃ (I : Type) (x y : I) (l : List I) (f : I → Slot A),
    TwoNew x y l ∧ f y=u ∧ f x=r ∧ l.map f=L := by
  have h := List.map_get_finRange (u::r::L)
  have m := List.nodup_finRange (u::r::L).length
  generalize List.finRange (u::r::L).length = l at h m
  obtain ⟨y,w,rfl,q,k⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨x,l,rfl,g,t⟩ := List.map_eq_cons_iff.mp k
  exact ⟨Fin (L.length+2),x,y,l,(u::r::L).get,⟨(List.Perm.swap _ _ _).nodup_iff.mpr m⟩,q,g,t⟩

theorem triples_merge (a : A) (u : Slot A) (h : 1≤L.length) :
    family e G (u::letter a::letter a::letter a::L) ≤
      family e G (u::square a::letter a::L) := by
  classical
  obtain ⟨I,x,y,l,f,p,q,g,t⟩ := tag_pair (letter a) (letter a) (letter a::L)
  obtain ⟨z,l,rfl,k,rfl⟩ := List.map_eq_cons_iff.mp t
  have c := correction_merge e G p g q (by simp at h ⊢;omega)
    (third e G u p (q.trans k.symm))
  simpa only [List.map_cons,k] using c

theorem doubles_merge (a b' : A) (u : Slot A) (h : 1≤L.length) :
    family e G (u::letter a::letter a::letter b'::letter b'::L) ≤
      family e G (u::square a::letter b'::letter b'::L) := by
  classical
  obtain ⟨I,x,y,l,f,p,q,g,t⟩ := tag_pair (letter a) (letter a) (letter b'::letter b'::L)
  obtain ⟨i,t,rfl,ki,d⟩ := List.map_eq_cons_iff.mp t
  obtain ⟨j,l,rfl,kj,rfl⟩ := List.map_eq_cons_iff.mp d
  cases l with
  | nil => simp at h
  | cons z l =>
    have c := correction_merge e G p g q (by simp)
      (extra e G u p ki kj)
    simpa only [List.map_cons,ki,kj] using c

theorem last_pair (a : A) (u : Slot A) (h : 3≤L.length) :
    finrank F ↥(family e G (u::letter a::letter a::L)) ≤ b (L.length+2)+1 := by
  classical
  obtain ⟨I,x,y,l,f,p,q,g,rfl⟩ := tag_pair (letter a) (letter a) L
  have r : (x::l++[y]).Perm (y::x::l) := List.perm_append_singleton _ _
  have z := ends_pair (r.nodup_iff.mpr p.insert.pair.nd)
  have k := last_rank e G p.insert g q (by simp at h ⊢;omega) u (atom r) z
  rw [←family_image,List.map_cons,List.map_cons,q,g,List.length_cons] at k
  rw [List.length_map]
  exact k

end
end Br4.Fold
