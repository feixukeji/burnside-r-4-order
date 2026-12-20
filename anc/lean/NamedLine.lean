import LineTransport

/-! The intrinsic vector of a chosen doubled letter. The end coefficient determines the value of every invisible difference. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

open scoped Classical
def hval (a : A) (L : List (Slot A)) : C :=
  if h : ∃ c, OneLine e G a L c then Classical.choose h else 0

variable {L T : List (Slot A)} {c : C}
lemma line_exists (a : A) (big : 4≤L.length) (even : L.length%2=0) :
    ∃ c, OneLine e G a L c := by
  cases L with
  | nil => contradiction
  | cons u L =>
    obtain ⟨I,x,y,l,f,p,g,k,rfl⟩ := tag_pair (letter a) (letter a) L
    obtain ⟨v,m,b,z⟩ := p.pair.even_end (by simp at big ⊢;omega) (by simp at even ⊢;omega)
    exact ⟨_,I,_,l,x,y,f,u,v,p,k,g,.refl _,m,b,z,rfl⟩

lemma line_spec (a : A) (big : 4≤L.length) (even : L.length%2=0) :
    OneLine e G a L (hval e G a L) := by
  have h := line_exists e G a big even
  rw [hval,dif_pos h]
  exact Classical.choose_spec h

variable {e G}
theorem OneLine.value (h : OneLine e G a L c) (big : 4≤L.length) : c=hval e G a L := by
  have t : ∃ c, OneLine e G a L c := ⟨_,h⟩
  rw [hval,dif_pos t]
  exact h.unique (Classical.choose_spec t) big

theorem hval_perm (e : Burnside.ExpFour A) (G : Reading A C) (a : A)
    (p : L.Perm T) (b : 4≤L.length) : hval e G a L=hval e G a T := by
  by_cases k : ∃c, OneLine e G a L c
  · rw [hval,dif_pos k]
    exact ((Classical.choose_spec k).order p).value (by rw [←p.length_eq];exact b)
  · have h : ¬∃c, OneLine e G a T c := by
      rintro ⟨c,r⟩;exact k ⟨_,r.order p.symm⟩
    rw [hval,hval,dif_neg k,dif_neg h]

variable [DecidableEq I]
theorem read_named (e : Burnside.ExpFour A) (G : Reading A C) (t : TwoNew x y l)
    (p : f x=letter a) (q : f y=letter a) (k : (u::l.map f).Perm L)
    (big : 4≤L.length) (m : v ∈ words (x::y::l)) (d : diff x y v ∈ Q (x::y::l)) :
    read e G u f v = ends x y v • hval e G a L := by
  rcases LV.cases₂ (ends x y v) with b|b
  · rw [b,zero_smul]
    have z := k.length_eq
    simp only [List.length_cons,List.length_map] at z
    exact last_choice e G t.pair p q (by simp;omega) m (Submodule.zero_mem _) (by simp [b]) d
      (by simp) |>.trans (map_zero _)
  · rw [b,one_smul]
    exact OneLine.value ⟨I,_,l,x,y,f,u,v,t,p,q,k,m,b,d,rfl⟩ big

end
end Br4.Fold
