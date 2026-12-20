import ProfilePoint

/-! Functoriality of the distinguished value under group homomorphisms and compatible readings. -/
namespace Br4.Fold
open LV Forms
noncomputable section
variable {I A C : Type} [Group A] [AddCommGroup C] [Module F C]
variable {l w s t : List I} {x y z : I} {v : V I} {a : A} {f : I → Slot A} {u : Slot A}
variable (e : Burnside.ExpFour A) (G : Reading A C)
set_option maxHeartbeats 1100000

open Burnside
variable {r n : ℕ} (π : B r →* B n)
variable {D : Type} [AddCommGroup D] [Module F D]

def raised (x : Slot (B r)) : Slot (B n) := ⟨x.idx,π x.val,Polar.mapped_D π x.mem⟩
lemma raised_letter (x : B r) : raised π (letter x)=letter (π x) := rfl
lemma raised_square (x : B r) : raised π (square x)=square (π x) := by
  unfold raised square; simp only [map_pow]

variable {S : Reading (B r) C} {T : Reading (B n) D} {φ : C →ₗ[F] D}

def Compatible (S : Reading (B r) C) (T : Reading (B n) D) (φ : C →ₗ[F] D) :=
  ∀ i v, v ∈ Br4.D (B r) i → φ (S.run i v).toAdd=(T.run i (π v)).toAdd

variable {π}
lemma raised_join (π : B r →* B n) (a b : Slot (B r)) :
    raised π (join (law r) a b)=join (law n) (raised π a) (raised π b) := by
  simp only [raised,join,br_map]

lemma Compatible.value (h : Compatible π S T φ) (x : Slot (B r)) (l : List (Slot (B r))) :
    φ (Fold.value (law r) S x l)=Fold.value (law n) T (raised π x) (l.map (raised π)) := by
  induction l generalizing x with
  | nil => exact h _ _ x.mem
  | cons a l ih =>
    rw [List.map_cons]
    change φ (Fold.value (law r) S (join (law r) x a) l)=
      Fold.value (law n) T (join (law n) (raised π x) (raised π a)) _
    rw [←raised_join,ih]

lemma Compatible.read (h : Compatible π S T φ) (x : Slot (B r))
    (f : I → Slot (B r)) (v : V I) :
    φ (Fold.read (law r) S x f v)=Fold.read (law n) T (raised π x) (raised π ∘ f) v := by
  induction v using all_ind with
  | z => simp
  | a _ _ t k => rw [map_add,map_add,map_add,t,k]
  | m w => rw [read_wt,read_wt,h.value,List.map_map]

lemma Compatible.at_line (h : Compatible π S T φ) {a : B r} {L : List (Slot (B r))} {c : C}
    (v : OneLine (law r) S a L c) :
    OneLine (law n) T (π a) (L.map (raised π)) (φ c) := by
  obtain ⟨I,inst,l,x,y,f,u,v,t,f₁,f₂,p,m,e,g,rfl⟩ := v
  have op := p.map (raised π)
  rw [List.map_cons,List.map_map] at op
  exact ⟨I,inst,l,x,y,raised π ∘ f,raised π u,v,t,by rw [Function.comp_apply,f₁,raised_letter],
    by rw [Function.comp_apply,f₂,raised_letter],op,m,e,g,(h.read _ _ _).symm⟩

theorem Compatible.point (h : Compatible π S T φ) (K L : List (B r))
    (big : 5≤K.length+L.length) (odd : (K.length+L.length)%2=1) :
    φ (Fold.point (law r) S K L) = Fold.point (law n) T (K.map π) (L.map π) := by
  cases K with
  | nil => simp [Fold.point]
  | cons a K =>
    rw [point_cons,List.map_cons,point_cons]
    have k := h.at_line (line_spec (law r) S a (L:=K.map square++L.map letter)
      (by simp at big ⊢;omega) (by simp at odd ⊢;omega))
    have m : (K.map square++L.map letter).map (raised π)=
        (K.map π).map square++(L.map π).map letter := by
      simp only [List.map_append,List.map_map,Function.comp_def,raised_square,raised_letter]
    rw [m] at k
    exact k.value (by simp at big ⊢;omega)

end
end Br4.Fold
