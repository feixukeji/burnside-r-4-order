import ResolvingPair

/-! At a specified pair of positions, a double gives the two orders and a triple gives three bracket-and-single choices. -/
namespace Br4.NextMark
open Burnside Forms
noncomputable section
variable {i r s : ℕ}
set_option maxHeartbeats 1100000

abbrev Reading₂ (r : ℕ) := S r → S r → Plane.F

structure Local (T : Reading₂ r) : Prop where
  left : ∀ a b u, T (letter (a*b)) u=T (letter a) u+T (letter b) u
  right : ∀ u a b, T u (letter (a*b))=T u (letter a)+T u (letter b)
  duplicate : ∀ j, T (unit j) (unit j)=0
  cut : ∀ (a b j : Fin r) (u : B r), omitMark j u=omitMark j (x a*x b) →
    T (square u) (unit j)=T (merged a b) (unit j)

variable (hi : 4≤ i) (P : Chart i)

lemma local_forward (s t w : Slots (i+1)) :
    Local (fun a b => rated hi P (s++a::(t++b::w))) := by
  constructor
  · intro a b u;exact rated_letter _ _ _ _ _ _
  · intro u a b;simpa only [List.append_assoc,List.cons_append] using
      rated_letter hi P (s++u::t) w a b
  · intro j;exact rated_zero _ _ (repeated_mark _ _ _ (j:=j) (Marks.plane_mem j) (Marks.plane_mem j))
  intro a b j u e
  exact (change_pair hi P _ _ _ (j:=j) (v:=x a*x b)
    (by rw [map_pow,e,map_pow])).trans (square_to_join hi P _ _ _ _)

lemma local_back (s t w : Slots (i+1)) :
    Local (fun a b => rated hi P (s++b::(t++a::w))) := by
  constructor
  · intro a b u;simpa only [List.append_assoc,List.cons_append] using
      rated_letter hi P (s++u::t) w a b
  · intro u a b;exact rated_letter _ _ _ _ _ _
  · intro j;exact rated_zero _ _ (repeated_mark _ _ _ (j:=j) (Marks.plane_mem j) (Marks.plane_mem j))
  intro a b j u e
  refine (change_pair' hi P s t w (j:=j) (v:=x a*x b)
    (by rw [map_pow,e,map_pow])).trans ?_
  simpa only [List.append_assoc,List.cons_append] using square_to_join hi P (s++unit j::t) w a b

lemma omit_at (j : Fin r) : omitMark j (x j)=1 :=
  (QuotientGroup.eq_one_iff _).mpr (Marks.plane_mem j)

lemma Local.two {T : Reading₂ r} (h : Local T) (a b : Fin r) :
    T (letter (x a*x b)) (letter (x a*x b)) =
    T (unit a) (unit b)+T (unit b) (unit a) := by
  rw [h.left,h.right,h.right]
  change T (unit a) (unit a) + T (unit a) (unit b) +
    (T (unit b) (unit a)+T (unit b) (unit b))=_
  rw [h.duplicate,h.duplicate,zero_add,add_zero]

def tri (a b c : Fin r) := x a * (x b * x c)

lemma Local.three {T : Reading₂ r} (h : Local T) (a b c : Fin r) :
    T (square (tri a b c)) (letter (tri a b c)) =
    T (merged a b) (unit c) + T (merged a c) (unit b) + T (merged b c) (unit a) := by
  rw [tri,h.right,h.right]
  change T (square (tri a b c)) (unit a) + (T (square (tri a b c)) (unit b)+
    T (square (tri a b c)) (unit c)) = _
  rw [h.cut b c a _ (by simp [tri,omit_at]),h.cut a c b _ (by simp [tri,omit_at]),
    h.cut a b c _ (by simp [tri,omit_at])]
  ac_rfl

end
end Br4.NextMark
