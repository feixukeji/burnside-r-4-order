import EngelSpan

/-! On the Engel ideal arbitrary tail actors commute, and two
occurrences of the same actor annihilate the class. -/
namespace Br4.Engel
open Burnside Subgroup Graded Marks
variable {A I : Type*} [Group A] {i n r : ℕ} {u : A}
set_option maxHeartbeats 700000

lemma adj_swap (e : ExpFour A) (hu : In A i u) (a b : A) :
    q (i+3) (bracket (bracket u a) b) = q (i+3) (bracket (bracket u b) a) := by
  have z := central e hu 1 le_rfl _ (L_le_D _ _ (br_base a b))
  have m := Graded.jacobi e (inside e hu) (zero a) (zero b)
  change q (i+3) (bracket u (bracket a b)) =
    q (i+3) (bracket (bracket u a) b * bracket (bracket u b) a) at m
  rw [q_kill.mpr z,map_mul] at m
  have h := D_br e (D_br e (inside e hu) (zero b)) (zero a)
  have t : bracket (bracket u b) a ∈ D A (i+2) := h
  exact mul_right_cancel (m.symm.trans (binary e t (by omega)).symm)

lemma adj_repeat (e : ExpFour A) (hu : In A i u) (a : A) :
    q (i+3) (bracket (bracket u a) a) = 1 := by
  rw [←adjoint_square e (inside e hu)]
  exact q_kill.mpr (central e hu 1 le_rfl _ (square_mem a))

lemma perm (e : ExpFour A) (hu : In A i u) (f : I → A) {t s : List I}
    (p : t.Perm s) (eq : n = i+t.length+1) : q n (act f u t) = q n (act f u s) := by
  induction p generalizing i u with
  | nil => rfl
  | cons a p ih =>
    rw [List.length_cons] at eq
    exact ih (.adj hu (zero (f a))) (by omega)
  | swap a b t =>
    rw [List.length_cons,List.length_cons] at eq
    rw [show n=i+3+t.length by omega]
    exact act_congr f t (adj_swap e hu (f b) (f a))
  | trans p _ ih ih' =>
    exact (ih hu eq).trans (ih' hu (by rw [←p.length_eq];exact eq))

lemma repeated (e : ExpFour A) (hu : In A i u) (f : I → A) {t : List I}
    (p : ¬t.Nodup) (eq : n=i+t.length+1) : q n (act f u t) = 1 := by
  induction t generalizing i u with
  | nil => exact absurd List.nodup_nil p
  | cons a t ih =>
    rw [List.nodup_cons,not_and_or] at p
    rcases p with h|h
    · obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (not_not.mp h)
      rw [perm e hu f (List.perm_middle.cons a) eq]
      simp only [List.length_cons,List.length_append] at eq
      have m : q (i+3) (bracket (bracket u (f a)) (f a)) = q (i+3) 1 :=
        (adj_repeat e hu (f a)).trans (map_one _).symm
      rw [show n=i+3+(s++t).length by rw [List.length_append];omega,act_cons,act_cons,
        act_congr f _ m,act_one,map_one]
    · rw [List.length_cons] at eq
      exact ih (.adj hu (zero (f a))) h (by omega)

abbrev Q (r n : ℕ) := B r ⧸ L (B r) (n+1)
def value (n : ℕ) (a b c : Fin r) (t : W r) : Q r n := q (n+1) (item a b c t)
lemma item_mem (a b c : Fin r) (t : W r) : item a b c t ∈ L (B r) (3+t.length) :=
  act_weight x t (triple_mem (law r) (x a) (x b) (x c))

lemma value_perm (a b c : Fin r) {t s : W r} (p : t.Perm s) (eq : 3+t.length=n) :
    value n a b c t = value n a b c s :=
  perm (law r) (triple_in (law r) _ _ _) x p (by omega)

lemma value_rep (a b c : Fin r) {t : W r} (p : ¬t.Nodup) (eq : 3+t.length=n) :
    value n a b c t = 1 :=
  repeated (law r) (triple_in (law r) _ _ _) x p (by omega)

lemma value_exp (a b c : Fin r) {t : W r} (eq : 3+t.length=n) :
    value n a b c t * value n a b c t = 1 := by
  subst n
  exact binary (law r) (L_le_D _ _ (item_mem a b c t)) (by omega)

lemma value_tri (a b c : Fin r) {t : W r} (eq : 3+t.length=n) :
    value n a b c t = value n b a c t * value n c a b t := by
  have h : q 4 (basic a b c) = q 4 (basic b a c * basic c a b) := by
    rw [map_mul];exact triangle (law r) _ _ _
  have e := act_congr x t h
  rw [show 4+t.length=n+1 by omega] at e
  exact e.trans (act_mul_mod x t (triple_mem (law r) _ _ _) (triple_mem (law r) _ _ _) (by omega))

end Br4.Engel
