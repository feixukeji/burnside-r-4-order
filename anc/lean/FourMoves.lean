import FormMoves

/-! Induction on the number of slots. Four occurrences of x are kept
as marked degree-one slots. A merger of two other slots reduces this
number of slots and preserves the homogeneous weight. -/
namespace Br4.Forms
open Burnside Graded
open scoped Classical
variable {A C : Type*} [Group A] [CommGroup C]
variable {e : ExpFour A} {x : A} {m k : ℕ}
abbrev W (A : Type*) [Group A] := List (Slot A)

def Short (e : ExpFour A) (x : A) (m : ℕ) (C : Type*) [CommGroup C] :=
  ∀ (F : Form A C) (u : Slot A) (l : W A), l.length<m → 4 ≤ l.count (letter x) → F.read e u l=1

def Represents (e : ExpFour A) (C : Type*) [CommGroup C] (d : Slot A) (l : W A) :=
  ∀ (F : Form A C) u s, F.read e u (d::s) = F.read e u (l++s)

lemma single_rep (e : ExpFour A) (C : Type*) [CommGroup C] (x : A) :
    Represents e C (letter x) [letter x] := fun _ _ _ => rfl
lemma double_rep (e : ExpFour A) (C : Type*) [CommGroup C] (x : A) :
    Represents e C (square x) [letter x,letter x] := fun F u s => sq e F u x s

variable (H : Short e x m C) (F : Form A C) (u : Slot A)
set_option maxHeartbeats 1000000
include H

lemma commute_pair (a b : Slot A) (p s : W A)
    (len : p.length+s.length+2 ≤ m) (four : 4 ≤ p.count (letter x)+s.count (letter x)) :
    F.read e u (p++a::b::s) = F.read e u (p++b::a::s) := by
  have z := H F u (p++join e a b::s) (by simp;omega)
    (by rw [List.count_append,List.count_cons];omega)
  rw [Form.read_append,jac] at z
  rw [Form.read_append,Form.read_append]
  exact mul_right_cancel (z.trans (F.read_two _ _ _).symm)

lemma block_move (p s l : W A) {d : Slot A} (rep : Represents e C d l)
    (len : p.length+s.length+l.length+3 ≤ m)
    (four : 4 ≤ p.count (letter x)+s.count (letter x)+l.count (letter x))
    (a b c : Slot A) :
    F.read e u (p++(a::b::(l++c::s))) = F.read e u (p++(a::(l++b::c::s))) := by
  have swap (a b : Slot A) (v w : W A)
      (_cut : v.length+w.length = 2)
      (kill : F.read e (applyList e u p) (v++join e a b::(w++s)) = 1) :
      F.read e (applyList e u p) (v++a::b::(w++s)) =
        F.read e (applyList e u p) (v++b::a::(w++s)) := by
    rw [Form.read_append,jac] at kill
    rw [Form.read_append,Form.read_append]
    exact mul_right_cancel (kill.trans (F.read_two _ _ _).symm)
  have remove (v w : W A) (cut : v.length+w.length=2) :
      F.read e (applyList e u p) (v++d::(w++s)) = 1 := by
    rw [Form.read_append,rep,←Form.read_append,←Form.read_append]
    apply H
    · simp only [List.length_append];omega
    · simp only [List.count_append];omega
  have rule : ∀ a b c, ab (applyList e u p) d a b c e (F.follow e s) := by
    intro a b c
    unfold ab
    simp only [←Form.read_suffix]
    refine ⟨swap a b [] [c,d] rfl ?_,swap a b [c] [d] rfl ?_,
      swap a b [] [d,c] rfl ?_,swap a b [c,d] [] rfl ?_,
      swap a b [d] [c] rfl ?_,swap a b [d,c] [] rfl ?_⟩
    · exact remove [join e a b,c] [] rfl
    · exact remove [c,join e a b] [] rfl
    · exact remove [join e a b] [c] rfl
    · exact remove [c] [join e a b] rfl
    · exact remove [] [join e a b,c] rfl
    · exact remove [] [c,join e a b] rfl
  have h := toggle e (F.follow e s) (applyList e u p) d rule a b c
  rw [←Form.read_suffix,←Form.read_suffix] at h
  simp only [List.cons_append,List.nil_append,Form.read_cons] at h
  rw [Form.read_append,Form.read_append]
  simp only [Form.read_cons]
  rw [←rep,←rep]
  exact h

end Br4.Forms
