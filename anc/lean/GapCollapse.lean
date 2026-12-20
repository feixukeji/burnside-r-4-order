import GapShift

/-! With shorter words already zero the value of a nontrivial pattern
is determined by the single list of intervening actors in their
original order. -/
namespace Br4.Forms
open Burnside Graded
open scoped Classical
variable {A C : Type*} [Group A] [CommGroup C]
variable {e : ExpFour A} {x : A} {m : ℕ}
variable (H : Short e x m C) (F : Form A C) (u : Slot A)
set_option maxHeartbeats 900000
local notation "X" => letter x

def gaps (e : ExpFour A) (F : Form A C) (u : Slot A) (x : A) (p q r : W A) :=
  F.read e u ((letter x) :: (p ++ (letter x) :: (q ++ (letter x) :: (r ++ [(letter x)]))))

include H
lemma join_left {p q : W A} (r : W A) (a : p ≠ []) (b : q ≠ [])
    (h : p.length+q.length+r.length+4 ≤ m) :
    gaps e F u x p q r = gaps e F u x [] (p++q) r := by
  obtain ⟨v,p,rfl⟩ := List.exists_cons_of_ne_nil a
  obtain ⟨w,q,rfl⟩ := List.exists_cons_of_ne_nil b
  have z := shift_block H F u [X] (q++X::(r++[X])) [X] p (single_rep _ _ _)
    (by simp at h ⊢;omega) (by simp;omega) v w
  have g := squeeze_left H F u (p++w::(q++X::(r++[X]))) v (by simp at h ⊢;omega) (by simp [List.count_cons];omega)
  simp only [gaps,List.append_assoc,List.cons_append,List.nil_append] at z g ⊢
  exact z.symm.trans g

lemma squeeze_end (p : W A) (c : Slot A) (h : p.length+3 ≤ m) (cnt : 2 ≤ p.count X) :
    F.read e u (p++[X,c,X]) = F.read e u (p++[c,X,X]) := by
  obtain ⟨l,b,rfl⟩ := last_split (show p ≠ [] by intro hp;rw [hp,List.count_nil] at cnt;omega)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    squeeze_right H F u l b c (by simp at h;omega) cnt

lemma join_right (p : W A) {q r : W A} (a : q ≠ []) (b : r ≠ [])
    (h : p.length+q.length+r.length+4 ≤ m) :
    gaps e F u x p q r = gaps e F u x p (q++r) [] := by
  obtain ⟨q,v,rfl⟩ := last_split a
  obtain ⟨r,w,rfl⟩ := last_split b
  have z := shift_block H F u (X::(p++X::q)) [X] [X] r (single_rep _ _ _)
    (by simp at h ⊢;omega) (by simp;omega) v w
  have g := squeeze_end H F u (X::(p++X::(q++v::r))) w
    (by simp at h ⊢;omega) (by simp;omega)
  simp only [gaps,List.append_assoc,List.cons_append,List.nil_append] at z g ⊢
  exact z.trans g

lemma join_double {p r : W A} (a : p ≠ []) (b : r ≠ [])
    (h : p.length+r.length+4 ≤ m) :
    gaps e F u x p [] r = gaps e F u x [] (p++r) [] := by
  obtain ⟨v,p,rfl⟩ := List.exists_cons_of_ne_nil a
  obtain ⟨w,r,rfl⟩ := List.exists_cons_of_ne_nil b
  have z := shift_block H F u [X] (r++[X]) [X,X] p (double_rep _ _ _)
    (by simp at h ⊢;omega) (by simp;omega) v w
  have g := squeeze_left H F u (X::(p++w::(r++[X]))) v (by simp at h ⊢;omega) (by simp [List.count_cons];omega)
  have j := join_right H F u [] (q:=[v]) (r:=p++w::r) (by simp) (by simp)
    (by simp at h ⊢;omega)
  simp only [gaps,List.append_assoc,List.cons_append,List.nil_append] at z g j ⊢
  exact z.symm.trans (g.trans j)

lemma middle_long (a b : Slot A) (r : W A) (hr : r ≠ []) (h : r.length+6 ≤ m) :
    gaps e F u x [] (a::b::r) [] = 1 := by
  let v := applyList e u [X,a]
  have z := three_zero e F v b x (r++[X]) (.inl (by simp))
  have t : gaps e F u x [a] [b] r * gaps e F u x [a] [] (b::r) *
      gaps e F u x [a,b] [] r = 1 := by
    have g : gaps e F u x [a] [] (b::r) * gaps e F u x [a] [b] r *
        gaps e F u x [a,b] [] r = 1 := z
    rw [mul_comm (gaps e F u x [a] [b] r)]
    exact g
  rw [join_left H F u r (by simp) (by simp) (by simp;omega),
      join_right H F u [] (by simp) hr (by simp;omega),
      join_double H F u (by simp) (by simp) (by simp;omega),
      join_double H F u (by simp) hr (by simp;omega)] at t
  simp only [List.cons_append,List.nil_append] at t
  unfold gaps at t
  rw [F.read_two,one_mul] at t
  exact t

end Br4.Forms
