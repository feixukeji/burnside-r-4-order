import FourMoves

namespace Br4.Forms
open Burnside Graded
open scoped Classical
variable {A C : Type*} [Group A] [CommGroup C]
variable {e : ExpFour A} {x : A} {m : ℕ}
variable (H : Short e x m C) (F : Form A C) (u : Slot A)
set_option maxHeartbeats 700000

local notation "X" => letter x

lemma last_split {w : W A} (h : w ≠ []) : ∃ t a, w=t++[a] :=
  ⟨_,_,(List.dropLast_append_getLast h).symm⟩

include H
lemma shift_block (p s l w : W A) {d : Slot A} (rep : Represents e C d l)
    (len : p.length+s.length+l.length+w.length+2 ≤ m)
    (four : 4 ≤ p.count X+s.count X+l.count X) (a b : Slot A) :
    F.read e u (p++a::(l++w++b::s)) = F.read e u (p++a::(w++l++b::s)) := by
  induction w generalizing p a with
  | nil => simp
  | cons c w ih =>
    rw [List.length_cons] at len
    have step : F.read e u (p++a::(l++c::(w++b::s))) =
        F.read e u (p++a::c::(l++(w++b::s))) := by
      cases w with
      | nil => exact (block_move H F u p s l rep (by simp at len;omega) four a c b).symm
      | cons y w =>
        exact (block_move H F u p (w++b::s) l rep (by simp at len ⊢;omega)
          (by rw [List.count_append,List.count_cons];omega) a c y).symm
    have z := ih (p++[a]) (by simp;omega) (by rw [List.count_append];omega) c
    simp only [List.append_assoc,List.cons_append,List.nil_append] at z step ⊢
    exact step.trans z

lemma head_drop (l : W A) (a : Slot A) (len : l.length+1 ≤ m) (four : 4 ≤ l.count X) :
    F.read e u (a::l)=1 := H F (join e u a) l (by omega) four

lemma tail_drop (l : W A) (a : Slot A) (len : l.length+1 ≤ m) (four : 4 ≤ l.count X) :
    F.read e u (l++[a])=1 := by
  rw [Form.read_suffix]
  exact H _ _ l (by omega) four

lemma squeeze_left (v : W A) (a : Slot A)
    (len : v.length+3 ≤ m) (cnt : 2 ≤ v.count X) :
    F.read e u (X::a::X::v) = F.read e u (X::X::a::v) := by
  have z := three_zero e F u a x v (.inl (by intro h;rw [h,List.count_nil] at cnt;omega))
  have h := head_drop H F u (X::X::v) a (by simp;omega) (by simp;omega)
  rw [h,mul_one] at z
  exact mul_left_cancel (z.trans (F.read_two _ _ _).symm)

lemma squeeze_right (p : W A) (b a : Slot A) (len : p.length+4 ≤ m)
    (cnt : 2 ≤ (p++[b]).count X) :
    F.read e u (p++[b,X,a,X]) = F.read e u (p++[b,a,X,X]) := by
  let v := applyList e u p
  have hv := br e v.mem b.mem
  have z := three_zero e F (join e v b) a x [] (.inr ⟨v.idx+b.idx,rfl,hv⟩)
  have h := tail_drop H F u ((p++[b])++[X,X]) a (by simp;omega)
    (by rw [List.count_append,show [X,X].count X = 2 by simp];omega)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h
  rw [Form.read_append] at h
  have g : F.read e (join e v b) [X,X,a] = 1 := h
  rw [g,one_mul] at z
  rw [Form.read_append,Form.read_append]
  exact mul_right_cancel (z.trans (F.read_two e (join e v b) [a,X,X]).symm)

end Br4.Forms
