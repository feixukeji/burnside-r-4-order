import GapCollapse

namespace Br4.Forms
open Burnside Graded
open scoped Classical
variable {A C : Type*} [Group A] [CommGroup C]
variable {e : ExpFour A} {x : A} {m : ℕ}
variable (H : Short e x m C) (F : Form A C) (u : Slot A)
set_option maxHeartbeats 900000
local notation "X" => letter x

lemma expand_square (e : ExpFour A) (x : A) (p t : W A) :
    F.read e u (p++square x::t) = F.read e u (p++letter x::letter x::t) := by
  rw [Form.read_append,Form.read_append,sq]

include H
lemma middle_two (a b : Slot A) (hm : 6 ≤ m) :
    gaps e F u x [] [a,b] [] = 1 := by
  let Y := square x
  let v := (F.pull e X).read e u
  let T := gaps e F u x [] [a,b] []
  have eq (z : W A) : v z = F.read e u (z++[X]) := (F.read_suffix e u z [X]).symm
  have elim (s t : W A) : v (s++X::Y::t) = 1 ∧ v (s++Y::X::t) = 1 := by
    rw [eq,eq,List.append_assoc,List.append_assoc]
    simp only [List.cons_append,Form.read_append]
    constructor
    · rw [Form.read_cons,show Y=square x from rfl,sq]
      exact cube_zero e F (applyList e u s) x _
    · rw [show Y=square x from rfl,sq]
      exact cube_zero e F (applyList e u s) x _
  have other : v [X,a,b,Y] = 1 := by
    rw [eq]
    change F.read e u ([X,a,b]++square x::[X]) = 1
    rw [expand_square,Form.read_append]
    exact cube_zero e F _ x []
  have comm : gaps e F u x [] [b,a] [] = T :=
    commute_pair H F u b a [X,X] [X,X] (by simpa using hm) (by simp)
  have p (i j : Slot A) : v [X,i,Y,j] = gaps e F u x [] [i,j] [] := by
    rw [eq]
    change F.read e u ([X,i]++square x::[j,X]) = _
    rw [expand_square]
    exact join_double H F u (p:=[i]) (r:=[j]) (by simp) (by simp) (by simpa using hm)
  have q (i j : Slot A) : v [Y,i,X,j] = gaps e F u x [] [i,j] [] := by
    rw [eq]
    change F.read e u (square x::[i,X,j,X]) = _
    rw [sq]
    exact join_right H F u [] (q:=[i]) (r:=[j]) (by simp) (by simp) (by simpa using hm)
  have r : v [Y,a,b,X] = T := by rw [eq];exact sq e F u x [a,b,X,X]
  have z := fourth e (F.pull e X) u b a X Y
  change v [b,a,X,Y] * v [X,a,b,Y] *
      (v [b,Y,X,a] * v [a,Y,X,b] * v [X,Y,a,b]) *
      (v [a,b,Y,X] * v [X,b,Y,a] * v [X,a,Y,b]) *
      (v [Y,b,X,a] * v [Y,a,b,X] * v [Y,a,X,b] * v [Y,X,b,a]) = 1 at z
  have tt : T*T=1 := F.read_two e u _
  erw [(elim [b,a] []).1,other,(elim [b] [a]).2,(elim [a] [b]).2,(elim [] [a,b]).1,
      (elim [a,b] []).2,p,p,q,r,q,(elim [] [b,a]).2,comm] at z
  change 1 * 1 * (1*1*1) * (1*T*T) * (T*T*T*1) = 1 at z
  simpa only [one_mul,mul_one,tt] using z

lemma middle (t : W A) (h : t.length+4 ≤ m) :
    gaps e F u x [] t [] = 1 := by
  match t with
  | [] => exact cube_zero e F u x [X]
  | [a] =>
    have z := three_zero e F (join e u X) a x [X] (.inl (by simp))
    have h1 : F.read e (join e u X) [X,X,a,X] = 1 := cube_zero e F u x [a,X]
    have h2 : F.read e (join e u X) [a,X,X,X] = 1 := cube_zero e F (join e (join e u X) a) x []
    rw [h1,h2,one_mul,mul_one] at z
    exact z
  | [a,b] => exact middle_two H F u a b (by simpa using h)
  | a::b::c::r => exact middle_long H F u a b (c::r) (by simp) (by simpa using h)

end Br4.Forms
