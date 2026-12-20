import FormCubic

/-! Moving one actor among three others. If adjacent pairs of the
other actors commute in this evaluation, the actor in the middle
can pass one of them. It may itself be a square. -/
namespace Br4.Forms
open Burnside Graded
variable {A C : Type*} [Group A] [CommGroup C]
variable (e : ExpFour A) (F : Form A C) (u : Slot A)
set_option maxHeartbeats 800000

lemma cross (a b d : Slot A)
    (h : F.read e u [a,b,d] = F.read e u [b,a,d])
    (k : F.read e u [d,a,b] = F.read e u [d,b,a]) :
    F.read e u [a,d,b] = F.read e u [b,d,a] := by
  have t := six e F u a b d
  rw [h,k,mul_left_comm,←mul_assoc (F.read e u [b,a,d]),
      F.read_two e u [b,a,d],one_mul,F.read_two e u [d,b,a],mul_one] at t
  exact mul_right_cancel (t.trans (F.read_two _ _ _).symm)

def ab (u : Slot A) (d : Slot A) (a b c : Slot A) (e : ExpFour A) (F : Form A C) :=
  F.read e u [a,b,c,d] = F.read e u [b,a,c,d] ∧
  F.read e u [c,a,b,d] = F.read e u [c,b,a,d] ∧
  F.read e u [a,b,d,c] = F.read e u [b,a,d,c] ∧
  F.read e u [c,d,a,b] = F.read e u [c,d,b,a] ∧
  F.read e u [d,a,b,c] = F.read e u [d,b,a,c] ∧
  F.read e u [d,c,a,b] = F.read e u [d,c,b,a]

lemma toggle (d : Slot A) (h : ∀ a b c, ab u d a b c e F) (a b c : Slot A) :
    F.read e u [a,b,d,c] = F.read e u [a,d,b,c] := by
  let v := F.read e u
  have m (a b c) : v [a,d,b,c] = v [b,d,a,c] :=
    cross e (F.pull e c) u a b d (h a b c).2.2.1 (h a b c).2.2.2.2.1
  have p (a b c) : v [c,a,d,b] = v [c,b,d,a] :=
    cross e F (join e u c) a b d (h a b c).2.1 (h a b c).2.2.2.1
  have l (a b c) : v [a,b,c,d] = v [c,b,a,d] :=
    (h a b c).1.trans ((h a c b).2.1.trans (h b c a).1)
  have n (a b c) : v [d,a,b,c] = v [d,b,c,a] :=
    (h a b c).2.2.2.2.1.trans (h a c b).2.2.2.2.2
  have k := fourth e F u a b c d
  change v [a,b,c,d] * v [c,b,a,d] *
    (v [a,d,c,b] * v [b,d,c,a] * v [c,d,b,a]) *
    (v [b,a,d,c] * v [c,a,d,b] * v [c,b,d,a]) *
    (v [d,a,c,b] * v [d,b,a,c] * v [d,b,c,a] * v [d,c,a,b]) = 1 at k
  have two (w) : v w * v w = 1 := F.read_two _ _ _
  have q : v [d,a,c,b] = v [d,b,a,c] := (n a c b).trans (n c b a)
  have r : v [d,b,c,a] = v [d,c,a,b] := n b c a
  rw [l,two,one_mul,m b c a,mul_assoc (v [a,d,c,b]),two,mul_one,p a b c,mul_assoc (v [b,a,d,c]),two,
    mul_one,q,two,one_mul,r,two,mul_one] at k
  have i : v [a,d,c,b] = v [a,d,b,c] := (h c b a).2.2.2.1
  have j : v [b,a,d,c] = v [a,b,d,c] := (h b a c).2.2.1
  rw [i,j] at k
  exact mul_left_cancel (k.trans (two _).symm)

end Br4.Forms
