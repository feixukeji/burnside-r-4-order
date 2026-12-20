import Trilinear

/-! A first variation in the cubic actor. Both the perturbed prefix and
the perturbed actor can change. Terms involving two changes are discarded
only at the precise cutoff justified by the exponent-two filtration. -/
namespace Br4.Engel
open Burnside Subgroup Graded Marks
variable {A : Type*} [Group A] {i j : ℕ} {a u z v h : A}
set_option maxHeartbeats 900000

lemma evolve (e : ExpFour A) (hu : u ∈ D A i) (hh : h ∈ D A j) (hj : 1 ≤ j)
    (hz : z ∈ D A (i+j)) (x : A) (eq : q (i+j+1) v = q (i+j+1) (u*z)) :
    q (i+j+2) (bracket v (x*h)) =
      q (i+j+2) (bracket u x * (bracket u h * bracket z x)) := by
  have m := D_br e hu (zero x)
  have n := D_br e hz (zero x)
  have a : q (i+j+2) (bracket z (x*h)) = q (i+j+2) (bracket z x) := by
    rw [br_right,map_mul,map_mul,map_mul,map_inv,
      (commute e hh n (by omega)).inv_mul_cancel,kill (D_br e hz hh) (by omega) (by omega),one_mul]
  have b : q (i+j+2) (bracket u (x*h)) =
      q (i+j+2) (bracket u x) * q (i+j+2) (bracket u h) := by
    rw [br_shear,map_mul,map_mul,kill (D_br e m hh) (by omega) (by omega),mul_one]
    exact (commute e (D_br e hu hh) m (by omega)).eq
  rw [Graded.left e eq (zero (x*h)) le_rfl,br_mul,map_mul,map_mul,map_mul,map_inv,
    (commute e hz (D_br e hu (zero (x*h))) (by omega)).inv_mul_cancel,a,b,
    map_mul,map_mul,mul_assoc]

theorem variation (e : ExpFour A) (hu : u ∈ D A i) (hh : h ∈ D A j) (hj : 1 ≤ j)
    (x : A) : q (i+j+4) (cube u (x*h)) =
      q (i+j+4) (cube u x) * q (i+j+4) (triple x u h) := by
  have one : q (i+j+2) (bracket u (x*h)) = q (i+j+2) (bracket u x * bracket u h) := by
    simpa only [mul_one,show bracket 1 x = 1 by simp [bracket]] using
      evolve (v:=u) e hu hh hj ((D A (i+j)).one_mem) x (by rw [mul_one])
  have n : bracket u x ∈ D A (i+1) := D_br (i:=i) (j:=0) e hu (zero x)
  have m := D_br e hu hh
  have two := evolve e n hh hj (z:=bracket u h) (v:=bracket u (x*h))
    (by simpa only [Nat.add_zero,show i+1+j=i+j+1 by omega] using m) x
    (by rw [show i+1+j+1=i+j+2 by omega];exact one)
  have a := D_br e n hh
  have b := D_br e m (zero x)
  have n' : bracket (bracket u x) x ∈ D A (i+2) := D_br (i:=i+1) (j:=0) e n (zero x)
  have ma : bracket (bracket u x) h ∈ D A (i+j+2) := by
    simpa only [Nat.add_zero,show i+1+j=i+j+1 by omega] using a
  have mb : bracket (bracket u h) x ∈ D A (i+j+2) := b
  have mc := (D A _).mul_mem ma mb
  have three := evolve e n' hh hj
    (v:=bracket (bracket u (x*h)) (x*h)) (z:=bracket (bracket u x) h * bracket (bracket u h) x)
    (by rw [show i+2+j=i+j+2 by omega];exact mc) x
    (by rw [show i+2+j+1=i+1+j+2 by omega];exact two)
  rw [show i+2+j+2=i+j+4 by omega] at three
  refine three.trans ?_
  simp only [cube,triple,term,map_mul,add_left (t:=i+j+4) e ma mb (zero x) (by omega),mul_assoc]

lemma prefix_triple (e : ExpFour A) (ha : a ∈ L A i) (hh : h ∈ D A j)
    (hj : 1 ≤ j) (b c x : A) :
    q (i+2+j+4) (triple x (bracket (bracket a b) c) h) = 1 := by
  have eq : q (i+2+j+4) (E a b c (x*h)) = q (i+2+j+4) (E a b c x) := by
    rcases hj.eq_or_lt with rfl|lt
    · rw [q_kill.mpr (down (deep_prefix e ha b c (x*h)) (by omega)),
        q_kill.mpr (down (deep_prefix e ha b c x) (by omega))]
    · exact q_down (change_prefix e ha (toL hh lt) b c x) (by omega)
  have d := variation e (L_le_D _ _ (next_mem (next_mem ha b) c)) hh hj x
  exact mul_left_cancel (d.symm.trans (eq.trans (mul_one _).symm))

end Br4.Engel
