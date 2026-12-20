import Burnside.Squares

/-! Equations (3)–(6). The integer i in the last two theorems corresponds to n = i+4.
All equalities at that precision are equalities in a genuine quotient of G. -/
namespace Burnside
open Subgroup
variable {G : Type*} [Group G]

lemma br_shear (u x y : G) :
    bracket u (x*y) = bracket u y * (bracket u x * bracket (bracket u x) y) := by
  unfold bracket
  group

private theorem norm_expand (e : ExpFour G) (u y : G)
    (c d z : G) (hc : y⁻¹*u*y=u*c) (hd : y⁻¹*c*y=c*d) (hz : y⁻¹*d*y=d*z)
    (uc : Commute u c) (ud : Commute u d) (cd : Commute c d) :
    c^2 = z := by
  have step2 : y⁻¹*(u*c)*y = u*c^2*d := by
    rw [show y⁻¹*(u*c)*y = (y⁻¹*u*y)*(y⁻¹*c*y) by group, hc,hd]
    simp [pow_two,mul_assoc]
  have step3 : y⁻¹*(u*c^2*d)*y = u*c^3*d^3*z := by
    rw [show y⁻¹*(u*c^2*d)*y = (y⁻¹*u*y)*(y⁻¹*c*y)^2*(y⁻¹*d*y) by
      simp only [pow_two];group, hc,hd,hz,cd.mul_pow]
    simp only [show c^3 = c*c^2 by group,show d^3=d^2*d by group, mul_assoc]
  have norm :
      u*(y⁻¹*u*y)*(y⁻¹*(y⁻¹*u*y)*y)*(y⁻¹*(y⁻¹*(y⁻¹*u*y)*y)*y) = 1 := by
    calc
      _ = (u*y⁻¹)^4*y^4 := by simp only [pow_succ,pow_zero,one_mul,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
      _ = 1 := by rw [e,e,mul_one]
  rw [hc,step2,step3] at norm
  have step4 : u*(u*c)*(u*c^2*d) = u^3*c^3*d := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [uc.symm.left_comm]
  rw [step4, show u^3*c^3*d*(u*c^3*d^3*z) = u^4*c^6*d^4*z by
    rw [show c^6=c^3*c^3 by group,pow_succ u 3,pow_succ d 3]
    simp only [mul_assoc]
    rw [ud.symm.left_comm, (uc.pow_right 3).symm.left_comm,
      (cd.pow_left 3).symm.left_comm]
    all_goals try group, e,e,one_mul,mul_one,
    show c^6=c^4*c^2 by group,e,one_mul] at norm
  calc
    c^2 = (c^2*c^2)*z := by rw [mul_assoc,norm,mul_one]
    _ = z := by rw [← pow_add,e,one_mul]

theorem square_correction (h : ExpFour G) {i : ℕ} {u : G} (hu : u ∈ L G (i+2))
    (y : G) : q (i+6) (bracket u y ^ 2) =
      q (i+6) (bracket (bracket (bracket u y) y) y) := by
  have hc := next_mem hu y
  have hd := next_mem hc y
  rw [map_pow]
  have conj (z : G) : (q (i+6) y)⁻¹ * q (i+6) z * q (i+6) y =
      q (i+6) z * q (i+6) (bracket z y) := by
    rw [br_map, bracket]; group
  exact norm_expand (q_law h (i+6)) _ _ _ _ _ (conj u) (conj (bracket u y))
    (conj (bracket (bracket u y) y))
    (q_comm hu hc (by omega)) (q_comm hu hd (by omega)) (q_comm hc hd (by omega))


lemma br_y_sq_mem (h : ExpFour G) {i : ℕ} {a : G} (ha : a ∈ L G i) (b : G) :
    bracket a (b^2) ∈ L G (i+2) := by
  rw [br_sq]
  exact (L G _).mul_mem (down (sq_shift h i (next_mem ha b)) (by omega))
    (next_mem (next_mem ha b) b)

lemma diff_fixed {i : ℕ} {u v : G} (hu : u ∈ L G i) (hv : v ∈ L G (i+1))
    (x : G) (hi : 1 ≤ i) :
    q (i+4) ((bracket u x)⁻¹ * bracket (u*v) x) = q (i+4) (bracket v x) := by
  have hc := q_comm (k:=i+4) hv (next_mem hu x) (by omega)
  simp only [br_mul u v x, map_inv, map_mul]
  rw [hc.inv_mul_cancel,inv_mul_cancel_left]

/-- The changed-letter case of (5), with factors in an equivalent order. -/
theorem diff_changed (h : ExpFour G) {i : ℕ} {u v : G}
    (hu : u ∈ L G (i+2)) (hv : v ∈ L G (i+3)) (x y : G) :
    q (i+6) ((bracket u x)⁻¹ * bracket (u*v) (x*y^2)) =
      q (i+6) (bracket (bracket (bracket u y) y) y *
                 bracket (bracket u y) y *
                 bracket (bracket (bracket u x) y) y *
                 bracket (bracket v y) y * bracket v x) := by
  have hvu := q_comm (k:=i+6) hv (next_mem hu (x*y^2)) (by omega)
  have hux := q_comm (k:=i+6) (next_mem hu x) (br_y_sq_mem h hu y) (by omega)
  have hlast := (q_kill (k:=i+6)).mpr (br_y_sq_mem h (next_mem hv x) y)
  have hy {z : G} (hz : z ∈ L G (i+3)) :
      q (i+6) (bracket z (y^2)) = q (i+6) (bracket (bracket z y) y) := by
    rw [br_sq, map_mul, (q_kill.mpr (sq_shift h (i+3) (next_mem hz y))), one_mul]
  have hu' : q (i+6) (bracket u (y^2)) =
      q (i+6) (bracket (bracket (bracket u y) y) y) * q (i+6) (bracket (bracket u y) y) := by
    rw [br_sq,map_mul, square_correction h hu]
  rw [br_mul u v, map_mul, map_inv, map_mul, map_mul, map_mul, map_inv, hvu.inv_mul_cancel,
      br_shear u x (y^2), br_shear v x (y^2), map_mul, map_mul, map_mul, map_mul,
      hlast, mul_one, ← mul_assoc (q (i+6) (bracket u (y^2))), hux.symm.eq,
      hu', hy (next_mem hu x), hy hv]
  simp only [map_mul, mul_assoc,inv_mul_cancel_left]

end Burnside
