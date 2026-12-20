import Filtration
import EngelLink

/-! Homogeneous calculus for the lower exponent-two series. D i denotes
degree i+1. All displayed congruences have cutoff at least two, where
D and the ordinary lower central series coincide. -/
namespace Br4.Graded
set_option maxHeartbeats 1200000
open Burnside Subgroup Finset
variable {A : Type*} [Group A] {i j k t : ℕ} {a b c u v z : A}

lemma toL (h : a ∈ D A i) (hi : 2 ≤ i) : a ∈ L A i := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+2 := ⟨i-2,by omega⟩
  exact h

lemma kill (h : a ∈ D A i) (hi : 2 ≤ i) (le : t ≤ i) : q t a = 1 :=
  q_kill.mpr (down (toL h hi) le)

lemma zero (a : A) : a ∈ D A 0 := mem_top _

lemma br (e : ExpFour A) (ha : a ∈ D A i) (hb : b ∈ D A j) :
    bracket a b ∈ L A (i+j+1) := by
  by_cases he : i+j=0
  · rw [he];exact br_base _ _
  exact toL (D_br e ha hb) (by omega)

lemma commute (e : ExpFour A) (ha : a ∈ D A i) (hb : b ∈ D A j)
    (le : t ≤ i+j+1) : Commute (q t a) (q t b) := by
  rw [←br_one,←br_map,q_kill]
  exact down (br e ha hb) le

lemma binary (e : ExpFour A) (ha : a ∈ D A i) (hi : 1 ≤ i) :
    q (i+1) a * q (i+1) a = 1 := by
  rw [←map_mul,←pow_two]
  exact kill (D_square e ha) (by omega) le_rfl

lemma swap (e : ExpFour A) (ha : a ∈ D A i) (hb : b ∈ D A j) :
    q (i+j+2) (bracket b a) = q (i+j+2) (bracket a b) := by
  rw [←br_swap a b,map_inv,inv_eq_of_mul_eq_one_left (binary e (D_br e ha hb) (by omega))]

lemma left (e : ExpFour A) (h : q i a = q i b) (hc : c ∈ D A j)
    (le : t ≤ i+j+1) : q t (bracket a c) = q t (bracket b c) := by
  have hh := L_le_D _ _ (q_eq.mp h)
  have ct := commute (t:=t) e hh (D_br e (zero a) hc) (by omega)
  conv_rhs => rw [show b = a*(a⁻¹*b) by group]
  rw [br_mul,map_mul,map_mul,map_mul,map_inv,ct.inv_mul_cancel,
      q_kill.mpr (down (br e hh hc) le),mul_one]

lemma right (e : ExpFour A) (h : q i a = q i b) (hc : c ∈ D A j)
    (le : t ≤ i+j+1) : q t (bracket c a) = q t (bracket c b) := by
  rw [←br_swap a,←br_swap b,map_inv,map_inv,left e h hc le]

lemma add_left (e : ExpFour A) (ha : a ∈ D A i) (hb : b ∈ D A i)
    (hc : c ∈ D A j) (le : t ≤ i+j+2) :
    q t (bracket (a*b) c) = q t (bracket a c) * q t (bracket b c) := by
  rw [br_mul,map_mul,map_mul,map_mul,map_inv,
      (commute e hb (D_br e ha hc) (by omega)).inv_mul_cancel]

lemma add_right (e : ExpFour A) (ha : a ∈ D A i) (hb : b ∈ D A j)
    (hc : c ∈ D A j) (le : t ≤ i+j+2) :
    q t (bracket a (b*c)) = q t (bracket a b) * q t (bracket a c) := by
  rw [br_right,map_mul,map_mul,map_mul,map_inv,
      (commute e hc (D_br e ha hb) (by omega)).inv_mul_cancel]
  exact (commute e (D_br e ha hc) (D_br e ha hb) (by omega)).eq

lemma br_conj_D (e : ExpFour A) {i j k : ℕ} {x y z : A} (hx : x ∈ D A i) (hy : y ∈ D A j)
    (hz : z ∈ D A k) {t : ℕ} (ht : t ≤ i+j+k+3) :
    q t (y⁻¹ * bracket (bracket x y⁻¹) z * y) =
      q t (bracket (bracket y x) z) := by
  have h1 := D_br e hx ((D A j).inv_mem hy)
  have hc := commute (t:=t) e hy (D_br e h1 hz) (by omega)
  rw [map_mul,map_mul,map_inv,hc.inv_mul_cancel]
  let u := bracket y x
  let v := bracket u y⁻¹
  have hv : v ∈ D A (j+i+1+j+1) := D_br e (D_br e hy hx) ((D A j).inv_mem hy)
  have hvz := (q_kill (k:=t)).mpr (down (br e hv hz) (by omega))
  have hcomm := commute (t:=t) e hv (D_br e (D_br e hy hx) hz) (by omega)
  rw [show bracket x y⁻¹ = u*v by unfold v u bracket; group, br_mul,
    map_mul, map_mul, map_mul, map_inv, hvz,mul_one]
  exact hcomm.inv_mul_cancel

lemma jacobi_D (e : ExpFour A) {i j k : ℕ} {x y z : A} (hx : x ∈ D A i) (hy : y ∈ D A j)
    (hz : z ∈ D A k) {t : ℕ} (ht : t ≤ i+j+k+3) :
    q t (bracket (bracket y x) z) * q t (bracket (bracket z y) x) *
    q t (bracket (bracket x z) y) = 1 := by
  rw [← br_conj_D e hx hy hz ht, ← br_conj_D e hy hz hx (by omega),
    ← br_conj_D e hz hx hy (by omega), ← map_mul,← map_mul,hallWitt,map_one]

/-- Jacobi in homogeneous degrees, including representatives of square classes. -/
theorem jacobi (e : ExpFour A) (ha : a ∈ D A i) (hb : b ∈ D A j) (hc : c ∈ D A k) :
    q (i+j+k+3) (bracket a (bracket b c)) =
    q (i+j+k+3) (bracket (bracket a b) c * bracket (bracket a c) b) := by
  have h := jacobi_D e hc hb ha (t:=i+j+k+3) (by omega)
  rw [←br_swap a (bracket b c),map_inv,
    left (t:=i+j+k+3) e (swap e ha hc) hb (by omega),mul_assoc] at h
  rw [map_mul]
  exact inv_mul_eq_one.mp h
end Br4.Graded
