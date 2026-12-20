import EngelIdeal

/-! Linearization in each slot of a three-actor commutator, including
homogeneous inputs represented by generator squares. -/
namespace Br4.Graded
open Burnside Marks
variable {A : Type*} [Group A] {i j k l t : ℕ} {u v a b c d z : A}
set_option maxHeartbeats 600000

lemma propagate (e : ExpFour A) (ha : a ∈ D A i) (hb : b ∈ D A i)
    (hc : c ∈ D A j) (eq : q (i+1) u = q (i+1) a * q (i+1) b) (le : t ≤ i+j+2) :
    q t (bracket u c) = q t (bracket a c) * q t (bracket b c) := by
  rw [←map_mul] at eq
  exact (left e eq hc (by omega)).trans (add_left e ha hb hc le)

lemma term0 (e : ExpFour A) (hu : u ∈ D A i) (hv : v ∈ D A i)
    (ha : a ∈ D A j) (hb : b ∈ D A k) (hc : c ∈ D A l) (le : t ≤ i+j+k+l+4) :
    q t (term (u*v) a b c) = q t (term u a b c) * q t (term v a b c) := by
  have e₁ := add_left e hu hv ha le_rfl
  have e₂ := propagate e (D_br e hu ha) (D_br e hv ha) hb e₁ le_rfl
  exact propagate e (D_br e (D_br e hu ha) hb) (D_br e (D_br e hv ha) hb) hc e₂ (by omega)

lemma term1 (e : ExpFour A) (hu : u ∈ D A i) (ha : a ∈ D A j) (hd : d ∈ D A j)
    (hb : b ∈ D A k) (hc : c ∈ D A l) (le : t ≤ i+j+k+l+4) :
    q t (term u (a*d) b c) = q t (term u a b c) * q t (term u d b c) := by
  have e₁ := add_right e hu ha hd le_rfl
  have e₂ := propagate e (D_br e hu ha) (D_br e hu hd) hb e₁ le_rfl
  exact propagate e (D_br e (D_br e hu ha) hb) (D_br e (D_br e hu hd) hb) hc e₂ (by omega)

lemma term2 (e : ExpFour A) (hu : u ∈ D A i) (ha : a ∈ D A j) (hb : b ∈ D A k)
    (hd : d ∈ D A k) (hc : c ∈ D A l) (le : t ≤ i+j+k+l+4) :
    q t (term u a (b*d) c) = q t (term u a b c) * q t (term u a d c) := by
  have e₁ := add_right e (D_br e hu ha) hb hd le_rfl
  exact propagate e (D_br e (D_br e hu ha) hb) (D_br e (D_br e hu ha) hd) hc e₁ (by omega)

lemma term3 (e : ExpFour A) (hu : u ∈ D A i) (ha : a ∈ D A j) (hb : b ∈ D A k)
    (hc : c ∈ D A l) (hd : d ∈ D A l) (le : t ≤ i+j+k+l+4) :
    q t (term u a b (c*d)) = q t (term u a b c) * q t (term u a b d) :=
  add_right e (D_br e (D_br e hu ha) hb) hc hd (by omega)

def triple (x u a : A) := term u x x a * term u x a x * term u a x x
lemma triple_as_T (x u a : A) : triple x u a = Laws.T x u a [] := rfl

lemma three_pairs {G : Type*} [Group G] (a b c d f g : G)
    (h : Commute b c) (k : Commute b f) (m : Commute d f) :
    a*b * (c*d) * (f*g) = a*c*f * (b*d*g) := by
  simp only [mul_assoc]
  rw [h.left_comm,m.left_comm,k.left_comm]

lemma triple_initial (e : ExpFour A) (hu : u ∈ D A i) (hv : v ∈ D A i)
    (ha : a ∈ D A j) (x : A) :
    q (i+j+4) (triple x (u*v) a) =
    q (i+j+4) (triple x u a) * q (i+j+4) (triple x v a) := by
  simp only [triple,map_mul]
  rw [term0 (t:=i+j+4) e hu hv (zero x) (zero x) ha le_rfl,term0 (t:=i+j+4) e hu hv (zero x) ha (zero x) le_rfl,
    term0 (t:=i+j+4) e hu hv ha (zero x) (zero x) le_rfl]
  apply three_pairs
  · exact commute e (term_mem e hv (zero x) (zero x) ha) (term_mem e hu (zero x) ha (zero x)) (by omega)
  · exact commute e (term_mem e hv (zero x) (zero x) ha) (term_mem e hu ha (zero x) (zero x)) (by omega)
  · exact commute e (term_mem e hv (zero x) ha (zero x)) (term_mem e hu ha (zero x) (zero x)) (by omega)

lemma triple_last (e : ExpFour A) (hu : u ∈ D A i) (ha : a ∈ D A j)
    (hb : b ∈ D A j) (x : A) :
    q (i+j+4) (triple x u (a*b)) =
    q (i+j+4) (triple x u a) * q (i+j+4) (triple x u b) := by
  simp only [triple,map_mul]
  rw [term3 (t:=i+j+4) e hu (zero x) (zero x) ha hb le_rfl,term2 (t:=i+j+4) e hu (zero x) ha hb (zero x) le_rfl,
    term1 (t:=i+j+4) e hu ha hb (zero x) (zero x) le_rfl]
  apply three_pairs
  · exact commute e (term_mem e hu (zero x) (zero x) hb) (term_mem e hu (zero x) ha (zero x)) (by omega)
  · exact commute e (term_mem e hu (zero x) (zero x) hb) (term_mem e hu ha (zero x) (zero x)) (by omega)
  · exact commute e (term_mem e hu (zero x) hb (zero x)) (term_mem e hu ha (zero x) (zero x)) (by omega)

end Br4.Graded
