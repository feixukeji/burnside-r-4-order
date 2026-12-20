import Differentiate

namespace Br4.Engel
open Burnside Subgroup Graded Marks
variable {A G : Type*} [Group A] [Group G] {i j k l t : ℕ} {u v a b c h : A}

lemma term_congr (e : ExpFour A) (hu : q (i+1) u = q (i+1) v)
    (ha : a ∈ D A j) (hb : b ∈ D A k) (hc : c ∈ D A l) (le : t ≤ i+j+k+l+4) :
    q t (term u a b c) = q t (term v a b c) := by
  have x := Graded.left e hu ha le_rfl
  have y := Graded.left e x hb le_rfl
  exact Graded.left e y hc (by omega)

lemma triple_congr (e : ExpFour A) (hu : q (i+1) u = q (i+1) v) (hh : h ∈ D A j) (x : A) :
    q (i+j+4) (triple x u h) = q (i+j+4) (triple x v h) := by
  simp only [triple,map_mul]
  rw [term_congr (i:=i) (t:=i+j+4) e hu (zero x) (zero x) hh le_rfl,
      term_congr (i:=i) (t:=i+j+4) e hu (zero x) hh (zero x) le_rfl,
      term_congr (i:=i) (t:=i+j+4) e hu hh (zero x) (zero x) le_rfl]

lemma extend_lc (f : A → G) (one : f 1 = 1)
    (mul : ∀ a ∈ L A (i+1), ∀ b ∈ L A (i+1), f (a*b) = f a * f b)
    (gen : ∀ a ∈ L A i, ∀ b, f (bracket a b) = 1) (hu : u ∈ L A (i+1)) :
    f u = 1 := by
  refine lc_induct (p:=fun z => f z = 1) u hu gen one ?_ ?_
  · intro a b ha hb p q
    rw [mul _ ha _ hb,p,q,one_mul]
  · intro a ha p
    have t := mul _ ha _ ((L A _).inv_mem ha)
    rw [mul_inv_cancel,one,p,one_mul] at t
    exact t.symm

/-- The remaining vanishing of Lemma 11, for all homogeneous inputs.
Here u has degree i+3 and h has degree j+1 ≥ 2. -/
theorem derivative (e : ExpFour A) (hu : u ∈ D A (i+2)) (hh : h ∈ D A j)
    (hj : 1 ≤ j) (x : A) :
    triple x u h ∈ D A (i+2+j+4) := by
  apply L_le_D
  rw [←q_kill]
  let f := fun a : A => q (i+2+j+4) (triple x a h)
  have one : f 1 = 1 := by
    have z (t : A) : bracket 1 t = 1 := by simp [bracket]
    simp only [f,triple,term,z,one_mul,map_one]
  have mul (a : A) (ha : a ∈ L A (i+2)) (b : A) (hb : b ∈ L A (i+2)) :
      f (a*b) = f a * f b := triple_initial (i:=i+2) e ha hb hh x
  apply extend_lc (i:=i+1) f one mul _ hu
  intro a ha c
  apply extend_lc (i:=i) (fun b => f (bracket b c)) _ _ _ ha
  · dsimp only
    rw [show bracket (1:A) c = 1 by simp [bracket]]; exact one
  · intro u hu v hv
    have m := add_left (t:=i+3) e (L_le_D _ _ hu) (L_le_D _ _ hv) (zero c) le_rfl
    rw [←map_mul] at m
    exact (triple_congr (i:=i+2) e m hh x).trans
      (mul _ (next_mem hu _) _ (next_mem hv _))
  · intro b hb d
    exact prefix_triple e hb hh hj d c x

end Br4.Engel
