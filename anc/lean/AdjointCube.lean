import DeepCube
import SixD

/-! Lemma 11, the adjoint of a third Engel term. Jacobi with the
square class gives four summands. The six-term identity removes
the two middle summands. -/
namespace Br4.Engel
open Burnside Subgroup Graded Marks
variable {A : Type*} [Group A] {i j : ℕ} {d u : A}
set_option maxHeartbeats 900000

lemma cube_mem (e : ExpFour A) (hd : d ∈ D A i) (x : A) : cube d x ∈ D A (i+3) := by
  have h := term_mem e hd (zero x) (zero x) (zero x)
  simpa only [cube,Nat.add_zero] using h

lemma square_pass (e : ExpFour A) (hd : d ∈ D A i) (x : A) :
    q (i+4) (bracket (bracket d (x^2)) x) = q (i+4) (cube d x) :=
  q_br_left (adjoint_square e hd x) (all_zero x) le_rfl

lemma square_after (e : ExpFour A) (hd : d ∈ D A i) (x : A) :
    q (i+4) (bracket (bracket d x) (x^2)) = q (i+4) (cube d x) :=
  adjoint_square e (D_br e hd (zero x)) x

lemma before (e : ExpFour A) (hd : d ∈ D A i) (u x : A) :
    q (i+5) (term d (x^2) x u) = q (i+5) (bracket (cube d x) u) :=
  q_br_left (square_pass e hd x) (all_zero u) le_rfl

lemma after (e : ExpFour A) (hd : d ∈ D A i) (u x : A) :
    q (i+5) (term d x (x^2) u) = q (i+5) (bracket (cube d x) u) :=
  q_br_left (square_after e hd x) (all_zero u) le_rfl

lemma cancel_middle (e : ExpFour A) (hd : d ∈ D A i) (u x : A) :
    q (i+5) (term d (x^2) u x) * q (i+5) (term d x u (x^2)) = 1 := by
  have h := sigma_zero e hd (square_mem x) (zero u) (zero x)
  have a : q (i+5) (term d u (x^2) x) = q (i+5) (cube (bracket d u) x) :=
    square_pass e (D_br e hd (zero u)) x
  have b : q (i+5) (term d u x (x^2)) = q (i+5) (cube (bracket d u) x) :=
    square_after e (D_br e hd (zero u)) x
  have h1 : cube (bracket d u) x ∈ D A (i+4) :=
    cube_mem e (D_br e hd (zero u)) x
  have h2 : bracket (cube d x) u ∈ D A (i+4) :=
    D_br (i:=i+3) (j:=0) e (cube_mem e hd x) (zero u)
  change q (i+5) (sigma d (x^2) u x) = 1 at h
  simp only [sigma,map_mul,a,b,before e hd u x,after e hd u x] at h
  rw [←mul_assoc (q _ (cube (bracket d u) x)),binary e h1 (by omega),one_mul,
      ←mul_assoc (q _ (bracket (cube d x) u)),binary e h2 (by omega),one_mul] at h
  exact h

theorem operator (e : ExpFour A) (hd : d ∈ D A i) (u x : A) :
    q (i+5) (bracket d (cube u x)) =
      q (i+5) (cube (bracket d u) x) * q (i+5) (bracket (cube d x) u) := by
  have hu := D_br e (zero u) (square_mem x)
  have eq := Graded.right (t:=i+5) e (square_pass e (zero u) x) hd (by omega)
  have J := Graded.jacobi e hd hu (zero x)
  have J1 := Graded.left (t:=i+5) e (Graded.jacobi e hd (zero u) (square_mem x)) (zero x) le_rfl
  have J2 := Graded.jacobi e (D_br e hd (zero x)) (zero u) (square_mem x)
  have h1 := D_br e (D_br e hd (zero u)) (square_mem x)
  have h2 := D_br e (D_br e hd (square_mem x)) (zero u)
  rw [add_left e h1 h2 (zero x) le_rfl] at J1
  rw [map_mul] at J J2
  have m : q (i+5) (term d u (x^2) x) = q (i+5) (cube (bracket d u) x) :=
    square_pass e (D_br e hd (zero u)) x
  refine eq.symm.trans (J.trans ?_)
  rw [J1,J2]
  change (q (i+5) (term d u (x^2) x) * q (i+5) (term d (x^2) u x)) *
    (q (i+5) (term d x u (x^2)) * q (i+5) (term d x (x^2) u)) = _
  rw [m,after e hd u x,mul_assoc,←mul_assoc (q _ (term d (x^2) u x)),
    cancel_middle e hd u x,one_mul]

/-- Every cubic generator with degree-one initial input centralizes
every component of degree at least two. -/
theorem cube_central (e : ExpFour A) (hd : d ∈ D A i) (hi : 1 ≤ i) (u x : A) :
    bracket d (cube u x) ∈ L A (i+5) := by
  rw [←q_kill,operator e hd,q_kill.mpr (deep_general e (D_br e hd (zero u)) (by omega) x),one_mul]
  rw [q_kill]
  rcases hi.eq_or_lt with rfl|h
  · exact square_central e hd x u
  · exact next_mem (deep_general e hd h x) _

end Br4.Engel
