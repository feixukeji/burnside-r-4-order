import StarTable

/-! Exact action of a bracket actor on two consecutive weights. Merely
using the two Jacobi terms on u would discard a degree. -/
namespace Br4.Star
open Burnside Subgroup
variable {A : Type*} [Group A] {k : ℕ} {u : A}

def adjusted (u a b : A) := u * bracket u a * bracket u b

lemma inv_actor (e : ExpFour A) (hu : u ∈ L A k) (a : A) :
    q (k+2) (bracket u a⁻¹) = q (k+2) (bracket u a) := by
  have h := congrArg (q (k+2)) (br_shear u a a⁻¹)
  have z := next_mem (next_mem hu a) a⁻¹
  rw [mul_inv_cancel,show bracket u 1 = 1 by simp [bracket],map_one,
    map_mul,map_mul,q_kill.mpr z,mul_one] at h
  have sq := q_kill.mpr (down (sq_shift e k (next_mem hu a)) (show k+2 ≤ k+3 by omega))
  rw [map_pow,pow_two] at sq
  exact (inv_eq_of_mul_eq_one_left h.symm).symm.trans (inv_eq_of_mul_eq_one_left sq)

lemma adjustment (e : ExpFour A) (hu : u ∈ L A k) (a b : A) :
    q (k+2) (adjusted u a b) = q (k+2) (b*a*u*(b*a)⁻¹) := by
  have z := next_mem (next_mem hu a⁻¹) b⁻¹
  rw [show b*a*u*(b*a)⁻¹ = u * bracket u (a⁻¹*b⁻¹) by unfold bracket; group,
    br_shear,adjusted,mul_assoc,map_mul,map_mul,map_mul,map_mul,map_mul,
    q_kill.mpr z,mul_one,inv_actor e hu,inv_actor e hu]
  rw [(q_comm (k:=k+2) (next_mem hu a) (next_mem hu b) (by omega)).eq]

lemma bracket_actor (e : ExpFour A) (hu : u ∈ L A (k+2)) (a b : A) :
    q (k+6) (bracket (bracket (adjusted u a b) b) a *
      bracket (bracket (adjusted u a b) a) b) = q (k+6) (bracket u (bracket a b)) := by
  let v := b*a*u*(b*a)⁻¹
  have hv : v ∈ L A (k+2) := Normal.conj_mem inferInstance _ hu (b*a)
  have h : q (k+4) (adjusted u a b) = q (k+4) v := adjustment e hu a b
  have change (c d : A) :
      q (k+6) (bracket (bracket (adjusted u a b) c) d) =
      q (k+6) (bracket (bracket v c) d) :=
    q_br_left (q_br_left (k:=k+5) h (all_zero c) (by omega)) (all_zero d) (by omega)
  have comm := q_comm (k:=k+6) (next_mem hv a) (next_mem hv b) (by omega)
  have sq := q_kill.mpr (sq_shift e (k+3) (next_mem (next_mem hv b) a))
  rw [map_pow,pow_two] at sq
  rw [map_mul,change,change,show bracket u (bracket a b) =
    (bracket v (b*a))⁻¹ * bracket v (a*b) by unfold v bracket; group,
    br_shear v b a,br_shear v a b,←mul_assoc (bracket v a),
    ←mul_assoc (bracket v b),map_mul,map_inv,map_mul,map_mul,map_mul,map_mul,comm.eq,
    mul_inv_rev,mul_assoc,inv_mul_cancel_left,inv_eq_of_mul_eq_one_left sq]

open Burnside.High Burnside.Binary
variable {v w z : Labels} {s t : Layer} {m : ℕ} {g : G}

lemma push_ok (h : Valid k s v w) (r : Represents (k+4) v m g) (i : Letter) :
    Represents (k+5) w (push s m i) (bracket g (x i)) :=
  (idOp (k+3) (k+5)).push h.hv.raw (binary h.hw) h.M (r.app h.hv i)

lemma pair_ok (h : Valid k s v w) (h' : Valid (k+1) t w z)
    (hg : g ∈ L G (k+2)) (r : Represents (k+4) v m (adjusted g (x 4) (x 5))) :
    Represents (k+6) z (pair s t m) (bracket g (bracket (x 4) (x 5))) := by
  have ba := push_ok h' (push_ok h r 5) 4
  have ab := push_ok h' (push_ok h r 4) 5
  exact (ba.mul h'.hw ab).change (bracket_actor (law 6) hg (x 4) (x 5))

end Br4.Star
