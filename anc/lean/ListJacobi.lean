import ListAction

/-! Re-root a homogeneous commutator on a prescribed input. Rewriting in
the free group itself would be wrong. Every use of Jacobi below carries
a congruence with its exact cutoff. -/
namespace Br4.Lists
open Burnside Subgroup
variable {A : Type*} [Group A] {i j k : ℕ} {u v z : A}

lemma swap_at (e : ExpFour A) (hu : u ∈ L A i) (hv : v ∈ L A j) :
    q (i+j+2) (bracket v u) = q (i+j+2) (bracket u v) := by
  have h := q_kill.mpr (down (sq_shift e (i+j) (br_weight hu hv)) (Nat.le_succ (i+j+2)))
  rw [map_pow,pow_two] at h
  rw [←br_swap,map_inv,inv_eq_of_mul_eq_one_left h]

lemma jacobi (e : ExpFour A) (hu : u ∈ L A i) (hv : v ∈ L A j) (hz : z ∈ L A k) :
    q (i+j+k+3) (bracket u (bracket v z)) =
      q (i+j+k+3) (bracket (bracket u v) z * bracket (bracket u z) v) := by
  have h := jacobi_mod hz hv hu (t:=i+j+k+3) (by omega)
  rw [←br_swap u (bracket v z),map_inv,
    q_br_left (k:=i+j+k+3) (swap_at e hu hz) hv (by omega),mul_assoc] at h
  rw [map_mul]
  exact inv_mul_eq_one.mp h

/-- Same identity with a tail of extra actors. -/
lemma jacobi_tail (e : ExpFour A) (hu : u ∈ L A i) (hv : v ∈ L A j) (hz : z ∈ L A k)
    (xs : Letter → A) (t : W) :
    q (i+j+k+3+t.length) (comb xs (bracket u (bracket v z)) t) =
      q (i+j+k+3+t.length) (comb xs (bracket (bracket u v) z) t) *
      q (i+j+k+3+t.length) (comb xs (bracket (bracket u z) v) t) := by
  rw [comb_congr _ _ (jacobi e hu hv hz)]
  have m := br_weight (br_weight hu hv) hz
  have n := br_weight (br_weight hu hz) hv
  rw [show i+k+1+j+1=i+j+1+k+1 by omega] at n
  exact comb_mul _ _ m n (by omega)

variable {S : Subgroup A}

lemma expand_right (lawA : ExpFour A) (xs : Letter → A) (a : Letter) (l t : W)
    (hu : u ∈ L A i) (deep : L A (i+l.length+t.length+2) ≤ S)
    (h : ∀ w : W, w.Perm (a::l) → comb xs u (w++t) ∈ S) :
    comb xs (bracket u (comb xs (xs a) l)) t ∈ S := by
  induction l using List.reverseRecOn generalizing u i t with
  | nil => exact h [a] (List.Perm.refl _)
  | append_singleton l b ih =>
    have hv : comb xs (xs a) l ∈ L A l.length := by
      simpa using comb_mem xs l (all_zero (xs a))
    have left : comb xs (bracket (bracket u (comb xs (xs a) l)) (xs b)) t ∈ S := by
      apply ih (b::t) hu
      · simpa [add_assoc,add_left_comm,add_comm] using deep
      · intro w hw
        have hw' : (w ++ [b]).Perm (a::(l++[b])) := hw.append_right _
        simpa using h _ hw'
    have right : comb xs (bracket (bracket u (xs b)) (comb xs (xs a) l)) t ∈ S := by
      apply ih t (next_mem hu (xs b))
      · simpa [add_assoc,add_left_comm,add_comm] using deep
      · intro w hw
        have hw' : (b::w).Perm (a::(l++[b])) := by
          apply (hw.cons b).trans
          exact List.perm_append_comm (l₁:=[b]) (l₂:=a::l)
        exact h _ hw'
    have le : L A (i+l.length+0+3+t.length) ≤ S := by
      rw [List.length_append,List.length_singleton] at deep
      rw [show i+l.length+0+3+t.length=i+(l.length+1)+t.length+2 by omega]
      exact deep
    rw [comb_append]
    exact transport le (by
      rw [map_mul]
      exact (jacobi_tail lawA hu hv (all_zero (xs b)) xs t).symm) (S.mul_mem left right)

end Br4.Lists
