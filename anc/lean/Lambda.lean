import Theorem14

/-! Corollary 15, including the low arities. -/
namespace Br4.Engel
open Burnside Subgroup Graded Marks
variable {A : Type*} [Group A] {s : ℕ}

def lambdaWord (x y z : A) :=
  bracket (cube y x) z *
  act id y [x,x,y,z,x] *
  act id y [x,x,z,x,z,z] *
  bracket (bracket (bracket (bracket (z^2) x) (y^2)) x) x

lemma lambda_start (e : ExpFour A) (x y z : A) :
    q 5 (lambdaWord x y z) = q 5 (bracket (cube y x) z) := by
  have b : act id y [x,x,y,z,x] ∈ L A 5 := act_weight id [x,x,y,z,x] (all_zero y)
  have c : act id y [x,x,z,x,z,z] ∈ L A 6 := act_weight id [x,x,z,x,z,z] (all_zero y)
  have d := next_mem (next_mem (right_squares e (left_squares e (square_mem z) (all_zero x)) (square_mem y)) x) x
  rw [lambdaWord,map_mul,map_mul,map_mul,q_kill.mpr b,q_kill.mpr (down c (by decide)),
      q_kill.mpr (down d (by decide)),mul_one,mul_one,mul_one]

lemma vertex_cube (a b : Fin s) (t : W s) (h : (a::b::t).Perm (List.finRange s)) :
    q (s+2) (Marks.act x (cube (x b) (x a)) t) = value (s+1) a a b t := by
  have z := len h
  simp only [List.length_cons] at z
  have r := act_congr x t (pure (law s) (x b) (x a))
  rw [show 4+t.length=s+2 by omega] at r
  rw [symm_last a a b (by omega)]
  exact r.symm

set_option maxHeartbeats 700000 in
theorem lambda_class (a b c : Fin s) (t : W s)
    (p : (a::b::c::t).Perm (List.finRange s)) :
    let u := Marks.act x (lambdaWord (x a) (x b) (x c)) t
    u ∈ L (B s) (s+1) ∧ u ∉ L (B s) (s+2) := by
  have h := len p
  simp only [List.length_cons] at h
  have k := act_congr x t (lambda_start (law s) (x a) (x b) (x c))
  rw [show 5+t.length=s+2 by omega] at k
  have v := vertex_cube a b (c::t) p
  rw [Marks.act_cons] at v
  have rel := k.trans v
  dsimp only
  constructor
  · have m := item_mem a a b (c::t)
    rw [List.length_cons,show 3+(t.length+1)=s+1 by omega] at m
    exact transport (lowerCentralSeries_antitone (Nat.le_succ (s+1))) rel.symm m
  · intro e
    have z := Witness.vertex_read a a b _ p
    rw [if_pos rfl,←rel,q_kill.mpr e,Witness.Setup.observe,map_one] at z
    exact zero_ne_one (show (0:Scalar.F)=1 from z)

theorem class_bound (s : ℕ) (hs : 3 ≤ s) : s+2 ≤ Group.nilpotencyClass (B s) := by
  let a : Fin s := ⟨0,by omega⟩
  obtain ⟨b,t,h⟩ := Witness.vertex_word (by omega : 2 ≤ s) a
  cases t with
  | nil =>
    have e := len h
    simp at e
    omega
  | cons c t =>
    by_contra! bad
    have z : L (B s) (s+1) = ⊥ := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
    have e := lambda_class a b c t h
    exact e.2 ((show L (B s) (s+1) ≤ L _ (s+2) from z.le.trans bot_le) e.1)

end Br4.Engel
