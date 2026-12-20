import SeparatedMarks

/-! Additivity through the second weight for a tail of homogeneous inputs. Once an action has occurred, the first possible cross term has excess at least two. -/
namespace Br4.NextMark
open Burnside Forms
noncomputable section
variable {i r s : ℕ}
set_option maxHeartbeats 1100000

variable {A : Type} [Group A] {a b : A} (e : ExpFour A)
def feed (u : A) (t : List (Slot A)) := Marks.act Slot.val u t

lemma feed_cons (a : A) (c : Slot A) (t : List (Slot A)) :
    feed a (c::t) = feed (bracket a c.val) t := rfl

lemma feed_append (a : A) (s t : List (Slot A)) :
    feed a (s++t) = feed (feed a s) t := Marks.act_append ..

include e in
lemma feed_mem (m : a∈D A i) (t : List (Slot A)) : feed a t ∈ D A (i+cost t) := by
  induction t generalizing i a with
  | nil => exact m
  | cons x t ih =>
    rw [feed_cons,cost_cons,show i+(x.idx+1+cost t)=i+x.idx+1+cost t by omega]
    exact ih (D_br e m x.mem)

include e in
lemma feed_congr (h : q i a = q i b) (t : List (Slot A)) :
    q (i+cost t) (feed a t)=q (i+cost t) (feed b t) := by
  induction t generalizing i a b with
  | nil => exact h
  | cons x t ih =>
    rw [feed_cons,feed_cons,cost_cons,show i+(x.idx+1+cost t)=i+x.idx+1+cost t by omega]
    exact ih (Graded.left e h x.mem le_rfl)

include e in
theorem feed_mul (m : a∈D A i) (n : b∈D A i) (hi : 1≤ i) (t : List (Slot A)) :
    q (i+cost t+2) (feed (a*b) t) =
    q (i+cost t+2) (feed a t) * q (i+cost t+2) (feed b t) := by
  induction t generalizing i a b with
  | nil => exact map_mul _ _ _
  | cons x t ih =>
    let j := i+x.idx+1
    have z : q (j+2) (bracket (a*b) x.val) =
        q (j+2) (bracket a x.val * bracket b x.val) := by
      rw [br_mul,map_mul,map_mul,map_mul,map_mul,map_inv,
        (Graded.commute (t:=j+2) e n (D_br e m x.mem) (by unfold j;omega)).inv_mul_cancel]
    rw [feed_cons,feed_cons,feed_cons,cost_cons,show i+(x.idx+1+cost t)+2=j+2+cost t by
        unfold j;omega,feed_congr e z,show j+2+cost t=j+cost t+2 by omega]
    exact ih (D_br e m x.mem) (D_br e n x.mem) (by omega)

include e in
lemma feed_split (m : a∈D A i) (x y : A) (t : List (Slot A)) :
    let π := q (i+1+cost t+2)
    π (feed (bracket a (x*y)) t) = π (feed (bracket a y) t) * π (feed (bracket a x) t) *
      π (feed (bracket (bracket a x) y) t) := by
  have b : bracket a (x*y) = bracket a y * bracket a x * bracket (bracket a x) y := by
    rw [br_right,mul_assoc]
    simp only [bracket];group
  have u := D_br e m (Graded.zero x)
  have v := D_br e m (Graded.zero y)
  have z := D_br e u (Graded.zero y)
  have w := D_anti _ (Nat.le_succ (i+1)) z
  dsimp only
  rw [b,feed_mul e ((D _ _).mul_mem v u) w (by omega),feed_mul e v u (by omega)]

end
end Br4.NextMark
