import PlanePell

/-! Consequences for the actual lower central series. The lower bound
alone does not settle the invisible factor in the diagonal rank. -/
namespace Br4
open Burnside Subgroup Finset
noncomputable section

theorem pell_joint (s : ℕ) (hs : 5 ≤ s) : 2^(b s+(s-1)+s) ≤ Nat.card (joint s) := by
  apply joint_enhanced s hs
  obtain _|n := s
  · omega
  exact Plane.multilinear_lower n (by omega)

def pellBound (s : ℕ) := if s ≤ 8 then proven s else b s+(s-1)+s

theorem pell_order_lower (r : ℕ) : 2^binom pellBound r ≤ Nat.card (B r) := by
  apply total_lower
  intro s _
  unfold pellBound
  split
  · unfold proven
    split
    · rename_i h
      exact (order_to_support supportTotal s (fun i hi => (order_le_six i (hi.trans h)).1)).ge
    split
    · rename_i e;subst s;exact joint_seven
    split
    · rename_i e;subst s;exact joint_eight
    · omega
  exact pell_joint _ (by omega)

namespace Plane
variable {n : ℕ}

theorem tight (h : 3 ≤ n) (zero : defect (n+1) = 0)
    (up : full (n+1) n ≤ 2^row (n+1) (n+1)) :
    DiagonalRank n ∧ Nat.card (visible n) = 2^b (n+1) ∧ invisible n = ⊥ := by
  rw [diagonal_row _ (by omega),zero,add_zero] at up
  have hn : 1 ≤ n := by omega
  have exactSize := le_antisymm up (multilinear_lower _ hn)
  have p : Nat.card (visible n) ≤ full (n+1) n := by
    rw [size hn];exact Nat.le_mul_of_pos_right _ Nat.card_pos
  have v := le_antisymm (p.trans up) (visible_lower n)
  refine ⟨(diagonal_iff _ h).mp ?_,v,(Subgroup.eq_bot_iff_card _).mpr ?_⟩
  · rw [diagonal_row _ (by omega),zero,add_zero,exactSize]
  · rw [size hn,v] at exactSize
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (exactSize.trans (Nat.mul_one _).symm)

set_option exponentiation.threshold 1024 in
theorem diagonal_nine_floor : 2^492 ≤ full 9 8 :=
  (show 2^492 = 2^b 9 by rw [show b 9=492 by decide]).le.trans (multilinear_lower 8 (by decide))

end Plane
end
end Br4
