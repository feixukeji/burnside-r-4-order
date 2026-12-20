import HiddenCount

/-! An unconditional lower bound at all finite ranks. At support
eight the known exact diagonal recovers one more bit. -/
namespace Br4.Polar
open Burnside Subgroup Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 6000000

lemma visible_all (s i : ℕ) (hs : 5 ≤ s) : 2^visibleRow s i ≤ full s i := by
  by_cases h : 4 ≤ i
  · exact visible_lower hs h
  rw [full_through_eight _ _ (.inr (by omega))]
  exact Nat.pow_le_pow_right (by decide) (by rw [remaining_bits (by omega)];omega)

lemma visible_total (s : ℕ) (hs : 5 ≤ s) :
    (∑ i ∈ range (3*s), visibleRow s i) + gap s = supportTotal s := by
  rw [←total_hidden s hs,←sum_add_distrib]
  simp only [←remaining_bits (s:=s) (by omega)]
  exact sum_row_padded s (3*s) le_rfl

theorem joint_visible (s : ℕ) (hs : 5 ≤ s) :
    2^(supportTotal s - gap s) ≤ Nat.card (joint s) := by
  rw [←visible_total s hs,Nat.add_sub_cancel]
  exact joint_lower s _ _ (fun i _ => visible_all s i hs)

theorem joint_eight_boost : 2^233791 ≤ Nat.card (joint 8) := by
  let f := fun i => visibleRow 8 i + if i=7 then 1 else 0
  have e : (∑ i ∈ range 24, f i) = 233791 := by
    have k := visible_total 8 (by decide)
    rw [show gap 8=1641 by decide,show supportTotal 8=235431 by decide] at k
    simp only [f,sum_add_distrib,sum_ite_eq',if_pos (show 7 ∈ range 24 by decide)]
    change (∑ i ∈ range (3*8), visibleRow 8 i) + 1 = _
    omega
  rw [←e]
  apply joint_lower
  intro i _
  by_cases h : i=7
  · subst i
    rw [Eight.exact_eight,show f 7=204 by decide]
  · rw [show f i=visibleRow 8 i by simp [f,h]]
    exact visible_all 8 i (by decide)

def better7 (i : ℕ) := if i=16 then 441 else if i=18 then 21 else lower7 i

theorem seven_lower (i : ℕ) : 2^better7 i ≤ full 7 i := by
  unfold better7
  split
  · rename_i e;subst i
    rw [←show visibleRow 7 16=441 by decide]
    exact visible_all 7 16 (by decide)
  split
  · rename_i e;subst i
    rw [←show visibleRow 7 18=21 by decide]
    exact visible_all 7 18 (by decide)
  exact seven_support_lower i

theorem seven_deficits :
    (openWeights.map (fun n => row 7 n - better7 (n-1))) = [1,28,35,7] ∧
    supportTotal 7 = 40333 + 71 := by decide

theorem joint_seven_boost : 2^40333 ≤ Nat.card (joint 7) := by
  rw [←show (∑ i ∈ range 19, better7 i)=40333 by decide]
  exact joint_lower 7 19 better7 (fun i _ => seven_lower i)

def guaranteed (s : ℕ) :=
  if s ≤ 6 then supportTotal s else if s = 7 then 40333 else if s=8 then 233791
  else supportTotal s-gap s

theorem guaranteed_joint (s : ℕ) : 2^guaranteed s ≤ Nat.card (joint s) := by
  unfold guaranteed
  split
  · rename_i h
    exact (order_to_support supportTotal s (fun i hi => (order_le_six i (hi.trans h)).1)).ge
  split
  · rename_i e;subst s;exact joint_seven_boost
  split
  · rename_i e;subst s;exact joint_eight_boost
  · exact joint_visible _ (by omega)

theorem order_lower (r : ℕ) : 2^binom guaranteed r ≤ Nat.card (B r) :=
  total_lower guaranteed r (fun s _ => guaranteed_joint s)

theorem rank7_lower : 2^122975 ≤ Nat.card (B 7) := by
  have h := order_lower 7
  rwa [show binom guaranteed 7=122975 by decide] at h

theorem rank8_lower : 2^835015 ≤ Nat.card (B 8) := by
  have h := order_lower 8
  rwa [show binom guaranteed 8=835015 by decide] at h

theorem rank9_lower : 2^5687342 ≤ Nat.card (B 9) := by
  have h := order_lower 9
  rwa [show binom guaranteed 9=5687342 by decide] at h

lemma support_loss (s : ℕ) : 4*supportTotal s ≤ 4*guaranteed s + (3^s+3) := by
  by_cases sm : s ≤ 8
  · interval_cases s <;> decide
  rw [guaranteed,if_neg (by omega),if_neg (by omega),if_neg (by omega),gap]
  split <;> omega

/-- Difference between the proposed logarithm and the proved
lower bound. This does not presume the proposed upper bound. -/
theorem order_deficit (r : ℕ) :
    4*exponent r ≤ 4*binom guaranteed r + (4^r+3*2^r) := by
  have a : 4^r = ∑ s ∈ range (r+1), r.choose s * 3^s := by
    rw [show (4:ℕ)=3+1 by decide,add_pow]
    simp [mul_comm]
  rw [exponent,binom,binom,a,←Nat.sum_range_choose r,mul_sum,mul_sum,mul_sum,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro s _
  convert Nat.mul_le_mul_left (r.choose s) (support_loss s) using 1 <;> ring

end Br4.Polar
