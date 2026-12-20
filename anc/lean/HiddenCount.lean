import VisibleRanks

/-! Count the predicted dimensions left over after the verified
profile lower bound. The diagonal and one-double corrections cancel
in the sum at odd untripled support, including residue class 1. -/
namespace Br4.Polar
open Finset
set_option maxHeartbeats 1500000

lemma mass (s : ℕ) (f : Contribution) :
    (∑ i ∈ range (3*s), aggregate s (i+1) f) =
    ∑ m ∈ range (s+1), s.choose m * ∑ d ∈ range (m+1), f m d (s-m) ∨ s=0 := by
  by_cases z : s=0
  · exact Or.inr z
  left
  unfold aggregate
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [mem_range] at hm
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [mem_range] at hd
  have k := at_one_weight (3*s) (3*(s-m)+m+d) (f m d (s-m)) (by omega)
  rw [sum_range_succ',if_neg (by omega),add_zero] at k
  exact k

def oddTerms (m : ℕ) := if m%2=1 then 2^(m-1) else 0

lemma hidden_sum (m k : ℕ) (hs : 5 ≤ m+k) :
    (∑ d ∈ range (m+1), hidden m d k) = oddTerms m +
    if k=0 ∧ m%2=0 then 1 else 0 := by
  by_cases even : m%2=0
  · by_cases sm : m < 4
    · have hk : k≠0 := by omega
      have cases : m=0 ∨ m=2 := by omega
      rcases cases with rfl|rfl <;> simp [hidden,extraVisible,H,hk,oddTerms]
    have big : 4 ≤ m := by omega
    have h (d : ℕ) : hidden m d k = if d=0 then (if k=0 then 1 else 0) else 0 := by
      by_cases a : d=0
      · subst d
        by_cases b : k=0
        · have ge : 6 ≤ m := by omega
          have n : m%4≠1 := by omega
          simp [hidden,extraVisible,H,b,defect,ge,n]
        · simp [hidden,extraVisible,big,even,b]
      simp [hidden,extraVisible,even,big,a]
    simp [h,oddTerms,even]
  · have odd : m%2=1 := by omega
    have e (d : ℕ) : hidden m d k = H m d k := by simp [hidden,extraVisible,even]
    simp only [e,adjust _ _ hs,oddTerms,if_pos odd,even,and_false,if_false,add_zero]
    have m0 : m≠0 := by omega
    have m2 : m≠2 := by omega
    simp only [ordinaryH,m0,m2,or_self,even,and_false,if_false]
    rw [sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : m-1<m),add_zero]
    conv_lhs => arg 1;rw [show m=m-1+1 by omega]
    exact Nat.sum_range_choose _

def oddSum (s : ℕ) := ∑ m ∈ range (s+1), s.choose m * oddTerms m
def gap (s : ℕ) := (3^s + if s%2=0 then 3 else 1)/4

lemma sum_over_odd (s : ℕ) :
    4*(oddSum s : ℤ) = 3^s - (-1 : ℤ)^s := by
  have expand (a : ℤ) : (a+1)^s = ∑ m ∈ range (s+1), (s.choose m : ℤ)*a^m := by
    rw [add_pow];simp [mul_comm]
  rw [show (3:ℤ) = 2+1 by decide,show (-1:ℤ) = -2+1 by decide,expand,expand,←sum_sub_distrib,
    oddSum,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro m _
  rw [Nat.cast_mul,←mul_sub,mul_left_comm]
  congr 1
  rw [neg_pow]
  by_cases h : m%2=1
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    have k : Odd (n+1) := Nat.odd_iff.mpr h
    simp [oddTerms,h,k.neg_one_pow,pow_succ];ring
  have k : Even m := Nat.even_iff.mpr (by omega)
  simp [oddTerms,h,k.neg_one_pow]

lemma gap_eq (s : ℕ) :
    gap s = oddSum s + (if s%2=0 then 1 else 0) := by
  have k := sum_over_odd s
  have cast : (3:ℤ)^s = (↑(3^s : ℕ) : ℤ) := by push_cast;rfl
  rw [cast] at k
  unfold gap
  by_cases h : s%2=0
  · rw [(Nat.even_iff.mpr h).neg_one_pow] at k
    rw [if_pos h,if_pos h];omega
  · rw [(show Odd s from Nat.odd_iff.mpr (by omega)).neg_one_pow] at k
    rw [if_neg h,if_neg h];omega

theorem total_hidden (s : ℕ) (hs : 5 ≤ s) :
    (∑ i ∈ range (3*s), aggregate s (i+1) hidden) = gap s := by
  rw [(mass s hidden).resolve_right (by omega),gap_eq,oddSum]
  have eq (m : ℕ) (hm : m ∈ range (s+1)) :
      s.choose m * (∑ d ∈ range (m+1), hidden m d (s-m)) =
      s.choose m * oddTerms m + if m=s then (if s%2=0 then 1 else 0) else 0 := by
    rw [mem_range] at hm
    rw [hidden_sum _ _ (by omega),mul_add]
    by_cases g : m=s
    · simp [g]
    simp [g,show s-m≠0 by omega]
  rw [sum_congr rfl eq,sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega))]

end Br4.Polar
