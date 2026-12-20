import Lambda

/-! Aggregate form of Theorem 14. The sole remaining support order
after removing R is a Pell number in the exponent. The product uses
the actual nilpotency class, without assuming the proposed class. -/
namespace Br4.Engel
open Burnside Subgroup Finset

noncomputable def residualOrder (s : ℕ) :=
  ∏ i ∈ range (Group.nilpotencyClass (B s)), reduced s i

theorem joint_factorization (s : ℕ) (hs : 5 ≤ s) :
    Nat.card (joint s) = 2^(2*s-1) * residualOrder s := by
  let c := Group.nilpotencyClass (B s)
  have end' : cut s c = ⊥ := by
    have h : L (B s) c = ⊥ := lowerCentralSeries_nilpotencyClass
    rw [cut,h,inf_bot_eq]
  have p := prefix_card s c
  rw [end',relIndex_bot_left] at p
  have terms : (∏ i ∈ range c, full s i) =
      ∏ i ∈ range c, (2^count s i * reduced s i) :=
    Finset.prod_congr rfl (fun i _ => decomposition s i hs)
  have bound : s+2 ≤ c := class_bound s (by omega)
  have sum : (∑ i ∈ range c, count s i) = 2*s-1 := by
    simp only [count,sum_add_distrib,sum_ite_eq',mem_range,
      if_pos (show s<c by omega),if_pos (show s+1<c by omega)]
    omega
  rw [p,terms,prod_mul_distrib,prod_pow_eq_pow_sum,sum]
  rfl

theorem support_iff (s : ℕ) (hs : 5 ≤ s) :
    Nat.card (joint s) = 2^supportTotal s ↔ residualOrder s = 2^(pell (2*s)/2) := by
  have eq : supportTotal s = (2*s-1) + pell (2*s)/2 := by
    rw [supportTotal,if_neg (by omega),if_neg (by omega),Nat.sub_zero,Nat.add_comm]
  rw [joint_factorization s hs,eq,pow_add,Nat.mul_right_inj (by positivity)]

/-- Equivalence for every rank up to r. No statements about the ranks
of individual repeated-letter terms are required by this route. -/
theorem pell_reduction (r : ℕ) :
    (∀ s ≤ r, Nat.card (B s) = 2^exponent s) ↔
    (∀ s ≤ r, 7 ≤ s → residualOrder s = 2^(pell (2*s)/2)) := by
  rw [reduction_by_support]
  exact ⟨fun h s hr hs => (support_iff s (by omega)).mp (h s hr hs),
    fun h s hr hs => (support_iff s (by omega)).mpr (h s hr hs)⟩

theorem order_from_residual (r : ℕ)
    (h : ∀ s ≤ r, 7 ≤ s → residualOrder s = 2^(pell (2*s)/2)) :
    Nat.card (B r) = 2^exponent r ∧ (exponent r : ℝ) = closed r :=
  ⟨(pell_reduction r).mpr h r le_rfl,exponent_closed r⟩

end Br4.Engel
