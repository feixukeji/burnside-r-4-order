import Theorem14
import Diagonal

/-! Lower bounds integrating the two Engel layers and the multilinear
component. They occur in three different ordinary weights. -/
namespace Br4
open Burnside Subgroup Finset

lemma single_support_floor (s i : ℕ) (hs : 5 ≤ s) (d : ℕ) (m : 2^d ≤ full s (s-1)) :
    2^((if i=s-1 then d else 0) + Engel.count s i) ≤ full s i := by
  by_cases eq : i=s-1
  · subst i
    simpa only [Engel.count,if_pos rfl,if_neg (by omega : s-1 ≠ s),if_neg (by omega : s-1 ≠ s+1),
      add_zero] using m
  rw [if_neg eq,zero_add]
  exact Engel.contribution _ _ hs

theorem joint_enhanced (s : ℕ) (hs : 5 ≤ s) {d : ℕ} (h : 2^d ≤ full s (s-1)) :
    2^(d + (s-1) + s) ≤ Nat.card (joint s) := by
  let f := fun i => (if i=s-1 then d else 0) + Engel.count s i
  have z : (∑ i ∈ range (s+2), f i) = d + (s-1) + s := by
    simp only [f,Engel.count,sum_add_distrib,sum_ite_eq',mem_range,
      if_pos (show s-1<s+2 by omega),if_pos (show s<s+2 by omega),if_pos (show s+1<s+2 by omega)]
    omega
  rw [←z]
  exact joint_lower s _ f (fun i _ => single_support_floor s i hs d h)

theorem large_joint_floor (s : ℕ) (hs : 5 ≤ s) :
    2^(3*s-2) ≤ Nat.card (joint s) := by
  have b : 2^(s-1) ≤ full s (s-1) := by
    obtain _ | m := s
    · omega
    exact Cubic.first_lower m (by omega)
  rw [show 3*s-2=(s-1)+(s-1)+s by omega]
  exact joint_enhanced s hs b

theorem joint_eight_floor : 2^219 ≤ Nat.card (joint 8) :=
  joint_enhanced 8 (by decide) Eight.lower
end Br4
