import OrderFloor

/-! At weight 3s−2 each choice of two doubled labels with every
other label tripled contributes at least one independent direction. -/
namespace Br4.Polar
open Burnside Subgroup Finset
set_option maxHeartbeats 1000000

lemma top_visible (s : ℕ) (h : 5 ≤ s) : visibleRow s (3*s-3) = s.choose 2 := by
  rw [visibleRow,Engel.count,if_neg (by omega),if_neg (by omega),zero_add,zero_add,
    aggregate,Finset.sum_eq_single 2]
  · rw [Finset.sum_eq_single 2]
    · rw [if_pos (by omega),timesChoices,detected,if_neg (by unfold extraVisible;omega),
        show b 2=1 by decide,Nat.choose_self,add_zero,mul_one,mul_one]
    · intro d _ ne;rw [if_neg (by omega)]
    · simp
  · intro m hm ne
    rw [mem_range] at hm
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro d hd
    rw [mem_range] at hd
    split
    · have eq : m=1 := by omega
      rw [eq,timesChoices,detected,show b 1=0 by decide,
        if_neg (by unfold extraVisible;omega),add_zero,mul_zero]
    · rfl
  · simp;omega

theorem top_lower (s : ℕ) (h : 5 ≤ s) :
    2^(s.choose 2) ≤ full s (3*s-3) := by
  rw [←top_visible s h]
  exact visible_all s _ h

theorem class_lower (s : ℕ) (hs : 5 ≤ s) :
    3*s-2 ≤ Group.nilpotencyClass (B s) := by
  by_contra! h
  have z : L (B s) (3*s-3) = ⊥ :=
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
  have g := top_lower s hs
  rw [vanish _ _ z] at g
  have p : 0 < s.choose 2 := Nat.choose_pos (by omega)
  exact (not_lt_of_ge g) (one_lt_pow₀ (by decide) p.ne')

theorem class_interval (s : ℕ) (hs : 5 ≤ s) :
    3*s-2 ≤ Group.nilpotencyClass (B s) ∧ Group.nilpotencyClass (B s) ≤ 3*s :=
  ⟨class_lower s hs,class_upper s⟩

theorem seven_class : 19 ≤ Group.nilpotencyClass (B 7) ∧
    Group.nilpotencyClass (B 7) ≤ 21 := class_interval 7 (by decide)

end Br4.Polar
