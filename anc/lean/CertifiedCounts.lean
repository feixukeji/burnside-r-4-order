import VertexKernel
import GlobalFloor
import MoreRun
import ProbeRun
import JointLayers
import Diagonal

namespace Br4
open Burnside Burnside.Model Probes Subgroup Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
attribute [local irreducible] Model.data words7 mixWords foldWords Probes.attained

theorem pure_count {n d : ℕ} (h : (n,d) ∈ goals7) :
    attained Model.data (n-1) tests7 words7 = d :=
  beq_iff_eq.mp (parallel_spec all7 (n,d) h)

theorem mixed_count {n d : ℕ} (h : (n,d) ∈ extras) :
    attained Model.data (n-1) (collisions (n-13)) (unseen Model.data (n-1) tests7 mixWords) = d :=
  beq_iff_eq.mp (parallel_spec extra_checks.1 (n,d) h)

def lower7 (i : ℕ) : ℕ :=
  [0,0,0,0,0,0,85,600,2031,4430,6945,8224,7539,5418,3073,1414,406,112][i]?.getD 0

theorem support_seven_nine : 2^2031 ≤ full 7 8 := by
  have h := nine_extra
  have z : attained Model.data 8 tests7 words7 = 2024 := pure_count (n:=9) (by decide)
  rw [z] at h
  exact h

lemma first_read (i : ℕ) (hi : 7 ≤ i) (hi' : i ≤ 12) (ne : i ≠ 8) :
    (i+1,lower7 i) ∈ goals7 := by interval_cases i <;> first | decide | contradiction

lemma both_reads (i : ℕ) (hi : 13 ≤ i) (hi' : i ≤ 17) :
    ∃ a b, (i+1,a) ∈ goals7 ∧ (i+1,b) ∈ extras ∧ lower7 i = a+b := by
  interval_cases i
  · exact ⟨5334,84,by decide⟩
  · exact ⟨2835,238,by decide⟩
  · exact ⟨1120,294,by decide⟩
  · exact ⟨231,175,by decide⟩
  · exact ⟨42,70,by decide⟩

theorem seven_support_lower (i : ℕ) : 2^lower7 i ≤ full 7 i := by
  by_cases small : i < 6
  · rw [full_too_short 7 i (by omega)]
    interval_cases i <;> decide
  by_cases start : i = 6
  · subst i
    exact Lists.seventh_lower
  by_cases special : i = 8
  · subst i
    exact support_seven_nine
  by_cases fin : i ≤ 12
  · have g := pure_count (first_read i (by omega) fin special)
    rw [←g]
    exact Probes.lower _ _ _ _
  by_cases last : i ≤ 17
  · obtain ⟨a,b,h,g,e⟩ := both_reads i (by omega) last
    rw [e,←pure_count h,←mixed_count g]
    exact add_tests _ _ _ _ _ _
  · have z : lower7 i = 0 := by
      unfold lower7
      rw [List.getElem?_eq_none (by simp;omega)]
      rfl
    rw [z,pow_zero]
    exact Nat.card_pos

theorem eight_multilinear_lower : 2 ^ 203 ≤ full 8 7 := by
  rw [←extra_checks.2]
  exact Probes.lower _ _ _ _

theorem joint_seven : 2^40277 ≤ Nat.card (joint 7) := by
  have eq : (∑ i ∈ range 18, lower7 i) = 40277 := by decide
  rw [←eq]
  exact joint_lower 7 18 lower7 (fun i _ => seven_support_lower i)

theorem joint_eight : 2^219 ≤ Nat.card (joint 8) := joint_eight_floor

def proven (s : ℕ) :=
  if s ≤ 6 then supportTotal s
  else if s = 7 then 40277 else if s = 8 then 219 else 3*s-2

theorem certified_order_lower (r : ℕ) : 2^binom proven r ≤ Nat.card (B r) := by
  apply total_lower
  intro s _
  unfold proven
  split
  · rename_i h
    exact (order_to_support supportTotal s (fun i hi => (order_le_six i (hi.trans h)).1)).ge
  split
  · rename_i e; subst s; exact joint_seven
  split
  · rename_i e; subst s; exact joint_eight
  · exact large_joint_floor _ (by omega)

theorem B7_lower : 2^122919 ≤ Nat.card (B 7) := by
  have h := certified_order_lower 7
  rwa [show binom proven 7 = 122919 by decide] at h

theorem B8_lower : 2^600995 ≤ Nat.card (B 8) := by
  have h := certified_order_lower 8
  rwa [show binom proven 8 = 600995 by decide] at h

theorem B7_class_lower : 18 ≤ Group.nilpotencyClass (B 7) := by
  by_contra! h
  have eq : L (B 7) 17 = ⊥ := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
  have b := seven_support_lower 17
  rw [vanish _ _ eq] at b
  exact absurd b (by decide)
end Br4
