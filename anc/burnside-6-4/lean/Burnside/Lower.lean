import Burnside.Count
import Burnside.TableRun
import Burnside.RankRun

namespace Burnside
open Model Subgroup

namespace Model

instance certified : Correct data := ⟨dimensions,identities,left_right⟩
instance stable : Stable data := ⟨all_subs⟩

theorem all_fourth_powers : ExpFour (Aff (rep data)) := exponent data

attribute [local irreducible] data proposals build rank

lemma target_value {i j r : Nat} (h : (i,j,r) ∈ targets) :
    rank (build data proposals 13) i j = r :=
  beq_iff_eq.mp (parallel_spec attained (i,j,r) h)

theorem target_safe {i j r : Nat} (h : (i,j,r) ∈ targets) : Allowed i j := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h
  all_goals
    cases h
    unfold Allowed precision
    refine ⟨by decide,by decide,by decide,?_⟩
    intro k h1 h2
    split_ifs <;> omega

lemma achieved {i j r : Nat} (h : (i,j,r) ∈ targets) :
    2^r ≤ (L (B 6) j).relIndex (L (B 6) i) :=
  target_value h ▸ block_lower data proposals (target_safe h)

lemma accumulate {i j r n : Nat} (h : (i,j,r) ∈ targets) (hij : i ≤ j)
    (prev : 2^n ≤ (L (B 6) i).index) : 2^(r+n) ≤ (L (B 6) j).index := by
  rw [← relIndex_mul_index (lowerCentralSeries_antitone hij),pow_add]
  exact Nat.mul_le_mul (achieved h) prev

end Model

/-- The lower bound uses no numerical input from the upper bound. -/
theorem lower_index : 2^18191 ≤ (L (B 6) 16).index := by
  have h4 := accumulate (show (3,4,280) ∈ targets by decide) (by decide) order_class_three.ge
  have h7 := accumulate (show (4,7,4529) ∈ targets by decide) (by decide) h4
  have h8 := accumulate (show (7,8,2805) ∈ targets by decide) (by decide) h7
  have h10 := accumulate (show (8,10,6055) ∈ targets by decide) (by decide) h8
  have h11 := accumulate (show (10,11,2094) ∈ targets by decide) (by decide) h10
  have h12 := accumulate (show (11,12,1301) ∈ targets by decide) (by decide) h11
  have h13 := accumulate (show (12,13,694) ∈ targets by decide) (by decide) h12
  have h14 := accumulate (show (13,14,245) ∈ targets by decide) (by decide) h13
  have h15 := accumulate (show (14,15,70) ∈ targets by decide) (by decide) h14
  have h16 := accumulate (show (15,16,21) ∈ targets by decide) (by decide) h15
  have e : 21+(70+(245+(694+(1301+(2094+(6055+(2805+(4529+(280+97))))))))) = 18191 := by decide
  rwa [e] at h16

theorem lower : 2^18191 ≤ Nat.card (B 6) := by
  apply lower_index.trans
  rw [index_eq_card]
  exact Nat.card_le_card_of_surjective (q 16) (QuotientGroup.mk'_surjective _)

end Burnside
