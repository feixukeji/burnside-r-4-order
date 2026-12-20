import ProbeBound
import MoreProbes

/-! To add a second set of ranks we have to land in the kernel of the
first map. We check the zero rows, rather than assuming a direct sum
between multiplicity profiles. -/
namespace Br4.Probes
open Burnside Burnside.Model Subgroup

theorem kernel_lower (a : ModelData) [Correct a] [Stable a] (n : ℕ)
    (fs gs : List (Test 7)) (ws : List (Candidate 7)) :
    2^attained a n gs (unseen a n fs ws) ≤ Nat.card (stacked a n fs).ker := by
  let f := stacked a n fs
  let g := (stacked a n gs).restrict f.ker
  letI : Finite g.range := Finite.of_surjective _ g.rangeRestrict_surjective
  apply le_trans _ (Nat.card_le_card_of_surjective g.rangeRestrict g.rangeRestrict_surjective)
  apply rank_in
  intro w hw ok
  have hz := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hw).2).2
  simp only [legal,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at ok
  let v := Lists.projectLayer 7 n ⟨Lists.evalList w,eval_mem ok.1⟩
  have h : v ∈ killed 7 n 7 := by
    intro k hk
    apply Subtype.ext
    change q (n+1) (erase _ k (Lists.evalList w)) = 1
    rw [eval_full ok.2 k hk,map_one]
  have hk : (⟨v,h⟩ : killed 7 n 7) ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    change stack a n fs v = 1
    rw [show stack a n fs v = _ from stack_eq a fs ok.1,hz];rfl
  exact ⟨⟨_,hk⟩,stack_eq a gs ok.1⟩

theorem add_tests (a : ModelData) [Correct a] [Stable a] (n : ℕ) (fs gs : List (Test 7))
    (u v : List (Candidate 7)) :
    2^(attained a n fs u + attained a n gs (unseen a n fs v)) ≤ full 7 n := by
  have h := Nat.mul_le_mul (image_lower a n fs u) (kernel_lower a n fs gs v)
  rw [←index_ker,index_mul_card] at h
  rw [pow_add]
  exact h

end Br4.Probes
