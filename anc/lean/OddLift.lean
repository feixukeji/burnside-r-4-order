import OddNorm

/-! The 290 norms cancel at degree six. In degree seven their sum lifts
to a product of group commutators whose correction has doubled root. -/
namespace Br4.Odd
open Burnside Subgroup Burnside.Binary
attribute [local irreducible] proposals kept
set_option maxHeartbeats 1000000

lemma short_binary : BinaryFamily (col ∘ shortWord) :=
  ⟨fun _ => (pow_two _).symm.trans (cols_two _),fun _ _ => cols_comm _ _⟩

lemma short_sum (l : Row) (h : ∀ w ∈ l, shortWord (shortKey w) = w) (x : ℕ) :
    eval (col ∘ shortWord) (l.foldl (fun a w => a ^^^ bit (shortKey w)) x) =
    eval (col ∘ shortWord) x * (l.map col).prod := by
  induction l generalizing x with
  | nil => exact (mul_one _).symm
  | cons w l ih =>
    rw [List.foldl_cons,ih (fun v hv => h _ (List.mem_cons_of_mem w hv)),
        eval_xor short_binary,eval_bit,Function.comp_apply,h w List.mem_cons_self,
        List.map_cons,List.prod_cons,mul_assoc]

theorem short_zero : (short.map col).prod = 1 := by
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1)
  have h := short_sum short (fun w hw => beq_iff_eq.mp (List.all_eq_true.mp ok.1 w hw)) 0
  change eval (col ∘ shortWord) (shortMask short) = _ at h
  rw [beq_iff_eq.mp ok.2,eval_zero,one_mul] at h
  exact h.symm

lemma separate (l : Row) : (l.map col).prod =
    ((l.filter small).map col).prod * ((l.filter (fun w => !small w)).map col).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have m : ((l.filter small).map col).prod ∈ N := by
      apply N.list_prod_mem
      intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact member _
    have e := elementary.comm (member a) m
    by_cases p : small a = true
    · simp [p,ih,mul_assoc]
    · simp [p,ih,e.left_comm]

theorem long_zero : (long.map col).prod = 1 := by
  have h := (separate kept).symm.trans total_zero
  change (short.map col).prod * (long.map col).prod = 1 at h
  rwa [short_zero,one_mul] at h

lemma every (w : W) (hw : w ∈ long) (i : Fin 7) : i = 0 ∨ i ∈ w := by
  unfold long kept at hw
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hw).1
  have h := (List.mem_filter.mp (List.mem_filter.mp hp).1).2
  rcases (show ∀ j : Fin 7, j = 0 ∨ j ∈ active by decide) i with a|b
  · exact Or.inl a
  exact Or.inr (List.contains_iff_mem.mp (List.all_eq_true.mp h _ b))

theorem lifted_mem {S : Subgroup Eight.K} (prev : Eight.earlier S 6) :
    q 8 (long.map comb).prod ∈ S.map Eight.emb := by
  have e : (long.map comb).prod ∈ bad ∅ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (long.map comb).prod = 1
    rw [map_list_prod,List.map_map,
        show (⇑π ∘ comb) = col from funext read_comb]
    exact long_zero
  have f : (long.map comb).prod ∈ joint 7 := Marks.in_joint 0 _ every
  exact correction prev (isolate e f Finset.univ)

end Br4.Odd
