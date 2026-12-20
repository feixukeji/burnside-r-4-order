import MonoSupport

namespace Br4
open Burnside Subgroup Finset

abbrev cut (r i : ℕ) := joint r ⊓ L (B r) i

lemma cut_anti (r : ℕ) : Antitone (cut r) := fun _ _ h =>
  inf_le_inf_left _ (lowerCentralSeries_antitone h)

lemma cut_image (r i : ℕ) :
    (cut r i).map (q (i+1)) = (killed r i r).map (layer r i).subtype := by
  apply le_antisymm
  · rintro _ ⟨u,h,rfl⟩
    let v : layer r i := ⟨_,mem_map_of_mem _ h.2⟩
    refine ⟨v,?_,rfl⟩
    intro j hj
    apply Subtype.ext
    change q (i+1) (erase r j u) = 1
    rw [h.1 j hj,map_one]
  · rw [map_le_iff_le_comap,kernel_eq_span,closure_le]
    rintro _ ⟨w,hw,rfl⟩
    refine mem_map_of_mem _ (show word r i w ∈ cut r i from ⟨?_,(spans_words r i).mem w⟩)
    intro j hj
    rw [erase_word,if_pos (hw (mem_range.mpr hj))]

theorem cut_index (r i : ℕ) : (cut r (i+1)).relIndex (cut r i) = full r i := by
  let f := (q (G:=B r) (i+1)).restrict (cut r i)
  have ker : f.ker = (cut r (i+1)).subgroupOf (cut r i) := by
    rw [MonoidHom.ker_restrict,QuotientGroup.ker_mk']
    ext u
    exact ⟨fun h => ⟨u.property.1,h⟩,fun h => h.2⟩
  have ran : f.range = (cut r i).map (q (i+1)) := by
    change ((q _).comp (cut r i).subtype).range = _
    rw [MonoidHom.range_comp, subtype_range]
  rw [relIndex,←ker,index_ker,ran,cut_image]
  let g := (layer r i).subtype.comp (killed r i r).subtype
  have inj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
  have eq : (killed r i r).map (layer r i).subtype = g.range := by
    unfold g
    rw [MonoidHom.range_comp,subtype_range]
  rw [eq]
  exact (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm

lemma prefix_card (r n : ℕ) : (cut r n).relIndex (joint r) = ∏ i ∈ range n, full r i := by
  induction n with
  | zero =>
    rw [prod_range_zero,relIndex_eq_one]
    exact le_inf le_rfl le_top
  | succ n ih =>
    rw [prod_range_succ,←ih,mul_comm,←cut_index]
    exact (relIndex_mul_relIndex _ _ _ (cut_anti r (Nat.le_succ n)) inf_le_left).symm

theorem joint_lower (r n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, 2^f i ≤ full r i) :
    2^(∑ i ∈ range n, f i) ≤ Nat.card (joint r) := by
  have b : (cut r n).relIndex (joint r) ≤ Nat.card (joint r) := by
    rw [relIndex,←index_bot]
    exact index_antitone bot_le
  apply le_trans _ b
  rw [prefix_card,←prod_pow_eq_pow_sum]
  exact prod_le_prod' fun i hi => h i (mem_range.mp hi)

theorem total_lower (f : ℕ → ℕ) (r : ℕ) (h : ∀ s ≤ r, 2^f s ≤ Nat.card (joint s)) :
    2^binom f r ≤ Nat.card (B r) := by
  rw [group_support,binom,←prod_pow_eq_pow_sum]
  apply prod_le_prod'
  intro s hs
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (h _ (mem_range_succ_iff.mp hs)) _

end Br4
