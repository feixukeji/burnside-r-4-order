import Lemma16

/-! Upper truncation from Lemma 16 alone. The sharper last two
weights in Proposition 30 require additional information. -/
namespace Br4.Polar
open Burnside Subgroup Finset Lists
variable {s i : ℕ}

def admissible (p : Profile s i) := ∀ a : Fin s, p.val.count a ≤ 3

lemma supported (p : Profile s i) (a : Fin s) : 1 ≤ p.val.count a :=
  Multiset.count_pos.mpr ((mem_filter.mp p.property).2 _)

lemma card_profile (p : Profile s i) : p.val.card = i+1 := by
  obtain ⟨f,h⟩ := realizes p
  rw [←h,marks,Multiset.coe_card,List.length_map,List.length_finRange]

lemma total (p : Profile s i) : ∑ a, p.val.count a = i+1 := by
  rw [Multiset.sum_count_eq_card (fun _ _ => mem_univ _),card_profile]

theorem bad_zero (p : Profile s i) (h : ¬admissible p) : profile p = ⊥ := by
  unfold admissible at h
  push Not at h
  obtain ⟨a,h⟩ := h
  exact four_profile p a h

theorem length_bound {p : Profile s i} (h : admissible p) : i+1 ≤ 3*s := by
  rw [←total p]
  calc
    _ ≤ ∑ _ : Fin s, 3 := sum_le_sum (fun a _ => h a)
    _ = _ := by simp [Nat.mul_comm]

theorem no_profiles (h : 3*s < i+1) : Engel.reduced s i = 1 := by
  have b : (⊤ : Subgroup (Space s i)) = ⊥ := by
    rw [←profiles_span,eq_bot_iff,iSup_le_iff]
    intro p
    rw [bad_zero p (fun ok => (length_bound ok).not_gt h)]
  rw [←cardinal,←Nat.card_congr (Subgroup.topEquiv (G:=Space s i)).toEquiv]
  exact (Subgroup.eq_bot_iff_card _).mp b

theorem full_high (h : 3*s < i+1) : full s i = 1 := by
  by_cases sm : s ≤ 6
  · rw [small_full s i sm,row_high _ _ h,pow_zero]
  rw [Engel.decomposition s i (by omega),no_profiles h,Engel.count,
    if_neg (by omega),if_neg (by omega),add_zero,pow_zero,one_mul]

theorem class_upper (s : ℕ) : Group.nilpotencyClass (B s) ≤ 3*s := by
  have bySize : ∀ r ≤ s, full r (3*s) = 2^(0 : ℕ) := by
    intro r hr; rw [full_high (by omega),pow_zero]
  have zero : Nat.card (layer s (3*s)) = 1 := by
    rw [reconstruct_layer _ s (fun _ => 0) bySize]
    simp [binom]
  rw [←layer_card,relIndex_eq_one] at zero
  exact lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    (stabilize _ (le_antisymm zero (lowerCentralSeries_antitone (by omega))))

lemma longer_than_support {p : Profile s i} {a : Fin s} (h : 4 ≤ p.val.count a) :
    s+3 ≤ i+1 := by
  have k : ∑ j ∈ univ.erase a, (1:ℕ) ≤ ∑ j ∈ univ.erase a, p.val.count j :=
    sum_le_sum (fun j _ => supported p j)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,
      mul_one] at k
  have z := total p
  rw [←add_sum_erase _ _ (mem_univ a)] at z
  omega

/-- In full support and rank at least five there is no surviving ideal
term at this weight. The original group layer is therefore zero here. -/
theorem four_in_group (hs : 5 ≤ s) (z : FullInput s i) (a : Fin s)
    (h : 4 ≤ (inputsList s i z.val).count a) :
    word s i z.val ∈ L (B s) (i+1) := by
  have hp : 4 ≤ (label z).val.count a := by
    change 4 ≤ (↑(inputsList s i z.val) : Multiset (Fin s)).count a
    rwa [Multiset.coe_count]
  have d := longer_than_support hp
  have e : q (i+1) (word s i z.val) ∈ Engel.portion s i :=
    ⟨⟨_,(raw z).property,rfl⟩,⟨_,four_word z.val a h,rfl⟩⟩
  rw [Engel.outside s i hs (by omega) (by omega),mem_bot,q_kill] at e
  exact e

end Br4.Polar
