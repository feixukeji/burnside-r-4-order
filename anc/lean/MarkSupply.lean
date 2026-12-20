import LayoutEvaluation

/-! Block lengths for a given profile, in terms of three disjoint lists of labels and the singleton receiving the extra mark. -/
namespace Br4.NextMark
open Burnside Forms Finset
noncomputable section
variable {i s : ℕ} {μ : Mark (i+1) → Fin s} {c : Fin s} {P : Chart (i+1)}
variable {K D R : List (Fin s)}
set_option maxHeartbeats 1100000

structure Supply (μ : Mark (i+1) → Fin s) (c : Fin s) (K D R : List (Fin s)) : Prop where
  all : (K++(D++R)).Perm (List.finRange s)
  single : c∈R
  threes : ∀ a∈K, (Polar.fiber μ a).length=3
  twos : ∀ a∈D, (Polar.fiber μ a).length=2
  ones : ∀ a∈R, (Polar.fiber μ a).length=if a=c then 2 else 1

lemma Supply.nd (h : Supply μ c K D R) : (K++(D++R)).Nodup :=
  h.all.nodup_iff.mpr (List.nodup_finRange _)

lemma Supply.size (h : Supply μ c K D R) : K.length+(D.length+R.length)=s :=
  by simpa using h.all.length_eq

lemma Supply.onto (h : Supply μ c K D R) : Function.Surjective μ := by
  intro j
  have m := h.all.mem_iff.mpr (List.mem_finRange j)
  have n : 0<(Polar.fiber μ j).length := by
    simp only [List.mem_append] at m
    rcases m with a|a|a
    · rw [h.threes _ a];decide
    · rw [h.twos _ a];decide
    rw [h.ones _ a];split <;> decide
  obtain ⟨z,k⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp n)
  exact ⟨_,(Polar.fiber_iff _ _ _).mp k⟩

open Polar in
theorem supply_profile {p : Profile s i} (a : Anchor p c) (h : admissible p)
    (k : CountsFor μ p c) :
    Supply μ c (univ \ ordinary p).toList (doubles p).toList (ordinary p \ doubles p).toList := by
  have sub := doubles_sub p
  constructor
  · rw [←Multiset.coe_eq_coe,←Multiset.coe_add,←Multiset.coe_add,Finset.coe_toList,
      Finset.coe_toList,Finset.coe_toList,sdiff_val,sdiff_val,
      add_comm (doubles p).val,Multiset.sub_add_cancel (val_le_iff.mpr sub),
      Multiset.sub_add_cancel (val_le_iff.mpr (subset_univ _))]
    apply Multiset.ext.mpr
    intro j
    rw [Multiset.count_eq_one_of_mem (univ : Finset (Fin s)).nodup (mem_univ j),Multiset.coe_count,
      List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange j)]
  · simp [ordinary_iff,doubles_iff,a.once]
  · intro j m
    simp [ordinary_iff] at m
    have n : j≠c := by intro e;rw [e,a.once] at m;contradiction
    rw [k,if_neg n];have := h j;omega
  · intro j m
    simp [doubles_iff] at m
    have n : j≠c := by intro e;rw [e,a.once] at m;contradiction
    rw [k,m,if_neg n]
  · intro j m
    simp [ordinary_iff,doubles_iff] at m
    have z := supported p j
    rw [k];split <;> omega

end
end Br4.NextMark
