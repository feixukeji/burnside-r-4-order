import FaceIndex
import ListVector

/-! If the singleton candidates separate away from one vertex, a
permutation-invariant nontrivial relation must be the full sum. -/
namespace Br4.Face
open Finset LV
noncomputable section
variable {C : Type} [AddCommGroup C] [Module F C] {r : ℕ}
set_option maxHeartbeats 1000000

lemma symmetric_difference (v : Fin r → C) (X Y : SetOf r)
    (h : ∑ j ∈ X, v j = ∑ j ∈ Y, v j) (ne : X ≠ Y) :
    ∃ T : SetOf r, T.Nonempty ∧ ∑ j ∈ T, v j = 0 := by
  let S := X ∩ Y
  have xs : S ⊆ X := inter_subset_left
  have ys : S ⊆ Y := inter_subset_right
  have g : ∑ j ∈ X \ S, v j = ∑ j ∈ Y \ S, v j :=
    add_right_cancel ((sum_sdiff xs).trans (h.trans (sum_sdiff ys).symm))
  refine ⟨(X \ S) ∪ (Y \ S),?_,?_⟩
  · by_contra t
    apply ne
    ext a
    have k : a ∉ (X \ S) ∪ (Y \ S) := fun m => t ⟨_,m⟩
    simp only [S,mem_union,mem_sdiff,mem_inter] at k
    tauto
  have d : Disjoint (X \ S) (Y \ S) := by
    rw [disjoint_left]
    intro j m n
    exact (mem_sdiff.mp m).2 (mem_inter.mpr ⟨(mem_sdiff.mp m).1,(mem_sdiff.mp n).1⟩)
  rw [sum_union d,g,two]

theorem one_orbit [Finite C] (v : Fin r → C) (a : Fin r) (W : Subgroup (Multiplicative C))
    (mem : ∀ j, Multiplicative.ofAdd (v j) ∈ W) (small : Nat.card W < 2^r)
    (symm : ∀ S : SetOf r, (∑ j ∈ S, v j) = 0 → ∀ p : Equiv.Perm (Fin r), ∑ j ∈ S, v (p j) = 0)
    (sep : ∀ S : SetOf r, a ∉ S → (∑ j ∈ S, v j) = 0 → ¬S.Nonempty) :
    ∑ j, v j = 0 := by
  let f (S : SetOf r) : W := ⟨Multiplicative.ofAdd (∑ j ∈ S, v j),by
    rw [ofAdd_sum];exact Subgroup.prod_mem W (fun j _ => mem j)⟩
  have k : ¬ Function.Injective f := by
    intro h
    have b := Nat.card_le_card_of_injective f h
    rw [Nat.card_eq_fintype_card (α:=SetOf r),Fintype.card_finset,Fintype.card_fin] at b
    omega
  unfold Function.Injective at k
  push Not at k
  obtain ⟨X,Y,p,ne⟩ := k
  have h : ∑ j ∈ X, v j = ∑ j ∈ Y, v j :=
    Multiplicative.ofAdd.injective (congrArg Subtype.val p)
  obtain ⟨S,non,z⟩ := symmetric_difference v X Y h ne
  have full : S=univ := by
    apply eq_univ_of_forall
    intro j
    by_contra out
    let σ := Equiv.swap a j
    have e : a ∉ S.image σ := by
      intro bad
      obtain ⟨i,m,k⟩ := mem_image.mp bad
      exact out ((σ.injective (k.trans (Equiv.swap_apply_right a j).symm)) ▸ m)
    have q : ∑ b ∈ S.image σ, v b = 0 := by
      rw [sum_image σ.injective.injOn];exact symm S z σ
    exact sep _ e q (non.image σ)
  rwa [full] at z

end
end Br4.Face
