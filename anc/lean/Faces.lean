import Burnside.Abelian
import Mathlib.Data.Finset.Powerset

/-! The fixed-triple-set linear algebra in Proposition 29. We work
multiplicatively, in an elementary abelian target. No assumption that
the original profile spaces are disjoint is required. -/

namespace Br4
open Burnside Finset Subgroup
variable {A : Type*} [CommGroup A] {M : Finset ℕ} {a d : ℕ}

/-- O_B is the product over all one-element extensions of B. -/
def faces (M : Finset ℕ) (d : ℕ) (v : Finset ℕ → A) : Prop :=
  ∀ B ⊆ M, B.card+1 = d → ∏ j ∈ M \ B, v (insert j B) = 1

def candidates (M : Finset ℕ) (d : ℕ) (v : Finset ℕ → A) :=
  closure (Set.range (fun z : ↥(M.powersetCard d) => v z.val))

lemma omit_vertex (ha : a ∈ M) (v : Finset ℕ → A) (h : faces M d v) :
    candidates M d v = candidates (M.erase a) d v := by
  apply le_antisymm
  · unfold candidates
    rw [closure_le]
    rintro _ ⟨⟨D,hD⟩,rfl⟩
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hD
    by_cases hit : a ∈ D
    · let B := D.erase a
      have subB : B ⊆ M := (erase_subset _ _).trans sub
      have cb : B.card+1 = d := by
        rw [show B = D.erase a by rfl,card_erase_of_mem hit,card]
        have := card_pos.mpr (show D.Nonempty from ⟨a,hit⟩)
        omega
      have ac : a ∈ M \ B := mem_sdiff.mpr ⟨ha,notMem_erase _ _⟩
      have rel := h B subB cb
      rw [←prod_erase_mul _ _ ac] at rel
      have eq : v D = (∏ j ∈ (M \ B).erase a, v (insert j B))⁻¹ := by
        rw [show insert a B = D from insert_erase hit] at rel
        exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans rel)
      change v D ∈ candidates (M.erase a) d v
      rw [eq]
      apply Subgroup.inv_mem
      apply Subgroup.prod_mem
      intro j hj
      obtain ⟨ne,jM⟩ := mem_erase.mp hj
      obtain ⟨inside,outside⟩ := mem_sdiff.mp jM
      have ok : insert j B ∈ (M.erase a).powersetCard d :=
        mem_powersetCard.mpr ⟨insert_subset (mem_erase.mpr ⟨ne,inside⟩)
          (erase_subset_erase a sub), (card_insert_of_notMem outside).trans cb⟩
      exact subset_closure ⟨⟨_,ok⟩,rfl⟩
    · exact subset_closure ⟨⟨D,mem_powersetCard.mpr ⟨subset_erase.mpr ⟨sub,hit⟩,card⟩⟩,rfl⟩
  · unfold candidates
    rw [closure_le]
    rintro _ ⟨⟨D,hD⟩,rfl⟩
    exact subset_closure ⟨⟨D,powersetCard_mono (erase_subset _ _) hD⟩,rfl⟩

lemma separated_card {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → A) (exp : ∀ i, v i ^ 2 = 1)
    (read : A →* Coordinates I 2) (sep : ∀ i, read (v i) = unitVector i) :
    Nat.card (closure (Set.range v)) = 2^Nat.card I := by
  let w := combine v exp
  have left : read.comp w = MonoidHom.id _ := by
    apply units_ext
    intro i
    simp only [MonoidHom.comp_apply,MonoidHom.id_apply,w,combine_unit,sep]
  have inj : Function.Injective w := Function.LeftInverse.injective
    (show Function.LeftInverse read w from fun z => DFunLike.congr_fun left z)
  have ran : closure (Set.range v) = w.range := by
    apply le_antisymm
    · rw [closure_le]
      rintro _ ⟨j,rfl⟩
      exact ⟨_,combine_unit v exp j⟩
    · rintro _ ⟨z,rfl⟩
      apply Subgroup.prod_mem
      intro j _
      exact Subgroup.pow_mem _ (subset_closure (Set.mem_range_self j)) _
  rw [ran,← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv,coordinates_card]

/-- The extra directions have rank choose(m-1,d) as soon as all star
relations and the separating readings are proved. Includes d=0 and d=m. -/
theorem face_count (ha : a ∈ M) (v : Finset ℕ → A)
    (exp : ∀ D ∈ M.powersetCard d, v D ^ 2 = 1) (rel : faces M d v)
    (read : A →* Coordinates ↥((M.erase a).powersetCard d) 2)
    (sep : ∀ D : ↥((M.erase a).powersetCard d), read (v D.val) = unitVector D) :
    Nat.card (candidates M d v) = 2 ^ (M.card-1).choose d := by
  rw [omit_vertex ha v rel]
  unfold candidates
  rw [separated_card _ (fun D => exp D.val (powersetCard_mono (erase_subset _ _) D.property))
    read sep,Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard,card_erase_of_mem ha]

end Br4
