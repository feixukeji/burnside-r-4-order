import Burnside.Squares
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.ZMod.Basic

namespace Burnside
open Subgroup
noncomputable section

abbrev Coordinates (ι : Type*) (m : ℕ) := ι → Multiplicative (ZMod m)
variable {A : Type*} [CommGroup A] {ι : Type*} {m : ℕ} [NeZero m]

def unitVector [DecidableEq ι] (i : ι) : Coordinates ι m :=
  fun j => if i=j then Multiplicative.ofAdd (1 : ZMod m) else 1

theorem coordinates_card [Finite ι] :
    Nat.card (Coordinates ι m) = m ^ Nat.card ι := by
  rw [Nat.card_fun,Nat.card_congr Multiplicative.toAdd,Nat.card_eq_fintype_card,ZMod.card]

omit [NeZero m] in
theorem coords_exponent (u : Coordinates ι m) : u ^ m = 1 := by
  funext i
  rw [Pi.pow_apply,Pi.one_apply]
  generalize u i = v
  obtain ⟨z,rfl⟩ := Multiplicative.ofAdd.surjective v
  rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]

def combine [Fintype ι] (f : ι → A) (hf : ∀ i, f i ^ m = 1) : Coordinates ι m →* A where
  toFun v := ∏ i, (f i) ^ (Multiplicative.toAdd (v i)).val
  map_one' := by simp
  map_mul' v w := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Pi.mul_apply, toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ (hf i)]

@[simp] lemma combine_unit [Fintype ι] [DecidableEq ι] (f : ι → A)
    (hf : ∀ i, f i ^ m = 1) (i : ι) :
    combine f hf (unitVector i) = f i := by
  change (∏ j, f j ^ (Multiplicative.toAdd (unitVector i j)).val) = _
  rw [Finset.prod_eq_single i]
  · simp only [unitVector, if_true]
    change f i ^ (1 : ZMod m).val = _
    have h : (1 : ZMod m).val = 1%m := by
      simpa using (ZMod.val_natCast m 1)
    rw [h, ← pow_eq_pow_mod _ (hf i), pow_one]
  · intro j _ h
    simp [unitVector,Ne.symm h]
  · simp

lemma units_ext [Fintype ι] [DecidableEq ι] {l r : Coordinates ι m →* A}
    (h : ∀ i, l (unitVector i) = r (unitVector i)) : l = r := by
  let idc := combine (unitVector (m:=m) (ι:=ι)) (fun _ => coords_exponent _)
  have hi (v : Coordinates ι m) : idc v = v := by
    funext i
    change (∏ j, (unitVector (m:=m) j) ^ (Multiplicative.toAdd (v j)).val) i = v i
    rw [Finset.prod_apply, Finset.prod_eq_single i]
    · simp only [Pi.pow_apply, unitVector, if_true, ← ofAdd_nsmul,
        nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rfl
    · intro j _ hj
      simp [unitVector, hj]
    · simp
  apply MonoidHom.ext
  intro v
  rw [← hi v]
  change l (∏ j : ι, unitVector j ^ (Multiplicative.toAdd (v j)).val) =
    r (∏ j : ι, unitVector j ^ (Multiplicative.toAdd (v j)).val)
  simp only [map_prod, map_pow, h]

theorem comm_card_bound [Fintype ι] (f : ι → A) (hf : ∀ i, f i ^ m = 1)
    (gen : closure (Set.range f) = ⊤) : Nat.card A ≤ m ^ Nat.card ι := by
  classical
  rw [← coordinates_card]
  apply Nat.card_le_card_of_surjective (combine f hf)
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← gen, closure_le]
  rintro _ ⟨i,rfl⟩
  exact ⟨unitVector i, combine_unit f hf i⟩

/-- An isomorphism, not only a comparison of cardinalities. -/
def abEquiv (d : ℕ) : Abelianization (B d) ≃* Coordinates (Fin d) 4 := by
  let a : Fin d → Abelianization (B d) := fun i => Abelianization.of (x i)
  have ha (i : Fin d) : (a i)^4 = 1 := by
    simp [a,← map_pow,law d (x i)]
  let f := Abelianization.lift (lift (G:=Coordinates (Fin d) 4) coords_exponent unitVector)
  let g := combine a ha
  have fg : f.comp g = MonoidHom.id _ := by
    apply units_ext
    intro i
    simp only [f,g,MonoidHom.comp_apply,combine_unit,a,Abelianization.lift_apply_of,lift_x,
      MonoidHom.id_apply]
  have gf : g.comp f = MonoidHom.id _ := by
    apply Abelianization.hom_ext
    apply PresentedGroup.ext
    intro i
    change g (f (Abelianization.of (x i))) = a i
    rw [show f (Abelianization.of (x i)) = unitVector i by
      simp only [f,Abelianization.lift_apply_of,lift_x]]
    exact combine_unit a ha i
  exact { f with
    invFun := g
    left_inv := fun z => DFunLike.congr_fun gf z
    right_inv := fun z => DFunLike.congr_fun fg z }

theorem ab_index (d : ℕ) : (L (B d) 1).index = 4 ^ d := by
  change Nat.card (Abelianization (B d)) = _
  rw [Nat.card_congr (abEquiv d).toEquiv,coordinates_card,Nat.card_fin]

end
end Burnside
