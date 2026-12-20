import Burnside.Morphisms
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin

namespace Burnside.Model
open Cubic
attribute [local irreducible] Binary.bit topBit
variable {a : ModelData} [Correct a] [Stable a]

def U (a : ModelData) [Correct a] (i : Letter) := rep a (xs a i)

omit [Stable a] in
lemma unit_bijective (p : V a →+* V a) (h : ∀ i, ∃ y, p y = U a i) :
    Function.Bijective p := by
  have surj : Function.Surjective p := by
    intro u
    induction u using right_ind with
    | hz => exact ⟨0,map_zero p⟩
    | h1 => exact ⟨1,map_one p⟩
    | ha x y hx hy =>
      obtain ⟨b,rfl⟩ := hx
      obtain ⟨c,rfl⟩ := hy
      exact ⟨b+c,map_add _ _ _⟩
    | hr x c ih =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨y,hy⟩ := h c
      refine ⟨b * (y+1),?_⟩
      rw [map_mul,map_add,map_one,hb,hy,←mul_X]
      exact congrArg _ (inc_x a c)
  exact ⟨Finite.injective_iff_surjective.mpr surj,surj⟩

lemma morph_apply (a : ModelData) [Correct a] [Stable a] (m : Mode)
    (hm : m ≠ .star) (i : Letter) : morph a m hm (U a i) = 1 + imageX a m i := by
  rw [U,rep_x,map_add,map_one]
  exact congrArg _ (p_x _ _ _)

def Realizes (a : ModelData) [Correct a] (σ : Equiv.Perm Letter) :=
  ∃ p : V a ≃+* V a, ∀ i, p (U a i) = U a (σ i)

lemma rename_by (a : ModelData) [Correct a] [Stable a] (m : Mode) (hm : m ≠ .star)
    (σ : Equiv.Perm Letter) (h : ∀ i, imageX a m i = X a (σ i)) : Realizes a σ := by
  have e (i) : morph a m hm (U a i) = U a (σ i) := by
    rw [morph_apply,h,U,rep_x]
  have surj (j) : ∃ y, morph a m hm y = U a j := by
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact ⟨_,e i⟩
  exact ⟨RingEquiv.ofBijective _ (unit_bijective _ surj),e⟩

theorem permute (a : ModelData) [Correct a] [Stable a] (σ : Equiv.Perm Letter) :
    Realizes a σ := by
  have hc : Subgroup.closure ({finRotate 6, Equiv.swap 0 1} : Set (Equiv.Perm Letter)) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate (n:=4)) support_finRotate 0
  apply positive_induction (Realizes a) _ _ _ (show σ ∈ Subgroup.closure _ from hc.symm ▸ Subgroup.mem_top _)
  · rintro s (hs|hs)
    · rw [hs]
      exact rename_by a .cycle (by decide) _ (by intro i;rw [finRotate_succ_apply];rfl)
    · rw [Set.mem_singleton_iff.mp hs]
      exact rename_by a .swap (by decide) _ (fun _ => rfl)
  · exact ⟨RingEquiv.refl _,fun _ => rfl⟩
  · rintro s t _ _ ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨q.trans p,fun i => by rw [RingEquiv.trans_apply,hq,hp,Equiv.Perm.mul_apply]⟩

omit [Stable a] in
lemma neg_value (a : ModelData) [Correct a] (i : Letter) :
    rep a (xs a i)⁻¹ = U a i ^ 3 := by
  have h : cube (rep a) (xs a i) := by rw [cube,inc_x,basis_cube]
  have e := faithful a (show rep a ((xs a i)^4) = rep a 1 by rw [map_one,fourth h])
  have v : (xs a i)⁻¹ = xs a i ^ 3 := inv_eq_of_mul_eq_one_left (by rw [←pow_succ,e])
  rw [v,map_pow];rfl

lemma invert_first (a : ModelData) [Correct a] [Stable a] :
    ∃ p : V a ≃+* V a, ∀ k, p (U a k) = if k=0 then rep a (xs a 0)⁻¹ else U a k := by
  let f := morph a .invert (by decide)
  have hf (k : Letter) : f (U a k) = if k=0 then rep a (xs a 0)⁻¹ else U a k := by
    unfold f
    rw [morph_apply,imageX]
    split
    · subst k
      rw [rep_neg,add_assoc]
    · rfl
  have surj (i : Letter) : ∃ y, f y = U a i := by
    by_cases hi : i=0
    · subst i
      refine ⟨U a 0 ^ 3,?_⟩
      rw [map_pow,hf,if_pos rfl,←map_pow]
      have h : (xs a 0)⁻¹ ^ 3 = xs a 0 := by
        rw [inv_pow,← inv_inj, inv_inv]
        apply faithful a
        rw [map_pow,neg_value];rfl
      rw [h];rfl
    · exact ⟨_,(hf _).trans (if_neg hi)⟩
  exact ⟨RingEquiv.ofBijective _ (unit_bijective _ surj),hf⟩

lemma shear_first (a : ModelData) [Correct a] [Stable a] :
    ∃ p : V a ≃+* V a, ∀ k, p (U a k) = if k=0 then U a 0 * U a 1 else U a k := by
  let f := morph a .shear (by decide)
  have hf (k : Letter) : f (U a k) = if k=0 then U a 0 * U a 1 else U a k := by
    unfold f
    rw [morph_apply,imageX]
    split
    · subst k
      simp only [U,rep_x,mul_add,mul_one,add_mul,one_mul]
      abel
    · rfl
  have surj (i : Letter) : ∃ y, f y = U a i := by
    by_cases hi : i=0
    · subst i
      refine ⟨U a 0 * U a 1 ^ 3,?_⟩
      rw [map_mul,map_pow,hf,hf,if_pos rfl,if_neg (by decide : (1:Letter) ≠ 0),
        ←neg_value,mul_assoc,U,U,←map_mul,mul_inv_cancel,map_one,mul_one]
    · exact ⟨_,(hf _).trans (if_neg hi)⟩
  exact ⟨RingEquiv.ofBijective _ (unit_bijective _ surj),hf⟩

end Burnside.Model
