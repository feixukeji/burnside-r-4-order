import Burnside.Automorphisms

namespace Burnside.Model
open Cubic
attribute [local irreducible] Binary.bit topBit

lemma pair_perm (i j : Letter) (h : i ≠ j) :
    ∃ s : Equiv.Perm Letter, s 0 = i ∧ s 1 = j := by
  let σ := Equiv.swap 0 i
  have e : σ 0 = i := Equiv.swap_apply_left _ _
  have f : σ 1 ≠ i := by rw [←e];exact σ.injective.ne (by decide)
  refine ⟨σ.trans (Equiv.swap (σ 1) j),?_,?_⟩
  · rw [Equiv.trans_apply,e,Equiv.swap_apply_of_ne_of_ne f.symm h]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]

theorem checks (a : ModelData) [Correct a] [Stable a] :
    Checks (rep a) (xs a) (filtration a) := by
  refine ⟨generates a,faithful a,?_,permute a,?_,?_,?_,?_,?_⟩
  · intro i;rw [inc_x]; exact X_degree a _
  · intro i
    let s := Equiv.swap 0 i
    have e : s 0 = i := Equiv.swap_apply_left _ _
    obtain ⟨p,hp⟩ := permute a s
    obtain ⟨t,ht⟩ := invert_first a
    refine ⟨(p.symm.trans t).trans p,?_⟩
    intro k
    obtain ⟨k,rfl⟩ := s.surjective k
    change p (t (p.symm (U a (s k)))) = _
    rw [← hp,p.symm_apply_apply,ht]
    by_cases hk : k=0
    · rw [if_pos hk,hk,e,if_pos rfl,neg_value,map_pow,hp,e,neg_value]
    · rw [if_neg hk,hp,if_neg (show s k ≠ i from e ▸ s.injective.ne hk)]
      rfl
  · intro i j h
    obtain ⟨s,e,f⟩ := pair_perm i j h
    obtain ⟨p,hp⟩ := permute a s
    obtain ⟨t,ht⟩ := shear_first a
    refine ⟨(p.symm.trans t).trans p,?_⟩
    intro k
    obtain ⟨k,rfl⟩ := s.surjective k
    change p (t (p.symm (U a (s k)))) = _
    rw [←hp,p.symm_apply_apply,ht]
    by_cases hk : k=0
    · rw [if_pos hk,hk,e,if_pos rfl,map_mul,map_mul,hp,hp,e,f]
      rfl
    · rw [if_neg hk,hp,if_neg (show s k ≠ i from e ▸ s.injective.ne hk)]
      rfl
  · refine ⟨P a .star,p_one _ _,?_,?_,?_⟩
    · exact fun x y => (p_mul .star x y).trans (if_pos rfl)
    · intro i
      rw [rep_x,map_add,p_one,p_x,imageX,rep_neg,add_assoc]
    · intro u;rw [inc_x];exact trace _
  · rw [cube,inc_x,basis_cube]
  · rw [inc_x];exact balanced a

theorem exponent (a : ModelData) [Correct a] [Stable a] : ExpFour (Aff (rep a)) :=
  Aff.exponent (checks a)

end Burnside.Model
