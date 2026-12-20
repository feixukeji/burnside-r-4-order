import Burnside.OrderTheorem

namespace Burnside
open Subgroup

abbrev Factor (i : ℕ) := ↥(L (B 6) i) ⧸ (L (B 6) (i+1)).subgroupOf (L (B 6) i)

lemma factor_iso (i : Nat) :
    Nonempty (Factor i ≃* ↥((L (B 6) i).map (q (i+1)))) := by
  let f := (q (G:=B 6) (i+1)).restrict (L (B 6) i)
  have k : f.ker = (L (B 6) (i+1)).subgroupOf (L (B 6) i) := by
    rw [MonoidHom.ker_restrict,QuotientGroup.ker_mk']
  have r : f.range = (L (B 6) i).map (q (i+1)) := by
    change ((q _).comp (L _ _).subtype).range = _
    rw [MonoidHom.range_comp,subtype_range]
  exact ⟨((QuotientGroup.quotientMulEquivOfEq k.symm).trans
    (QuotientGroup.quotientKerEquivRange f)).trans (MulEquiv.subgroupCongr r)⟩

lemma elementary {i r : Nat} {ι : Type} [Fintype ι] {f : ι → B 6}
    (s : Spans (i+1) f) (num : Nat.card ι = r)
    (size : (L (B 6) (i+2)).relIndex (L (B 6) (i+1)) = 2^r) :
    Nonempty (Factor (i+1) ≃* Coordinates (Fin r) 2) := by
  classical
  let K := (L (B 6) (i+1)).map (q (i+2))
  letI : CommGroup K := { K.toGroup with
    mul_comm := by
      rintro ⟨_,u,hu,rfl⟩ ⟨_,w,hw,rfl⟩
      exact Subtype.ext (q_comm (k:=i+2) hu hw (by omega)).eq }
  let e := Finite.equivFinOfCardEq num
  let v : Fin r → K := fun j => ⟨_,mem_map_of_mem _ (s.mem (e.symm j))⟩
  have exp (j) : v j ^ 2 = 1 := by
    apply Subtype.ext
    change q (i+2) (f (e.symm j)) ^ 2 = 1
    rw [←map_pow,q_kill]
    exact down (sq_shift (law 6) i (s.mem _)) (by omega)
  have onto : Function.Surjective (combine v exp) := by
    rw [←MonoidHom.range_eq_top,eq_top_iff]
    rintro ⟨_,u,hu,rfl⟩ _
    obtain ⟨a,ha,b,hb,he⟩ := mem_sup_of_normal_right.mp (s.cover hu)
    have inside : (closure (Set.range f)).map (q (i+2)) ≤
        (combine v exp).range.map K.subtype := by
      rw [MonoidHom.map_closure,closure_le]
      rintro _ ⟨_, ⟨t,rfl⟩,rfl⟩
      refine ⟨v (e t),⟨_,combine_unit v exp (e t)⟩,?_⟩
      change q (i+2) (f (e.symm (e t))) = _
      rw [e.symm_apply_apply]
    obtain ⟨z,hz,hval⟩ := inside (mem_map_of_mem (q (i+2)) ha)
    have eq : z = (⟨q (i+2) u,mem_map_of_mem _ hu⟩ : K) := by
      apply Subtype.ext
      change K.subtype z = q (i+2) u
      rw [hval,← he,map_mul,q_kill.mpr hb,mul_one]
    exact eq ▸ hz
  letI : Fintype K := Fintype.ofFinite _
  have bij : Function.Bijective (combine v exp) := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨onto,?_⟩
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,coordinates_card,Nat.card_fin,
        ←size,layer_card]
  obtain ⟨iso⟩ := factor_iso (i+1)
  exact ⟨iso.trans (MulEquiv.ofBijective _ bij).symm⟩

theorem second_factor : Nonempty (Factor 1 ≃* Coordinates (Fin 15) 2) :=
  elementary (i:=0) (pair_spans 6) pair_count (by rw [←pair_count];exact pairs_index 6)

theorem higher_factors (k : Nat) (hk : k ≤ 13) :
    Nonempty (Factor (k+2) ≃* Coordinates (Fin (width k)) 2) := by
  obtain ⟨_,h⟩ := allBounds k (by omega)
  exact elementary (i:=k+1) h (Nat.card_fin _) (factors_B64 k hk)

end Burnside
